;;; tuned-org-indent-tests.el --- Tests for tuned-org-indent -*- lexical-binding: t; -*-
;; Run: emacs --batch -Q -L lisp -L tests -l tests/tuned-org-indent-tests.el \
;;        -f ert-run-tests-batch-and-exit
;; The tests compare the text properties with the ones org-indent itself sets.

(require 'ert)
(require 'tuned-org-indent-kit)

(defmacro tuned-org-indent-test--with-org (text &rest body)
  "Run BODY in an Org buffer holding TEXT with `org-indent-mode' on."
  (declare (indent 1))
  `(with-temp-buffer
     (insert ,text)
     (let ((inhibit-message t)) (delay-mode-hooks (org-mode)) (org-indent-mode 1))
     (setq org-indent-agentized-buffers (delq (current-buffer) org-indent-agentized-buffers))
     (when (timerp org-indent-agent-timer) (cancel-timer org-indent-agent-timer))
     ,@body))

(defun tuned-org-indent-test--both ()
  "Return the line numbers where the tuned pass differs from org-indent's."
  (let ((orig (tuned-org-indent-kit-run
               (lambda () (org-indent-add-properties (point-min) (point-max)))))
        (tuned (tuned-org-indent-kit-run
                (lambda () (tuned-org-indent-add-properties (point-min) (point-max))))))
    (tuned-org-indent-kit-diff orig tuned)))

(ert-deftest tuned-org-indent-matches-org-indent-on-generated-sample ()
  (tuned-org-indent-test--with-org
      (with-temp-buffer (tuned-org-indent-kit-generate 60000) (buffer-string))
    (should (null (tuned-org-indent-test--both)))))

(ert-deftest tuned-org-indent-matches-org-indent-on-edge-cases ()
  (tuned-org-indent-test--with-org
      (concat "text before any headline\n- item before any headline\n"
              "* H1\n  indented text\n\ttab text\n \t- tab item\n"
              "- a\n  - b\n    continuation\n1. one\n2) two\n  * star item\n*bold* line\n"
              "#+begin_src sh\n- not item\n  1. nor this\n#+end_src\n- item again\n"
              "#+BEGIN_EXAMPLE\n  - inside\n#+END_EXAMPLE\n#+begin_quote\n- real item\n#+end_quote\n"
              "#+begin_src sh\n- unclosed block is no block\n"
              "** H2\n:PROPERTIES:\n:ID: x\n:END:\nSCHEDULED: <2026-01-02 Fri>\n- [ ] box\n"
              "| a | b |\n|---+---|\n: fixed\n\n   \n-----\n"
              "*** H3 :tag:\n- x :: def\n中文 text\n")
    (should (null (tuned-org-indent-test--both)))))

(ert-deftest tuned-org-indent-matches-with-headline-data-and-custom-width ()
  (tuned-org-indent-test--with-org
      "* H\nSCHEDULED: <2026-01-02 Fri>\n:PROPERTIES:\n:A: b\n:END:\ntext\n** H2\n- item\n"
    (let ((org-adapt-indentation 'headline-data)
          (org-indent-indentation-per-level 4))
      (org-indent--compute-prefixes)
      (should (null (tuned-org-indent-test--both))))
    (org-indent--compute-prefixes)))

(ert-deftest tuned-org-indent-refresh-after-edit-matches-a-full-pass ()
  (tuned-org-indent-test--with-org
      "* A\ntext\n#+begin_src sh\nx\n#+end_src\n- i\n** B\nmore\n"
    (tuned-org-indent-mode 1)
    (unwind-protect
        (progn
          (tuned-org-indent-add-properties (point-min) (point-max))
          (goto-char (point-min)) (search-forward "text")
          (insert "\n- new item\n  more")
          (goto-char (point-min)) (search-forward "x")
          (insert "\n- inside block")
          (goto-char (point-min)) (insert "** promoted\n")
          (let ((live (tuned-org-indent-kit-snapshot)))
            (should (null (tuned-org-indent-kit-diff
                           live
                           (tuned-org-indent-kit-run
                            (lambda () (org-indent-add-properties (point-min) (point-max)))))))))
      (tuned-org-indent-mode -1))))

(ert-deftest tuned-org-indent-delay-interrupts-and-resumes ()
  (tuned-org-indent-test--with-org
      (with-temp-buffer (tuned-org-indent-kit-generate 40000) (buffer-string))
    (let ((expected (tuned-org-indent-kit-run
                     (lambda () (org-indent-add-properties (point-min) (point-max)))))
          (pos (point-min)) (rounds 0))
      (org-indent-remove-properties (point-min) (point-max))
      ;; A zero delay stops at the first check; the pass must resume from the
      ;; position it reports and end with the same properties.
      (while (and pos (< rounds 1000))
        (setq rounds (1+ rounds))
        (setq pos (catch 'interrupt
                    (let ((org-indent-agent-resume-delay '(0 0 0)))
                      (cl-letf (((symbol-function 'current-idle-time) (lambda () '(0 0 0))))
                        (tuned-org-indent-add-properties pos (point-max) '(0 0 0))))
                    nil)))
      (when (timerp org-indent-agent-resume-timer) (cancel-timer org-indent-agent-resume-timer))
      (should (> rounds 1))
      (should (null (tuned-org-indent-kit-diff expected (tuned-org-indent-kit-snapshot)))))))

(ert-deftest tuned-org-indent-mode-installs-and-restores-advice ()
  (tuned-org-indent-mode 1)
  (should (advice-member-p #'tuned-org-indent-add-properties 'org-indent-add-properties))
  (tuned-org-indent-mode -1)
  (should-not (advice-member-p #'tuned-org-indent-add-properties 'org-indent-add-properties)))

(ert-deftest tuned-org-indent-initialize-buffer-completes ()
  (tuned-org-indent-test--with-org "* A\n- x\n** B\ntext\n"
    (tuned-org-indent-mode 1)
    (unwind-protect
        (progn
          (push (current-buffer) org-indent-agentized-buffers)
          (set-marker org-indent--initial-marker 1)
          (org-indent-initialize-buffer (current-buffer) '(1 0 0))
          (should-not (memq (current-buffer) org-indent-agentized-buffers))
          (should (get-text-property (1+ (string-search "text" (buffer-string))) 'wrap-prefix)))
      (tuned-org-indent-mode -1))))

(provide 'tuned-org-indent-tests)
