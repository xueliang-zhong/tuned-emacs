;;; tuned-ivy-tests.el --- tests for the ivy stack and its matching -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-ivy-tests.el -f ert-run-tests-batch-and-exit
;;
;; The ivy stack needs ivy, counsel, swiper and orderless.  A `-Q' Emacs
;; activates no package, so the suite looks for the profile's package
;; directory first; `bin/tuned' installs it at ~/.emacs-profiles/tuned-emacs
;; (on Windows, straight into ~/.emacs.d), and CI runs these tests after that
;; setup.  The matching itself is proved in lean/Tuned/IvyOrderless.lean.

;;; Code:

(require 'ert)
(require 'seq)

(defun tuned-ivy-tests--activate-packages ()
  "Put the profile's installed packages on `load-path', when they exist.
`-Q' reads no init file and activates nothing, so the unit-test run starts
with no ivy.  The directory the setup step wrote is the one `tuned-early'
would name: `elpa-MAJOR.MINOR' under the profile."
  (unless (require 'ivy nil t)
    (let* ((versioned (format "elpa-%d.%d" emacs-major-version emacs-minor-version))
           (roots (list (getenv "TUNED_PROFILE_DIR")
                        (expand-file-name "~/.emacs-profiles/tuned-emacs")
                        user-emacs-directory))
           (dirs (delq nil (mapcar (lambda (root)
                                     (and root (expand-file-name versioned root)))
                                   roots)))
           (dir (seq-find #'file-directory-p dirs)))
      (when dir
        (setq package-user-dir dir)
        (require 'package)
        (package-activate-all)))))

(tuned-ivy-tests--activate-packages)
(require 'tuned-ivy)

(defun tuned-ivy-tests--builder ()
  "The re-builder the ivy lists use."
  (ivy-alist-setting ivy-re-builders-alist))

(defun tuned-ivy-tests--keeps-p (filter candidate)
  "Non-nil when ivy's FILTER keeps CANDIDATE.
FILTER is what a re-builder returns: a regexp or a list of them."
  (and (member candidate (ivy--re-filter filter (list candidate))) t))

(defun tuned-ivy-tests--match-p (query candidate)
  "Non-nil when the ivy lists keep CANDIDATE for QUERY."
  (tuned-ivy-tests--keeps-p (funcall (tuned-ivy-tests--builder) query)
                            candidate))

;;; The builder

(ert-deftest tuned-ivy-uses-the-orderless-builder ()
  "The lists match with orderless, through its ivy adapter."
  (should (eq 'tuned-ivy-orderless-re-builder (tuned-ivy-tests--builder)))
  (should (eq 'orderless-ivy-highlight
              (cdr (assq 'tuned-ivy-orderless-re-builder
                         ivy-highlight-functions-alist)))))

(ert-deftest tuned-ivy-matches-the-words-in-any-order ()
  "Both orders of two words find a candidate, as orderless promises.
Proved in lean/Tuned/IvyOrderless.lean (`new_order_independent')."
  (should (tuned-ivy-tests--match-p "fo ba" "foo-bar"))
  (should (tuned-ivy-tests--match-p "fo ba" "bar-foo"))
  (should-not (tuned-ivy-tests--match-p "fo ba" "bar-baz")))

(ert-deftest tuned-ivy-regex-plus-was-order-dependent ()
  "The old builder matched the words in the order typed.
Proved in lean/Tuned/IvyOrderless.lean (`regex_plus_rejects_out_of_order')."
  (should (tuned-ivy-tests--keeps-p (ivy--regex-plus "fo ba") "foo-bar"))
  (should-not (tuned-ivy-tests--keeps-p (ivy--regex-plus "fo ba") "bar-foo")))

(ert-deftest tuned-ivy-an-empty-query-keeps-everything ()
  "Nothing typed lists every candidate."
  (should (equal '("foo-bar" "bar-foo")
                 (ivy--re-filter (funcall (tuned-ivy-tests--builder) "")
                                 '("foo-bar" "bar-foo")))))

;;; `!'

(ert-deftest tuned-ivy-negation-excludes-the-word ()
  "A word after `!' must not occur.
Proved in lean/Tuned/IvyOrderless.lean (`new_negation_is_literal')."
  (should (tuned-ivy-tests--match-p "foo !bar" "foo-baz"))
  (should-not (tuned-ivy-tests--match-p "foo !bar" "foo-bar"))
  (should (tuned-ivy-tests--match-p "!bar" "foo-baz"))
  (should-not (tuned-ivy-tests--match-p "!bar" "bar-foo")))

(ert-deftest tuned-ivy-suffix-negation-excludes-the-word ()
  "The affix dispatcher reads a trailing `!' as well.
Proved in lean/Tuned/IvyOrderless.lean (`suffix_bang_also_negates')."
  (should (tuned-ivy-tests--match-p "foo bar!" "foo-baz"))
  (should-not (tuned-ivy-tests--match-p "foo bar!" "foo-bar")))

(ert-deftest tuned-ivy-a-lone-bang-is-not-a-condition ()
  "A lone `!' adds nothing, as orderless's affix dispatcher does.
Proved in lean/Tuned/IvyOrderless.lean (`lone_bang_adds_no_condition')."
  (should (tuned-ivy-tests--match-p "!" "anything"))
  (should (tuned-ivy-tests--match-p "foo !" "foo-bar")))

(ert-deftest tuned-ivy-orderless-adapter-drops-the-negation ()
  "The raw adapter drops orderless's `!' predicate, so the wrapper exists.
`orderless-ivy-re-builder' keeps only the regexps of a compiled pattern;
`orderless-not' returns a predicate, and `!bar' then adds no condition.
Pinned in lean/Tuned/IvyOrderless.lean (`old_accepts_the_excluded_word')."
  (should (equal (orderless-ivy-re-builder "foo !bar")
                 (orderless-ivy-re-builder "foo")))
  (should (equal "" (orderless-ivy-re-builder "!bar"))))

(ert-deftest tuned-ivy-negation-is-an-ivy-negative-matcher ()
  "A negated word becomes `(RE . nil)', which ivy and swiper both read.
Proved in lean/Tuned/IvyOrderless.lean (`new_negation_is_literal')."
  (let ((re (tuned-ivy-orderless-re-builder "foo !bar")))
    (should (cdr (assoc "foo" re)))
    (should-not (cdr (assoc "bar" re)))))

;;; The other dispatchers

(ert-deftest tuned-ivy-orderless-dispatchers-still-work ()
  "The dispatchers that return a regexp keep their orderless meaning."
  (should (tuned-ivy-tests--match-p "^pro" "project-switch-to-buffer"))
  (should-not (tuned-ivy-tests--match-p "^pro" "switch-project"))
  (should (tuned-ivy-tests--match-p ",pstb" "project-switch-to-buffer"))
  (should-not (tuned-ivy-tests--match-p ",pstb" "project"))
  (should (tuned-ivy-tests--match-p "~fbr" "foo-bar"))
  (should (tuned-ivy-tests--match-p "=f.o" "f.o"))
  (should-not (tuned-ivy-tests--match-p "=f.o" "foo"))
  (should (tuned-ivy-tests--match-p "%foo" "foo-bar")))

(ert-deftest tuned-ivy-a-backslash-quotes-a-space ()
  "An escaped space is part of the word, not a separator."
  (should (tuned-ivy-tests--match-p "foo\\ bar" "x foo bar y"))
  (should-not (tuned-ivy-tests--match-p "foo\\ bar" "foo-bar")))

;;; Highlighting and swiper

(ert-deftest tuned-ivy-highlights-every-word ()
  "Each word of the query is highlighted in the candidate."
  (let* ((ivy-regex (funcall (tuned-ivy-tests--builder) "fo ba"))
         (highlight (cdr (assq 'tuned-ivy-orderless-re-builder
                               ivy-highlight-functions-alist)))
         (line (funcall highlight "foo-bar")))
    (should (equal "foo-bar" (substring-no-properties line)))
    (should (get-text-property 0 'face line))
    (should (get-text-property 4 'face line))
    (should-not (get-text-property 3 'face line))))

(ert-deftest tuned-ivy-swiper-filters-lines-with-the-same-regexps ()
  "swiper-isearch keeps a line when every matcher of the query holds.
The builder's list is the `(RE . MATCH-P)' shape swiper already reads, so a
`!word' excludes a line and not only a whole candidate string."
  (with-temp-buffer
    (insert "foo baz\nfoo bar\nbar baz\n")
    (let* ((positions (list (point-min)
                            (save-excursion
                              (goto-char (point-min))
                              (forward-line 1)
                              (point))
                            (save-excursion
                              (goto-char (point-min))
                              (forward-line 2)
                              (point))))
           (kept (swiper--isearch-filter-ignore-order
                  (funcall (tuned-ivy-tests--builder) "foo !bar")
                  (copy-sequence positions))))
      (should (equal (list (point-min)) kept)))))

(provide 'tuned-ivy-tests)
;;; tuned-ivy-tests.el ends here
