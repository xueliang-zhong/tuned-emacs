;;; tuned-tagbar-tests.el --- tests for the tagbar's pure helpers -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L tuned-emacs/lisp -L tuned-emacs/tests \
;;        -l tuned-emacs/tests/tuned-tagbar-tests.el -f ert-run-tests-batch-and-exit

;; The tagbar's grouping, icon choice and point-to-tag lookup are pure: they
;; take tags and return answers without touching a window.  Consult supplies
;; the tags in real use; a stand-in lets the module load in the batch run.

(require 'ert)
(require 'cl-lib)

(require 'tuned-tagbar)

(ert-deftest tuned-tagbar-grouped-keeps-first-appearance-order ()
  "Tags group by section in the order each section first appears."
  (let ((items '(("a" . 1) ("b" . 2) ("c" . 3))))
    (cl-letf (((symbol-function 'tuned-tagbar--group-title)
               (lambda (item _f) (if (equal (car item) "b") "Methods" "Functions"))))
      (should (equal '(("Functions" ("a" . 1) ("c" . 3))
                       ("Methods" ("b" . 2)))
                     (tuned-tagbar--grouped items nil))))))

(ert-deftest tuned-tagbar-kind-from-title-recognises-section-names ()
  "A section title names its icon kind, and an unknown title is a plain tag."
  (should (eq 'function (tuned-tagbar--kind-from-title "Functions")))
  (should (eq 'method (tuned-tagbar--kind-from-title "Methods")))
  (should (eq 'variable (tuned-tagbar--kind-from-title "Variables")))
  (should (eq 'heading (tuned-tagbar--kind-from-title "Headlines")))
  (should (eq 'tag (tuned-tagbar--kind-from-title "Stuff"))))

(ert-deftest tuned-tagbar-item-position-reads-marker-number-and-cons ()
  "A tag's position is read from a marker, a number, or a (POSITION . x) cons."
  (with-temp-buffer
    (insert "hello\n")
    (let ((marker (copy-marker 3)))
      (should (= 3 (tuned-tagbar--item-position (cons "x" marker))))
      (should (= 7 (tuned-tagbar--item-position (cons "x" 7))))
      (should (= 4 (tuned-tagbar--item-position (cons "x" (cons 4 nil))))))))

(ert-deftest tuned-tagbar-entry-enclosing-point-picks-the-nearest-tag-before-point ()
  "The tag that encloses point is the last one starting at or before it."
  (let ((tuned-tagbar--entries
         (list (list :item (cons "a" 10) :start 1 :end 2)
               (list :item (cons "b" 30) :start 3 :end 4)
               (list :item (cons "c" 50) :start 5 :end 6))))
    (should (equal "b" (car (plist-get (tuned-tagbar--entry-enclosing-point 35) :item))))
    (should-not (tuned-tagbar--entry-enclosing-point 5))))

(ert-deftest tuned-tagbar-icon-falls-back-to-unicode-without-nerd-font ()
  "With the auto style on a display without the Nerd Font, the Unicode symbol is used."
  (let ((tuned-tagbar-icon-style 'unicode))
    (should (equal "ƒ" (tuned-tagbar--icon 'function nil)))
    ;; With the Nerd Font wanted, its glyph is used instead of the symbol.
    (should (equal "\xea8c" (tuned-tagbar--icon 'function t)))
    (should (equal "" (tuned-tagbar--icon 'missing-kind nil)))))

(ert-deftest tuned-tagbar-icon-style-none-shows-nothing ()
  "The none style draws no icon at all."
  (let ((tuned-tagbar-icon-style 'none))
    (should (equal "" (tuned-tagbar--icon 'function t)))))

;; Proved in lean/Tuned/TagbarFlatten.lean: the old flattening appended a
;; section's items to a list that is reversed at the end, so a section came out
;; backwards and ahead of the items before it.
(ert-deftest tuned-tagbar-flatten-keeps-the-order-of-the-index ()
  (require 'imenu)
  (cl-flet ((names (index)
              (mapcar (lambda (item) (substring-no-properties (car item)))
                      (tuned-tagbar--flatten-imenu index))))
    ;; Plain items.
    (should (equal (names '(("a" . 1) ("b" . 2) ("c" . 3))) '("a" "b" "c")))
    ;; A section between plain items stays between them, in order.
    (should (equal (names '(("A" . 1) ("Sec" ("x" . 2) ("y" . 3)) ("B" . 4)))
                   '("A" "x" "y" "B")))
    ;; Two sections keep their own order and their order among themselves.
    (should (equal (names '(("S1" ("a" . 1) ("b" . 2)) ("S2" ("c" . 3) ("d" . 4))))
                   '("a" "b" "c" "d")))
    ;; A section inside a section.
    (should (equal (names '(("O" ("p" . 1) ("I" ("q" . 2) ("r" . 3)) ("s" . 4)) ("t" . 5)))
                   '("p" "q" "r" "s" "t")))
    ;; Each item keeps the title of its own section.
    (let ((items (tuned-tagbar--flatten-imenu
                  '(("S1" ("a" . 1)) ("S2" ("b" . 2))))))
      (should (equal (mapcar (lambda (item) (tuned-tagbar--group-title item nil)) items)
                     '("S1" "S2"))))))

;; The tags of an Emacs Lisp buffer, from its imenu index.
(defconst tuned-tagbar-tests--source
  "(defun tuned-tagbar-test-fn () nil)\n(defvar tuned-tagbar-test-var nil)\n")

(ert-deftest tuned-tagbar-imenu-items-come-from-the-index ()
  "The imenu index is flattened in order, each item carrying its section."
  (with-temp-buffer
    (emacs-lisp-mode)
    (insert tuned-tagbar-tests--source)
    (let* ((items (tuned-tagbar--items))
           (names (mapcar (lambda (item) (substring-no-properties (car item))) items))
           (var (seq-find (lambda (item) (equal (car item) "tuned-tagbar-test-var")) items)))
      (should (member "tuned-tagbar-test-fn" names))
      (should var)
      (should (equal "Variables" (tuned-tagbar--group-title var nil)))
      (should (integerp (tuned-tagbar--item-position var))))))

(ert-deftest tuned-tagbar-renders-the-tags-of-its-source ()
  "Rendering draws each tag of the source buffer into the tagbar."
  (let ((source (generate-new-buffer "tuned-tagbar-test-source.el"))
        (tagbar (get-buffer-create "*tuned-tagbar-test*")))
    (unwind-protect
        (save-window-excursion
          (delete-other-windows)
          (with-current-buffer source
            (emacs-lisp-mode)
            (insert tuned-tagbar-tests--source))
          (set-window-buffer (selected-window) source)
          (let ((side (split-window (selected-window) nil 'right)))
            (set-window-buffer side tagbar)
            (with-current-buffer tagbar (tuned-tagbar-mode))
            (let ((tuned-tagbar--source-window (selected-window))
                  (tuned-tagbar--window side))
              (tuned-tagbar--render)
              (with-current-buffer tagbar
                (should (string-match-p "tuned-tagbar-test-fn" (buffer-string)))
                (should (string-match-p "tuned-tagbar-test-var" (buffer-string)))))))
      (kill-buffer tagbar)
      (kill-buffer source))))

;; The titles are read with Org's own heading expression instead of
;; `org-get-heading', which was most of a refresh on a large file.
(ert-deftest tuned-tagbar-org-titles-are-those-of-org-get-heading ()
  (require 'org)
  (with-temp-buffer
    (insert "#+TODO: TODO WAIT | DONE\nbefore the first heading\n"
            "* TODO [#A] with all of them :a:b:\n"
            "** WAIT COMMENT a comment heading\n"
            "*** DONE [2/3] cookie and [[https://example.org][a link]]\n"
            "* COMMENT\n"
            "* TODO\n"
            "* \n"
            "*not a heading\n"
            "*\tnor this\n"
            "  * a list item\n"
            "* 中文标题 *bold* :标签:\n")
    (let ((org-inhibit-startup t)) (org-mode))
    (let ((expected nil))
      (goto-char (point-min))
      (while (re-search-forward "^\\*+ " nil t)
        (let ((title (substring-no-properties
                      (string-trim (org-get-heading t t t t)))))
          (push (cons (if (string-empty-p title) "(untitled)" title)
                      (line-beginning-position))
                expected)))
      (should (equal (nreverse expected)
                     (mapcar (lambda (item)
                               (cons (substring-no-properties (car item))
                                     (cdr item)))
                             (tuned-tagbar--org-items)))))))

(defmacro tuned-tagbar-tests--with-org (&rest body)
  "Run BODY with an Org `source' drawn in the tagbar buffer `tagbar'."
  (declare (indent 0))
  `(let ((source (generate-new-buffer "tuned-tagbar-test-source.org"))
         (tagbar (get-buffer-create tuned-tagbar--buffer-name)))
     (unwind-protect
         (save-window-excursion
           (delete-other-windows)
           (with-current-buffer source
             (insert "* one\nbody\n* two\n")
             (let ((org-inhibit-startup t)) (org-mode)))
           (set-window-buffer (selected-window) source)
           (let ((side (split-window (selected-window) nil 'right)))
             (set-window-buffer side tagbar)
             (with-current-buffer tagbar (tuned-tagbar-mode))
             (let ((tuned-tagbar--source-window (selected-window))
                   (tuned-tagbar--window side))
               (tuned-tagbar--render)
               ,@body)))
       (kill-buffer tagbar)
       (kill-buffer source))))

(ert-deftest tuned-tagbar-body-edits-move-the-tags-without-a-redraw ()
  (require 'org)
  (tuned-tagbar-tests--with-org
    (let ((tick (with-current-buffer tagbar (buffer-chars-modified-tick)))
          (markers (with-current-buffer tagbar
                     (mapcar #'cdr tuned-tagbar--items))))
      (with-current-buffer source
        (goto-char (point-min))
        (forward-line 1)
        (insert "more body\n"))
      (tuned-tagbar--render)
      (with-current-buffer tagbar
        (should (= tick (buffer-chars-modified-tick)))
        (should (equal markers (mapcar #'cdr tuned-tagbar--items)))
        (should (equal (mapcar (lambda (entry)
                                 (tuned-tagbar--item-position
                                  (plist-get entry :item)))
                               tuned-tagbar--entries)
                       (with-current-buffer source
                         (goto-char (point-min))
                         (let (starts)
                           (while (re-search-forward "^\\* " nil t)
                             (push (match-beginning 0) starts))
                           (nreverse starts)))))))))

(ert-deftest tuned-tagbar-heading-edits-redraw-and-release-the-markers ()
  (require 'org)
  (tuned-tagbar-tests--with-org
    (let ((old (with-current-buffer tagbar
                 (mapcar #'cdr tuned-tagbar--items))))
      (with-current-buffer source
        (goto-char (point-max))
        (insert "* three\n"))
      (tuned-tagbar--render)
      (with-current-buffer tagbar
        (should (string-match-p "three" (buffer-string))))
      (should-not (seq-some #'marker-buffer old))
      (let ((drawn (with-current-buffer tagbar
                     (mapcar #'cdr tuned-tagbar--items))))
        (with-current-buffer tagbar (tuned-tagbar--release-all))
        (should-not (seq-some #'marker-buffer drawn))))))

;; The look of a drawn tagbar.
(ert-deftest tuned-tagbar-clicking-a-tag-jumps-and-a-heading-folds ()
  (require 'org)
  (tuned-tagbar-tests--with-org
    (with-current-buffer tagbar
      (goto-char (point-min))
      (search-forward "Headings")
      (push-button (match-beginning 0))
      (should (plist-get (car tuned-tagbar--groups) :folded))
      (push-button (match-beginning 0))
      (should-not (plist-get (car tuned-tagbar--groups) :folded))
      (search-forward "two")
      (select-window (get-buffer-window tagbar))
      (push-button (match-beginning 0)))
    (should (eq (window-buffer) source))
    (with-current-buffer source
      (should (looking-at-p "\\* two")))))

(ert-deftest tuned-tagbar-outline-shows-levels-and-sections-name-functions ()
  (require 'org)
  (tuned-tagbar-tests--with-org
    (with-current-buffer source
      (goto-char (point-max))
      (insert "** child\n*** grandchild\n"))
    (let ((tuned-tagbar-icon-style 'none))
      (tuned-tagbar-refresh t))
    (with-current-buffer tagbar
      (let ((text (buffer-substring-no-properties (point-min) (point-max))))
        (should (string-match-p "Headings  4" text))
        (should (string-match-p "^  two$" text))
        (should (string-match-p "^  [│|] child$" text))
        (should (string-match-p "^  [│|] [│|] grandchild$" text)))
      ;; A name carries no button underline.
      (goto-char (point-min))
      (search-forward "child")
      (should (get-text-property (match-beginning 0) 'face))
      (should-not (eq 'button (get-text-property (match-beginning 0) 'face))))))

(defmacro tuned-tagbar-tests--with-elisp (&rest body)
  "Run BODY with the Emacs Lisp `source' shown beside its drawn `tagbar'."
  (declare (indent 0) (debug t))
  `(let ((source (generate-new-buffer "tuned-tagbar-test-index.el"))
         (tagbar (get-buffer-create tuned-tagbar--buffer-name))
         (imenu-auto-rescan nil))
     (unwind-protect
         (save-window-excursion
           (delete-other-windows)
           (with-current-buffer source
             (insert "(defun tuned-tagbar-test-one () 1)\n")
             (emacs-lisp-mode))
           (set-window-buffer (selected-window) source)
           (let ((side (split-window (selected-window) nil 'right)))
             (set-window-buffer side tagbar)
             (with-current-buffer tagbar (tuned-tagbar-mode))
             (let ((tuned-tagbar--source-window (selected-window))
                   (tuned-tagbar--window side))
               (tuned-tagbar--render)
               ,@body)))
       (kill-buffer tagbar)
       (kill-buffer source))))

(defun tuned-tagbar-tests--add (source name)
  "Add a function NAME at the end of SOURCE."
  (with-current-buffer source
    (goto-char (point-max))
    (insert (format "(defun %s () 2)\n" name))))

(defun tuned-tagbar-tests--shows (tagbar name)
  "Non-nil when TAGBAR lists NAME."
  (with-current-buffer tagbar
    (string-match-p (regexp-quote name) (buffer-string))))

(ert-deftest tuned-tagbar-new-definitions-show-without-imenu-auto-rescan ()
  "imenu keeps its first index by default; the tagbar reads a new one."
  (tuned-tagbar-tests--with-elisp
    ;; An index imenu made for itself must not be taken either.
    (with-current-buffer source (imenu--make-index-alist t))
    (tuned-tagbar-tests--add source "tuned-tagbar-test-two")
    (tuned-tagbar--render)
    (should (tuned-tagbar-tests--shows tagbar "tuned-tagbar-test-two"))))

(ert-deftest tuned-tagbar-large-buffer-is-read-again-on-save-or-g ()
  "Over the limit, edits move the tags and only a save or `g' reads again."
  (let ((imenu-auto-rescan-maxout 10))
    (tuned-tagbar-tests--with-elisp
      (with-current-buffer source
        (goto-char (point-min))
        (insert ";; above\n"))
      (tuned-tagbar-tests--add source "tuned-tagbar-test-two")
      (tuned-tagbar--render)
      (should-not (tuned-tagbar-tests--shows tagbar "tuned-tagbar-test-two"))
      (with-current-buffer tagbar
        (should (string-match-p "old: save or g" header-line-format))
        (should (= 10 (tuned-tagbar--item-position
                       (car tuned-tagbar--items)))))
      (tuned-tagbar-refresh t)
      (should (tuned-tagbar-tests--shows tagbar "tuned-tagbar-test-two"))
      (tuned-tagbar-tests--add source "tuned-tagbar-test-three")
      (with-current-buffer source (set-buffer-modified-p nil))
      (tuned-tagbar--render)
      (should (tuned-tagbar-tests--shows tagbar "tuned-tagbar-test-three"))
      (with-current-buffer tagbar
        (should-not (string-match-p "old:" header-line-format))))))

(ert-deftest tuned-tagbar-imenu-rescan-entry-is-not-a-tag ()
  (with-temp-buffer
    (emacs-lisp-mode)
    (insert tuned-tagbar-tests--source)
    (let ((items (tuned-tagbar--items)))
      (should-not (assoc "*Rescan*" items))
      (should (equal "Functions"
                     (tuned-tagbar--group-title
                      (assoc "tuned-tagbar-test-fn" items) nil))))))

(ert-deftest tuned-tagbar-glyphs-fall-back-when-the-display-lacks-them ()
  (cl-letf (((symbol-function 'char-displayable-p)
             (lambda (char) (< char 128))))
    (let ((tuned-tagbar-icon-style 'unicode))
      (should (equal "" (tuned-tagbar--icon 'function nil))))
    (should (equal "  | | "
                   (substring-no-properties (tuned-tagbar--guide 2 nil t))))
    (should (equal " ` "
                   (substring-no-properties (tuned-tagbar--guide 0 t nil))))))

;; A window and a terminal show the same symbols unless asked otherwise.
(ert-deftest tuned-tagbar-default-icons-are-the-terminal-ones ()
  (should (eq 'unicode (default-value 'tuned-tagbar-icon-style)))
  (cl-letf (((symbol-function 'display-graphic-p) (lambda (&rest _) t))
            ((symbol-function 'find-font) (lambda (&rest _) t))
            ((symbol-function 'char-displayable-p) (lambda (_) t)))
    (should-not (tuned-tagbar--nerd-icons-p))
    (should (equal "ƒ" (tuned-tagbar--icon 'function
                                           (tuned-tagbar--nerd-icons-p))))))

(ert-deftest tuned-tagbar-theorems-have-their-own-icon ()
  (should (eq 'theorem (tuned-tagbar--kind-from-title "Theorems")))
  (should (eq 'function (tuned-tagbar--kind-from-title "Definitions"))))

(ert-deftest tuned-tagbar-help-list-keys-run-their-commands ()
  "Each key in the tagbar's ? list, RET and TAB included, runs the listed command."
  (let ((groups (cdr (assq 'tuned-tagbar-mode tuned-help--menu-specs))))
    (should (assoc "RET" (cdr (assoc "Tags" groups))))
    (should (assoc "TAB" (cdr (assoc "Tags" groups))))
    (dolist (group groups)
      (dolist (spec (cdr group))
        (should (eq (nth 2 spec)
                    (keymap-lookup tuned-tagbar-mode-map (nth 0 spec))))))))

(ert-deftest tuned-tagbar-l-jumps-or-unfolds ()
  "l jumps to the tag on a tag line, and unfolds a folded section heading."
  (with-temp-buffer
    (tuned-tagbar-mode)
    (let ((inhibit-read-only t)
          jumped)
      (insert "Functions\n  a-function\n")
      (setq tuned-tagbar--groups
            (list (list :title "Functions" :heading 1 :start 11 :end 24
                        :folded t :overlay nil :arrow-overlay nil))
            tuned-tagbar--entries
            (list (list :item (cons "a-function" 1) :start 11 :end 24)))
      (cl-letf (((symbol-function 'tuned-tagbar--jump-item)
                 (lambda (item) (setq jumped (car item)))))
        (goto-char 1)
        (tuned-tagbar-open-at-point)
        (should-not (plist-get (car tuned-tagbar--groups) :folded))
        (should-not jumped)
        (goto-char 11)
        (tuned-tagbar-open-at-point)
        (should (equal "a-function" jumped))))
    (should (eq #'tuned-tagbar-open-at-point
                (keymap-lookup tuned-tagbar-mode-map "l")))))

(ert-deftest tuned-tagbar-h-goes-up-then-folds ()
  "h moves from a tag to its section heading, then folds the section."
  (with-temp-buffer
    (tuned-tagbar-mode)
    (let ((inhibit-read-only t))
      (insert "Functions\n  a-function\n")
      (setq tuned-tagbar--groups
            (list (list :title "Functions" :heading 1 :start 11 :end 24
                        :folded nil :overlay nil :arrow-overlay nil))
            tuned-tagbar--entries
            (list (list :item (cons "a-function" 1) :start 11 :end 24)))
      (goto-char 11)
      (tuned-tagbar-up)
      (should (= 1 (point)))
      (should-not (plist-get (car tuned-tagbar--groups) :folded))
      (tuned-tagbar-up)
      (should (plist-get (car tuned-tagbar--groups) :folded))
      (tuned-tagbar-up)
      (should (plist-get (car tuned-tagbar--groups) :folded))))
  (should (eq #'tuned-tagbar-up (keymap-lookup tuned-tagbar-mode-map "h"))))

;; TAB looks, RET goes.
(ert-deftest tuned-tagbar-tab-previews-and-stays-in-the-tagbar ()
  (let ((source (generate-new-buffer "tuned-tagbar-preview.el")))
    (unwind-protect
        (save-window-excursion
          (delete-other-windows)
          (switch-to-buffer source)
          (emacs-lisp-mode)
          (insert "(defun first () 1)\n\n(defun second () 2)\n")
          (goto-char (point-min))
          (let ((from (selected-window)))
            (select-window (tuned-tagbar-open))
            (goto-char (point-min))
            (search-forward "second")
            ;; On the name itself, where the button's own keys apply.
            (backward-char)
            (should (eq #'tuned-tagbar--toggle-at-point
                        (key-binding (kbd "TAB"))))
            (call-interactively (key-binding (kbd "TAB")))
            (should (eq (current-buffer) (tuned-tagbar--buffer)))
            (with-current-buffer source
              (should (= (window-point from)
                         (save-excursion (goto-char (point-min))
                                         (search-forward "(defun second")
                                         (line-beginning-position)))))))
      (tuned-tagbar-close)
      (kill-buffer source))))

;; `C-x 0' on the described window must not close a tagbar in the panel.
(ert-deftest tuned-tagbar-in-the-panel-outlives-its-source-window ()
  (require 'tuned-windows)
  (require 'tuned-panel)
  (let ((source (generate-new-buffer "tuned-tagbar-outlives.el")))
    (unwind-protect
        (save-window-excursion
          (delete-other-windows)
          (switch-to-buffer source)
          (emacs-lisp-mode)
          (insert "(defun first () 1)\n")
          (tuned-panel-mode 1)
          (let ((first (selected-window))
                (second (split-window-below)))
            (set-window-buffer second source)
            (tuned-tagbar-open)
            (select-window second)
            (delete-window first)
            (tuned-tagbar--post-command)
            (should (get-buffer-window (tuned-tagbar--buffer)))
            (should (eq tuned-tagbar--source-window second))))
      (tuned-tagbar-close)
      (tuned-panel-mode -1)
      (kill-buffer source))))

(provide 'tuned-tagbar-tests)
;;; tuned-tagbar-tests.el ends here
