;;; tuned-git-show.el --- Diff and commit views for tuned-git-status -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1") (tuned-async "0.1.0") (tuned-git-core "0.1.0"))
;; Keywords: tools, vc

;;; Commentary:
;; The faces shared by the status and commit buffers, the code that turns a
;; diff into foldable hunks, and the asynchronous commit view.  The status
;; buffer and the G commands use these; the Git processes and parsing live
;; in tuned-git-core.el.

;;; Code:

(require 'tuned-help) ; the ? key
(require 'subr-x)
(require 'seq)
(eval-when-compile (require 'tuned-tel))
(require 'tuned-async)
(require 'tuned-spinner)
(require 'tuned-git-core)

;; The faces keep the `tuned-git-status-' prefix although they live here: they
;; are user-facing, and themes customize them by name.  Renaming them would
;; break every theme that sets, say, `tuned-git-status-file'.
(defgroup tuned-git-status nil
  "Faces for `tuned-git-status'."
  :group 'tools)

;; The colours are Magit's, without loading Magit.  Each face below inherits a
;; Magit face, so a theme that colours Magit colours this status too.  Until
;; Magit is loaded those names have no definition, and a theme's settings for
;; them lie unused; so declare each with Magit's own default.  Magit's later
;; `defface' leaves a face that is already declared as it is, which is why the
;; specs and docstrings are copies of Magit's.
(defun tuned-git-show--declare-magit-face (face light dark docstring &rest args)
  "Declare the Magit FACE unless it exists.
LIGHT and DARK are its attributes on either background; DOCSTRING and ARGS
go to `custom-declare-face'."
  (unless (facep face)
    (apply #'custom-declare-face face
           `((((class color) (background light)) ,@light)
             (((class color) (background dark)) ,@dark))
           docstring args)))

(pcase-dolist
    (`(,face ,light ,dark ,docstring)
     '((magit-section-heading
        (:extend t :foreground "DarkGoldenrod4" :weight bold)
        (:extend t :foreground "LightGoldenrod2" :weight bold)
        "Face for section headings.")
       (magit-diff-file-heading
        (:extend t :weight bold) (:extend t :weight bold)
        "Face for diff file headings.")
       (magit-diff-hunk-heading
        (:extend t :background "grey90" :foreground "grey20")
        (:extend t :background "grey25" :foreground "grey95")
        "Face for diff hunk headings.")
       (magit-diff-added
        (:extend t :background "#ddffdd" :foreground "#22aa22")
        (:extend t :background "#335533" :foreground "#ddffdd")
        "Face for lines in a diff that have been added.")
       (magit-diff-removed
        (:extend t :background "#ffdddd" :foreground "#aa2222")
        (:extend t :background "#553333" :foreground "#ffdddd")
        "Face for lines in a diff that have been removed.")
       (magit-diff-context
        (:extend t :foreground "grey50") (:extend t :foreground "grey70")
        "Face for lines in a diff that are unchanged.")
       (magit-hash
        (:foreground "grey60") (:foreground "grey40")
        "Face for the commit object name in the log output.")
       (magit-tag
        (:foreground "Goldenrod4") (:foreground "LightGoldenrod2")
        "Face for tag labels shown in log buffer.")
       (magit-branch-local
        (:foreground "SkyBlue4") (:foreground "LightSkyBlue1")
        "Face for local branches.")
       (magit-branch-remote
        (:foreground "DarkOliveGreen4") (:foreground "DarkSeaGreen2")
        "Face for remote branch head labels shown in log buffer.")
       (magit-section-highlight
        (:extend t :background "grey95") (:extend t :background "grey20")
        "Face for highlighting the current section.")
       (magit-diff-hunk-heading-highlight
        (:extend t :background "grey80" :foreground "grey20")
        (:extend t :background "grey35" :foreground "grey95")
        "Face for current diff hunk headings.")
       (magit-diff-added-highlight
        (:extend t :background "#cceecc" :foreground "#22aa22")
        (:extend t :background "#336633" :foreground "#cceecc")
        "Face for lines in a diff that have been added.")
       (magit-diff-removed-highlight
        (:extend t :background "#eecccc" :foreground "#aa2222")
        (:extend t :background "#663333" :foreground "#eecccc")
        "Face for lines in a diff that have been removed.")
       (magit-diff-context-highlight
        (:extend t :background "grey95" :foreground "grey50")
        (:extend t :background "grey20" :foreground "grey70")
        "Face for lines in the current context in a diff.")
       (magit-dimmed
        (:foreground "grey50") (:foreground "grey50")
        "Face for text that shouldn't stand out.")))
  (tuned-git-show--declare-magit-face face light dark docstring
                                      :group 'tuned-git-status))

(defface tuned-git-status-heading
  '((t :inherit magit-section-heading :extend t))
  "Face for Git status section headings."
  :group 'tuned-git-status)

(defface tuned-git-status-branch
  '((t :inherit magit-branch-local))
  "Face for the current and other local branches."
  :group 'tuned-git-status)

(defface tuned-git-status-remote
  '((t :inherit magit-branch-remote))
  "Face for remote branches in the log."
  :group 'tuned-git-status)

(defface tuned-git-status-tag
  '((t :inherit magit-tag))
  "Face for tags in the log."
  :group 'tuned-git-status)

(defface tuned-git-status-file
  '((t :inherit magit-diff-file-heading))
  "Face for changed file names."
  :group 'tuned-git-status)

(defface tuned-git-status-status
  '((t :inherit magit-diff-file-heading))
  "Face for status labels such as \"modified\"."
  :group 'tuned-git-status)

(defface tuned-git-status-deleted
  '((t :inherit font-lock-warning-face))
  "Face for deleted and unmerged files."
  :group 'tuned-git-status)

(defface tuned-git-status-hash
  '((t :inherit magit-hash))
  "Face for commit hashes."
  :group 'tuned-git-status)

(defface tuned-git-status-ref
  '((t :inherit font-lock-string-face :box t))
  "Face for other decorations in the log."
  :group 'tuned-git-status)

(defface tuned-git-status-comment
  '((t :inherit magit-dimmed))
  "Face for status notes such as a clean working tree."
  :group 'tuned-git-status)

(defface tuned-git-status-hunk-heading
  '((t :inherit magit-diff-hunk-heading :extend t))
  "Face for diff hunk headings."
  :group 'tuned-git-status)

(defface tuned-git-status-added
  '((t :inherit magit-diff-added :extend t))
  "Face for added diff lines."
  :group 'tuned-git-status)

(defface tuned-git-status-removed
  '((t :inherit magit-diff-removed :extend t))
  "Face for removed diff lines."
  :group 'tuned-git-status)

(defface tuned-git-status-context
  '((t :inherit magit-diff-context :extend t))
  "Face for unchanged diff lines."
  :group 'tuned-git-status)

(defface tuned-git-status-section-highlight
  '((t :inherit magit-section-highlight :extend t))
  "Face for the other lines of the current section."
  :group 'tuned-git-status)

(defface tuned-git-status-hunk-heading-highlight
  '((t :inherit magit-diff-hunk-heading-highlight :extend t))
  "Face for hunk headings in the current section."
  :group 'tuned-git-status)

(defface tuned-git-status-added-highlight
  '((t :inherit magit-diff-added-highlight :extend t))
  "Face for added lines in the current section."
  :group 'tuned-git-status)

(defface tuned-git-status-removed-highlight
  '((t :inherit magit-diff-removed-highlight :extend t))
  "Face for removed lines in the current section."
  :group 'tuned-git-status)

(defface tuned-git-status-context-highlight
  '((t :inherit magit-diff-context-highlight :extend t))
  "Face for unchanged lines in the current section."
  :group 'tuned-git-status)

(defun tuned-git-show-label-face (label)
  "Return the face for status LABEL."
  (pcase label
    ((or "deleted" "unmerged") 'tuned-git-status-deleted)
    ((or "renamed" "copied") 'tuned-git-status-file)
    (_ 'tuned-git-status-status)))

;; ============================================================
;; Diff view
;; ============================================================

(defun tuned-git-show--split-diff (text)
  "Split diff TEXT into its header and hunks.
Return (HEADER HUNKS): HEADER is the text before the first hunk and
HUNKS is a list of line lists, each starting with its `@@' line."
  (let (header hunk hunks)
    (dolist (line (split-string (string-trim-right text) "\n"))
      (cond
       ((string-prefix-p "@@" line)
        (when hunk (push (nreverse hunk) hunks))
        (setq hunk (list line)))
       (hunk (push line hunk))
       (t (push line header))))
    (when hunk (push (nreverse hunk) hunks))
    (list (mapconcat #'identity (nreverse header) "\n") (nreverse hunks))))

(defun tuned-git-show--diff-path-header (rest)
  "Return PATH when REST is `a/PATH b/PATH' for a non-empty PATH, or nil."
  (let* ((n (/ (max 0 (- (length rest) 5)) 2))
         (path (and (> n 0) (substring rest 2 (+ 2 n)))))
    (and path (string= rest (concat "a/" path " b/" path)) path)))

(defun tuned-git-show--diff-path-rest (line)
  "Return LINE after its `diff --git ' prefix, or nil without one."
  (when (string-prefix-p "diff --git " line)
    (substring line (length "diff --git "))))

(defun tuned-git-show--diff-path (lines)
  "Return the path a per-file diff, given as LINES, applies to, or nil.
A rename or copy names it on its `rename to'/`copy to' line.
Otherwise the `diff --git a/X b/X' line names the same X twice, which
holds even when X has spaces; `diff --cc X' names it once."
  (when lines
    (let ((first (car lines)))
      (or (seq-some (lambda (line)
                      (and (string-match "\\`\\(?:rename\\|copy\\) to \\(.*\\)\\'" line)
                           (match-string 1 line)))
                    (seq-take-while (lambda (line) (not (string-prefix-p "@@" line)))
                                    (cdr lines)))
          (and (string-prefix-p "diff --cc " first)
               (substring first 10))
          (let ((rest (tuned-git-show--diff-path-rest first)))
            (and rest (tuned-git-show--diff-path-header rest)))))))

(tel-declare tuned-git-show--diff-path-header ((rest string)) (or null string))
(tel-declare tuned-git-show--diff-path-rest ((line string)) (or null string))
(tel-declare tuned-git-show--diff-path ((lines (list string))) (or null string))

(tel-theorem diff-path-header-roundtrip ((x string))
  :prop (implies (not (equal x ""))
                 :then (equal (tuned-git-show--diff-path-header
                               (concat "a/" x " b/" x))
                              x))
  :by-lean "
  intro hx
  have ha : \"a/\".toList = ['a', '/'] := by decide
  have hb : \" b/\".toList = [' ', 'b', '/'] := by decide
  have hxlen' : x.length = x.toList.length := String.length_toList.symm
  have hextract :
      String.ofList (List.drop 2 (List.take (2 + x.length) (\"a/\" ++ x ++ \" b/\" ++ x).toList)) = x := by
    simp only [String.toList_append, ha, hb, List.cons_append, List.nil_append]
    rw [show 2 + x.length = x.length + 1 + 1 by omega]
    rw [List.take_succ_cons, List.take_succ_cons]
    rw [List.append_assoc x.toList [' ', 'b', '/'] x.toList]
    rw [List.take_left' hxlen'.symm]
    rw [List.drop_succ_cons, List.drop_succ_cons]
    simp
  have hlen : ((\"a/\" ++ x ++ \" b/\" ++ x).length - 5) / 2 = x.length := by
    have ha2 : \"a/\".length = 2 := by decide
    have hb2 : \" b/\".length = 3 := by decide
    simp [String.length_append, ha2, hb2]
    omega
  have hxpos : 0 < x.length := by
    have hne : x.toList ≠ [] := by
      intro h
      apply hx
      exact String.toList_eq_nil_iff.mp h
    simpa [String.length_toList] using List.length_pos_iff.mpr hne
  unfold tuned_git_show__diff_path_header
  simp only
  rw [hlen]
  simp only [hxpos, ↓reduceIte, hextract]
  simp
  ")

(tel-theorem diff-path-header-sound ((rest string) (p string))
  :prop (implies (equal (tuned-git-show--diff-path-header rest) p)
                 :then (and (equal rest (concat "a/" p " b/" p))
                            (not (equal p ""))))
  :by-lean "
  intro h
  unfold tuned_git_show__diff_path_header at h
  simp only at h
  by_cases hn : (rest.length - 5) / 2 > 0
  · simp only [hn, ↓reduceIte, Option.getD_some] at h
    let path := String.ofList (List.drop 2 (List.take (2 + (rest.length - 5) / 2) rest.toList))
    change (if some path ≠ none ∧ decide (rest = \"a/\" ++ path ++ \" b/\" ++ path) = true then some path else none) = some p at h
    by_cases hm : rest = \"a/\" ++ path ++ \" b/\" ++ path
    · have hpath_ne : path ≠ \"\" := by
        intro hp
        have hlen : path.length = 0 := by simp [hp]
        have hplen : path.length = (rest.length - 5) / 2 := by
          simp only [path, String.length_ofList, List.length_drop, List.length_take,
            String.length_toList]
          have hle : 2 + (rest.length - 5) / 2 ≤ rest.length := by omega
          rw [Nat.min_eq_left hle]
          omega
        omega
      have hpath_eq : path = p := by
        have hsome : some path = some p := by simpa [hm] using h
        exact Option.some.inj hsome
      subst hpath_eq
      exact ⟨hm, hpath_ne⟩
    · have hnone : ¬ (some path ≠ none ∧ decide (rest = \"a/\" ++ path ++ \" b/\" ++ path) = true) := by
        intro hc
        exact hm (of_decide_eq_true hc.2)
      simp [hnone] at h
      exact absurd h.1 hm
  · simp [hn] at h

  ")

(tel-theorem diff-path-rest-of-git ((rest string))
  :prop (equal (tuned-git-show--diff-path-rest (concat "diff --git " rest)) rest)
  :by-lean "
  unfold tuned_git_show__diff_path_rest
  have ha : \"diff --git \".toList = ['d','i','f','f',' ','-','-','g','i','t',' '] := by decide
  have h11 : \"diff --git \".length = 11 := by decide
  have hpre : (\"diff --git \".toList.isPrefixOf (\"diff --git \" ++ rest).toList = true) := by
    simp [ha, String.toList_append]
  rw [if_pos (by simp [hpre])]
  have hlen : (\"diff --git \" ++ rest).length = 11 + rest.length := by
    simp [String.length_append, h11]
  have hy : rest.length = rest.toList.length := String.length_toList.symm
  simp only [String.toList_append, ha, List.cons_append, List.nil_append]
  rw [hlen, hy]
  let p : List Char := ['d','i','f','f',' ','-','-','g','i','t',' ']
  have hp : p.length = 11 := by decide
  change some (String.ofList (List.drop 11 (List.take (11 + rest.toList.length) (p ++ rest.toList)))) = some rest
  rw [show 11 + rest.toList.length = p.length + rest.toList.length by omega]
  rw [List.take_append]
  rw [List.take_of_length_le (by omega)]
  rw [show p.length + rest.toList.length - p.length = rest.toList.length by omega]
  rw [List.take_length, List.drop_left' hp, String.ofList_toList]
  ")

(tel-theorem diff-path-roundtrip ((x string))
  :prop (implies (not (equal x ""))
                 :then (equal (tuned-git-show--diff-path
                               (list (concat "diff --git "
                                             (concat "a/" x " b/" x))))
                              x))
  :by-lean "
  intro hx
  unfold tuned_git_show__diff_path
  dsimp only
  simp only [List.cons_ne_nil, List.headD_cons, List.tail_cons,
    List.takeWhile_nil, List.findSome?_nil, ne_eq, not_false_eq_true,
    not_true_eq_false]
  have hcc : (['d','i','f','f',' ','-','-','c','c',' '].isPrefixOf (\"diff --git \" ++ (\"a/\" ++ x ++ \" b/\" ++ x)).toList = true) = False := by simp
  have hgit : (['d','i','f','f',' ','-','-','g','i','t',' '].isPrefixOf (\"diff --git \" ++ (\"a/\" ++ x ++ \" b/\" ++ x)).toList = true) = True := by simp
  simp only [ite_true, ite_false, hcc, hgit, Option.none_or]
  change (if ¬ tuned_git_show__diff_path_rest (\"diff --git \" ++ (\"a/\" ++ x ++ \" b/\" ++ x)) = none then
      tuned_git_show__diff_path_header ((tuned_git_show__diff_path_rest (\"diff --git \" ++ (\"a/\" ++ x ++ \" b/\" ++ x))).getD \"\")
    else none) = some x
  rw [diff_path_rest_of_git]
  simp only [Option.getD_some]
  exact diff_path_header_roundtrip x hx
  ")

(tel-theorem diff-path-sound ((rest string) (p string))
  :prop (implies (equal (tuned-git-show--diff-path
                          (list (concat "diff --git " rest)))
                         p)
                 :then (and (equal rest (concat "a/" p " b/" p))
                            (not (equal p ""))))
  :by-lean "
  intro h
  unfold tuned_git_show__diff_path at h
  dsimp only at h
  simp only [List.cons_ne_nil, List.headD_cons, List.tail_cons,
    List.takeWhile_nil, List.findSome?_nil, ne_eq, not_false_eq_true,
    not_true_eq_false] at h
  have hcc : (['d','i','f','f',' ','-','-','c','c',' '].isPrefixOf (\"diff --git \" ++ rest).toList = true) = False := by simp
  have hgit : (['d','i','f','f',' ','-','-','g','i','t',' '].isPrefixOf (\"diff --git \" ++ rest).toList = true) = True := by simp
  simp only [ite_true, ite_false, hcc, hgit, Option.none_or] at h
  change (if ¬ tuned_git_show__diff_path_rest (\"diff --git \" ++ rest) = none then
      tuned_git_show__diff_path_header ((tuned_git_show__diff_path_rest (\"diff --git \" ++ rest)).getD \"\")
    else none) = some p at h
  rw [diff_path_rest_of_git] at h
  simp only [Option.getD_some] at h
  exact diff_path_header_sound rest p h
  ")

(tel-theorem diff-path-examples ()
  :prop (and (equal (tuned-git-show--diff-path
                     (list "diff --git a/old b/new" "rename to new"))
                    "new")
             (equal (tuned-git-show--diff-path
                     (list "diff --git a/old b/new" "copy to new"))
                    "new")
             (equal (tuned-git-show--diff-path
                     (list "diff --cc file.txt"))
                    "file.txt")
             (equal (tuned-git-show--diff-path
                     (list "diff --git a/x b/x" "@@ -1 +1 @@" "rename to y"))
                    "x"))
  :by-lean "decide")

(defun tuned-git-show-split-files (text)
  "Split the diff TEXT of many files into a list of (PATH . DIFF).
Each DIFF starts at its `diff --git' line, the same text `git diff --
PATH' prints for that file alone.  A header whose path cannot be read
\(a C-quoted name with control characters) is left out."
  (let (chunks lines)
    (dolist (line (split-string (string-trim-right text "\n+") "\n"))
      (when (string-match-p "\\`diff --\\(?:git\\|cc\\) " line)
        (when lines (push (nreverse lines) chunks))
        (setq lines nil))
      (when (or lines (string-match-p "\\`diff --\\(?:git\\|cc\\) " line))
        (push line lines)))
    (when lines (push (nreverse lines) chunks))
    (delq nil
          (mapcar (lambda (chunk)
                    (when-let* ((path (tuned-git-show--diff-path chunk)))
                      (cons path (concat (mapconcat #'identity chunk "\n") "\n"))))
                  (nreverse chunks)))))

(defun tuned-git-show--header-notes (header)
  "Return the informative lines of a diff HEADER.
The file name already appears on the section line, so drop the
`diff --git', `index', `---' and `+++' lines."
  (seq-remove (lambda (line)
                (or (string-empty-p line)
                    (string-match-p "\\`\\(?:diff --git \\|index \\|--- \\|\\+\\+\\+ \\)"
                                    line)))
              (split-string header "\n")))

(defun tuned-git-show--diff-line-face (line)
  "Return the face for one LINE of a diff."
  (if (string-empty-p line)
      'tuned-git-status-context
    (pcase (aref line 0)
      (?+ 'tuned-git-status-added)
      (?- 'tuned-git-status-removed)
      (_ 'tuned-git-status-context))))

(defun tuned-git-show-insert-diff (status path text)
  "Insert diff TEXT for PATH with STATUS as foldable hunk sections.
Return the hunk sections it made, newest first, or nil for a binary file
or a mode change.  The caller owns the section list, so this file does
not write another module's buffer-local state."
  (let* ((parts (tuned-git-show--split-diff text))
         (header (car parts))
         (hunks (cadr parts)))
    (if (null hunks)
        ;; Binary files and mode changes have no hunks, only header lines.
        (dolist (line (tuned-git-show--header-notes header))
          (insert (propertize (concat line "\n") 'face 'diff-header)))
      (let ((index 0)
            (sections nil))
        (dolist (hunk hunks)
          (setq index (1+ index))
          (let* ((patch (concat (if (string-empty-p header) "" (concat header "\n"))
                                (mapconcat #'identity hunk "\n") "\n"))
                 (section (list :key (format "hunk:%s:%s:%d" status path index)
                                :kind 'hunk
                                :status status
                                :path path
                                :patch patch
                                :hunk-text (mapconcat #'identity hunk "\n")
                                :heading-start (point))))
            (insert (propertize (concat (car hunk) "\n")
                                'face 'tuned-git-status-hunk-heading))
            (plist-put section :content-start (point))
            (dolist (line (cdr hunk))
              (insert (propertize (concat line "\n")
                                  'face (tuned-git-show--diff-line-face line))))
            (plist-put section :content-end (point))
            (push section sections)))
        sections))))

(defun tuned-git-show--ref-label (ref)
  "Return the log decoration REF, shortened and coloured by its kind.
REF is a full name, as `--decorate=full' prints it; any other text keeps
`tuned-git-status-ref'."
  (pcase-let ((`(,prefix . ,face)
               (seq-find (lambda (kind) (string-prefix-p (car kind) ref))
                         '(("tag: refs/tags/" . tuned-git-status-tag)
                           ("refs/heads/" . tuned-git-status-branch)
                           ("refs/remotes/" . tuned-git-status-remote)))))
    (if prefix
        (propertize (substring ref (length prefix)) 'face face)
      (propertize ref 'face 'tuned-git-status-ref))))

(defun tuned-git-show-insert-commit (line)
  "Insert one LINE of `git log' in `tuned-git-core-log-format' with faces."
  (if-let* ((fields (tuned-git-core-log-fields line)))
      (let* ((hash (nth 0 fields))
             (subject (nth 2 fields))
             (refs (seq-remove (lambda (ref)
                                 (or (string-prefix-p "HEAD -> " ref)
                                     (string-prefix-p "origin/HEAD -> " ref)
                                     (string= ref "origin/HEAD")
                                     ;; A remote's HEAD repeats one of its
                                     ;; branches.
                                     (string-match-p
                                      "\\`refs/remotes/.*/HEAD\\(?: -> .*\\)?\\'"
                                      ref)))
                               (split-string (nth 1 fields) ", " t)))
             (text (concat
                    (propertize hash 'face 'tuned-git-status-hash)
                    " "
                    (if refs
                        (concat (mapconcat #'tuned-git-show--ref-label refs " ")
                                " ")
                      "")
                    subject "\n")))
        (insert (propertize text 'tuned-git-status-commit hash)))
    (insert (concat line "\n"))))

(defun tuned-git-show--show-line-face (line)
  "Return the face for one LINE of `git show' diff output."
  (cond
   ((string-prefix-p "@@" line) 'tuned-git-status-hunk-heading)
   ((string-prefix-p "+++" line) 'diff-header)
   ((string-prefix-p "---" line) 'diff-header)
   ((string-prefix-p "+" line) 'tuned-git-status-added)
   ((string-prefix-p "-" line) 'tuned-git-status-removed)
   ((string-match-p
     "\\`\\(?:diff --\\(?:git\\|cc\\|combined\\) \\|index \\|new file mode \\|deleted file mode \\|old mode \\|new mode \\|similarity index \\|dissimilarity index \\|rename \\|copy \\|Binary files \\)"
     line)
    'diff-header)
   (t 'tuned-git-status-context)))

(defun tuned-git-show--insert-show-header-line (line)
  "Insert one LINE of a `git show' commit header with faces."
  (cond
   ((string-match "\\`commit \\([0-9a-f]+\\)\\'" line)
    (insert (propertize "commit " 'face 'tuned-git-status-heading)
            (propertize (match-string 1 line) 'face 'tuned-git-status-hash)
            "\n"))
   ((string-match "\\`\\(Author\\|Date\\|Merge\\|Committer\\): *\\(.*\\)\\'" line)
    (insert (propertize (concat (match-string 1 line) ":")
                        'face 'tuned-git-status-heading)
            " " (match-string 2 line) "\n"))
   (t (insert line "\n"))))

(defun tuned-git-show--insert-show (text)
  "Insert `git show' output TEXT, styled like the status buffer.
The commit header gets the status faces and every diff line the same
added, removed, context and hunk-heading faces as the status hunks."
  (let ((header t))
    (dolist (line (split-string (string-trim-right text) "\n"))
      (when (and header
                 (string-match-p "\\`diff --\\(?:git\\|cc\\|combined\\) " line))
        (setq header nil))
      (if header
          (tuned-git-show--insert-show-header-line line)
        (insert (propertize (concat line "\n")
                            'face (tuned-git-show--show-line-face line)))))))


;; ============================================================
;; Commit view
;; ============================================================
;; `git show' runs in the background: the buffer opens at once with the
;; commit hash and a loader, and is filled when the diff arrives.  A new
;; request for the same buffer (another commit, or the same hash again)
;; discards the older answer.
(defvar-local tuned-git-show--show-spinner nil
  "Overlay drawing the loader in this commit buffer.")

(defun tuned-git-show--show-draw (text)
  "Show TEXT in this commit buffer's loader; nil removes it."
  (if (and text (overlayp tuned-git-show--show-spinner))
      (overlay-put tuned-git-show--show-spinner 'display text)
    (when (overlayp tuned-git-show--show-spinner)
      (delete-overlay tuned-git-show--show-spinner)
      (setq tuned-git-show--show-spinner nil))))

(defun tuned-git-show--show-teardown ()
  "Stop this commit buffer's loader; `tuned-async' kills its process."
  (tuned-spinner-stop))

(defun tuned-git-show--show-fetch (hash root)
  "Fill this commit buffer with `git show' HASH, run in ROOT.
The run takes the buffer's `show' slot, so a newer request cancels it."
  (tuned-async-run
   :name "tuned-git-show"
   :command (list (tuned-git-core-executable) "--no-pager" "show" "--no-color" hash)
   :directory root
   :slot 'show
   :on-done (lambda (text code)
              (tuned-spinner-stop)
              (let ((inhibit-read-only t))
                (erase-buffer)
                (if (zerop code)
                    (tuned-git-show--insert-show text)
                  (insert (propertize "git show failed: " 'face 'error)
                          (string-trim text) "\n")))
              (goto-char (point-min))
              (dolist (window (get-buffer-window-list (current-buffer) nil t))
                (set-window-point window (point-min))))))

(defun tuned-git-show-commit (hash)
  "Show commit HASH in a read-only buffer, with the status buffer's faces.
The buffer opens at once and fills when `git show' answers."
  (let* ((root default-directory)
         (buffer (get-buffer-create (format "*git-show: %s*" hash))))
    (with-current-buffer buffer
      ;; The mode resets buffer-locals, but not `tuned-async''s ownership:
      ;; the fetch below still replaces an older one in the `show' slot.
      (tuned-git-show-mode)
      (let ((inhibit-read-only t))
        (erase-buffer)
        (insert (propertize "commit " 'face 'tuned-git-status-heading)
                (propertize hash 'face 'tuned-git-status-hash) "\n")
        (let ((start (point)))
          (insert "   ")
          (setq tuned-git-show--show-spinner (make-overlay start (point)))
          (overlay-put tuned-git-show--show-spinner
                       'face 'tuned-git-status-branch))
        (insert "  " (propertize "Loading..." 'face 'tuned-git-status-comment)
                "\n"))
      ;; A minute of frames at most, should git never answer.
      (tuned-spinner-start #'tuned-git-show--show-draw :limit 600)
      (add-hook 'kill-buffer-hook #'tuned-git-show--show-teardown nil t)
      (tuned-git-show--show-fetch hash root)
      (goto-char (point-min)))
    (pop-to-buffer buffer)
    buffer))


(define-derived-mode tuned-git-show-mode special-mode "Git-Show"
  "Major mode for `tuned-git-show-commit' buffers."
  (require 'diff-mode))
(tuned-help-bind tuned-git-show-mode-map)

(tuned-help-define-menu tuned-git-show-mode
  ("Move"
   ("<" "Go to the beginning" beginning-of-buffer)
   (">" "Go to the end" end-of-buffer)))

(provide 'tuned-git-show)
;;; tuned-git-show.el ends here
