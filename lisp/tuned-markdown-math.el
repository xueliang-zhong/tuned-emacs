;;; tuned-markdown-math.el --- readable mathematics in Markdown -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Xueliang Zhong

;;; Commentary:

;; `tuned-markdown-math-mode' shows the formulas of a Markdown buffer the
;; way they read: $\sum_{k<b} c(k)$ appears as a sum sign with its limits
;; raised and lowered.  It needs no LaTeX and no images: only the display of
;; each token changes, the buffer text stays, and the formula under point
;; shows its source.  A command it does not know stays as written.  In Org
;; buffers only the `#+begin_src markdown' blocks are read.
;;
;; The cutting of text into formulas and of a formula into tokens is modelled
;; in lean/Tuned/MarkdownMath.lean; the radicand has its proof beside it.

;;; Code:

(eval-when-compile (require 'tuned-tel))

(require 'cl-lib)
(require 'seq)
(require 'subr-x)

(defvar tuned-markdown-math-mode)
(declare-function markdown-code-block-at-pos "markdown-mode" (pos))
(defvar markdown-enable-math)

(defgroup tuned-markdown-math nil
  "Readable mathematics in Markdown."
  :group 'faces)

(defface tuned-markdown-math '((t :inherit font-lock-constant-face))
  "Face of a rendered formula.")

;;; Cutting the text

(defun tuned-markdown-math--find (close s from)
  "Return where CLOSE first occurs unescaped in S at or after FROM, or nil."
  (let ((i from)
        (length (length s))
        found)
    (while (and (not found) (< i length))
      (cond ((and (<= (+ i (length close)) length)
                  (string= close (substring s i (+ i (length close)))))
             (setq found i))
            ((= (aref s i) ?\\) (setq i (+ i 2)))
            (t (setq i (1+ i)))))
    found))

(defun tuned-markdown-math--blank-p (char)
  "Non-nil when CHAR is a blank."
  (memq char '(?\s ?\t ?\n)))

(defun tuned-markdown-math--opening (s i)
  "Return the formula of S that opens at I, or nil.
The value is (START BODY-START BODY-END END)."
  (let* ((length (length s))
         (next (and (< (1+ i) length) (aref s (1+ i))))
         (pair (lambda (width close)
                 (when-let* ((at (tuned-markdown-math--find close s (+ i width))))
                   (list i (+ i width) at (+ at (length close)))))))
    (cond
     ((and (eq (aref s i) ?\\) (eq next ?\[)) (funcall pair 2 "\\]"))
     ((and (eq (aref s i) ?\\) (eq next ?\()) (funcall pair 2 "\\)"))
     ((and (eq (aref s i) ?$) (eq next ?$))
      (let ((span (funcall pair 2 "$$")))
        (and span (< (nth 1 span) (nth 2 span)) span)))
     ((eq (aref s i) ?$)
      (let ((span (funcall pair 1 "$")))
        (and span
             (< (nth 1 span) (nth 2 span))
             (not (tuned-markdown-math--blank-p (aref s (nth 1 span))))
             (not (tuned-markdown-math--blank-p (aref s (1- (nth 2 span)))))
             (not (and (< (nth 3 span) length)
                       (<= ?0 (aref s (nth 3 span)) ?9)))
             (not (seq-contains-p (substring s (nth 1 span) (nth 2 span)) ?`))
             span))))))

(defun tuned-markdown-math--skip (s i)
  "Return how many characters of S at I are taken as plain text at once."
  (let* ((length (length s))
         (char (aref s i))
         (next (and (< (1+ i) length) (aref s (1+ i)))))
    (cond
     ((and (eq char ?\\) next) 2)
     ((and (eq char ?$) (eq next ?$)) 2)
     ((eq char ?`)
      (let ((end i))
        (while (and (< end length) (eq (aref s end) ?`))
          (setq end (1+ end)))
        (let* ((run (- end i))
               (close (tuned-markdown-math--find (substring s i end) s end)))
          (if close (- (+ close run) i) run))))
     (t 1))))

(defun tuned-markdown-math--spans (s)
  "Return the formulas of S, each as (START BODY-START BODY-END END)."
  (let ((i 0)
        spans)
    (while (< i (length s))
      (if-let* ((span (tuned-markdown-math--opening s i)))
          (progn (push span spans)
                 (setq i (nth 3 span)))
        (setq i (+ i (tuned-markdown-math--skip s i)))))
    (nreverse spans)))

(defun tuned-markdown-math--token-length (s i)
  "Return the length of the token of S that starts at I."
  (let* ((length (length s))
         (char (aref s i))
         (run (lambda (from predicate)
                (let ((end from))
                  (while (and (< end length) (funcall predicate (aref s end)))
                    (setq end (1+ end)))
                  (- end i))))
         (alpha (lambda (c) (or (<= ?a c ?z) (<= ?A c ?Z)))))
    (cond
     ((and (eq char ?\\) (< (1+ i) length))
      (if (funcall alpha (aref s (1+ i)))
          (funcall run (+ i 2) alpha)
        2))
     ((tuned-markdown-math--blank-p char)
      (funcall run (1+ i) #'tuned-markdown-math--blank-p))
     (t 1))))

(defun tuned-markdown-math--tokens (s)
  "Cut S into tokens, each as (START . END)."
  (let ((i 0)
        tokens)
    (while (< i (length s))
      (let ((end (+ i (tuned-markdown-math--token-length s i))))
        (push (cons i end) tokens)
        (setq i end)))
    (nreverse tokens)))

;;; What each token shows

;; Modelled as `Tuned.MarkdownMath.arrows'.
(defconst tuned-markdown-math--arrows
  '(("to" . "→") ("rightarrow" . "→") ("gets" . "←")
    ("leftarrow" . "←") ("leftrightarrow" . "↔") ("Rightarrow" . "⇒")
    ("Leftarrow" . "⇐") ("Leftrightarrow" . "⇔") ("longrightarrow" . "⟶")
    ("longleftarrow" . "⟵") ("longleftrightarrow" . "⟷") ("Longrightarrow" . "⟹")
    ("Longleftarrow" . "⟸") ("Longleftrightarrow" . "⟺") ("implies" . "⟹")
    ("impliedby" . "⟸") ("iff" . "⟺") ("mapsto" . "↦")
    ("longmapsto" . "⟼") ("hookrightarrow" . "↪") ("hookleftarrow" . "↩")
    ("twoheadrightarrow" . "↠") ("rightsquigarrow" . "⇝") ("leadsto" . "⇝")
    ("uparrow" . "↑") ("downarrow" . "↓") ("updownarrow" . "↕")
    ("Uparrow" . "⇑") ("Downarrow" . "⇓") ("nearrow" . "↗")
    ("searrow" . "↘") ("swarrow" . "↙") ("nwarrow" . "↖"))
  "What each arrow command shows.")

(defconst tuned-markdown-math--symbols
  (let ((table (make-hash-table :test 'equal)))
    (pcase-dolist (`(,name . ,shown)
                   '(;; Greek
                     ("alpha" . "α") ("beta" . "β") ("gamma" . "γ") ("delta" . "δ")
                     ("epsilon" . "ϵ") ("varepsilon" . "ε") ("zeta" . "ζ") ("eta" . "η")
                     ("theta" . "θ") ("vartheta" . "ϑ") ("iota" . "ι") ("kappa" . "κ")
                     ("lambda" . "λ") ("mu" . "μ") ("nu" . "ν") ("xi" . "ξ")
                     ("pi" . "π") ("rho" . "ρ") ("sigma" . "σ") ("tau" . "τ")
                     ("upsilon" . "υ") ("phi" . "ϕ") ("varphi" . "φ") ("chi" . "χ")
                     ("psi" . "ψ") ("omega" . "ω") ("Gamma" . "Γ") ("Delta" . "Δ")
                     ("Theta" . "Θ") ("Lambda" . "Λ") ("Xi" . "Ξ") ("Pi" . "Π")
                     ("Sigma" . "Σ") ("Phi" . "Φ") ("Psi" . "Ψ") ("Omega" . "Ω")
                     ;; Big operators
                     ("sum" . "∑") ("prod" . "∏") ("coprod" . "∐") ("int" . "∫")
                     ("oint" . "∮") ("bigcup" . "⋃") ("bigcap" . "⋂")
                     ("bigsqcup" . "⨆") ("bigvee" . "⋁") ("bigwedge" . "⋀")
                     ;; Binary operators
                     ("pm" . "±") ("mp" . "∓") ("times" . "×") ("div" . "÷")
                     ("cdot" . "·") ("ast" . "∗") ("star" . "⋆") ("circ" . "∘")
                     ("bullet" . "•") ("oplus" . "⊕") ("otimes" . "⊗")
                     ("cup" . "∪") ("cap" . "∩") ("sqcup" . "⊔") ("sqcap" . "⊓")
                     ("setminus" . "\\") ("vee" . "∨") ("lor" . "∨")
                     ("wedge" . "∧") ("land" . "∧")
                     ;; Relations
                     ("le" . "≤") ("leq" . "≤") ("ge" . "≥") ("geq" . "≥")
                     ("ne" . "≠") ("neq" . "≠") ("equiv" . "≡") ("approx" . "≈")
                     ("cong" . "≅") ("simeq" . "≃") ("sim" . "∼") ("propto" . "∝")
                     ("ll" . "≪") ("gg" . "≫") ("prec" . "≺") ("succ" . "≻")
                     ("preceq" . "⪯") ("succeq" . "⪰")
                     ("in" . "∈") ("notin" . "∉") ("ni" . "∋")
                     ("subset" . "⊂") ("subseteq" . "⊆") ("subsetneq" . "⊊")
                     ("supset" . "⊃") ("supseteq" . "⊇") ("supsetneq" . "⊋")
                     ("sqsubseteq" . "⊑") ("mid" . "|") ("nmid" . "∤")
                     ("parallel" . "∥") ("perp" . "⊥") ("vdash" . "⊢")
                     ("dashv" . "⊣") ("models" . "⊨") ("coloneqq" . "≔")
                     ;; Others
                     ("forall" . "∀") ("exists" . "∃") ("nexists" . "∄")
                     ("neg" . "¬") ("lnot" . "¬") ("top" . "⊤") ("bot" . "⊥")
                     ("emptyset" . "∅") ("varnothing" . "∅") ("infty" . "∞")
                     ("partial" . "∂") ("nabla" . "∇") ("aleph" . "ℵ")
                     ("ell" . "ℓ") ("prime" . "′") ("angle" . "∠")
                     ("ldots" . "…") ("dots" . "…") ("cdots" . "⋯")
                     ("vdots" . "⋮") ("ddots" . "⋱") ("triangle" . "△")
                     ("Box" . "□") ("square" . "□") ("checkmark" . "✓")
                     ;; Delimiters
                     ("vert" . "|") ("lvert" . "|") ("rvert" . "|")
                     ("Vert" . "‖") ("lVert" . "‖") ("rVert" . "‖")
                     ("langle" . "⟨") ("rangle" . "⟩") ("lfloor" . "⌊")
                     ("rfloor" . "⌋") ("lceil" . "⌈") ("rceil" . "⌉")
                     ("lbrace" . "{") ("rbrace" . "}") ("backslash" . "\\")
                     ;; Spacing
                     ("quad" . "  ") ("qquad" . "    ")))
      (puthash (concat "\\" name) shown table))
    (pcase-dolist (`(,name . ,shown) tuned-markdown-math--arrows)
      (puthash (concat "\\" name) shown table))
    ;; Function names are upright words.
    (dolist (name '("sin" "cos" "tan" "log" "ln" "exp" "max" "min" "sup" "inf"
                    "lim" "det" "dim" "ker" "gcd" "deg" "arg" "Pr"))
      (puthash (concat "\\" name) name table))
    ;; Escaped characters and spacing.
    (pcase-dolist (`(,token . ,shown)
                   '(("\\{" . "{") ("\\}" . "}") ("\\|" . "‖") ("\\_" . "_")
                     ("\\$" . "$") ("\\%" . "%") ("\\#" . "#") ("\\&" . "&")
                     ("\\," . " ") ("\\;" . " ") ("\\:" . " ") ("\\ " . " ")
                     ("\\!" . "") ("'" . "′")))
      (puthash token shown table))
    ;; Sizing commands say nothing here.
    (dolist (name '("left" "right" "big" "Big" "bigg" "Bigg" "bigl" "bigr"
                    "Bigl" "Bigr" "middle" "limits" "nolimits" "displaystyle"))
      (puthash (concat "\\" name) "" table))
    table)
  "What a token shows.")

(defconst tuned-markdown-math--styles
  '("\\operatorname" "\\mathrm" "\\text" "\\textrm" "\\textit" "\\textbf"
    "\\texttt" "\\textsf" "\\mathbf" "\\mathit" "\\mathsf" "\\mathtt"
    "\\boldsymbol" "\\mathbb" "\\mathcal"
    ;; A vector is bold: the combining arrow sits beside its letter in many fonts.
    "\\vec")
  "Commands that only style their argument.")

(defconst tuned-markdown-math--accents
  '(("\\hat" . #x302) ("\\tilde" . #x303) ("\\bar" . #x304)
    ("\\overline" . #x305) ("\\dot" . #x307))
  "Commands that put a combining mark on their argument.")

(defconst tuned-markdown-math--blackboard
  '((?C . "ℂ") (?F . "𝔽") (?N . "ℕ") (?P . "ℙ") (?Q . "ℚ") (?R . "ℝ")
    (?Z . "ℤ") (?B . "𝔹") (?E . "𝔼") (?K . "𝕂"))
  "Blackboard bold letters.")

(defconst tuned-markdown-math--superscripts
  (cl-mapcar #'cons
             "0123456789+-−=()abcdefghijklmnoprstuvwxyzABDEGHIJKLMNOPRTUVW′"
             "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁻⁼⁽⁾ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻᴬᴮᴰᴱᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾᴿᵀᵁⱽᵂ′")
  "Characters that have a superscript form.")

(defconst tuned-markdown-math--subscripts
  (cl-mapcar #'cons "0123456789+-−=()aehijklmnoprstuvx"
             "₀₁₂₃₄₅₆₇₈₉₊₋₋₌₍₎ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ")
  "Characters that have a subscript form.")

;; The walk over the tokens of one formula.  An edit is (START END SHOWN LEVEL):
;; show SHOWN instead of those characters.  LEVEL lists the scripts they are in,
;; outermost first, 1 for a superscript and -1 for a subscript; nil is the
;; baseline.  SHOWN is (stack SUB SUP) for two scripts drawn in one column, or
;; (vector LETTERS) for letters with an arrow drawn over them, or (sqrt TEXT)
;; for TEXT under a radical sign whose bar runs over it.
;; Every function takes the tokens still to be read and returns the rest.

(defvar tuned-markdown-math--body "" "The formula being walked.")
(defvar tuned-markdown-math--edits nil "Edits found so far, last first.")
(defvar tuned-markdown-math--raise t "Non-nil when the display can raise text.")

(defun tuned-markdown-math--text (token)
  "Return the characters of TOKEN."
  (substring tuned-markdown-math--body (car token) (cdr token)))

(defun tuned-markdown-math--edit (token shown level)
  "Record that TOKEN shows SHOWN at LEVEL, unless that changes nothing."
  (unless (and (null level)
               (equal shown (tuned-markdown-math--text token)))
    (push (list (car token) (cdr token) shown level)
          tuned-markdown-math--edits)))

(defun tuned-markdown-math--skip-blanks (tokens level)
  "Hide the blanks at the head of TOKENS, at LEVEL; return the rest."
  (while (and tokens (string-blank-p (tuned-markdown-math--text (car tokens))))
    (tuned-markdown-math--edit (pop tokens) "" level))
  tokens)

(defun tuned-markdown-math--group (tokens level open close style)
  "Walk the group that starts TOKENS at LEVEL, showing its braces as OPEN, CLOSE.
STYLE is the command styling it, or nil.  Return the tokens after it."
  (tuned-markdown-math--edit (pop tokens) open level)
  (while (and tokens (not (equal (tuned-markdown-math--text (car tokens)) "}")))
    (setq tokens (tuned-markdown-math--atom tokens level style)))
  (when tokens
    (tuned-markdown-math--edit (pop tokens) close level))
  tokens)

(defun tuned-markdown-math--single-p (tokens)
  "Non-nil when the group at the head of TOKENS holds at most one token."
  (seq-some (lambda (n)
              (when-let* ((token (nth n tokens)))
                (equal (tuned-markdown-math--text token) "}")))
            '(1 2)))

(defun tuned-markdown-math--argument (tokens level open close)
  "Walk the argument at the head of TOKENS at LEVEL.
A group of several tokens shows OPEN and CLOSE.  Return the tokens after it."
  (setq tokens (tuned-markdown-math--skip-blanks tokens level))
  (cond
   ((null tokens) nil)
   ((equal (tuned-markdown-math--text (car tokens)) "{")
    (if (tuned-markdown-math--single-p tokens)
        (tuned-markdown-math--group tokens level "" "" nil)
      (tuned-markdown-math--group tokens level open close nil)))
   (t (tuned-markdown-math--atom tokens level nil))))

(defun tuned-markdown-math--flat (edits table)
  "Return EDITS written with the characters of TABLE, or nil if one has none."
  (catch 'none
    (mapcar (lambda (edit)
              (pcase-let ((`(,start ,end ,shown ,_) edit))
                (list start end
                      (apply #'string
                             (mapcar (lambda (char)
                                       (cond ((tuned-markdown-math--blank-p char)
                                              char)
                                             ((alist-get char table))
                                             (t (throw 'none nil))))
                                     shown))
                      nil)))
            edits)))

;;; The walk: cases

(defun tuned-markdown-math--cut (tokens)
  "Cut TOKENS, a list of strings, into cells.
Return (FIRST (SEPARATOR . CELL)...): a SEPARATOR is \"&\" or \"\\\\\", and
one inside braces does not cut."
  (let ((depth 0)
        separator cell cells)
    (dolist (token tokens)
      (if (and (= depth 0) (member token '("&" "\\\\")))
          (progn (push (cons separator (nreverse cell)) cells)
                 (setq separator token
                       cell nil))
        (cond ((equal token "{") (setq depth (1+ depth)))
              ((equal token "}") (setq depth (max 0 (1- depth)))))
        (push token cell)))
    (push (cons separator (nreverse cell)) cells)
    (let ((all (nreverse cells)))
      (cons (cdar all) (cdr all)))))

(defun tuned-markdown-math--plain (source)
  "Return the formula SOURCE as one line of characters."
  (let ((out source))
    (dolist (edit (reverse (tuned-markdown-math--render source nil)))
      (setq out (concat (substring out 0 (nth 0 edit))
                        (nth 2 edit)
                        (substring out (nth 1 edit)))))
    (string-trim (replace-regexp-in-string "[ \t\n]+" " " out))))

(defun tuned-markdown-math--rows (body)
  "Return the rows of the `cases' body BODY, each a list of cells."
  (pcase-let ((`(,first . ,more)
               (tuned-markdown-math--cut
                (mapcar (lambda (token)
                          (substring body (car token) (cdr token)))
                        (tuned-markdown-math--tokens body)))))
    (let ((cell (lambda (tokens)
                  (tuned-markdown-math--plain (apply #'concat tokens))))
          row rows)
      (push (funcall cell first) row)
      (pcase-dolist (`(,separator . ,tokens) more)
        (when (equal separator "\\\\")
          (push (nreverse row) rows)
          (setq row nil))
        (push (funcall cell tokens) row))
      (push (nreverse row) rows)
      ;; A `\\\\' before the end starts no row.
      (nreverse (if (equal (car rows) '("")) (cdr rows) rows)))))

(defconst tuned-markdown-math--environments
  '(("cases" . cases) ("aligned" . aligned) ("align" . aligned)
    ("align*" . aligned))
  "The environments drawn, and how.")

(defun tuned-markdown-math--environment (tokens)
  "Walk the environment at the head of TOKENS, one of `--environments'.
Return the tokens after it, or nil, having done nothing, when it is not
one of them, has no end or holds another environment."
  (let* ((body tuned-markdown-math--body)
         (start (car (car tokens)))
         (name (and (eql (string-match "\\\\begin{\\([^}]*\\)}" body start) start)
                    (match-string 1 body)))
         (how (cdr (assoc name tuned-markdown-math--environments)))
         (open (and how (match-end 0)))
         (ending (format "\\end{%s}" name))
         (close (and how (string-search ending body open))))
    (when (and close
               (not (string-search "\\begin{" (substring body open close))))
      (let ((end (+ close (length ending))))
        (push (list start end
                    (list how (tuned-markdown-math--rows
                               (substring body open close)))
                    nil)
              tuned-markdown-math--edits)
        (while (and tokens (< (car (car tokens)) end))
          (setq tokens (cdr tokens)))
        (or tokens t)))))

(defun tuned-markdown-math--radicand (source)
  "Return what is between the braces of the radicand SOURCE, or nil.
SOURCE follows `\\sqrt'; nil when it is not one non-empty braced group."
  (declare (ftype (function (string) (or null string))))
  (let ((inside (string-trim source)))
    (and (string-prefix-p "{" inside)
         (string-suffix-p "}" inside)
         (> (length inside) 2)
         (substring inside 1 -1))))

(tel-declare tuned-markdown-math--radicand ((source string)) (or null string))

(tel-theorem markdown-math-root-bar-covers-the-braces
    ((source string) (b string))
  :prop (implies (equal (tuned-markdown-math--radicand source) b)
                 :then (and (equal (string-trim source) (concat "{" b "}"))
                            (not (equal b ""))))
  :by ((intro h)
       (unfold tuned-markdown-math--radicand :at h)
       (simp :at h)
       (obtain (hp hb) h)
       (obtain (hpre hsuf hgt) hp)
       (obtain ((u (lean "List Char")) hu) hpre)
       (obtain ((w (lean "List Char")) hw) hsuf)
       (have ht (lean "(Tel.Str.trim source).toList = '{' :: u")
         :by (exact (lean "hu.symm")))
       (have hwsuf (lean "(Tel.Str.trim source).toList = w ++ ['}']")
         :by (exact (lean "hw.symm")))
       (have htlen
           (lean "(Tel.Str.trim source).length = (Tel.Str.trim source).toList.length")
         :by (exact (lean "String.length_toList.symm")))
       (have hgtlist (lean "2 < (Tel.Str.trim source).toList.length")
         :by (omega))
       (have hwne (lean "w ≠ []")
         :by ((intro hwempty)
              (rw hwempty (lean "List.nil_append") :at hwsuf)
              (rw hwsuf :at hgtlist)
              (simp :at hgtlist)))
       (obtain ((c (lean "Char")) (wt (lean "List Char")) hwcons)
         (lean "List.exists_cons_of_ne_nil hwne"))
       (rw hwcons (lean "List.cons_append") :at hwsuf)
       (have hcons (lean "'{' :: u = c :: (wt ++ ['}'])")
         :by ((rw (<- ht))
              (exact hwsuf)))
       (have hu2 (lean "u = wt ++ ['}']")
         :by (exact (lean "List.tail_eq_of_cons_eq hcons")))
       (have hdrop
           (lean "List.drop 1 (List.take ((Tel.Str.trim source).length - 1) (Tel.Str.trim source).toList) = wt")
         :by ((rw htlen ht (lean "List.length_cons") hu2)
              (have hlenw (lean "(wt ++ ['}']).length = wt.length + 1")
                :by (simp))
              (rw hlenw)
              (have harith (lean "wt.length + 1 + 1 - 1 = wt.length + 1")
                :by (omega))
              (rw harith (lean "List.take_succ_cons") (lean "List.take_left"))
              (rfl)))
       (have hbl (lean "String.ofList wt = b")
         :by ((rw (<- hb) (<- (lean "List.drop_one")) hdrop)))
       (constructor)
       (goal
        (rw (<- (lean "String.ofList_toList (s := Tel.Str.trim source)")))
        (rw ht hu2)
        (rw (<- hbl))
        (rw (lean "String.append_assoc"))
        (simp))
       (goal
        (intro hbempty)
        (have h0 (lean "String.ofList wt = String.ofList ([] : List Char)")
          :by ((rw hbl hbempty)))
        (have hwempty (lean "wt = []")
          :by (exact (lean "String.ofList_injective h0")))
        (have hlen2 (lean "(Tel.Str.trim source).toList.length = 2")
          :by ((rw ht hu2 hwempty) (simp)))
        (omega))))
(tel-theorem markdown-math-root-returns-the-braces
    ((source string) (b string))
  :prop (implies (and (equal (string-trim source) (concat "{" b "}"))
                      (not (equal b "")))
                :then (equal (tuned-markdown-math--radicand source) b))
  :by ((intro hh)
       (obtain (h hb) hh)
       (unfold tuned-markdown-math--radicand)
       (have ht (lean "(Tel.Str.trim source).toList = '{' :: (b.toList ++ ['}'])")
         :by ((rw h (lean "String.toList_append") (lean "String.toList_append"))
              (simp (lean "String.toList_ofList")
                    (lean "List.append_assoc")
                    (lean "List.singleton_append"))))
       (have hbne (lean "b.toList ≠ []")
         :by ((intro e)
              (apply hb)
              (apply (lean "String.toList_inj.mp"))
              (rw e)
              (rfl)))
       (have hlen1 (lean "(Tel.Str.trim source).toList.length = b.toList.length + 2")
         :by ((rw ht)
              (simp (lean "List.length_cons")
                    (lean "List.length_append")
                    (lean "List.length_nil"))))
       (have hpre (lean "['{'].isPrefixOf (Tel.Str.trim source).toList = true")
         :by ((rw (lean "List.isPrefixOf_iff_prefix") ht)
              (exact (lean "List.prefix_append ['{'] (b.toList ++ ['}'])"))))
       (have hsuf (lean "['}'].isSuffixOf (Tel.Str.trim source).toList = true")
         :by ((rw (lean "List.isSuffixOf_iff_suffix") ht)
              (exact (lean "List.suffix_append ('{' :: b.toList) ['}']"))))
       (have hlen (lean "2 < (Tel.Str.trim source).length")
         :by ((rw (<- (lean "String.length_toList (s := Tel.Str.trim source)")) hlen1)
              (simp)
              (exact (lean "List.length_pos_iff.mpr hbne"))))
       (rw (lean "if_pos ⟨hpre, hsuf, hlen⟩"))
       (simp-only (lean "Option.some.injEq"))
       (apply (lean "String.toList_inj.mp"))
       (have hdrop
           (lean "List.drop 1 (List.take ((Tel.Str.trim source).length - 1) (Tel.Str.trim source).toList) = b.toList")
         :by ((rw (<- (lean "String.length_toList (s := Tel.Str.trim source)")) hlen1 ht)
              (have hk (lean "b.toList.length + 2 - 1 = b.toList.length + 1")
                :by (omega))
              (rw hk (lean "List.take_succ_cons") (lean "List.take_left"))
              (rfl)))
       (rw hdrop)
       (simp (lean "String.toList_ofList"))))
;;; The walk: underbrace

(defun tuned-markdown-math--group-end (depth tokens)
  "Return how many of TOKENS end with the brace closing the group, or nil.
TOKENS are strings, read with DEPTH braces already open."
  (declare (ftype (function (natnum list) (or null natnum))))
  (let ((count 0) found)
    (while (and tokens (not found))
      (let ((token (pop tokens)))
        (setq count (1+ count))
        (cond ((equal token "{") (setq depth (1+ depth)))
              ((and (equal token "}") (= depth 1)) (setq found count))
              ((equal token "}") (setq depth (if (<= depth 1) 0 (1- depth)))))))
    found))

(tel-declare tuned-markdown-math--group-end
  ((depth nat) (tokens (list string))) (or null nat)
  :locals ((count nat) (found (or null nat)))
  :loops ((while :termination-by (length tokens))))

(tel-theorem markdown-math-group-end-found
    ((depth nat) (tokens (list string)) (count nat) (found nat))
  :prop (equal (tuned-markdown-math--group-end/while depth tokens count found)
               found)
  :by ((rw (lean "«tuned-markdown-math--group-end/while».eq_def"))
       (simp)))

(tel-theorem markdown-math-group-end-invariant
    ((depth nat) (tokens (list string)) (count nat) (n nat))
  :prop (implies (equal (tuned-markdown-math--group-end/while depth tokens count nil) n)
                 :then (and (< count n)
                            (<= n (+ count (length tokens)))
                            (lean "tokens.getD (n - count - 1) \"\" = \"}\"")))
  :by ((induction tokens
         :generalizing (depth count n)
         (nil (intro h)
              (rw (lean "«tuned-markdown-math--group-end/while».eq_def") :at h)
              (simp :at h))
         ((cons tok rest ih)
          (intro h)
          (rw (lean "«tuned-markdown-math--group-end/while».eq_def") :at h)
          (simp :at h)
          (by-cases htok (equal tok "{")
            (t (rw (lean "if_pos htok") :at h)
               (obtain (h1 h2 h3) (ih (+ depth 1) (+ count 1) n h))
               (constructor)
               (omega)
               (constructor)
               (simp)
               (omega)
               (have hidx (lean "n - count - 1 = (n - (count + 1) - 1) + 1")
                 :by (omega))
               (rw hidx (lean "List.getD_cons_succ"))
               (exact h3))
            (nil (rw (lean "if_neg htok") :at h)
                 (by-cases hclose
                     (and (equal tok "}") (equal depth 1))
                   (t (rw (lean "if_pos hclose") :at h)
                      (obtain (htok hdep) hclose)
                      (have hsame :from
                        (markdown-math-group-end-found depth rest (+ count 1) (+ count 1)))
                      (rw hsame :at h)
                      (simp :at h)
                      (constructor)
                      (omega)
                      (constructor)
                      (simp)
                      (omega)
                      (have hidx (lean "n - count - 1 = 0") :by (omega))
                      (rw hidx (lean "List.getD_cons_zero"))
                      (exact htok))
                   (nil (rw (lean "if_neg hclose") :at h)
                        (by-cases hbrace (equal tok "}")
                          (t (rw (lean "if_pos hbrace") :at h)
                             (obtain (h1 h2 h3)
                               (ih (if (<= depth 1) 0 (1- depth))
                                   (+ count 1) n h))
                             (constructor)
                             (omega)
                             (constructor)
                             (simp)
                             (omega)
                             (have hidx (lean "n - count - 1 = (n - (count + 1) - 1) + 1")
                               :by (omega))
                             (rw hidx (lean "List.getD_cons_succ"))
                             (exact h3))
                          (nil (rw (lean "if_neg hbrace") :at h)
                               (obtain (h1 h2 h3) (ih depth (+ count 1) n h))
                               (constructor)
                               (omega)
                               (constructor)
                               (simp)
                               (omega)
                               (have hidx (lean "n - count - 1 = (n - (count + 1) - 1) + 1")
                                 :by (omega))
                               (rw hidx (lean "List.getD_cons_succ"))
                               (exact h3)))))))))))

(tel-theorem markdown-math-group-end-examples ()
  :prop (and (equal (tuned-markdown-math--group-end 0 (list "a" "}")) nil)
             (equal (tuned-markdown-math--group-end 0 (list "{" "a" "}" "}")) 3)
             (equal (tuned-markdown-math--group-end 0 (list "}" "a")) nil)
             (equal (tuned-markdown-math--group-end 1 (list "a" "}")) 2)
             (equal (tuned-markdown-math--group-end 0 (list "{" "}")) 2))
  :by (decide))

(tel-theorem markdown-math-group-end-closes
  ((depth nat) (tokens (list string)) (n nat))
  :prop (implies (equal (tuned-markdown-math--group-end depth tokens) n)
                 :then (and (< 0 n) (<= n (length tokens))
                            (equal (nth (1- n) tokens) "}")))
  :by ((intro h)
       (unfold tuned-markdown-math--group-end :at h)
       (obtain (h1 h2 h3)
         (markdown-math-group-end-invariant depth tokens 0 n h))
       (constructor)
       (omega)
       (constructor)
       (omega)
       (simpa h3)))

(defun tuned-markdown-math--group-source (tokens)
  "Return (END . REST) for the braced group at the head of TOKENS, or nil.
END is where its closing brace ends; REST are the tokens after it."
  (when (and tokens (equal (tuned-markdown-math--text (car tokens)) "{"))
    (when-let* ((n (tuned-markdown-math--group-end
                    0 (mapcar #'tuned-markdown-math--text tokens))))
      (cons (cdr (nth (1- n) tokens)) (nthcdr n tokens)))))

(defun tuned-markdown-math--underbrace (tokens level)
  "Walk the `\\underbrace' at the head of TOKENS at LEVEL.
Return the tokens after it, t when there are none, or nil, having done
nothing, when its argument is not a whole braced group."
  (let* ((command (car tokens))
         (body (tuned-markdown-math--group-source (cdr tokens))))
    (when body
      (let* ((after (cdr body))
             (mark (seq-drop-while
                    (lambda (token)
                      (string-blank-p (tuned-markdown-math--text token)))
                    after))
             (label (and mark
                         (equal (tuned-markdown-math--text (car mark)) "_")
                         (tuned-markdown-math--group-source (cdr mark))))
             (end (if label (car label) (car body)))
             (slice (lambda (from to)
                      (substring tuned-markdown-math--body from to))))
        (if (and (null level) tuned-markdown-math--raise
                 (not (string-search "\\begin{" (funcall slice (car command) end))))
            (progn
              (push (list (car command) end
                          (list 'underbrace
                                (tuned-markdown-math--plain
                                 (funcall slice (1+ (car (cadr tokens)))
                                          (1- (car body))))
                                (if label
                                    (tuned-markdown-math--plain
                                     (funcall slice (1+ (car (cadr mark)))
                                              (1- (car label))))
                                  ""))
                          level)
                    tuned-markdown-math--edits)
              (or (if label (cdr label) after) t))
          ;; As one line: the body, then a brace and the label in brackets.
          (tuned-markdown-math--edit command "" level)
          (let ((rest (tuned-markdown-math--group
                       (cdr tokens) level "" (if label "" "⏟") nil)))
            (if (not label)
                (or rest t)
              (setq rest (tuned-markdown-math--skip-blanks rest level))
              (tuned-markdown-math--edit (pop rest) "⏟(" level)
              (or (tuned-markdown-math--group rest level "" ")" nil) t))))))))

;;; The walk: scripts

(defun tuned-markdown-math--script (tokens level)
  "Walk the script whose `^' or `_' heads TOKENS, inside LEVEL."
  (let* ((marker (pop tokens))
         (up (equal (tuned-markdown-math--text marker) "^"))
         (inner (append level (list (if up 1 -1))))
         (argument (tuned-markdown-math--skip-blanks tokens inner))
         (before tuned-markdown-math--edits)
         (rest (tuned-markdown-math--argument argument inner "" "")))
    (if tuned-markdown-math--raise
        (tuned-markdown-math--edit marker "" level)
      ;; No raising here (a terminal): use the script characters when there
      ;; is one for each, else keep the marker and bracket a group.
      (let* ((found (seq-take tuned-markdown-math--edits
                              (- (length tuned-markdown-math--edits)
                                 (length before))))
             (flat (and found
                        (tuned-markdown-math--flat
                         found (if up tuned-markdown-math--superscripts
                                 tuned-markdown-math--subscripts)))))
        (setq tuned-markdown-math--edits before)
        (cond
         (flat
          (tuned-markdown-math--edit marker "" level)
          (setq tuned-markdown-math--edits
                (append flat tuned-markdown-math--edits)))
         (t
          ;; Out of the script this walk may read further: a `cases' is
          ;; taken whole there.
          (setq rest (tuned-markdown-math--argument argument level "(" ")"))))))
    rest))

(defun tuned-markdown-math--column (from to edits level)
  "Return what FROM..TO shows with EDITS, or nil if not all one step off LEVEL.
EDITS are the ones made inside that range, last first."
  (let ((at from)
        (depth (1+ (length level)))
        parts)
    (catch 'deeper
      ;; A marker is recorded after its argument.
      (dolist (edit (sort (copy-sequence edits)
                          (lambda (a b) (< (car a) (car b)))))
        (pcase-let ((`(,start ,end ,shown ,inside) edit))
          ;; A marker or brace sits on the outer level and shows nothing.
          (unless (or (equal shown "")
                      (and (stringp shown) (= (length inside) depth)))
            (throw 'deeper nil))
          (push (substring tuned-markdown-math--body at start) parts)
          (push shown parts)
          (setq at end)))
      (push (substring tuned-markdown-math--body at to) parts)
      (string-trim (apply #'concat (nreverse parts))))))

(defun tuned-markdown-math--scripts (tokens level)
  "Walk the script at the head of TOKENS, and the opposite one right after it.
Where text can be raised, the two share one column.  Return the rest."
  (let* ((before tuned-markdown-math--edits)
         (first (car tokens))
         (middle (tuned-markdown-math--script tokens level))
         (other (if (equal (tuned-markdown-math--text first) "^") "_" "^")))
    (if (not (and tuned-markdown-math--raise
                  middle
                  (cdr middle)
                  (equal (tuned-markdown-math--text (car middle)) other)))
        middle
      (let* ((halfway tuned-markdown-math--edits)
             (rest (tuned-markdown-math--script middle level))
             (start (car first))
             (turn (car (car middle)))
             (end (if rest (car (car rest)) (length tuned-markdown-math--body)))
             (one (tuned-markdown-math--column
                   start turn (seq-take halfway (- (length halfway)
                                                   (length before)))
                   level))
             (two (tuned-markdown-math--column
                   turn end (seq-take tuned-markdown-math--edits
                                      (- (length tuned-markdown-math--edits)
                                         (length halfway)))
                   level)))
        (when (and one two)
          (setq tuned-markdown-math--edits
                (cons (list start end
                            (if (equal other "^")
                                (list 'stack one two)
                              (list 'stack two one))
                            level)
                      before)))
        rest))))

(defun tuned-markdown-math--styled (token style)
  "Return what TOKEN shows under the styling command STYLE."
  (let ((text (tuned-markdown-math--text token)))
    (cond
     ;; Words are written as they are: a quote is no prime there.
     ((and (member style '("\\text" "\\textrm" "\\texttt"))
           (not (string-prefix-p "\\" text)))
      text)
     (t (if (equal style "\\vec")
        (propertize (or (gethash text tuned-markdown-math--symbols) text)
                    'face 'bold)
      (or (and (equal style "\\mathbb")
             (= (length text) 1)
             (alist-get (aref text 0) tuned-markdown-math--blackboard))
        (gethash text tuned-markdown-math--symbols)
        text))))))

(defun tuned-markdown-math--atom (tokens level style)
  "Walk the next construction of TOKENS at LEVEL under STYLE; return the rest."
  (let* ((token (car tokens))
         (text (tuned-markdown-math--text token))
         (rest (cdr tokens))
         (braced (and rest (equal (tuned-markdown-math--text (car rest)) "{")))
         (accent (assoc text tuned-markdown-math--accents)))
    (cond
     ((and (equal text "\\begin") (null level)
           (setq accent (tuned-markdown-math--environment tokens)))
      (and (consp accent) accent))
     ((and (equal text "\\underbrace")
           (setq accent (tuned-markdown-math--underbrace tokens level)))
      (and (consp accent) accent))
     ((equal text "{")
      (tuned-markdown-math--group tokens level "" "" style))
     ((member text '("^" "_"))
      (if (member style '("\\text" "\\texttt" "\\textrm"))
          (progn (tuned-markdown-math--edit token text level) rest)
        (tuned-markdown-math--scripts tokens level)))
     ;; Bold is hard to tell apart in some fonts: draw the arrow where we can.
     ((and (equal text "\\vec") braced (null level) tuned-markdown-math--raise
           (tuned-markdown-math--single-p rest)
           (not (equal (tuned-markdown-math--text (cadr rest)) "}")))
      (tuned-markdown-math--edit token "" level)
      (tuned-markdown-math--edit (car rest) "" level)
      (tuned-markdown-math--edit
       (cadr rest)
       (list 'vector (substring-no-properties
                      (tuned-markdown-math--styled (cadr rest) nil)))
       level)
      (tuned-markdown-math--edit (nth 2 rest) "" level)
      (nthcdr 3 rest))
     ((and braced (member text tuned-markdown-math--styles))
      (tuned-markdown-math--edit token "" level)
      (tuned-markdown-math--group rest level "" "" text))
     ((and braced (equal text "\\frac"))
      (tuned-markdown-math--edit token "" level)
      (let ((after (if (tuned-markdown-math--single-p rest)
                       (tuned-markdown-math--group rest level "" "/" nil)
                     (tuned-markdown-math--group rest level "(" ")/" nil))))
        (tuned-markdown-math--argument after level "(" ")")))
     ((equal text "\\sqrt")
      (let* ((before tuned-markdown-math--edits)
             (after (progn (tuned-markdown-math--edit token "√" level)
                           (tuned-markdown-math--argument rest level "(" ")")))
             (end (if after (car (car after)) (length tuned-markdown-math--body)))
             (inside (tuned-markdown-math--radicand
                      (substring tuned-markdown-math--body (cdr token) end))))
        ;; Where an image can be drawn, the bar of the sign covers the
        ;; whole radicand, read as one line.
        ;; An environment is not one line, so it gets no bar.
        (when (and (null level) tuned-markdown-math--raise inside
                   (not (string-search "\\begin{" inside)))
          (setq tuned-markdown-math--edits
                (cons (list (car token) end
                            (list 'sqrt (tuned-markdown-math--plain inside))
                            level)
                      before)))
        after))
     ((and accent braced (tuned-markdown-math--single-p rest)
           (not (equal (tuned-markdown-math--text (cadr rest)) "}")))
      (let ((inside (cadr rest)))
        (tuned-markdown-math--edit token "" level)
        (tuned-markdown-math--edit (car rest) "" level)
        (tuned-markdown-math--edit
         inside (concat (tuned-markdown-math--styled inside nil)
                        (string (cdr accent)))
         level)
        (tuned-markdown-math--edit (nth 2 rest) "" level)
        (nthcdr 3 rest)))
     ;; An unknown command keeps its braces: \begin{cases} stays as written.
     ((and braced (string-prefix-p "\\" text)
           (not (gethash text tuned-markdown-math--symbols))
           (not accent))
      (tuned-markdown-math--group rest level "{" "}" nil))
     (t
      (tuned-markdown-math--edit
       token (tuned-markdown-math--styled token style) level)
      rest))))

(defun tuned-markdown-math--render (body raise)
  "Return the edits that make the formula BODY readable, in order.
RAISE is non-nil when the display can raise and lower text."
  (let ((tuned-markdown-math--body body)
        (tuned-markdown-math--raise raise)
        (tuned-markdown-math--edits nil)
        (tokens (tuned-markdown-math--tokens body)))
    (while tokens
      (setq tokens (tuned-markdown-math--atom tokens nil nil)))
    (sort tuned-markdown-math--edits
          (lambda (a b) (< (car a) (car b))))))

;;; Showing it

(defconst tuned-markdown-math--small-glyph-tenths 14
  "How wide the infinity sign is drawn, in tenths: many fonts make it tiny.")

;; The sizes below are whole pixels, so that lean/Tuned/MarkdownMath.lean can
;; state what they ensure.

(defun tuned-markdown-math--tenths (text)
  "Return the width of TEXT in tenths of a column, the infinity sign enlarged."
  (apply #'+ 0 (mapcar (lambda (char)
                         (* (if (eq char ?∞)
                                tuned-markdown-math--small-glyph-tenths
                              10)
                            (char-width char)))
                       text)))

(defun tuned-markdown-math--cover (num unit tenths)
  "Return NUM thousandths of UNIT pixels for each of TENTHS, rounded up."
  (declare (ftype (function (natnum natnum natnum) natnum)))
  (/ (+ (* num unit tenths) 999) 1000))

(tel-declare tuned-markdown-math--cover
  ((num nat) (unit nat) (tenths nat)) nat)

(defun tuned-markdown-math--stack-width (size sub sup)
  "Return the width of SUB and SUP stacked in text of SIZE pixels.
A column of that text is taken as 0.62 of its size; 3 pixels are spare."
  (+ 3 (tuned-markdown-math--cover
        62 size (max (tuned-markdown-math--tenths sub)
                     (tuned-markdown-math--tenths sup)))))

(defun tuned-markdown-math--root-width (column text)
  "Return the width of a root over TEXT, with columns of COLUMN pixels.
The sign takes a column and TEXT 1.04 of its own; 4 pixels are spare."
  (+ column 4 (tuned-markdown-math--cover
               104 column (tuned-markdown-math--tenths text))))

(defun tuned-markdown-math--vector-geometry (line)
  "Return (HEAD ROOM LETTERS BASELINE) of a vector in lines of LINE pixels.
The arrow is HEAD pixels down and its head reaches HEAD up and down; ROOM is
above the letters, which are LETTERS pixels and stand on BASELINE."
  (declare (ftype (function (natnum) list)))
  (let* ((head (/ (+ (* 11 line) 50) 100))
         (room (max (/ (+ (* 18 line) 50) 100) 5))
         (letters (/ (+ (* 78 line) 50) 100)))
    (list (max 2 head) room letters (+ room letters))))

(tel-declare tuned-markdown-math--vector-geometry ((line nat)) (list nat))

(tel-theorem markdown-math-vector-geometry-exact ((line nat))
  :prop (equal (tuned-markdown-math--vector-geometry line)
               (list (max 2 (/ (+ (* 11 line) 50) 100))
                     (max 5 (/ (+ (* 18 line) 50) 100))
                     (/ (+ (* 78 line) 50) 100)
                     (+ (max 5 (/ (+ (* 18 line) 50) 100))
                        (/ (+ (* 78 line) 50) 100))))
  :by ((unfold tuned-markdown-math--vector-geometry) (grind)))

(defvar-local tuned-markdown-math--shown-source nil
  "The formula overlay whose source is shown, or nil.")

(defun tuned-markdown-math--xml (text)
  "Return TEXT with the characters XML reserves written out."
  (replace-regexp-in-string
   "[&<>]" (lambda (char)
             (pcase char ("&" "&amp;") ("<" "&lt;") (_ "&gt;")))
   text t t))

(defun tuned-markdown-math--colour ()
  "Return the colour of a formula."
  (or (face-foreground 'tuned-markdown-math nil t)
      (face-foreground 'default)))

(defun tuned-markdown-math--image (width height ascent size body)
  "Return an SVG image of WIDTH and HEIGHT holding BODY in text of SIZE.
ASCENT is that of the image; the colour and family are the formula's."
  (list 'image :type 'svg :scale 1 :ascent ascent
        :data (encode-coding-string
               (format "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"%d\" height=\"%d\"><g fill=\"%s\" font-family=\"%s\" font-size=\"%d\">%s</g></svg>"
                       width height
                       (tuned-markdown-math--colour)
                       (tuned-markdown-math--xml
                        (face-attribute 'default :family))
                       size body)
               'utf-8)))

(defun tuned-markdown-math--row (text baseline)
  "Return the SVG element that writes TEXT on BASELINE."
  (format "<text x=\"0\" y=\"%d\">%s</text>"
          baseline
          (string-replace
           "∞" (format "<tspan font-size=\"%d%%\">∞</tspan>"
                       (* 10 tuned-markdown-math--small-glyph-tenths))
           (tuned-markdown-math--xml text))))

(defun tuned-markdown-math--stack-image (sub sup)
  "Return an image with SUP above SUB."
  (let* ((line (default-font-height))
         (height (round (* 1.25 line)))
         (size (round (* 0.66 line))))
    (tuned-markdown-math--image
     (tuned-markdown-math--stack-width size sub sup)
     height 'center size
     (concat (tuned-markdown-math--row sup (round (* 0.44 height)))
             (tuned-markdown-math--row sub (round (* 0.94 height)))))))

(defun tuned-markdown-math--vector-image (letters)
  "Return an image of LETTERS under an arrow."
  (pcase-let* ((line (default-font-height))
               (width (* (default-font-width) (max 1 (string-width letters))))
               (`(,head ,room ,size ,baseline)
                (tuned-markdown-math--vector-geometry line))
               (arrow head))
    (tuned-markdown-math--image
     width (+ line room) (round (* 100.0 (/ (float baseline) (+ line room))))
     size
     (concat (tuned-markdown-math--row letters baseline)
             (format "<path d=\"M1 %d H%d M%d %d L%d %d L%d %d\" fill=\"none\" stroke=\"%s\" stroke-width=\"1.5\"/>"
                     arrow (1- width)
                     (- width 1 head) (- arrow head) (1- width) arrow
                     (- width 1 head) (+ arrow head)
                     (tuned-markdown-math--colour))))))

(defun tuned-markdown-math--sqrt-image (text)
  "Return an image of TEXT under a radical sign with its bar over TEXT."
  (let* ((line (default-font-height))
         (column (default-font-width))
         (sign column)
         (room (round (* 0.14 line)))
         (height (+ line room))
         (baseline (+ room (round (* 0.78 line))))
         (bar (max 1 (- room 1)))
         (width (tuned-markdown-math--root-width column text)))
    (tuned-markdown-math--image
     width height (round (* 100.0 (/ (float baseline) height)))
     (round (/ column 0.6))
     (concat
      (format "<text x=\"%d\" y=\"%d\" xml:space=\"preserve\">%s</text>"
              (+ sign 2) baseline (tuned-markdown-math--xml text))
      (format "<path d=\"M1 %d L%d %d L%d %d L%d %d H%d\" fill=\"none\" stroke=\"%s\" stroke-width=\"1.4\" stroke-linejoin=\"round\"/>"
              (round (* 0.62 height))
              (round (* 0.3 sign)) (round (* 0.54 height))
              (round (* 0.6 sign)) (- height 2)
              sign bar (1- width)
              (tuned-markdown-math--colour))))))

(defun tuned-markdown-math--pad (text columns)
  "Return TEXT filled with blanks to COLUMNS."
  (concat text (make-string (max 0 (- columns (string-width text))) ?\s)))

(defun tuned-markdown-math--first-width (rows)
  "Return the width in columns of the widest first cell of ROWS."
  (apply #'max 0 (mapcar (lambda (row) (string-width (car row))) rows)))

(defun tuned-markdown-math--cases-string (rows)
  "Return ROWS as lines behind a brace, for a terminal."
  (let ((first (tuned-markdown-math--first-width rows))
        (last (1- (length rows)))
        (i -1))
    (concat
     "\n"
     (mapconcat
      (lambda (row)
        (setq i (1+ i))
        (concat "  "
                (cond ((= last 0) "{") ((= i 0) "⎧") ((= i last) "⎩")
                      ((= i (/ (1+ last) 2)) "⎨") (t "⎪"))
                " " (tuned-markdown-math--pad (car row) first)
                "  " (string-join (cdr row) "  ")))
      rows "\n")
     "\n")))

(defun tuned-markdown-math--brace (width height)
  "Return the path of a left brace in a box of WIDTH and HEIGHT."
  (let ((mid (/ height 2))
        (x (/ width 2))
        (turn (max 3 (/ width 2))))
    (format "M%d 2 Q%d 2 %d %d V%d Q%d %d 1 %d Q%d %d %d %d V%d Q%d %d %d %d"
            (1- width) x x (+ 2 turn)
            (- mid turn) x mid mid
            x mid x (+ mid turn)
            (- height 2 turn) x (- height 2) (1- width) (- height 2))))

(defun tuned-markdown-math--cases-image (rows)
  "Return an image of ROWS in two columns behind a brace."
  (let* ((column (default-font-width))
         (line (round (* 1.3 (default-font-height))))
         (size (round (/ column 0.6)))
         (brace (round (* 1.4 column)))
         (first (tuned-markdown-math--first-width rows))
         (second (apply #'max 0 (mapcar (lambda (row)
                                          (string-width
                                           (string-join (cdr row) "  ")))
                                        rows)))
         (left (+ brace column))
         (right (+ left (* (+ first 3) column)))
         (height (* line (max 1 (length rows))))
         (i -1))
    (tuned-markdown-math--image
     ;; Wide characters of another font may run a little over two columns.
     (+ right (ceiling (* 1.08 second column)) column)
     height 'center size
     (concat
      (format "<path d=\"%s\" fill=\"none\" stroke=\"%s\" stroke-width=\"1.5\"/>"
              (tuned-markdown-math--brace brace height)
              (tuned-markdown-math--colour))
      (mapconcat
       (lambda (row)
         (setq i (1+ i))
         (let ((baseline (+ (* i line) (round (* 0.68 line)))))
           (format "<text x=\"%d\" y=\"%d\" xml:space=\"preserve\">%s</text><text x=\"%d\" y=\"%d\" xml:space=\"preserve\">%s</text>"
                   left baseline (tuned-markdown-math--xml (car row))
                   right baseline (tuned-markdown-math--xml
                                   (string-join (cdr row) "  ")))))
       rows "")))))

;; The columns of `aligned', modelled in lean/Tuned/MarkdownMath.lean.
;; Widths are in tenths of a column.

(defun tuned-markdown-math--merge-max (a b)
  "Return the rows of widths A and B merged, the wider of each column."
  (cond ((null a) b)
        ((null b) a)
        (t (cons (max (car a) (car b))
                 (tuned-markdown-math--merge-max (cdr a) (cdr b))))))

(defun tuned-markdown-math--column-widths (rows)
  "Return the width of each column of ROWS of widths: its widest cell."
  (seq-reduce #'tuned-markdown-math--merge-max rows nil))

(defun tuned-markdown-math--gap (i)
  "Return the space after column I: a column after a right-aligned one."
  (if (= (% i 2) 0) 10 30))

(defun tuned-markdown-math--starts (widths)
  "Return where each column of WIDTHS starts."
  (let ((at 0) (i 0) starts)
    (dolist (width widths)
      (push at starts)
      (setq at (+ at width (tuned-markdown-math--gap i))
            i (1+ i)))
    (nreverse starts)))

(defun tuned-markdown-math--cell-x (j start width w)
  "Return where a cell W wide starts in column J at START, WIDTH wide.
Even columns are right-aligned, odd ones left-aligned."
  (if (= (% j 2) 0) (- (+ start width) w) start))

(defun tuned-markdown-math--aligned-layout (rows measure)
  "Return the columns of ROWS of cells as (STARTS . WIDTHS).
MEASURE gives the width of a cell in tenths of a column."
  (let ((widths (tuned-markdown-math--column-widths
                 (mapcar (lambda (row) (mapcar measure row)) rows))))
    (cons (tuned-markdown-math--starts widths) widths)))

(defun tuned-markdown-math--aligned-string (rows)
  "Return ROWS of cells as lines with their columns aligned, for a terminal."
  (pcase-let* ((measure (lambda (cell) (* 10 (string-width cell))))
               (`(,starts . ,widths)
                (tuned-markdown-math--aligned-layout rows measure)))
    (concat
     "\n"
     (mapconcat
      (lambda (row)
        (let ((line "") (j 0))
          (dolist (cell row)
            (let ((x (/ (tuned-markdown-math--cell-x
                         j (nth j starts) (nth j widths) (funcall measure cell))
                        10)))
              (setq line (concat (tuned-markdown-math--pad line x) cell)
                    j (1+ j))))
          (concat "  " (string-trim-right line))))
      rows "\n")
     "\n")))

(defun tuned-markdown-math--aligned-image (rows)
  "Return an image of ROWS of cells with their columns aligned.
A right-aligned cell is drawn by its end, so the ends line up exactly."
  (pcase-let* ((column (default-font-width))
               (line (round (* 1.3 (default-font-height))))
               (size (round (/ column 0.6)))
               (`(,starts . ,widths)
                (tuned-markdown-math--aligned-layout
                 rows #'tuned-markdown-math--tenths))
               ;; A column of this text is a column of the buffer; a wide
               ;; character counts two, more than another font draws it.
               (pixels (lambda (tenths)
                         (+ column (tuned-markdown-math--cover 100 column tenths))))
               (width (+ column (funcall pixels (+ (car (last starts))
                                                    (car (last widths))))))
               (height (* line (max 1 (length rows))))
               (i -1))
    (tuned-markdown-math--image
     width height 'center size
     (mapconcat
      (lambda (row)
        (setq i (1+ i))
        (let ((baseline (+ (* i line) (round (* 0.68 line))))
              (j -1))
          (mapconcat
           (lambda (cell)
             (setq j (1+ j))
             (let ((right (= (% j 2) 0)))
               (format "<text x=\"%d\" y=\"%d\" text-anchor=\"%s\" xml:space=\"preserve\">%s</text>"
                       (funcall pixels (if right
                                           (+ (nth j starts) (nth j widths))
                                         (nth j starts)))
                       baseline (if right "end" "start")
                       (tuned-markdown-math--xml cell))))
           row "")))
      rows ""))))

(defun tuned-markdown-math--under-geometry (line column body label)
  "Lay out a body over a brace over its label.
LINE and COLUMN are pixels; BODY and LABEL widths in tenths of a column, the
label written three quarters the size.  Return (WIDTH BODY-X LABEL-X HEIGHT
BASELINE BRACE-TOP BRACE-HEIGHT LABEL-BASELINE)."
  (declare (ftype (function (natnum natnum natnum natnum) list)))
  (let* ((bw (/ (+ (* column body) 9) 10))
         (lw (tuned-markdown-math--cover 75 column label))
         (width (+ (max bw lw) 4))
         (brace (max 4 (/ (+ (* 30 line) 50) 100)))
         (under (+ line brace (/ (+ (* 70 line) 50) 100))))
    (list width (/ (- width bw) 2) (/ (- width lw) 2)
          (+ under (/ (* 25 line) 100) 2)
          (/ (+ (* 78 line) 50) 100)
          line brace under)))

(tel-declare tuned-markdown-math--under-geometry
  ((line nat) (column nat) (body nat) (label nat)) (list nat))

(tel-theorem markdown-math-underbrace-geometry
    ((line nat) (column nat) (body nat) (label nat))
  :prop (let* ((bw (/ (+ (* column body) 9) 10))
               (lw (tuned-markdown-math--cover 75 column label))
               (width (+ (max bw lw) 4))
               (brace (max 4 (/ (+ (* 30 line) 50) 100)))
               (under (+ line brace (/ (+ (* 70 line) 50) 100))))
          (equal (tuned-markdown-math--under-geometry line column body label)
                 (list width (/ (- width bw) 2) (/ (- width lw) 2)
                       (+ under (/ (* 25 line) 100) 2)
                       (/ (+ (* 78 line) 50) 100)
                       line brace under)))
  :by ((unfold tuned-markdown-math--under-geometry)
       (unfold tuned-markdown-math--cover) (grind)))

(defun tuned-markdown-math--under-brace-path (left right top height)
  "Return the path of a brace lying from LEFT to RIGHT, HEIGHT below TOP."
  (let ((mid (/ (+ left right) 2))
        (half (+ top (/ height 2)))
        (turn (max 3 (/ height 2)))
        (bottom (+ top height)))
    (format "M%d %d Q%d %d %d %d H%d Q%d %d %d %d Q%d %d %d %d H%d Q%d %d %d %d"
            left top left half (+ left turn) half
            (- mid turn) mid half mid bottom
            mid half (+ mid turn) half
            (- right turn) right half right top)))

(defun tuned-markdown-math--under-image (body label)
  "Return an image of BODY over a brace over LABEL.
The baseline of BODY is that of the line it stands in."
  (pcase-let* ((column (default-font-width))
               (size (round (/ column 0.6)))
               (`(,width ,body-x ,label-x ,height ,baseline ,top ,brace ,under)
                (tuned-markdown-math--under-geometry
                 (default-font-height) column
                 (tuned-markdown-math--tenths body)
                 (tuned-markdown-math--tenths label)))
               (row (lambda (x y size text)
                      (format "<text x=\"%d\" y=\"%d\" font-size=\"%d\" xml:space=\"preserve\">%s</text>"
                              x y size (tuned-markdown-math--xml text)))))
    (tuned-markdown-math--image
     width height (round (* 100.0 (/ (float baseline) height))) size
     (concat
      (funcall row body-x baseline size body)
      (format "<path d=\"%s\" fill=\"none\" stroke=\"%s\" stroke-width=\"1.4\"/>"
              (tuned-markdown-math--under-brace-path 2 (- width 2) top brace)
              (tuned-markdown-math--colour))
      (funcall row label-x under (round (* 0.75 size)) label)))))

(defun tuned-markdown-math--shown (shown level)
  "Return the display property that shows SHOWN at LEVEL."
  (cond
   ((eq (car-safe shown) 'stack)
    (tuned-markdown-math--stack-image (nth 1 shown) (nth 2 shown)))
   ((eq (car-safe shown) 'cases)
    (if (and (display-graphic-p) (image-type-available-p 'svg))
        (tuned-markdown-math--cases-image (nth 1 shown))
      (tuned-markdown-math--cases-string (nth 1 shown))))
   ((eq (car-safe shown) 'aligned)
    (if (and (display-graphic-p) (image-type-available-p 'svg))
        (tuned-markdown-math--aligned-image (nth 1 shown))
      (tuned-markdown-math--aligned-string (nth 1 shown))))
   ((eq (car-safe shown) 'underbrace)
    (tuned-markdown-math--under-image (nth 1 shown) (nth 2 shown)))
   ((eq (car-safe shown) 'sqrt)
    (tuned-markdown-math--sqrt-image (nth 1 shown)))
   ((eq (car-safe shown) 'vector)
    (tuned-markdown-math--vector-image (nth 1 shown)))
   ((and (null level) (not (string-search "∞" shown))) shown)
   (t
    (let ((height 1.0)
          (raise 0.0)
          (text (copy-sequence shown)))
      (dolist (step level)
        (setq raise (+ raise (* height (if (> step 0) 0.4 -0.2)))
              height (* height 0.75)))
      (setq height (max height 0.6))
      (dotimes (i (length text))
        (add-face-text-property
         i (1+ i)
         (list :height (if (eq (aref text i) ?∞)
                           (* height
                              (/ tuned-markdown-math--small-glyph-tenths 10.0))
                         height))
         nil text))
      (if (null level)
          text
        ;; `raise' counts in the height of the raised text itself.
        (propertize text 'display `(raise ,(/ raise height))))))))

(defun tuned-markdown-math--piece (formula start end shown level)
  "Show SHOWN at LEVEL over START..END as part of the FORMULA overlay."
  (let ((overlay (make-overlay start end))
        (display (tuned-markdown-math--shown shown level)))
    (overlay-put overlay 'tuned-markdown-math t)
    (overlay-put overlay 'evaporate t)
    (overlay-put overlay 'tuned-markdown-math-display display)
    (overlay-put overlay 'display display)
    (overlay-put formula 'tuned-markdown-math-pieces
                 (cons overlay
                       (overlay-get formula 'tuned-markdown-math-pieces)))))

(defun tuned-markdown-math--add (base span text)
  "Show the formula SPAN of TEXT, which starts at position BASE."
  (pcase-let* ((`(,start ,body-start ,body-end ,end) span)
               (formula (make-overlay (+ base start) (+ base end)))
               (raise (display-graphic-p)))
    (overlay-put formula 'tuned-markdown-math t)
    (overlay-put formula 'tuned-markdown-math-formula t)
    (overlay-put formula 'evaporate t)
    (overlay-put formula 'face 'tuned-markdown-math)
    (tuned-markdown-math--piece formula (+ base start) (+ base body-start)
                                "" nil)
    (pcase-dolist (`(,from ,to ,shown ,level)
                   (tuned-markdown-math--render
                    (substring text body-start body-end)
                    (and raise (image-type-available-p 'svg))))
      (tuned-markdown-math--piece formula (+ base body-start from)
                                  (+ base body-start to) shown level))
    (tuned-markdown-math--piece formula (+ base body-end) (+ base end) "" nil)))

;;; Markdown blocks in Org

(defun tuned-markdown-math--org-kind (line)
  "Return what LINE of an Org buffer is to the blocks.
`markdown' opens a markdown source block, `other' opens another block,
`close' ends a block and `plain' is anything else."
  (let ((s (apply #'string
                  (mapcar (lambda (char) (if (<= ?A char ?Z) (+ char 32) char))
                          (string-trim-left line "[ \t]+")))))
    (cond
     ((string-prefix-p "#+end_" s) 'close)
     ((string-prefix-p "#+begin_" s)
      (let* ((rest (substring s 8))
             (name (and (string-match "\\`[^ \t]*" rest) (match-string 0 rest)))
             (after (string-trim-left (substring rest (length name)) "[ \t]+"))
             (lang (and (string-match "\\`[^ \t]*" after) (match-string 0 after))))
        (if (and (equal name "src") (member lang '("markdown" "md")))
            'markdown
          'other)))
     (t 'plain))))

(defun tuned-markdown-math--org-step (inside line)
  "Return whether a markdown block is open after LINE, being INSIDE before it."
  (pcase (tuned-markdown-math--org-kind line)
    ('markdown t)
    ((or 'other 'close) nil)
    (_ inside)))

(defun tuned-markdown-math--org-marks (inside lines)
  "Return, for each of LINES, whether it may hold a formula.
INSIDE is whether a markdown block is open before the first line."
  (mapcar (lambda (line)
            (prog1 (and (eq (tuned-markdown-math--org-kind line) 'plain) inside)
              (setq inside (tuned-markdown-math--org-step inside line))))
          lines))

(defun tuned-markdown-math--org-inside-p (position)
  "Non-nil when a markdown block is open before the line at POSITION.
Only the nearest block line above counts (`run_last' in the Lean model)."
  (save-excursion
    (goto-char position)
    (forward-line 0)
    (let (found)
      (while (and (not found) (re-search-backward "^[ \t]*#\\+" nil t))
        (let ((kind (tuned-markdown-math--org-kind
                     (buffer-substring-no-properties (point) (line-end-position)))))
          (unless (eq kind 'plain) (setq found kind))))
      (eq found 'markdown))))

(defvar tuned-markdown-math--org-state nil
  "While a region is read in Org: `none' outside Org, else whether a block is open.")

(defun tuned-markdown-math--line ()
  "Return the text of the line at point."
  (buffer-substring-no-properties (line-beginning-position) (line-end-position)))

(defun tuned-markdown-math--plain-line-p ()
  "Non-nil when the line at point can hold a formula."
  (and (not (looking-at-p "[ \t]*$"))
       (if (eq tuned-markdown-math--org-state 'none)
           (not (and (fboundp 'markdown-code-block-at-pos)
                     (markdown-code-block-at-pos (point))))
         (car (tuned-markdown-math--org-marks tuned-markdown-math--org-state
                                              (list (tuned-markdown-math--line)))))))

(defun tuned-markdown-math--next-line ()
  "Move to the next line, keeping the Org block state."
  (unless (eq tuned-markdown-math--org-state 'none)
    (setq tuned-markdown-math--org-state
          (tuned-markdown-math--org-step tuned-markdown-math--org-state
                                         (tuned-markdown-math--line))))
  (forward-line 1))

(defun tuned-markdown-math--clear (start end)
  "Remove the formula overlays between START and END."
  (remove-overlays start end 'tuned-markdown-math t))

(defun tuned-markdown-math--fontify (start end)
  "Show the formulas of the paragraphs that touch START..END."
  (save-excursion
    (save-match-data
      (goto-char start)
      (forward-line 0)
      (while (and (not (bobp))
                  (save-excursion (forward-line -1)
                                  (not (looking-at-p "[ \t]*$"))))
        (forward-line -1))
      (setq start (point))
      (goto-char end)
      (forward-line 0)
      (while (not (or (eobp) (looking-at-p "[ \t]*$")))
        (forward-line 1))
      (setq end (line-end-position))
      (syntax-propertize end)
      (tuned-markdown-math--clear start end)
      (goto-char start)
      (let ((tuned-markdown-math--org-state
             (if (derived-mode-p 'org-mode)
                 (tuned-markdown-math--org-inside-p start)
               'none)))
        (while (< (point) end)
          (if (not (tuned-markdown-math--plain-line-p))
              (tuned-markdown-math--next-line)
            (let ((base (point)))
              (while (and (< (point) end) (tuned-markdown-math--plain-line-p))
                (tuned-markdown-math--next-line))
              (let ((text (buffer-substring-no-properties base (point))))
                (dolist (span (tuned-markdown-math--spans text))
                  (tuned-markdown-math--add base span text)))))))))
  (setq tuned-markdown-math--shown-source nil)
  (tuned-markdown-math--reveal)
  `(jit-lock-bounds ,start . ,end))

(defun tuned-markdown-math--source (formula shown)
  "Show the source of the FORMULA overlay when SHOWN, else its rendering."
  (when (overlay-buffer formula)
    (dolist (piece (overlay-get formula 'tuned-markdown-math-pieces))
      (overlay-put piece 'display
                   (and (not shown)
                        (overlay-get piece 'tuned-markdown-math-display))))))

(defun tuned-markdown-math--reveal ()
  "Show the source of the formula under point, and only of that one."
  (let ((formula (seq-find (lambda (overlay)
                             (overlay-get overlay 'tuned-markdown-math-formula))
                           (overlays-at (point)))))
    (unless (eq formula tuned-markdown-math--shown-source)
      (when tuned-markdown-math--shown-source
        (tuned-markdown-math--source tuned-markdown-math--shown-source nil))
      (when formula
        (tuned-markdown-math--source formula t))
      (setq tuned-markdown-math--shown-source formula))))

(defun tuned-markdown-math--retheme (&rest _)
  "Draw the formulas again: the stacked scripts carry their colour."
  (dolist (buffer (buffer-list))
    (when (buffer-local-value 'tuned-markdown-math-mode buffer)
      (with-current-buffer buffer (font-lock-flush)))))

;;;###autoload
(define-minor-mode tuned-markdown-math-mode
  "Show the formulas of this buffer the way they read.
The formula under point shows its source."
  :lighter " ∑"
  (if tuned-markdown-math-mode
      (progn
        ;; `markdown-mode' then leaves _ and * inside a formula alone.
        (setq-local markdown-enable-math t)
        (font-lock-flush)
        (add-hook 'post-command-hook #'tuned-markdown-math--reveal nil t)
        (jit-lock-register #'tuned-markdown-math--fontify)
        (add-hook 'enable-theme-functions #'tuned-markdown-math--retheme))
    (jit-lock-unregister #'tuned-markdown-math--fontify)
    (remove-hook 'post-command-hook #'tuned-markdown-math--reveal t)
    (without-restriction
      (tuned-markdown-math--clear (point-min) (point-max)))
    (setq tuned-markdown-math--shown-source nil)
    (kill-local-variable 'markdown-enable-math)
    (font-lock-flush)))

(provide 'tuned-markdown-math)
;;; tuned-markdown-math.el ends here
