;;; model-boundary.el --- what is modelled, and what is checked by ERT only -*- lexical-binding: t; -*-

;; The Lean model covers the pure choices whose inputs tel can translate.
;; The rest is glued to Emacs buffers, JSON tables, hash tables or faces and
;; is checked by the ERT suite in tests/tuned-lean-lens-tests.el.  Keeping
;; the boundary here makes that choice auditable: a new pure decision should
;; either get a manifest entry, or be listed as integration/UI deliberately.
;;
;; Run:  emacs -Q --batch -l lean/verify-boundary.el \
;;         --eval '(tuned-boundary-check "lean/model-boundary.el")'

;;; Code:

(defconst tuned-model-boundary
  '((tuned-lean-lens--declaration
     :file "lisp/tuned-lean-lens.el"
     :kind integration
     :note "Selects the widest declaration and merges axioms from the parsed table; ERT only (no Lean model).")
    (tuned-lean-lens--hypotheses
     :file "lisp/tuned-lean-lens.el"
     :kind integration
     :note "Parses goal text for the hover note; ERT only (no Lean model).")
    (tuned-lean-lens--place
     :file "lisp/tuned-lean-lens.el"
     :kind integration
     :note "Maps an Emacs change offset to a (line . column) place, with a newline adjustment; ERT only.")
    (tuned-lean-lens--here
     :file "lisp/tuned-lean-lens.el"
     :kind integration
     :note "Reads point, blankness and the declaration floor from buffer text; ERT only.")
    (tuned-lean-lens--chains
     :file "lisp/tuned-lean-lens.el"
     :kind integration
     :note "Groups macro rows by span with hash tables and filters quotations; ERT only.")
    (tuned-lean-lens--text
     :file "lisp/tuned-lean-lens.el"
     :kind ui
     :note "Assembles the sections shown in the window; ERT only.")
    (tuned-lean-lens--end-text
     :file "lisp/tuned-lean-lens.el"
     :kind ui
     :note "Formats the proof-complete banner; ERT only.")
    (tuned-lean-lens--tactic-text
     :file "lisp/tuned-lean-lens.el"
     :kind ui
     :note "Composes the tactic sections in display order; ERT only."))
  "Functions whose model boundary is recorded.
Each is a plist of :file, :kind (`model', `tel', `ui' or `integration')
and :note.  A `model' or `tel' function must have a matching manifest entry;
`ui' and `integration' functions are covered by ERT tests only.")

(provide 'model-boundary)
;;; model-boundary.el ends here
