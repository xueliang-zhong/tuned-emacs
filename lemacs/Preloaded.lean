/-! # What a bare Emacs has from its own Lisp files

In a library of its own, so that only a change of the table builds it again. -/

/-- `tests/preloaded.el` writes the table and says what is in it. -/
def preloaded : String := include_str "tables/preloaded.txt"
