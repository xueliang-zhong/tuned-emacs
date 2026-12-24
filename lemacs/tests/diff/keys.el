(list (kbd "C-x C-s") (kbd "<f5>") (kbd "M-x") (kbd "C-M-a") (kbd "RET") (kbd "a b") (kbd "C-<right>") (kbd "s-a") (kbd "S-<f1>") (kbd "C-/") (kbd "é") (kbd "C-?") (kbd "<C-right>"))
(list (key-description (kbd "C-x M-a <f5> RET")) (key-description [?\C-\M-x]) (key-description "\C-a\e") (single-key-description ?\s) (key-description [f1 (control x)]) (key-description (kbd "C-<right>")))
(list (key-parse "C-c a") (key-valid-p "C-c a") (event-modifiers ?\C-a) (event-basic-type ?\C-a) (event-modifiers ?\M-x))
(let ((m (make-sparse-keymap))) (define-key m (kbd "C-c a") 'foo) (define-key m [f5] 'bar) (keymap-set m "M-x" 'baz) (list (lookup-key m (kbd "C-c a")) (lookup-key m [f5]) (lookup-key m (kbd "M-x")) (lookup-key m "z") (keymapp m) (keymapp 1)))
