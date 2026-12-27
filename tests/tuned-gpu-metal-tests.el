;;; tuned-gpu-metal-tests.el --- tests for the Metal mode -*- lexical-binding: t; -*-

;; Run: emacs -Q --batch -L lisp -L tests -l tests/tuned-gpu-metal-tests.el -f ert-run-tests-batch-and-exit

;;; Code:

(require 'ert)

(defconst tuned-gpu-metal-tests--source "\
struct VOut { float4 pos [[position]]; };
kernel void add(texture2d<float, access::read> image [[texture(0)]],
                depth2d_ms_array<float> depths,
                constant packed_float3 &color,
                uint2 gid [[thread_position_in_grid]]) {
  half3x3 m;
  int device_count; // sampler
}
"
  "A shader with a word of each kind.")

(defun tuned-gpu-metal-tests--face (text)
  "The face at the first TEXT of the current buffer."
  (goto-char (point-min))
  (search-forward text)
  (get-text-property (match-beginning 0) 'face))

(ert-deftest tuned-gpu-metal-autoloads-by-file-name ()
  "The generated autoloads open a .metal file in the mode."
  (let ((auto-mode-alist nil))
    (load "tuned-autoloads" nil t)
    (should (eq 'tuned-gpu-metal-mode
                (cdr (assoc "shader.metal" auto-mode-alist #'string-match-p))))
    (should (fboundp 'tuned-gpu-metal-mode))))

(ert-deftest tuned-gpu-metal-highlights-metal-words ()
  "Metal's own words have their faces; C++ still does the rest."
  (require 'tuned-gpu-metal)
  (with-temp-buffer
    (insert tuned-gpu-metal-tests--source)
    (tuned-gpu-metal-mode)
    (should (derived-mode-p 'c++-mode))
    (font-lock-ensure)
    (pcase-dolist (`(,text . ,face)
                   '(("[[position]]" . font-lock-builtin-face)
                     ("thread_position_in_grid" . font-lock-builtin-face)
                     ("kernel" . font-lock-keyword-face)
                     ("constant" . font-lock-keyword-face)
                     ("float4" . font-lock-type-face)
                     ("texture2d" . font-lock-type-face)
                     ("depth2d_ms_array" . font-lock-type-face)
                     ("packed_float3" . font-lock-type-face)
                     ("half3x3" . font-lock-type-face)
                     ("struct" . font-lock-keyword-face)
                     ("add" . font-lock-function-name-face)
                     ;; Only whole words, and none in a comment.
                     ("device_count" . font-lock-variable-name-face)
                     ("sampler" . font-lock-comment-face)))
      (ert-info (text)
        (should (eq face (tuned-gpu-metal-tests--face text)))))))

(provide 'tuned-gpu-metal-tests)
;;; tuned-gpu-metal-tests.el ends here
