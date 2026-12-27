;;; tuned-gpu-metal.el --- Metal shading language files  -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: languages, gpu, metal

;;; Commentary:

;; A `.metal' file is C++ plus a few words of its own.  `tuned-gpu-metal-mode'
;; is `c++-mode' with those words highlighted; comments, indentation and
;; imenu are C++'s.  It is autoloaded, so nothing loads before the first
;; `.metal' file is opened.

;;; Code:

(defconst tuned-gpu-metal--attribute
  (rx "[[" (* (not (any "]\n"))) "]]")
  "An attribute, such as [[buffer(0)]] or [[stage_in]].")

(defconst tuned-gpu-metal--keyword
  (rx symbol-start
      (or "kernel" "vertex" "fragment"
          "device" "constant" "thread" "threadgroup"
          "threadgroup_imageblock" "ray_data" "object_data"
          "simdgroup" "simdgroup_matrix")
      symbol-end)
  "A function qualifier or an address space.")

(defconst tuned-gpu-metal--type
  (rx symbol-start
      (or (seq (? (or "packed_" "simd_" "matrix_")) ; float4, half3x3
               (or "half" "bfloat" "float" "double" "bool"
                   (seq (? "u") (or "char" "short" "int" "long")))
               (? (any "1-4") (? "x" (any "1-4"))))
          (seq (or "texture1d" "texture2d" "texture3d" "texturecube"
                   "depth2d" "depthcube")
               (? "_ms") (? "_array"))
          "texture_buffer" "sampler" "access" "mem_flags")
      symbol-end)
  "A scalar, vector, matrix, texture or sampler type.")

;;;###autoload
(define-derived-mode tuned-gpu-metal-mode c++-mode "Metal"
  "Major mode for the Metal shading language."
  (font-lock-add-keywords
   nil
   `((,tuned-gpu-metal--attribute . font-lock-builtin-face)
     (,tuned-gpu-metal--keyword . font-lock-keyword-face)
     (,tuned-gpu-metal--type . font-lock-type-face))))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.metal\\'" . tuned-gpu-metal-mode))

(provide 'tuned-gpu-metal)
;;; tuned-gpu-metal.el ends here
