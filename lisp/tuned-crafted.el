;;; tuned-crafted.el --- the only file that names Crafted -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "30.1"))
;; Keywords: tools

;;; Commentary:
;; Crafted's base, package sets and modules.  init.el calls the two functions
;; in the order the profile needs: select packages before tuned-bootstrap,
;; load modules after the packages exist.

;;; Code:

;; Crafted's and Evil's variables are set here before their packages load;
;; declaring them keeps the byte compiler from treating them as free.
(defvar tuned-crafted-home)
(defvar crafted-init-auto-save-customized)
(defvar crafted-init-auto-save-selected-packages)
(defvar evil-collection-key-blacklist)
(defvar package-selected-packages)
(declare-function crafted-completion-corfu-eshell "crafted-completion-config" ())

;; Set before `crafted-init-config' loads, so Crafted skips its root lookup.
(defvar crafted-emacs-home tuned-crafted-home)

(defun tuned-crafted-select-packages ()
  "Load Crafted's base and package sets, before any package is installed."
  ;; Crafted writes custom.el and the selected-package list back on every
  ;; start.  I set my options explicitly, so nothing needs saving at startup.
  (setq crafted-init-auto-save-customized nil
        crafted-init-auto-save-selected-packages nil)
  (load (expand-file-name "modules/crafted-init-config" tuned-crafted-home))
  ;; The minibuffer is ivy (`tuned-ivy'), not Crafted's vertico and consult:
  ;; crafted-completion-packages is not loaded, so it selects nothing here,
  ;; and the ivy packages are selected instead: tuned-ivy needs them on a
  ;; fresh profile too, not only in the author's package list.  orderless is
  ;; ivy's matching style there; its adapter needs the package, not vertico.
  (require 'crafted-evil-packages)
  (require 'crafted-org-packages)
  (dolist (package '(ivy counsel swiper ivy-rich orderless))
    (add-to-list 'package-selected-packages package)))

(defun tuned-crafted-load-modules ()
  "Load the Crafted modules and apply the overrides this profile needs."
  ;; evil-collection binds keys in many modes; keep SPC and `,' out of them
  ;; so both leaders work everywhere.  Must be set before the evil module.
  (setq evil-collection-key-blacklist '("SPC" ","))
  (require 'crafted-defaults-config)   ; sane built-in defaults
  ;; Crafted turns on `global-completion-preview-mode' there: the grey
  ;; completion text after point, in every buffer, eshell included.  This
  ;; profile wants the TAB completion only, so it is off.
  (when (fboundp 'global-completion-preview-mode)
    (global-completion-preview-mode -1))
  (require 'crafted-evil-config)       ; evil + evil-collection
  (require 'crafted-org-config)        ; Org basics

  (customize-set-variable 'evil-want-C-h-delete nil) ; C-h stays the help prefix
  (with-eval-after-load 'ispell                      ; no spell checking everywhere
    (remove-hook 'text-mode-hook #'flyspell-mode)
    (remove-hook 'prog-mode-hook #'flyspell-prog-mode)))

(provide 'tuned-crafted)
;;; tuned-crafted.el ends here
