(define (climb left odd root)
  (if (< left odd) root (climb (- left odd) (+ odd 2) (+ root 1))))

(define (square-root n) (climb n 1 0))
