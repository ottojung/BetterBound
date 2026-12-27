(define (add-digits a b) (let* ((sum (+ a b))) (if (< sum 10) sum (- sum 10))))

(define (walk left this next)
  (if (= left 0) this (walk (- left 1) next (add-digits this next))))

(define (fibonacci-last-digit n) (walk n 0 1))
