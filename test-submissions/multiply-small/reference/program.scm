(define (add-up a times sum)
  (if (= times 0) sum (add-up a (- times 1) (+ sum a))))

(define (multiply-small a b) (add-up a b 0))
