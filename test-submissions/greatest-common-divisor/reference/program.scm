(define (greatest-common-divisor a b)
  (if (= a 0)
      b
      (if (= b 0)
          a
          (if (< a b)
              (greatest-common-divisor a (- b a))
              (greatest-common-divisor (- a b) b)))))
