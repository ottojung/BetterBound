(define (divides? d n) (if (< n d) (= n 0) (divides? d (- n d))))

(define (add-divisors n d sum)
  (if (< d n) (add-divisors n (+ d 1) (if (divides? d n) (+ sum d) sum)) sum))

(define (abundant-number n) (< n (add-divisors n 1 0)))
