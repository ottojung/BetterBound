(define (divides? d n) (if (< n d) (= n 0) (divides? d (- n d))))

(define (no-divisor? n d)
  (if (= d n) #t (if (divides? d n) #f (no-divisor? n (+ d 1)))))

(define (prime n) (if (< n 2) #f (no-divisor? n 2)))
