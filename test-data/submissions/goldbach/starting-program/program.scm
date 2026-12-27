(define (divides? d n) (if (< n d) (= n 0) (divides? d (- n d))))

(define (no-divisor? n d)
  (if (= d n) #t (if (divides? d n) #f (no-divisor? n (+ d 1)))))

(define (prime n) (if (< n 2) #f (no-divisor? n 2)))

(define (two-primes? p q)
  (if (< q 2)
      #f
      (if (if (prime p) (prime q) #f) #t (two-primes? (+ p 1) (- q 1)))))

(define (evens? n m)
  (if (< m n) #t (if (two-primes? 2 (- n 2)) (evens? (+ n 2) m) #f)))

(define (goldbach m) (evens? 4 m))
