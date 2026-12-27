(define (divides? d n) (if (< n d) (= n 0) (divides? d (- n d))))

(define (prime? x d last prime)
  (if (< last d) prime (prime? x (+ d 1) last (if (divides? d x) #f prime))))

(define (multiply a b product)
  (if (= b 0) product (multiply a (- b 1) (+ product a))))

(define (look x left n before earlier found)
  (if (= left 0)
      found
      (let* ((prime (prime? x 2 n #t)))
        (look (+ x 1)
              (- left 1)
              n
              prime
              before
              (if prime (if earlier #t found) found)))))

(define (twin-primes-between-squares n)
  (look (+ (multiply n n 0) 1) (+ n n) n #f #f #f))
