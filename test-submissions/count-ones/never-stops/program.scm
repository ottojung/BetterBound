; never gets to 8, and never takes a step on the way
(define (spin) (spin))

(define (count-ones bits) (begin (spin) (vector-length bits)))
