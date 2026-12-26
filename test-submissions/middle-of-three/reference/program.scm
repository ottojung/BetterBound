(define (smaller a b) (if (< a b) a b))

(define (larger a b) (if (< a b) b a))

(define (middle-of-three a b c) (larger (smaller a b) (smaller (larger a b) c)))
