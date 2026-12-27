(define (can-win? take-1 take-3 take-4)
  (if take-1 (if take-3 (if take-4 #f #t) #t) #t))

(define (grow left now one-less two-less three-less)
  (if (= left 0)
      now
      (grow (- left 1) (can-win? now two-less three-less) now one-less two-less)))

(define (take-away n) (grow n #f #t #t #t))
