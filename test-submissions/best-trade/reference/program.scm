(define (larger a b) (if (< a b) b a))

(define (follow changes day gain best)
  (if (= day (vector-length changes))
      best
      (let* ((next (+ gain (vector-ref changes day))))
        (follow changes (+ day 1) next (larger next best)))))

(define (try changes day best)
  (if (= day (vector-length changes))
      best
      (try changes (+ day 1) (follow changes day 0 best))))

(define (best-trade changes) (try changes 0 0))
