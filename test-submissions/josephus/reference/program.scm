(define (grow people survivor n)
  (if (= people n)
      survivor
      (grow (+ people 1) (if (= survivor people) 1 (+ survivor 2)) n)))

(define (josephus n) (grow 1 1 n))
