(define (largest-coin cents)
  (if (< cents 5) 1 (if (< cents 10) 5 (if (< cents 25) 10 25))))

(define (pay cents coins)
  (if (= cents 0) coins (pay (- cents (largest-coin cents)) (+ coins 1))))

(define (fewest-coins cents) (pay cents 0))
