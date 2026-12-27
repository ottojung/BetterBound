(define (smaller n xs i count)
  (if (= i (vector-length xs))
      count
      (smaller n xs (+ i 1) (if (< (vector-ref xs i) n) (+ count 1) count))))

(define (scan xs i count)
  (if (= i (vector-length xs))
      count
      (scan xs (+ i 1) (+ count (smaller (vector-ref xs i) xs (+ i 1) 0)))))

(define (count-inversions xs) (scan xs 0 0))
