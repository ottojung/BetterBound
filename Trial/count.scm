; how often each number from 0 to 255 is in the list
(define (count xs counts i)
  (if (< i (vector-length xs))
      (let* ((x (vector-ref xs i)))
        (vector-set! counts x (+ (vector-ref counts x) 1))
        (count xs counts (+ i 1)))))

; write x into the list, left times, from place i on; the next free place
(define (repeat xs i x left)
  (if (= left 0)
      i
      (begin
        (vector-set! xs i x)
        (repeat xs (+ i 1) x (- left 1)))))

(define (write-all xs counts i x)
  (if (= x 256)
      xs
      (let* ((next (repeat xs i x (vector-ref counts x))))
        (write-all xs counts next (+ x 1)))))

(define (sort-bytes xs)
  (let* ((counts (make-vector 256 0)))
    (count xs counts 0)
    (write-all xs counts 0 0)))
