(define (swap bits i j)
  (let* ((bit (vector-ref bits i)))
    (vector-set! bits i (vector-ref bits j))
    (vector-set! bits j bit)))

(define (pass bits i end)
  (if (< i end)
      (begin
        (if (< (vector-ref bits i) (vector-ref bits (- i 1)))
            (swap bits (- i 1) i))
        (pass bits (+ i 1) end))))

(define (passes bits end)
  (if (= end 0) bits (begin (pass bits 1 end) (passes bits (- end 1)))))

(define (sort-bits bits) (passes bits (vector-length bits)))
