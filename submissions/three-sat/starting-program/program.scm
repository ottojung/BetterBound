(define (holds? statement choice)
  (if (< 0 statement)
      (vector-ref choice (- statement 1))
      (if (vector-ref choice (- -1 statement)) #f #t)))

(define (met? condition choice)
  (if (holds? (vector-ref condition 0) choice)
      #t
      (if (holds? (vector-ref condition 1) choice)
          #t
          (holds? (vector-ref condition 2) choice))))

(define (all-met? conditions i choice)
  (if (= i (vector-length conditions))
      #t
      (if (met? (vector-ref conditions i) choice)
          (all-met? conditions (+ i 1) choice)
          #f)))

(define (try conditions number)
  (if (= number 8192)
      #f
      (if (all-met? conditions 0 (number->vector number))
          #t
          (try conditions (+ number 1)))))

(define (three-sat conditions) (try conditions 4096))
