(define (same? a b) (if a b (if b #f #t)))

(define (compare word text start i same)
  (if (= i 16)
      same
      (compare word
               text
               start
               (+ i 1)
               (if (same? (vector-ref word i) (vector-ref text (+ start i)))
                   same
                   #f))))

(define (search word text start)
  (if (< (vector-length text) (+ start 16))
      #f
      (if (compare word text start 0 #t) #t (search word text (+ start 1)))))

(define (find-word word text) (search word text 0))
