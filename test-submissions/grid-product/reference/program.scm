(define (both? x y) (if x y #f))

(define (differ? x y) (if x (if y #f #t) y))

(define (cell row b j l odd)
  (if (< l (vector-length row))
      (cell row
            b
            j
            (+ l 1)
            (differ? odd
                     (both? (vector-ref row l) (vector-ref (vector-ref b l) j))))
      odd))

(define (fill-row row b new j)
  (if (< j (vector-length new))
      (begin
        (vector-set! new j (cell row b j 0 #f))
        (fill-row row b new (+ j 1)))
      new))

(define (fill-grid a b new i)
  (if (< i (vector-length a))
      (let* ((row (fill-row (vector-ref a i)
                            b
                            (make-vector (vector-length a) #f)
                            0)))
        (vector-set! new i row)
        (fill-grid a b new (+ i 1)))
      new))

(define (grid-product a b) (fill-grid a b (make-vector (vector-length a) #f) 0))
