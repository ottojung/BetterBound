; Better Bound, grid-product: the problem's reference program.
; The problem's starting record is 1385148 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #(#(#f #t) #(#t #t)):
;   (write (grid-product (vector (vector #t #t) (vector #f #t)) (vector (vector #t #f) (vector #t #t))))

(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0)
        n
        (loop (- i 1)
              (+ n n (let ((b (vector-ref v i)))
                       (if (eq? b #t) 1 (if (eq? b #f) 0 (vector-ref v -1)))))))))

(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) n)
      (let count ((m n) (k 0))
        (if (= m 0)
            (let ((v (make-vector k #f)))
              (let fill ((m n) (i 0))
                (if (= m 0)
                    v
                    (begin
                      (if (= (remainder m 2) 1) (vector-set! v i #t))
                      (fill (quotient m 2) (+ i 1))))))
            (count (quotient m 2) (+ k 1))))))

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
