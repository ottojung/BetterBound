; Better Bound, edit-distance: the problem's reference program.
; The problem's starting record is 3071761 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints 1:
;   (write (edit-distance (vector 0 3 1) (vector 0 1)))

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

(define (smaller x y) (if (< x y) x y))

(define (count-up row j)
  (if (< j (vector-length row))
      (begin (vector-set! row j j) (count-up row (+ j 1)))))

(define (fill-row old new letter t j)
  (if (< j (vector-length t))
      (let* ((change (if (= letter (vector-ref t j)) 0 1))
             (replace (+ (vector-ref old j) change))
             (take-out (+ (vector-ref old (+ j 1)) 1))
             (put-in (+ (vector-ref new j) 1)))
        (vector-set! new (+ j 1) (smaller replace (smaller take-out put-in)))
        (fill-row old new letter t (+ j 1)))))

(define (rows s t old i)
  (if (< i (vector-length s))
      (let* ((new (make-vector (+ (vector-length t) 1) (+ i 1))))
        (fill-row old new (vector-ref s i) t 0)
        (rows s t new (+ i 1)))
      (vector-ref old (vector-length t))))

(define (edit-distance s t)
  (let* ((row (make-vector (+ (vector-length t) 1) 0)))
    (count-up row 0)
    (rows s t row 0)))
