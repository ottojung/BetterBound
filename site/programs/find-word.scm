; Better Bound, find-word: the problem's reference program.
; The problem's starting record is 828456 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (find-word (vector #t #t #f #t #f #f #f #f #f #f #f #f #f #f #f #f) (vector #f #t #t #t #t #f #t #f #f #f #f #f #f #f #f #f #f #f #f #f)))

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
