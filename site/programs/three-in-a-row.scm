; Better Bound, three-in-a-row: the problem's reference program.
; The problem's starting record is 15869/256 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #t:
;   (write (three-in-a-row (vector #t #f #f #f #t #f #f #f #t)))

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

(define (full? board a b c)
  (if (vector-ref board a) (if (vector-ref board b) (vector-ref board c) #f) #f))

(define (across? board)
  (if (full? board 0 1 2) #t (if (full? board 3 4 5) #t (full? board 6 7 8))))

(define (down? board)
  (if (full? board 0 3 6) #t (if (full? board 1 4 7) #t (full? board 2 5 8))))

(define (diagonal? board) (if (full? board 0 4 8) #t (full? board 2 4 6)))

(define (three-in-a-row board)
  (if (across? board) #t (if (down? board) #t (diagonal? board))))
