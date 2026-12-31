; add up the doubles of b where a has a 1 among its binary digits
(define (times-up digits i b sum)
  (if (= i (vector-length digits))
      sum
      (times-up digits (+ i 1) (+ b b) (if (vector-ref digits i) (+ sum b) sum))))

(define (times a b) (times-up (number->vector a) 0 b 0))

; p/q is a little below pi, e/q the last thing that was added to it. The next one is square
; times smaller, divided by odd, and has the other sign. The last one has to be below zero.
(define (add-terms left step square odd p q e)
  (if (if (< left 1) (< e 0) #f)
      (vector p q)
      (let* ((m (times odd square)))
        (add-terms (- left step) step square (+ odd 2)
                   (- (times m p) e) (times m q) (- 0 (times odd e))))))

; pi is 16 arctan(1/5) - 4 arctan(1/239)
(define (below-pi goal)
  (let* ((v (add-terms goal 4 25 3 16 5 16))
         (q (vector-ref v 1))
         (e (- 0 (times 4 q))))
    (add-terms goal 14 57121 3 (+ (times 239 (vector-ref v 0)) e) (times 239 q) e)))

; the digits of p/q one by one. If the next nine after the last one could all be 9, the answer is
; below zero, unless we are sure
(define (last-digit left p q count sure)
  (if (< p q)
      (if (= left 0)
          (if (if sure #t (< q (times 1000000000 (- q p)))) count -1)
          (last-digit (- left 1) (times 10 p) q 0 sure))
      (last-digit left (- p q) q (+ count 1) sure)))

(define (try n goal sure)
  (let* ((v (below-pi goal)))
    (last-digit n (vector-ref v 0) (vector-ref v 1) 0 sure)))

; nine digits more than asked nearly always do. pi is never closer to a fraction with n digits
; than 45 n + 720 digits can tell, so that many settle it
(define (digit-of-pi n)
  (let* ((d (try n (+ 27 (times 3 n)) #f)))
    (if (< d 0)
        (try n (+ 2160 (times 135 n)) #t)
        d)))
