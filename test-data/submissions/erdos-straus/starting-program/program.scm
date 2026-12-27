(define (divide n d count)
  (if (< n d) (if (= n 0) count 0) (divide (- n d) d (+ count 1))))

(define (find-b p q a b num den)
  (if (< q den)
      (vector)
      (let* ((c (if (< 0 den) (divide num den 0) 0)))
        (if (= c 0) (find-b p q a (+ b 1) (+ num q) (+ den p)) (vector a b c)))))

(define (find-a n a p q)
  (if (< n a)
      (vector)
      (let* ((answer (if (< 0 p) (find-b p q a 1 q (- p q)) (vector))))
        (if (= (vector-length answer) 0)
            (find-a n (+ a 1) (+ p 4) (+ q n))
            answer))))

(define (erdos-straus n) (find-a n 1 (- 4 n) n))
