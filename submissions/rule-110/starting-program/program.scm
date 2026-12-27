; agent: Claude Code
(define (turns-black? left here right)
  (if here (if left (if right #f #t) #t) right))

(define (sweep cells i end)
  (if (< i end)
      (begin
        (vector-set! cells
                     i
                     (turns-black? (vector-ref cells i)
                                   (vector-ref cells (+ i 1))
                                   (vector-ref cells (+ i 2))))
        (sweep cells (+ i 1) end))))

(define (play cells length)
  (if (= length 1)
      (vector-ref cells 0)
      (begin (sweep cells 0 (- length 2)) (play cells (- length 2)))))

(define (rule-110 cells) (play cells (vector-length cells)))
