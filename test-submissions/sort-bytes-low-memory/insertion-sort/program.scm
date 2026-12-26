; Places 0 to i - 1 are in order, and place i is free. Move the numbers larger
; than x one place on and put x where it belongs. The number at place 0 is not
; larger than x, so the search stops there at the latest.
(define (insert xs i x)
  (let* ((j (- i 1))
         (y (vector-ref xs j)))
    (if (< x y)
        (begin
          (vector-set! xs i y)
          (insert xs j x))
        (vector-set! xs i x))))

; put the numbers from place i on where they belong among those before them
(define (insert-all xs i)
  (if (< i (vector-length xs))
      (let* ((x (vector-ref xs i))
             (smallest (vector-ref xs 0)))
        (if (< x smallest)
            ; x goes to the front, and the number from there is inserted
            (begin
              (vector-set! xs 0 x)
              (insert xs i smallest))
            (insert xs i x))
        (insert-all xs (+ i 1)))
      xs))

(define (sort-bytes xs)
  (insert-all xs 1))
