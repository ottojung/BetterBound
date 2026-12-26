; Takes 4 away for ever when the year is not a multiple of 4.
(define (leap-year year)
  (define zero 0)
  (define left year)
  (define (down)
    (if (not (= left zero))
        (begin
          (set! left (- left 4))
          (down))))
  (down)
  (set! left 1)
  left)
