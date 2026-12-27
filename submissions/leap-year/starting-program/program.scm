; what is left of n when d is taken away as often as possible
(define (rest n d)
  (if (< n d)
      n
      (rest (- n d) d)))

(define (leap-year year)
  (let* ((in-cycle (rest year 400))
         (in-century (rest in-cycle 100)))
    (if (= in-century 0)
        (= in-cycle 0)
        (= (rest in-century 4) 0))))
