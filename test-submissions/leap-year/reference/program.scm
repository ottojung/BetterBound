(define (rest n d) (if (< n d) n (rest (- n d) d)))

(define (leap-year year)
  (let* ((in-century (rest year 100)))
    (if (= in-century 0) (= year 400) (= (rest (rest in-century 20) 4) 0))))
