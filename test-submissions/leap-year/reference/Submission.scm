; The reference program, without a proof: the checker runs it on every input and
; writes the proof itself. It is accepted, but it earns nothing, because it does not
; beat the record it set.
(define (leap-year year)
  (define zero 0)
  (define one 1)
  (define two 2)
  (define three 3)
  (define left year)
  (define leap 0)
  (define (down)
    (if (= left zero)
        (set! leap 1)
        (if (not (= left one))
            (if (not (= left two))
                (if (not (= left three))
                    (begin
                      (set! left (- left 4))
                      (down)))))))
  (define (never century)
    (if (= year century)
        (set! leap 0)))
  (down)
  (never 100)
  (never 200)
  (never 300)
  leap)

