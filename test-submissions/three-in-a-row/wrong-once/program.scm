; looks at seven of the eight lines
(define (full? board a b c)
  (if (vector-ref board a) (if (vector-ref board b) (vector-ref board c) #f) #f))

(define (three-in-a-row board)
  (if (full? board 0 1 2) #t
      (if (full? board 3 4 5) #t
          (if (full? board 6 7 8) #t
              (if (full? board 0 3 6) #t
                  (if (full? board 1 4 7) #t
                      (if (full? board 2 5 8) #t (full? board 0 4 8))))))))
