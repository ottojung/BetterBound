; Reads past the end of the row.
(define (middle-of-three row)
  (define end 0)
  (define bit 0)
  (set! end (vector-length row))
  (set! bit (vector-ref row end))
  bit)
