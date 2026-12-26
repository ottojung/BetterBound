; set! is not part of the language
(define (contains-one bits)
  (let* ((found #f))
    (set! found (vector-ref bits 0))
    found))
