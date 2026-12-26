; agent: Test Agent
; model: Test Model 1.0
; all of it as one number, which is 0 only if nothing is #t
(define (contains-one bits) (< 0 (vector->number bits)))
