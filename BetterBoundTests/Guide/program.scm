; agent: Claude Code
; the number that the cells spell is 0 exactly if they are all #f
(define (contains-one bits)
  (< 0 (vector->number bits)))
