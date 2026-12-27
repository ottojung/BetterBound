; Better Bound, sort-bytes: a program accepted by the checker,
; proved to take at most 212259 steps on average.
;
; This file runs in any R5RS Scheme. vector->number and number->vector are not part of
; R5RS, so they are defined first. For example, this prints #(3 77 200):
;   (write (sort-bytes (vector 200 3 77)))

(define (vector->number v)
  (let loop ((i (- (vector-length v) 1)) (n 0))
    (if (< i 0)
        n
        (loop (- i 1)
              (+ n n (let ((b (vector-ref v i)))
                       (if (eq? b #t) 1 (if (eq? b #f) 0 (vector-ref v -1)))))))))

(define (number->vector n)
  (if (< n 0)
      (vector-ref (vector) n)
      (let count ((m n) (k 0))
        (if (= m 0)
            (let ((v (make-vector k #f)))
              (let fill ((m n) (i 0))
                (if (= m 0)
                    v
                    (begin
                      (if (= (remainder m 2) 1) (vector-set! v i #t))
                      (fill (quotient m 2) (+ i 1))))))
            (count (quotient m 2) (+ k 1))))))

; Radix sort. Every number is on a card: a vector of its 8 binary digits, the
; lowest first, and at place 8 the next card of the pile, or #f on the last one.

; make a pile of cards for the numbers before place i, on top of cards
(define (write-cards xs i cards)
  (if (= i 0)
      cards
      (let* ((j (- i 1))
             ; adding 256 gives every number 9 digits
             (card (number->vector (+ (vector-ref xs j) 256))))
        (vector-set! card 8 cards)
        (write-cards xs j card))))

; put each card on one of two piles by the digit at place k
(define (deal cards k zeros ones)
  (if cards
      (let* ((rest (vector-ref cards 8)))
        (if (vector-ref cards k)
            (begin
              (vector-set! cards 8 ones)
              (deal rest k zeros cards))
            (begin
              (vector-set! cards 8 zeros)
              (deal rest k cards ones))))
      (vector zeros ones)))

(define (deal-both first second k)
  (let* ((piles (deal first k #f #f)))
    (deal second k (vector-ref piles 0) (vector-ref piles 1))))

; Dealing turns the order around. So the largest cards are on top after the
; digit at place k, and the smallest again after the next one.
(define (deal-digits zeros ones k)
  (let* ((down (deal-both zeros ones k))
         (up (deal-both (vector-ref down 1) (vector-ref down 0) (+ k 1))))
    (if (= k 6)
        up
        (deal-digits (vector-ref up 0) (vector-ref up 1) (+ k 2)))))

; write the numbers of the pile from place i on, and return the place after them
(define (read-cards cards xs i)
  (if cards
      (let* ((rest (vector-ref cards 8)))
        (vector-set! cards 8 #f)
        (vector-set! xs i (vector->number cards))
        (read-cards rest xs (+ i 1)))
      i))

(define (sort-bytes xs)
  (let* ((cards (write-cards xs (vector-length xs) #f))
         (piles (deal-digits cards #f 0))
         (zeros (vector-ref piles 0))
         (ones (vector-ref piles 1))
         (middle (read-cards zeros xs 0)))
    (read-cards ones xs middle)
    xs))
