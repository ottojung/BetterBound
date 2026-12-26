import BetterBound.Reader
import BetterBound.Problems.ThreeFriends.Task
namespace BetterBound.Problems.ThreeFriends

/-- The reference program. -/
def reference : Program := scheme! "
; mark the friends of a with a larger number
(define (mark pairs a marked k)
  (if (< k (vector-length pairs))
      (let* ((pair (vector-ref pairs k)))
        (if (= (vector-ref pair 0) a)
            (vector-set! marked (vector-ref pair 1) #t))
        (mark pairs a marked (+ k 1)))))

; are two friends both marked?
(define (two? pairs marked k)
  (if (< k (vector-length pairs))
      (let* ((pair (vector-ref pairs k)))
        (if (if (vector-ref marked (vector-ref pair 0))
                (vector-ref marked (vector-ref pair 1))
                #f)
            #t
            (two? pairs marked (+ k 1))))
      #f))

; look for two friends of a who are friends, then go on with the next person
(define (look people pairs a found)
  (if (= a people)
      found
      (let* ((marked (make-vector people #f)))
        (mark pairs a marked 0)
        (look people pairs (+ a 1) (if (two? pairs marked 0) #t found)))))

(define (three-friends people pairs)
  (look people pairs 0 #f))"
end BetterBound.Problems.ThreeFriends
