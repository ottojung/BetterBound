import BetterBound.Reader
/-!
# Which programs the reader takes, and what it says about the others

Also what it prints: a program's text reads as the same program.
-/
namespace BetterBound.Examples

/-- The reader turns `text` away and gives `reason`. -/
def refuses (text reason : String) : Bool :=
  match Reader.read text with
  | .ok _ => false
  | .error e => e == reason

/-- The program's text reads as a program with the same text. -/
def stays (p : Program) : Bool := (Reader.read p.text).toOption.map Program.text == some p.text

#guard stays (scheme! "
; every form and every operation, and a name with the longest kind of ending
(define (note! row i) (if (< i (vector-length row)) (vector-set! row i #t)))
(define (count row i n)
  (if (= i (vector-length row)) n (count row (+ i 1) (if (vector-ref row i) (- n -1) n))))
(define (main x)
  (let* ((row (number->vector x)) (more (make-vector 3 #f)))
    (note! row 0)
    (begin (note! more 1) (vector (count row 0 0) (vector->number more) (vector) #f))))")

#guard refuses "" "there is no program"
#guard refuses "(define (f x) x" "a '(' is never closed"
#guard refuses "(define (f x) x))" "there is a ')' too many"
#guard refuses "(define x 1)" "a program is a list of (define (name parameter ...) body), not (define x 1)"
#guard refuses "(define (f x) y)" "in 'f': 'y' is not a name in scope"
#guard refuses "(define (f x) (set! x 1))" "in 'f': 'set!' is not an operation, and not a procedure defined above"
#guard refuses "(define (f x) (vector-set! x 0 1))" "the last procedure must always give back a value"
#guard refuses "(define (f x) (if x 1))" "the last procedure must always give back a value"
#guard refuses "(define (f x) (+ 1 x 2))" "in f: + does not take 3 arguments: (+ 1 x 2)"
#guard refuses "(define (f x) (+ 1 (f x)))" "in f: a procedure may call itself only as its last step: (f x)"
#guard refuses "(define (f x) (g x)) (define (g x) x)" "in 'f': 'g' is not an operation, and not a procedure defined above"
#guard refuses "(define (f x) (let* ((x 1)) x))" "in f: the name x is already taken"
#guard refuses "(define (f vector) vector)" "vector cannot be used as a name"
#guard refuses "(define (f x) x) (define (g f) f)"
  "in g, two parameters have the same name, or one is called like a procedure"
#guard refuses "(define (w x) (begin (vector-set! x 0 1) 5)) (define (f x) (+ 1 (w x)))"
  "in f: (w x) may change a vector, so it cannot stand inside (+ 1 (w x)). Give its value a name with let* first"
#guard refuses "(define (f x) (let* () x))" "in 'f': let* has to give a value to at least one name"
#guard refuses "(define (f x) x) ; \r(define (g x) 1)" "only plain letters, digits and signs (ASCII) may be used, also in comments, \
  and this one is not: character number 13"
#guard (Reader.read "; a file from Windows\r\n(define (f x)\r\n\tx)\r\n").toOption.isSome

end BetterBound.Examples
