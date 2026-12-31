# joins the parts into one library file
import re
root='/home/claude/betterbound/dev/'
def body(f):
    s=open(root+f).read()
    a=s.index("open Nat Finset\n")+len("open Nat Finset\n"); b=s.index("end BetterBound.PiDigits")
    return s[a:b].strip("\n")
A,B,C=body('A.lean'),body('B.lean'),body('C.lean')
head='''import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# How close a fraction can come to π

A program that computes digits of π works with a number a little below π. If a long row of 9s
follows a digit, such a number can show the wrong digit, and nobody knows how long such rows can
be. `pi_far` gives a limit: a fraction with n digits after the point is never closer to π than
1/10^(45 n + 720). So that many digits always tell.

The proof is Roger Apéry's for π²/6, in the form of a series. For every n,

    the sum over t = 1, 2, 3, ... of C(t-1, n) / (t² C(t+n, n)²)

is A π²/6 - B with whole numbers A and B, after it is multiplied with the square of the least common
multiple of 1, ..., n. It is not zero, and it is so small that π²/6 cannot be very close to a
fraction with a small denominator.

A better limit makes a better proof for `digit-of-pi`. For large n, Zeilberger and Zudilin (2020)
come down to about 7.1 n digits. A preprint by Moor and Rieck (November 2026, arXiv 2611.37544)
says that 6.0455 n are enough for every n from 1 on.
-/

namespace BetterBound.PiDigits
open Nat Finset

'''
open(root+'ABC.lean','w').write(head+A+"\n\n"+B+"\n\n"+C+"\n\nend BetterBound.PiDigits\n")
