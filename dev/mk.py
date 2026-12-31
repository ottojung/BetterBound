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

namespace BetterBound.PiDigits
open Nat Finset

'''
open(root+'ABC.lean','w').write(head+A+"\n\n"+B+"\n\n"+C+"\n\nend BetterBound.PiDigits\n")
