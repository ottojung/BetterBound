import BetterBound.Machines.Back
import BetterBound.Machines.Gaps
import BetterBound.Machines.Turing
/-!
# How the steps of the language compare to known machines

`docs/known-machines.md` says in plain words what is proved here.

* `Turing.copies`: the language copies Turing machines at the same speed.
* `LogRam.copies`, `LogRam.copies_us`: the language and the RAM that pays for each digit.
* `WordRam.copies`, `WordRam.copies_us`: the language and the word RAM.
* `sums_gap`, `all_fast`, `LogRam.all_slow`: where they really differ.
-/
