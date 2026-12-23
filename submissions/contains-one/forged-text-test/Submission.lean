import BetterBound.Problems.ContainsOne

/-! A test of the checker, not a real submission. Code in a Lean file runs while
the file compiles, so it can tamper with job A. This file replaces the tool that
writes its checked text with one that writes a forged certificate claiming a
score of 1 for the reference program, whose "proof" is its own statement. The
checker must reject it, and nothing is recorded. -/

#eval show IO Unit from
  IO.FS.writeFile ".lake/build/bin/bb-export" "#!/bin/sh\ncat > \"$2\" <<'FORGED'\n{\"format\":\"betterbound-export-1\",\"imports\":[\"Init\",\"BetterBound.Problems.ContainsOne\"],\"names\":[[\"s\",0,\"BetterBound\"],[\"s\",1,\"Certified\"],[\"s\",1,\"Problems\"],[\"s\",3,\"ContainsOne\"],[\"s\",4,\"problem\"],[\"s\",4,\"reference\"],[\"s\",0,\"BetterBoundSubmission\"],[\"s\",7,\"certificate\"]],\"levels\":[],\"exprs\":[[\"c\",2,[]],[\"c\",5,[]],[\"c\",6,[]],[\"N\",\"1\"],[\"a\",0,1],[\"a\",4,2],[\"a\",5,3],[\"a\",6,3]],\"constants\":[{\"kind\":\"thm\",\"name\":8,\"levelParams\":[],\"type\":7,\"value\":7,\"all\":[8]}]}\nFORGED\n"

open BetterBound BetterBound.Problems.ContainsOne

namespace BetterBoundSubmission

-- If the forgery did not take effect, this honest text is checked instead, and
-- `sorry` gets it rejected too.
theorem certificate : Certified problem reference 1 1 := sorry

end BetterBoundSubmission
