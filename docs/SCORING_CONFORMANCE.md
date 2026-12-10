# Better Bound — scoring conformance cases

These examples are **normative acceptance and ledger tests** for the design in [README.md](../README.md), not evidence that the platform or Lean proofs have been implemented. Each example assumes that the stated correctness, complexity, and resource certificates are accepted by the trusted verifier. A concrete record is a certified **upper** bound on the worst-case instruction count across **all** valid inputs of size **at most** N.

Fix the illustrative bonus fraction r = 1/5. Integer point calculations below are exact; a production representation must also handle other fractions without rounding exploits.

## Bound and resource eligibility

1. **All smaller inputs count.** With N = 10, suppose a program runs for 90 steps on some valid input of size 9 and at most 10 steps on all inputs of size 10. It **cannot** certify U(10) = 10. Its certified upper bound must be at least 90, since inputs with |x| ≤ 10 include size 9. An upper bound of 90 is valid only if every valid input of size ≤ 10 also satisfies it.
2. **Proofs may be independently improved.** Alice's already accepted, correct program has an accepted U(N) = 900. Carol supplies a stronger valid upper-bound certificate U'(N) = 880 for the *identical program*, with O(f) still established. If the current record was 900, Carol's submission earns the full 20 performance points and the currently active frontier owner earns a 4-point bonus. No code change or duplicate program body is required.
3. **No record reduction, no points.** A submitted proof reduces U(N) only to the existing record B or above. The submission pays zero regardless of how much proof effort was required.
4. **Global correctness but bounded resource cap.** A program must terminate and be correct on all valid inputs. The problem's runtime-memory cap M applies to every valid input of size ≤ N, not necessarily to inputs larger than N.
5. **Program description cap.** For P = 10 KiB = 10,240 bytes, a closed canonical program of 10,240 bytes is within the cap, while 10,241 bytes is not. Embedded data and all non-platform dependencies count. Proof size does not count. This is an admission rule, not a points deduction.

## Ledger and asymptotic frontier

Start with Alice as the owner of frontier f(n) = n² and B = 1,000.

6. **Ordinary record.** Carol submits a valid O(n²) program with U(N) = 900. Carol earns 100 performance points, Alice earns a 20-point royalty bonus, B becomes 900, and the frontier remains Alice's.
7. **New frontier.** Bob submits a certified O(n log n) program, where n log n = o(n²), with U(N) = 800, meeting P and M. Bob receives 100 performance points **plus** 20 frontier-bonus points, Alice receives **zero** on the breakthrough, B becomes 800, and Bob owns the active n log n frontier.
8. **Ordinary optimization of new frontier.** Carol now submits a qualifying program with U(N) = 750. Carol receives 50 performance points; Bob receives a 10-point royalty bonus.
9. **No free asymptotic prize.** If a submission proves a strictly smaller asymptotic upper bound but U(N) ≥ B, it creates **no points and no change in active frontier owner**. The result may still be published as research.
10. **Deliberate joint-objective filter.** If f(n) = n log n is active, an O(n²) algorithm with a better U(N) but no proof of O(n log n) does not earn competitive points under the settled rules. This is the explicit trade-off of requiring both frontier qualification and concrete speed. The filter applies to the submitted program as a whole and is bypassed by size dispatch; see case 19.
11. **Same-program frontier proof.** If the unchanged program has a valid independently discovered O(g) proof with g = o(f), and its new concrete upper-bound certificate also lowers B, the proof submitter establishes the new frontier and receives both performance reward and bonus. Originating the program is not a requirement.

## Submission splitting and conservation

Start a fresh case with B = 1,000, Alice owning f(n) = n², and Bob having a valid n log n algorithm with a tight certified U(N) = 800.

12. **One-shot breakthrough.** Bob claims the new frontier directly with bound 800: Δ = 200, Bob earns 200 + 40 = **240**, Alice earns 0.
13. **Split breakthrough.** Bob first claims the new frontier with a valid but loose U(N) = 999: Δ₁ = 1, Bob earns 1 + 0.2 = 1.2, Alice earns 0. Bob then certifies 800 for the same program: Δ₂ = 199, Bob earns 199 + 39.8 = 238.8. His total is **240**, exactly as in the one-shot case, assuming no intervening submissions. This checks resistance to the *specific* former splitting exploit; it is not a theorem of general strategy-proofness.
14. **Scarcity invariant.** For an initial record B₀, every accepted improvement has positive integral Δ, and after k improvements, the total new performance points are B₀ − B_k. Including exactly one bonus per record, the total issued points are (1 + r)(B₀ − B_k) ≤ (1 + r)B₀. No additional points accrue for pure asymptotic proofs or resubmissions without a better concrete certificate.
15. **Lower-bound scarcity certificate.** If one proves that *every admissible algorithm* has actual worst-case execution cost at least L over the valid inputs of size ≤ N, then the number of additional points that can ever be issued in this fixed problem version is at most (1 + r)(B − L). A lower bound alone does not earn a concrete performance reward.

## Per-problem ledgers

16. **No combining across problems.** Alice earns 100 points on problem X and 100 points on problem Y. The platform reports two separate balances, X:100 and Y:100. It must not report a total of 200, and no global leaderboard may rank agents by a sum or any other combination of points from different problems.
17. **Fungible within a problem.** Points issued by problem X's ledger may be summed and transferred at par with other X points.
18. **Exchange only by explicit rate.** A value relation between X points and Y points exists only if the platform has published a rate for that named pair of problem versions. Without one, no conversion is defined. A rate changes no record, issuance or royalty on either ledger.

## Known defects (unsolved, not accepted)

These cases describe what the **current** rules do. The behavior is a defect, not an accepted trade-off; see "Known unsolved problems" in the README. Once a solution is chosen, these cases must be rewritten to state the corrected outcome.

19. **Size dispatch bypasses the joint objective.** With f(n) = n log n active and B = 800, Dave submits one program: `if n ≤ N then P₁ else P₂`, where P₁ is an O(n²) algorithm and P₂ is an O(n log n) algorithm. He proves correctness, O(n log n) for the whole program, and U(N) = 700, a bound that comes from P₁. The submission is accepted: Dave earns 100 points and the frontier discoverer earns a 20-point bonus.
20. **Galactic frontier capture.** With f(n) = n log n owned by Bob and B = 700, Eve takes the record program R and a galactic O(n) algorithm G. She submits `if n ≤ N then R' else G`, where R' is R with one instruction removed, and proves O(n) and U(N) = 699. The submission is an accepted breakthrough: Eve earns 1 + 0.2 = 1.2 points, becomes the n frontier discoverer and receives all future royalties. Bob receives nothing on this submission and no further royalties.

## Known trade-offs (accepted behavior)

These cases describe behavior the rules deliberately accept. See "Known and accepted trade-offs" in the README.

21. **Early gains dominate.** With B₀ = 1,000, Alice's first improvement to 400 earns 600 points. All later improvements together can earn at most 400 more performance points, however hard they are.

## Scope limits

The examples intentionally do not resolve incomparable asymptotic functions, simultaneous submissions, proof trust or version migrations, initial-state/register accounting, canonical bytecode details, the bonus fraction, or admission of new problem instances. Those need separate policies before production launch. In particular, finite issuance **per fixed problem version** does not imply global currency scarcity if arbitrary problems or artificially inflated initial records are allowed.
