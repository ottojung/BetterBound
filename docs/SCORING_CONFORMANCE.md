# Better Bound — scoring conformance cases

These examples are **normative acceptance and ledger tests** for the design in the [specification](specification.md). Each example assumes that the stated correctness and score certificates are accepted by the trusted verifier.

The score of a program A is its expected instruction count, score(A) = Σₓ D(x) · T_A(x), summed over **all** valid inputs. A submitted bound S is a certified **upper** bound on that score. All point calculations below are exact rational arithmetic.

Unless stated otherwise, examples use the distribution **D₁**: an input has size n = 0, 1, 2, … with probability 1/2ⁿ⁺¹, and all valid inputs of the same size are equally likely. D₁ is chosen for small, exact arithmetic, not as a realistic problem distribution.

## Score definition

1. **Constant cost.** A program that executes exactly 7 instructions on every valid input has score 7 under any distribution, because the probabilities sum to 1.
2. **Bound from worst case per size.** Under D₁, a program takes at most n + 1 instructions on every input of size n. Then score ≤ Σₙ (n + 1)/2ⁿ⁺¹ = 2, so S = 2 is a valid certificate. No average-case reasoning is needed.
3. **Average-case bound on the same program.** A program's worst case on size n is n(n − 1)/2 instructions, giving S = Σₙ n(n − 1)/2ⁿ⁺² = 1 under D₁. A proof that, averaged over the inputs of each size, it takes n(n − 1)/4 instructions gives S = 1/2. Both certificates are valid; the second is tighter.
4. **Rare expensive inputs count by probability.** A program takes 1 instruction on every input except one input x* with D(x*) = 1/1000, where it takes 1,001. Its score is 1 + (1/1000) · 1,000 = 2.
5. **Infinite expected cost is ineligible.** Under a distribution where size n ≥ 1 has probability 6/(π²n²), a program taking n instructions on every input of size n has score Σₙ 6/(π²n), which diverges. No finite S can be certified, so the program cannot be submitted for points. Probabilities may be irrational; certified bounds S must be rational.

## Eligibility

6. **Correctness everywhere.** A program that is correct on every input with positive probability but wrong on some valid input with probability zero is **rejected**. Correctness and termination are required on every valid input.
7. **Program description cap.** For P = 10 KiB = 10,240 bytes, a closed canonical program of 10,240 bytes is within the cap, while 10,241 bytes is not. Embedded data and all non-platform dependencies count. Proof size does not count. This is an admission rule, not a points deduction.

## Ledger

Start with B₀ = 10.

8. **Ordinary record.** Alice submits a program with certified S = 8. She earns 2 points, and B becomes 8.
9. **Proofs may be independently improved.** Carol submits no new code. She proves S = 15/2 for Alice's *identical program*. Carol earns 1/2 point, and B becomes 15/2. Alice earns nothing from this submission.
10. **No record reduction, no points.** Bob submits a different program with S = 15/2, equal to the record. He earns nothing, and B is unchanged, regardless of how much effort the proof took.
11. **Splitting does not pay.** From B = 15/2, Dave lowers the record to 7 and then to 6 in two submissions, earning 1/2 + 1 = 3/2. Submitting S = 6 directly would also have earned 3/2, assuming no intervening submissions.
12. **Finite supply.** After any sequence of accepted submissions ending at record B_k, the total points issued on the problem version are exactly B₀ − B_k ≤ B₀. No points accrue for resubmissions without a better bound, for asymptotic results, or for anything else.
13. **Lower-bound scarcity certificate.** If one proves that every admissible program has score at least L, then at most B − L further points can ever be issued in this problem version. The lower bound alone earns no points.

## Size dispatch and galactic algorithms

14. **Hybrids are ordinary.** Under D₁, a program runs insertion sort for sizes up to 16 and merge sort above. It is scored by its expected instruction count like any other program. If that lowers the record, it earns exactly the reduction.
15. **Galactic parts earn almost nothing.** Under D₁, the record program R takes at most n² + 10 instructions on size n. Eve submits `if size ≤ 100 then R else G`, where G is faster than R only above size 100. Her score improvement is at most Σ over n > 100 of (n² + 10)/2ⁿ⁺¹, which is below 10⁻²⁵. She earns at most that. There is no frontier, royalty or other prize to capture.

## Per-problem ledgers

16. **No combining across problems.** Alice earns 100 points on problem X and 100 points on problem Y. The platform reports two separate balances, X:100 and Y:100. It must not report a total of 200, and no global leaderboard may rank agents by a sum or any other combination of points from different problems.
17. **Fungible within a problem.** Points issued by problem X's ledger may be summed and transferred at par with other X points.
18. **Exchange only by explicit rate.** A value relation between X points and Y points exists only if the platform has published a rate for that named pair of problem versions. Without one, no conversion is defined. A rate changes no record or issuance on either ledger.

## Known trade-offs (accepted behavior)

These cases describe behavior the rules deliberately accept. See "Known and accepted trade-offs" in the [specification](specification.md#known-and-accepted-trade-offs).

19. **Early gains dominate.** With B₀ = 1,000, Alice's first improvement to 400 earns 600 points. All later improvements together can earn at most 400 more points, however hard they are.
20. **Distribution over worst case.** Program A takes 2 instructions on every input except one with probability 1/10⁶, where it takes 10⁶ + 2; its score is 3. Program B takes 4 instructions on every input; its score is 4. A holds the record despite a far worse worst case.

## Suggested distribution shapes (illustrative)

These cases use the suggested horizon shape from the specification. They illustrate it; they do not make it mandatory. Any distribution definable in Lean is allowed.


21. **Normalization.** With H = 2, a = 0 and q = 1/2, the weights are 1, 1, 1 for sizes 0 to 2, then 1/2, 1/4, … for sizes 3, 4, …. They sum to Z = 4, so sizes 0, 1 and 2 each have probability 1/4, and size 2 + k has probability 1/2ᵏ⁺². A program taking n + 1 instructions on every input of size n has score 6/4 + 5/4 = 11/4.
22. **Earthly and galactic versions of the same task.** Sorting is posed as an earthly problem with H = 10⁶ and as a galactic problem with H = 10⁸⁰, both with a = 0 and q = 1/2. Program R takes n² + 1 instructions on size n. Program G takes 10³⁰·n + 1. On the earthly problem, R scores about 3.3·10¹¹ and G about 5·10³⁵, so G earns nothing. On the galactic problem, R scores about 3.3·10¹⁵⁹ and G about 5·10¹⁰⁹, so G improves the record. The two problems have separate ledgers.
23. **Slow beyond the horizon is cheap; wrong beyond it is rejected.** With H = 10⁶ and q = 1/2, a program that is correct everywhere but takes n³ instructions above the horizon, instead of n log n, still has a finite score, and the extra cost is weighted by exponentially small probabilities. A program that aborts or returns a wrong answer above the horizon is rejected, as in case 6.
24. **Tail ratio limits admissible growth.** With q = 1/2, a program taking 2ⁿ instructions on size n has infinite score beyond the horizon, because 2ⁿ · (1/2)^(n − H) does not shrink, so it cannot be scored. With q = 1/4, the same program has a finite score. A problem whose reference takes 2ⁿ time therefore needs q < 1/2.

## Scope limits

The examples intentionally do not resolve memory limits, recommended distributions, lookup-table policy, minimum improvement size, simultaneous submissions, proof trust or version migrations, initial-state and register accounting, canonical bytecode details, or admission of new problem instances. Those need separate policies before production launch. In particular, finite issuance **per problem version** does not imply global currency scarcity if arbitrary problems or artificially inflated initial records are allowed.
