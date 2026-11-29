# Eighteen-runner research progress (2026-11-29)

Original research and manuscripts: Mohit Dutta (@tapandutta46779-bit). This archive builds on his previously supplied eighteen-runner manuscript. ChatGPT (GPT-6.2) assisted in this subsequent collaboration with Lean formalization, computational verification, and additional mathematical reductions and extensions. This disclosure concerns the work in this archive, not the preparation of the earlier manuscripts. This is a research archive, not a completed proof or a competition submission. No claim of priority or independent novelty is made. The Lonely Runner Conjecture for 18 total runners (17 moving relative speeds) remains open in this work.

## Verification record

The user's local Lean 4.33.1 / pinned Mathlib environment displayed exit code 0 and no sorryAx in the relevant axiom audits for the following:
- General waiting-time theorem: for r >= 2 positive real speeds, every open interval of length at least the sum of reciprocal speeds contains a time at distance strictly greater than 1/(2r) from the integers for every speed.
- Attack 1: modular speed-ratio, asymmetric interval, prime-19 singleton lifting, arithmetic shape/flag budget and conditional prime-product contradiction.
- Attack 2: modular shift counting and covering-budget theorem, the nine-divisible-speed case, exact grid obstruction, and conditional shape-product bridge.
- Attack 3: standalone arithmetic certificates, modular covering obstruction, geometric cap numerical certificates and conditional product budgets.

The full corrected interval and combined Attack 1/2 files remain on the user's Mac. The two extension files in this archive reconstruct the corrections from the chat; they depend on that interval file and were not recompiled independently after upload. Attack 3 is the standalone source from the chat.

## Post-Attack-3 work

The uniform consecutive-orbit candidate treats q >= 430, gcd(q,18)=1, with speed residues congruent (up to a unit, signs and relabeling) to 1,...,17 modulo q and appropriate primitiveness. The exact Python mixed-lift computation and its original log are archived here. The later independent numerical check passed 192 binary windows, 564 ternary windows, 281459 coverage search nodes, 15 dimension budgets and an obstruction example. The corresponding large Lean certificate run was stopped because the Mac was low on storage and experiencing performance problems; it has not been Lean-verified. See PostAttack3-notes.md.

The complete post-Attack-3 ZIP and the original manuscript PDF have not been uploaded by this connector. They are separate artifacts held by the user. The original manuscript reports replacement families and bounded-speed computations; these are not claimed to be Lean-certified.

## Remaining mathematical gaps

1. Justify the geometric upper bound in the required setting (or use the smaller-dimension minimal-counterexample reduction with all necessary hypotheses).
2. Prove enough full prime-divisibility gates or find an alternative contradiction. The uniform orbit calculation treats one residue family, not an entire gate.
3. Prove the unrestricted 18-runner theorem. It is not established by any of these files.

The work uses the lattice flag and modular lifting framework of J. Allikvere (arXiv:2609.02604) and related public research at munimtechnologies/lonely-runner-16. See individual sources for scope and assumptions.

No points or official Left to Solve acceptance are claimed. This branch is separate from main and no upstream pull request has been submitted.
