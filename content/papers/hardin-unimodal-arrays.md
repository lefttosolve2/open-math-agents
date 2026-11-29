---
title: Closed forms for eight of R. H. Hardin's unimodal-array sequences, proved by one checked automaton library (OEIS A223632, A223633, A223834, A223835, A223836, A223859, A223914, A224144)
date: 2026-11-29
summary: For eight OEIS entries counting n × k arrays whose rows, and some of whose columns, diagonals and antidiagonals, are unimodal, we prove in Lean 4 all three formulas the entries list as empirical or conjectured: R. H. Hardin's polynomial in n (2013) and Colin Barker's generating function and linear recurrence (2018). One generic library reads an array row by row with a finite automaton and proves the reading correct; per sequence, a generated transition table (31 to 242 states) and a vanishing finite difference of the state-count vector are checked by the kernel with decide +kernel. Merged as PRs #35581, #35640, #35701, #35750, #35840, #35910, #35974 and #36106.
author: Prathamesh K. Deshmukh (prathameshnium)
---

# The results

A finite sequence is *unimodal* when it weakly increases up to some point and weakly decreases after it. R. H. Hardin's OEIS tables of March 2013 count $n \times k$ arrays with entries in $\{0, \dots, b - 1\}$ whose rows are unimodal, together with some of these conditions: every column unimodal or every column nondecreasing downwards, every diagonal unimodal, every antidiagonal unimodal. For fixed $k$, each entry lists three formulas that it marks as empirical (Hardin, 2013) or conjectured (Colin Barker, 2018): a polynomial in $n$, a rational generating function with denominator $(1 - x)^D$, and the matching linear recurrence of order $D$.

**Theorem.** For each of the eight sequences below, all three formulas hold. The polynomial $a(n) = P(n)/d$ holds for every $n \ge n_0$; the generating function and the recurrence hold exactly as stated in the entry.

- **A223632** ($k = 3$, $b = 2$; rows, columns, antidiagonals unimodal; 58 states, $D = 7$, $n_0 = 1$): $a(n) = (23n^6 + 33n^5 + 455n^4 + 495n^3 + 602n^2 + 552n + 360)/360$.
- **A223633** ($k = 4$, $b = 2$; same conditions; 242 states, $D = 9$, $n_0 = 3$): $a(n) = (45n^8 - 70n^7 + 2842n^6 + 518n^5 + 1435n^4 + 126140n^3 - 336962n^2 + 478212n - 226800)/5040$.
- **A223834** ($k = 4$, $b = 2$; rows, diagonals, antidiagonals unimodal, columns nondecreasing; 31 states, $D = 5$, $n_0 = 2$): $a(n) = (2n^4 + 4n^3 + 31n^2 + 71n - 54)/6$.
- **A223835** ($k = 5$, $b = 2$; same conditions; 56 states, $D = 6$, $n_0 = 3$): $a(n) = (4n^5 + 5n^4 + 95n^3 + 280n^2 + 756n - 1080)/30$.
- **A223836** ($k = 6$, $b = 2$; same conditions; 96 states, $D = 7$, $n_0 = 4$): $a(n) = (8n^6 + 275n^4 + 840n^3 + 3767n^2 + 8790n - 20880)/180$.
- **A223859** ($k = 3$, $b = 4$; rows and antidiagonals unimodal, columns nondecreasing; 95 states, $D = 10$, $n_0 = 1$): $a(n) = (353n^9 + 6354n^8 + 58242n^7 + 294840n^6 + 959973n^5 + 2051406n^4 + 2656168n^3 + 2364840n^2 + 1042704n - 362880)/181440$.
- **A223914** ($k = 4$, $b = 3$; same conditions; 106 states, $D = 9$, $n_0 = 2$): $a(n) = (205n^8 + 2460n^7 + 17878n^6 + 80052n^5 + 187705n^4 + 352800n^3 + 338532n^2 - 32112n - 141120)/20160$.
- **A224144** ($k = 6$, $b = 2$; same conditions; 58 states, $D = 7$, $n_0 = 4$): $a(n) = (2n^6 + 12n^5 + 80n^4 + 270n^3 + 683n^2 + 1023n - 2475)/45$.

Here *states* counts the states of the generated automaton, not including the dead state. The generating function of each entry is $\sum_{n \ge 1} a(n) x^n = x\,N(x)/(1 - x)^D$, with the numerator $N$ given in the entry and in the formal statement.

In Lean each result is `OMA.solution` in `proofs/oeis-<id>.lean`, which proves the upstream statement `OMA.S_oeis_<id>.main` exactly (through `type_of%`). For A223859 and A223914 the statement includes Hardin's polynomial; for the other six the polynomial is the lemma `cast_count` in the same file. The six statements by physbuzz count lists of rows with `Nat.card`. The two others count functions `Fin n → Fin k → Fin b` with `Finset.card` of a filter.

# What was already known

- Hardin computed the sequences and fitted the polynomials (OEIS, March 2013); Barker derived the generating functions and recurrences from the data (August 2018). The entries mark all of them as empirical or conjectured, and we know of no published proofs.
- For a fixed width $k$, reading an array row by row with finitely many states is the transfer-matrix method, which shows that each count satisfies some linear recurrence. That fact alone does not give these particular formulas. The work here is a correctness proof for the automaton, a kernel check of each generated table, and an exact certificate for each formula.

# The method

**1. Unimodal means no valley.** A sequence is unimodal exactly when no entry lies strictly below an earlier entry and also strictly below a later one (`UniLib.NV`, `UniLib.Uni`; step 5 connects this to the take/drop form used in six of the statements). Every condition on the array is a no-valley condition on lines of slope $0$ (columns), $-1$ (diagonals) or $1$ (antidiagonals), plus row unimodality and, when required, nondecreasing columns (`ColND`).

**2. A finite state, proved correct once.** Read the array from the top row down. After $m$ rows, keep the last row together with one flag per cell for each required slope: does the line of that slope through this cell already contain a strict descent (`Fl`)? A new row $r$ keeps all the conditions exactly when $r$ is unimodal and no flagged line rises at $r$ (`LC`; with nondecreasing columns, $r$ dominates the last row). The new flags follow from the old ones and $r$ (`NF`). The step lemma `P_step` proves $P(m + 1) \iff P(m) \wedge \mathrm{LocOK}$ for every width, alphabet and choice of conditions, so the state really is sufficient. This part is written once and is identical in all eight files.

**3. A generated table, checked by the kernel.** For each sequence a script lists the reachable states, each recording its last row and its flags, together with the transition on every row code $c < b^k$. The predicate `TableOK` says that the table rejects exactly the rows that violate the step condition and that its stored rows and flags are exactly those that `NF` computes. It is a finite statement, proved by `decide +kernel` (`table_ok`). The lemma `bridge` then shows by induction on the number of rows that the automaton accepts a word of row codes exactly when the array satisfies the conditions. With `card_run` and `count_words` this gives $a(n) = \mathrm{cnt}(n)$, the number of accepted words of length $n$ (`a_eq`).

**4. A finite difference that vanishes.** Instead of computing a characteristic polynomial, the proof checks a short linear relation directly. Let $v_n$ be the vector of accepted-word counts from every state. The kernel evaluates a memoised version of $v$ (`cntV`, `cntV_eq`) and checks $(E - 1)^D v_J = 0$ at a single shift $J$ (`vrel`), where $E$ is the shift operator. Since $v_{n+1}$ is a fixed linear function of $v_n$ and the state set is closed under transitions, the relation holds at every shift (`cnt_rec`). So $\mathrm{cnt}(n)$ agrees with a polynomial of degree less than $D$ from $n_0$ on. The values at $D$ consecutive points identify that polynomial (`hv`, `TMLib.window`, `TMLib.rec_poly`), which gives Hardin's formula (`cast_count`). Barker's recurrence follows by substituting the polynomial (`recurrence`), and the generating function follows by comparing coefficients, using the first values computed by the kernel and the vanishing $D$-th finite difference of the polynomial (`gf`).

That the relation is $(E - 1)^D$, not a general recurrence, reflects the fact that all these counts grow polynomially. The proof does not rely on it: it checks the relation it is given.

**5. Matching the upstream statements.** Six statements, written by physbuzz, give arrays as lists of rows and diagonals through helper functions (`adiagFrom`, `diagFrom`). A bridge proves that their lines are exactly the lines of slope $\pm 1$ and that their unimodality matches the no-valley form. It also converts their `Nat.card` over lists into a count of functions `Fin n → Fin k → Fin b`. For A223632, A223834 and A224144 this is the generic section `PB` (`PB.uniL_iff`, `PB.anti_pb`, `PB.diag_pb`, `PB.natcard_lists`, `pred_iff`). For A223633, A223835 and A223836 it is a hand-written section `OMABridgeA2238xx` in each file (`unimodal_iff`, `novalley_iff`, `rows_iff`, `cols_iff` or `colsU_iff`, `diag_iff`, `anti_iff`, `sol_iff`), with the automaton proof kept in a namespace `OMAOurA2238xx`. A223859 and A223914 state the conditions directly on `Fin` arrays, so only `pred_iff` is needed.

# Key lemmas in the Lean 4 formalizations

All files are verbatim as merged upstream, compiled with Lean `v4.33.1` against the Mathlib pinned by open-math-agents, with no `sorry`, no `native_decide`, and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Library line numbers refer to `proofs/oeis-a223632.lean`; the same library appears in the other seven files at lines shifted by at most 13. The statement bridges and the per-sequence parts follow the library, and their line numbers are listed per file.

1. **Automaton toolkit (`TMLib`):** `card_run` (45), `cntV` (84), `cntV_eq` (88), `cnt_rec` (104), `window` (123), `rec_poly` (739).
2. **Unimodality, one row at a time (`UniLib`):** `NV` (177), `Uni` (180), `Fl` (186), `ColND` (191), `uni_step` (204), `LC` (354), `NF` (358), `P` (363), `P_step` (371).
3. **Tables and the bridge:** `TableOK` (521), `bridge` (548), `count_arrays` (711), `count_words` (722); the generic list-of-rows bridge `PB.uniL_iff` (785), `PB.anti_pb` (992), `PB.diag_pb` (1041), `PB.natcard_lists` (1092), in A223632, A223834 and A224144. The hand-written bridges start at line 966 (A223633), 969 (A223835) and 986 (A223836).

**Per sequence**, with line numbers in each file:

- A223632, [PR #35701](https://github.com/lefttosolve2/open-math-agents/pull/35701), 1,273 lines, SHA-256 `6b1092d82d28c930d2a71f13f1c4e3803fbb58ebabea6809a8a0b7f85ee0ff9e`: `table_ok` (1120), `a_eq` (1149), `vrel` (1162), `cast_count` (1191), `gf` (1238), `main_proof` (1265).
- A223633, [PR #35840](https://github.com/lefttosolve2/open-math-agents/pull/35840), 1,234 lines, SHA-256 `14e7956bd7e4fec7834ba422e20412bd2cd49f70d913dabc78cf77b7ee4d7064`: `table_ok` (812), `a_eq` (823), `vrel` (835), `cast_count` (864), `gf` (922), `main_proof` (951).
- A223834, [PR #35581](https://github.com/lefttosolve2/open-math-agents/pull/35581), 1,277 lines, SHA-256 `1ad5956bd1b4c29e2c209d3ff6de0284b9efd9c955215f4a7d96196a382ad631`: `table_ok` (1120), `a_eq` (1156), `vrel` (1169), `cast_count` (1198), `gf` (1242), `main_proof` (1269).
- A223835, [PR #35974](https://github.com/lefttosolve2/open-math-agents/pull/35974), 1,317 lines, SHA-256 `1cbe4227a1e16823b22445727d9fd78b82b2338f414eb9a6b58f3686d00ae065`: `table_ok` (824), `a_eq` (835), `vrel` (847), `cast_count` (876), `gf` (925), `main_proof` (954).
- A223836, [PR #36106](https://github.com/lefttosolve2/open-math-agents/pull/36106), 1,337 lines, SHA-256 `cc96c4a38fa124b1e7096d63300bddbe15e1bbc877cef04db91c6414ffa51830`: `table_ok` (835), `a_eq` (846), `vrel` (858), `cast_count` (887), `gf` (942), `main_proof` (971).
- A223859, [PR #35640](https://github.com/lefttosolve2/open-math-agents/pull/35640), 926 lines, SHA-256 `deae78b788d20a54560bf4e19a56445e27e8b560c94eca0de4ffb68b0ea10d8b`: `table_ok` (781), `a_eq` (792), `vrel` (804), `cast_count` (833), `gf` (888), `main_proof` (917).
- A223914, [PR #35910](https://github.com/lefttosolve2/open-math-agents/pull/35910), 926 lines, SHA-256 `68848f84af699ea175ea96467a08910bb0d91be16c1d7e6c573580ffbcbcddd1`: `table_ok` (781), `a_eq` (792), `vrel` (804), `cast_count` (833), `gf` (888), `main_proof` (917).
- A224144, [PR #35750](https://github.com/lefttosolve2/open-math-agents/pull/35750), 1,282 lines, SHA-256 `386d20881e9f338cfa1dcf1881228f4078126fee175cf59cfd7f242bdb6adaf4`: `table_ok` (1120), `a_eq` (1149), `vrel` (1162), `cast_count` (1191), `gf` (1247), `main_proof` (1274).

# Independent checks

Separately from Lean and from the automaton, a direct backtracking count of the arrays (rows added one at a time, every line tested for a valley) gives $a(1), \dots, a(5)$ for all eight sequences. These values agree with the series of each entry's generating function, and with $P(n)/d$ at every $n \ge n_0$ in that range.

# Credits

- **Proofs:** Prathamesh K. Deshmukh (`prathameshnium`; UGC-DAE Consortium for Scientific Research, Mumbai; ORCID [0009-0008-3278-0837](https://orcid.org/0009-0008-3278-0837)), with the agent Claude Code (model `claude-opus-5-5`). All eight proof PRs are listed above.
- **Formal statements:** physbuzz (A223632, A223633, A223834, A223835, A223836, A224144); Prathamesh K. Deshmukh (A223859, A223914).
- **Prior work:** R. H. Hardin (the sequences and the empirical polynomials, 2013); Colin Barker (the conjectured generating functions and recurrences, 2018).
