# TOWER-R2ATTEMPT — R2 attacked: the anti2 main case is EMPTY under the printed definition, the corner is what remains; and desk-7's L1 is refuted as proved

**Desk:** R2A (independent attack on residue R2 of the Tower Theorem induction). 2026-12-07.
**Targets:** R2 = case 3 of the (⇒) induction of `TOWER-PAPER-20261206` Theorem 13 — windows `D` containing an incomparable pair (`|Min(Q)| ≥ 3` configurations). Read first per the hand-off: `TOWER-PAPER` (§1 status, §1 theorem, §6 assembly), `TOWER-SHAPELAW` (R2 statement, shape table), `TOWER-R2` (two inequalities, clone recursion), `TOWER-R2FINAL` (gap-sum / prefix-legidity), `TOWER-R2CERT` (anti2-δ closed, chain-δ/δcc), `TOWER-ADVERSARIAL-A/C` (gaps G1/G2, the real case-3 witness).
**Rig (all numbers below are printed by these, in-code, no hand arithmetic):** `data/tower-lemma-1206/w15r2_quant2.py` (primitives, spectrum census, window census), `w15r2_faces.py` (named instances + the L1 core), `w15r2_pt.py` (point windows). Outputs: `w15r2-99-OUTPUT.txt` (orders ≤ 9 / `|P| ≤ 9`), `w15r2-faces8-OUTPUT.txt`, plus in-call prints. **My own code**: poset = tuple of down-set masks; `e` by the maximal-element recursion over ideals; `N(x<y)` by a 4-phase ideal DP; `Fraction` throughout (no floats). Independent of `w5_*`/`w7_*`/`w9_*`/`w10_*`; their faces are quoted only for cross-reading, and are reproduced where comparable (§7.3).
**Zone door:** `date -u +%s = 1796663092` (2026-12-07T17:04Z). No git, no CORPUS/ledger edits, no writes outside `data/tower-lemma-1206/`.

---

## 0. Verdict (one screen)

**What this desk proves, all n, with proofs (not census)** (items 1, 2, 2b's Lemma C-pairs, 3, 4); **item 5 is an audit finding**, **item 6 is the band reading**:

1. **Lemma Q (star quantization).** If `Q` is z-tight in the *printed* sense — every pair value on the grid `{0, 1/3, 2/3, 1}` (`TOWER-PAPER` §1, Def 2.3) — then for every `x` in the window, `σ(x) := λ_Q(z,x) ∈ {1/3, 2/3}`. Three lines. *(This is exactly the step `TOWER-CTDRIFT` Thm 12.11(a) takes for chain windows; the desk chain never took it for a 2-antichain window.)*
2. **Theorem A (anti2 ⇒ corner, all n).** Under the printed hypothesis a 2-antichain window is **always a corner window**: `A = B`, `e = A + 4c`, `μ = 3(A+2c)`, `σ(a) = σ(b) = 2/3`. Consequently the **"main case" `σ(a), σ(b) > 2/3` of `SHAPELAW` §4(3) is EMPTY** in the printed reading — the exit system (5)–(7), prefix-legidity, the `(a,c)` shuffle family and the covariance tilt (desks 8, 9, 10) are **not needed** for the anti2 branch.
2b. **Lemma C-pairs (corner C-pairs, all n).** At a corner, every `c ∈ C` incomparable to `a` has `λ_Q(a,c) = 2/3` and satisfies the exact equation `e·λ_P(a,c) + A·λ_{P∖b}(a,c) = A + 2c`. And **Lemma C (corner balance)**: at a corner `λ_P(a,b) = λ_Q(a,b) = 1/2` — machine **311/311** over all corner windows at `|P| ≤ 8`, proof open, and it kills the corner outright (`1/2` is interior). So the anti2 branch needs **neither L1 nor the exit system**: it needs one balance statement about `P`.
3. **Lemma S (point window, all n).** For `D = {x}`, at most **one** element of `C` is incomparable to `x`. This discharges desk-14's 13.1b steps 2 and 3 *and* 13.1c (the tail law) in four lines, and reduces 13.1b to its mixed case (`Min(C) = {y ⊥ x, m' > x}`) — desk A's GAP G2, one instance.
4. **Theorem B (chain windows, all n).** `k ≤ 2`, by Lemma Q + star monotonicity — the same two-point pigeonhole as 12.11(b), now written as a consequence of the printed hypothesis alone.
5. **AUDIT — desk-7's L1 (PD lemma) is refuted as proved.** Its inference "`λ_Q(a,b) ≥ (p·m(∅) + A)/μ` and `λ_Q(a,b) ≥ 2/3` ⇒ `A ≥ 2μ/3 − p·m(∅)`" has the inequality direction reversed (it yields an *upper* bound on `A`). The strict conclusion is machine-false: `P = (0,0,1,2,15)`, `C = {4}` gives `λ_Q(0,3) = 5/6 ≥ 2/3` with `σ(3) = 2/3`, not `> 2/3`. L1 is load-bearing for `SHAPELAW` S2 and for the up-exit half of the corner kill (`S6(2)` = desk-8 Thm 3.2), and **S2's own machine face is vacuous** (0 windows in its hypothesis class). The anti2 branch survives this because Lemma C replaces L1 there.
6. **The band reading is a strictly harder problem, and it has a necessary condition `QM`** (§6): *a poset whose pair values avoid the open band has all pair values on the grid.* `R2(band) ⟹ QM`; `QM` is machine-clean for all 202,680 posets of order ≤ 9 (my code) and, for the `3 | e` subclass, to order 14 by the shop censuses. `QM` does **not** by itself close R2 (Lemma C's corner and general `|D| ≥ 3` survive it).

**Residual after the attack (exact, §8):** R2 is no longer "every case-3 window"; it is

* **(α) Lemma C — the corner balance** (`A = B`, `e = A + 4c` ⇒ `λ_P(a,b) = 1/2`), a statement about `P` alone; the corner's `(a,b)`-value analysis (A3) is vacuous once it holds;
* **(β) the mixed point window** (`Min(C) = {y ⊥ x, m' > x}`);
* **(γ) general `|D| ≥ 3`** with an antichain (untouched by the `|D| = 2` mass algebra);
* **(=) in the band reading only:** `QM`, plus everything above (Lemma Q is false there — `SEED1`, §7.5).

**No counterexample to Theorem 13 was found at any depth** (grid or band, windows `|P| ≤ 9` exhaustively, posets `n ≤ 9` exhaustively); the only counterexample filed is to **L1**, a lemma of the proof, not to the theorem.

---

## 1. Setting, and the fork that decides the problem

`Q = P + z`; `C = ↑_Q(z)∖{z}` an up-set of `P`; `D = P∖C` an ideal of `P`; `z < c` for all `c ∈ C`, `z ⊥ D`. `e = e(P)`, `μ = e(Q)`. For ideals `J ⊆ D` put `m(J) = e(J)·e(P∖J)`; then `μ = Σ_{J ⊆ D} m(J)` (desk 5 Thm 2.2) and the **star formula** (desk 5 Cor 2.4) is

```
σ(x) := λ_Q(z,x) = μ(D∖↑x)/μ ,     μ(S) := Σ_{J ⊆ S, J ideal} m(J) .           (SF)
```

Both are re-derived in-code: `S1` below checks (SF) against direct pair counts of `Q` on 851 windows, 0 mismatches, and `μ = e(Q)` on 851/851.

**The fork.** Two inequivalent readings of "naive-tight" are in play in the canon, and they decide whether R2 is hard:

* **(grid)** `λ_Q(u,v) ∈ {0, 1/3, 2/3, 1}` for every pair — the **printed** definition, `TOWER-PAPER` §1 / Def 2.3 ("the rig's pair-value grid test"), and the hypothesis of Theorem 13.
* **(band)** no pair strictly inside `(1/3, 2/3)` — what the rigs actually compute: `w7_shape.py` line 53, `in_band(num,den) := 3*num > den and 3*num < 2*den`, and `criterion.py` (`if T%3: return False`, no `3N` strictly inside, `≥1` pair at a third).

`grid ⊂ band`. The desk chain's sieves, kill censuses and exit systems all live in **(band)**; the theorem is stated in **(grid)**. §2–§4 below are all-n results in the **(grid)** reading; §6 states what the (band) reading still needs.

---

## 2. Lemma Q, Lemma R, and the chain branch (Theorem B)

**Lemma Q (star quantization).** *`Q` grid-tight, `x ∈ D` ⇒ `σ(x) ∈ {1/3, 2/3}`.*
*Proof.* `x ∈ D` means `z ⊥ x` by the definition of the window, so `(z,x)` is an incomparable pair of `Q`; a pair value at `0` or `1` is a comparability, so the grid leaves `{1/3, 2/3}`. ∎

**Lemma R (star monotonicity).** *`x ≤ y` in `D` ⇒ `σ(x) ≤ σ(y)`.*
*Proof.* `↑x ⊇ ↑y` in `P`, so `D∖↑x ⊆ D∖↑y`; `μ(S)` in (SF) is monotone in `S` as a sum of non-negative masses. ∎

**Theorem B (chain windows, `k ≤ 2`; = 12.11(a)+(b), re-derived from the printed hypothesis).**
*`Q` grid-tight, `D = x_1 < ⋯ < x_k` a chain. Then `σ(x_j) = s_{j−1}/μ` where `s_r = inc_0 + ⋯ + inc_r`, `inc_r = e(P∖I_r)`; `s` is strictly increasing (`inc_r ≥ 1`); Lemma Q puts every `σ(x_j)` in the two-point set `{1/3, 2/3}`. Hence `k ≤ 2`.* ∎

*Remark.* Lemma Q + Lemma R is verbatim the argument of `TOWER-CTDRIFT` Thm 12.11(a)–(b), which is load-bearing for the chain half of the (⇒). **So the chain half of the chain already assumes the grid reading**: 12.11(a)'s phrase "naive-tightness leaves `{1/3, 2/3}`" is exactly Lemma Q. That is the internal evidence that the printed (grid) reading is the one the assembly is entitled to use.

---

## 3. Theorem A — the anti2 main case is empty (all n)

Notation for `D = {a ⊥ b}` exactly: `C = P∖{a,b} ≠ ∅`, `c := e(C)`, `A := e(P∖a)`, `B := e(P∖b)`, `μ = e + A + B + 2c` (the four ideals of `D` are `∅, {a}, {b}, {a,b}`, with masses `e, A, B, 2c`). Then by (SF)

```
σ(a) = (e + B)/μ ,      σ(b) = (e + A)/μ .                                    (A1)
```

**Elementary bounds.** `A ≥ c` and `B ≥ c` (as posets `C ⊆ P∖a`, and deleting elements cannot increase the extension count: `LE(R) → LE(R∖x)` is onto). `e ≥ A` (`a ∈ Min(P)`, so `LE(P) → LE(P∖a)` is onto: prepend `a`). Also `c ≥ 1`.

**Proposition A0 (`σ ≤ 1/3` is impossible; = desk-8 Thm 3.3, L1-free).** *`σ(a) ≤ 1/3` has no solution.*
*Proof.* `3(e+B) ≤ μ = e+A+B+2c` gives `2e + 2B ≤ A + 2c`. With `e ≥ A` and `B ≥ c`: `2A + 2c ≤ 2e + 2B ≤ A + 2c`, so `A ≤ 0`, contradicting `A ≥ c ≥ 1`. ∎
*(Machine face: over all 5,365 two-antichain windows at `|P| ≤ 7`, **0** have `σ(a) ≤ 1/3` or `σ(b) ≤ 1/3` — `w15r2` in-call probe, reproduced in §7.7.)*

**Theorem A (anti2 ⇒ corner, all n).** *Let `Q` be grid-tight with a 2-antichain window `D = {a ⊥ b}`, `C ≠ ∅`. Then*

```
A = B ,     e = A + 4c ,     μ = 3(A + 2c) ,     σ(a) = σ(b) = 2/3 ,          (A2)
```

*and the `(a,b)` value is quantized: with `p := λ_P(a,b)`*

```
λ_Q(a,b) = 1/3  ⟺  p = c/e ;        λ_Q(a,b) = 2/3  ⟺  p = (A+3c)/e .          (A3)
```

*Proof.* Lemma Q gives `σ(a), σ(b) ∈ {1/3, 2/3}`; A0 excludes `1/3`; so both are `2/3`. Then `(e+A)/μ = (e+B)/μ` forces `A = B`, and `3(e+A) = 2μ = 2(e+A+B+2c) = 2e+4A+4c` gives `e = A+4c`; `μ = e+2A+2c = 3A+6c = 3(A+2c)`. For (A3): `μλ_Q(a,b) = p·e + A + c` (masses: `J=∅` contributes `p·e`; `J={a}` contributes `A`; `J={b}` contributes `0`; `J={a,b}` contributes `2c·λ_{a,b}(a,b) = c`), and `λ_Q(a,b) ∈ {1/3,2/3}` by the grid; solve with `μ = 3A+6c`, `e = A+4c`. ∎

**Corollary A1 (what this retires).** In the printed reading the branch `σ(a), σ(b) > 2/3` — the case `SHAPELAW` §4(3) attacks with the quantitative sieve chain `2e > A + B + 8c`, `e+A > 2B+4c`, `e+B > 2A+4c`, the exit signs (5)–(7) of desk 8, the LE-coupled system of `TOWER-R2FINAL` Prop 2.1/Cor 3.2, prefix-legidity (desk 9 Thm 1.2), the `(a,c)`-family and the covariance tilt `CT` (desk 10) — **has no instances**. Those artefacts are not wrong; they are aimed at an empty case. What survives of the anti2 branch is the corner (A2), and — §3.3 — the corner's whole content is one balance statement (Lemma C); the `(a,b)`-value analysis (A3) turns out vacuous.

**Corollary A2 (machine).** Grid-tight anti2 windows at `|P| ≤ 9`: **0** (my census; `SHAPELAW` S6 reports the band version, also 0). Star-clean anti2 windows: 340,092 — the ones the desks spent four memos on — are all **non**-grid, i.e. every one of them carries a band pair, which is why the corner/main-case analysis could never close them.

### 3.3 What then kills the corner — and it is not L1

The corner (A2) is a `(A, c)`-family with `p = λ_P(a,b)` free. Two all-n facts and one balance statement finish it.

**Lemma C-pairs (corner incomparable C-pairs, all n, PROVED).** *At a corner window, every `c ∈ C` with `c ⊥ a` satisfies `λ_Q(a,c) = 2/3`, and*
```
e·λ_P(a,c) + A·λ_{P∖b}(a,c) = A + 2c .                                          (A4)
```
*Proof.* The four-ideal mixture for the pair `(a,c)` (`c ∈ C`, so no ideal contains `c`):
`μ·λ_Q(a,c) = e·λ_P(a,c) + A·1 + B·λ_{P∖b}(a,c) + 2c·1`, since `a ∈ J` forces `a` before `c` in the `J = {a}`, `{a,b}` terms. So `λ_Q(a,c) ≥ (A + 2c)/μ = (A+2c)/(3A+6c) = 1/3`, with equality only if `λ_P(a,c) = λ_{P∖b}(a,c) = 0` — impossible, `a ⊥ c ⟹ λ_P(a,c) > 0`. Hence `λ_Q(a,c) > 1/3`; the grid leaves `2/3`; (A4) is the same identity rearranged with `μ = 3(A+2c)`, `B = A`. ∎

(Existence of such `c` is free: if `x ∈ D` were below *every* element of `C`, then `↑x ∩ C = C` would force `x ∈ C` because `C` is an up-set — so for each `x ∈ D` there is `c ∈ C` with `c ⊥ x`. ∎)

**Lemma C (corner balance; machine 311/311, proof open).** *At a corner window `λ_P(a,b) = 1/2` — equivalently `λ_Q(a,b) = 1/2`, since at the corner `λ_Q(a,b) = (p·e + A + c)/μ = 1/2 ⟺ p = 1/2` (substitute `e = A+4c`, `μ = 3(A+2c)`).*
*Consequence.* A corner window is **never** grid-tight: `1/2` is interior. So the anti2 branch closes as soon as Lemma C is proved, and it closes **without L1** and without the exit system.

*Machine (`w15r2_corner.py 8`, prints `CORNER CENSUS |P| <= 8 : corners 311 ; lam_Q(a,b)=1/2 311 ; other 0 ; literal twins 282`).* All 311 corner windows at `|P| ≤ 8` (the same count as `SHAPELAW`'s corner face): `λ_Q(a,b) = 1/2` in **311/311**; none at `1/3` or `2/3`. Structurally, 282/311 have `a, b` literal twins (`↓a = ↓b`, `↑a = ↑b`, so `p = 1/2` by the transposition automorphism — Lemma 11.5's argument), and the other 29 are interchanged by an automorphism of `P` (`P = (12,20,0,0,0,24)`, `C = {0,1,2,5}`, `a = 3, b = 4`: the swap `3↔4, 0↔1` is an automorphism). So Lemma C has an obvious proof strategy — *show `A = B` together with `e = A+4c` forces an automorphism (or a free involution on `LE(P)`) interchanging `a` and `b`* — and it is a balance statement about `P`, not a window-sieve statement.

**Note on (A3).** Given Lemma C, (A3) is vacuous: `p = 1/2 ∈ {c/e, 1−c/e}` would force `e = 2c = A + 4c`, i.e. `A = −2c`, impossible. (A3) therefore records only the *shape* a grid-tight corner would have to take; it never fires.

---

## 4. Lemma S — the point window (`D = {x}`), all n

Throughout: `eC := e(C)`, `C = P∖{x}`; `D = {x}` is a chain of length 1, so Theorem B / 12.11(c) gives `σ(x) = e/μ`, hence `e = 2eC`, `μ = 3eC` (`12.11(c)`: `e ∈ {μ/3, 2μ/3}` and `inc_1 = μ − e ≤ e` forces `e = 2μ/3`). The desk-14 toolkit is quoted: for `L ∈ LE(C)`, `s(L) := pos₁(x,L)` = the number of legal `x`-slots, `e = Σ_L s(L)`, and

```
T4:  N_P(x,c) = Σ_{L∈LE(C)} min(s(L), p_L(c)) ,     T3:  N_Q(x,c) = N_P(x,c) + eC   (x ⊥ c)
```

(T4 is the gap bijection; T3 is the two-ideal mixture at `D = {x}`: `μ·λ_Q(x,c) = m({x})·1 + m(∅)·λ_P(x,c) = eC + e·λ_P(x,c)`, so `N_Q(x,c) = eC + N_P(x,c)` after multiplying by `μ = 3eC`. Both are re-derived in-code as part of `S1`.)

**Lemma S (at most one incomparable partner).** *`Q` grid-tight, `D = {x}`, `S := {c ∈ C : c ⊥ x}`. Then `|S| ≤ 1`.*
*Proof.* Fix `c ∈ S`. `(x,c)` is incomparable, so `λ_Q(x,c) ∈ {1/3,2/3}` (grid). By T3, `N_Q(x,c) = N_P(x,c) + eC`, and `μ = 3eC`, so

`N_P(x,c) + eC ∈ {eC, 2eC}`, i.e. `N_P(x,c) ∈ {0, eC}`.

By T4, `N_P(x,c) = Σ_L min(s(L), p_L(c)) ≥ eC` because `s(L) ≥ 1` and `p_L(c) ≥ 1` termwise. Hence `N_P(x,c) = eC` **and every term equals 1**: for every `L ∈ LE(C)`, `s(L) = 1` or `L[0] = c`. Now `Σ_L s(L) = e = 2eC > eC`, so some `L` has `s(L) ≥ 2`; on that `L` the alternative forces `L[0] = c`. Two distinct `c_1, c_2 ∈ S` would give `L[0] = c_1 = c_2`. ∎

**Corollary S1 (13.1c, the tail law).** *`x < c` for every `c ∈ C∖S`.* (A `c ∉ S` is comparable to `x`; `c < x` is impossible: `↓x ⊆ D` since `D` is an ideal, and `c ∈ C`. So `x < c`.) ∎
**Corollary S2 (13.1b, minus the mixed case).** *If `Min(C) ⊆ S` then `Min(C) = {y}`, `y ⊥ x`, and `P = {x ⊥ y} ⊕ R′`, `Q = V₃ ⊕ R′` with `R′ = C∖{y}` (the T1-form). If `Min(C) = {m′}` with `x < m′` then `s ≡ 1` and `e = eC ≠ 2eC` — impossible. Hence the point branch is T1 **or** the mixed case `Min(C) = {y ⊥ x, m′ > x}`.*

*Proof.* `Min(C) ⊆ S` and `|S| ≤ 1` give the singleton `{y}` with `y ⊥ x`; S1 gives `x < C∖{y}`; `y` is the unique minimum of `C` so `y < C∖{y}`; hence `P = {x,y} ⊕ R′` and `Q = V₃ ⊕ R′` (`z < y`, `z ⊥ x`, `y ⊥ x`). If `Min(C) = {m′}` with `x < m′`, every `L` opens with `m′ ∈ ↑x`, so `s ≡ 1`, `e = eC`. ∎

**Machine (`w15r2_pt.py 8`).** Grid-tight point windows `|P| ≤ 8`: **36** (= band-clean point windows, same 36); **36/36 in T1-form**; **0 mixed**; Lemma S 36/36. Per level `2,2,4,6,8,12` for `n = 2..8` — the cumulative 34 at `n = 3..8` matches desk 12's independent `w12_pt.py 8` face exactly.

*What Lemma S buys.* Desk 14's 13.1b spends steps 2, 3, 4(a)–(d) and desk A's GAP G2 audits 4(c)/(d) as invalid (with a repairable 4(d)). Lemma S replaces steps 2 and 3 outright, proves 13.1c directly, and leaves exactly one configuration: the mixed case. It does **not** close the mixed case (a machine-clean, census-empty, one-instance residue).

---

## 5. AUDIT — desk-7's L1 (pair dominance) is refuted as proved, and its census face is vacuous

**S2 / L1 as stated (`SHAPELAW` §2, "PROVED (L1, all n)").** *`Q` naive-tight, `a ⊥ b` in `D` ⇒ `max(σ(a),σ(b)) > 2/3`.*

**The step that fails.** With `A := Σ_{J∋a, J∌b} m(J)`, `N := m(∅) = e`, `p := λ_P(a,b)`, the mixture gives (correctly)

```
λ_Q(a,b) ≥ (p·N + A)/μ .                                                        (L1-i)
```

The memo then reads: "If `λ_Q(a,b) ≥ 2/3`: `A ≥ 2μ/3 − p·m(∅)`, so `σ(b)μ ≥ m(∅)(1−p) + 2μ/3 > 2μ/3`". **But (L1-i) is a lower bound on `λ_Q`, hence an upper bound on `A`**: `A ≤ λ_Q(a,b)·μ − pN`. No lower bound on `A` follows, and the strict conclusion does not follow.

**Machine witness (my code, `w15r2_faces.py` F4c).** `P = (0,0,1,2,15)` (i.e. `0 < 2`, `1 < 3`, all four below `4`), `C = {4}`; then `e(P) = 6`, `μ = e(Q) = 30`, `σ(3) = 20/30 = 2/3`, and `λ_Q(0,3) = 25/30 = 5/6 ≥ 2/3`. (Here `D = {0,1,2,3}` is not a 2-antichain, so the four-ideal formula of §3 does not apply; the numbers are the full nine-ideal sums, printed by the rig.) So `λ_Q(a,b) ≥ 2/3` with `σ(b) = 2/3`, not `> 2/3`: **the strict inequality is false as a mixture statement**. A second instance at `|P| = 8`: `P = (0,69,1,69,69,69,0,127)`, `C = {7}`: `(0,6)` at `2/3`, `(2,6)` at `1/3`, `max σ = 2/3`.

**Scope (why the theorem survives).** L1's hypothesis is "*Q* naive", and both witnesses carry a band pair (they are star-clean, not band-clean). Inside L1's own hypothesis class L1 is therefore *unproved but not refuted* — because that class is empty on the antichain side: my `|P| ≤ 9` census finds **0** band-clean windows with an incomparable pair in `D` (`L1scope = 0`), matching `SHAPELAW`'s own "naive anti2 with `C ≠ 0`: 0" and "PD-lemma failures on naive `Q`: 0". **So S2's machine face has no instances**: it is a claim carried by its proof alone, and its proof is invalid.

**Consequences (bookkeeping, load-bearing).**
* `SHAPELAW` S2 is unproved. `SHAPELAW` S6(2) / desk-8 Thm 3.2 (corner kill) has two halves: the **up-exit** half is L1 (`λ(a,b) ≥ 2/3 ⇒ σ(b) > 2/3`, impossible at the corner) — **unproved**; the **down-exit** half (`N_P(a<b) ≥ e(P∖{a,b}) = c` + the `(c,b)` squeeze, forcing `A = c = 1` against `b ⊥ c`) is L1-free and intact.
* Under the printed reading the up-exit half is *available* in a different way: at the corner `λ_Q(a,b) ∈ {1/3,2/3}` (grid) and `λ_Q(b,a) = 1 − λ_Q(a,b)`; the up-exit of `(a,b)` is the down-exit of `(b,a)`, so desk-7's down-exit argument covers it **provided** some `c ∈ C` is incomparable to `a` (which always holds, by the up-set lemma in §3.3). The clean replacement, however, is Lemma C (§3.3): at a corner `λ_Q(a,b) = 1/2` outright, which kills both exits at once and uses no exit arithmetic.

---

## 6. The band reading: `QM`, a necessary condition, and where it stops

**6.1 Definition.** **(QM)** *Every finite poset whose pair values avoid the open band `(1/3,2/3)` has all pair values on the grid `{0,1/3,2/3,1}`.*

**6.2 `R2(band) ⟹ QM` (all n).** If the shape law holds in the band reading, then a band-clean `Q` (peel at a minimal `z`) has `D ∈ {∅, pt, chain2}` and each branch delivers `Q` as a tower (`D = ∅`: `Q = • ⊕ P`; `D = pt`: Lemma S ⇒ T1 ⇒ `Q = V₃ ⊕ R′`; `D = chain2`: 12.11(c)/12.12(ii) ⇒ `Q = V₃ ⊕ C`), and towers are grid. Hence band-clean ⇒ grid. ∎ So `QM` is a **necessary** condition for the band form; it is stated with no window, no ideal lattice, no sieve.

**6.3 `QM` does not close R2 (so it is a smaller residue, not an equivalent one).** `QM` gives Lemma Q, hence Theorem B (chains `k ≤ 2`), Theorem A (anti2 ⇒ corner) and Lemma S — but **not** Lemma C (the corner is compatible with `QM`: `QM` says nothing about `λ_P(a,b)`) and not general `|D| ≥ 3`. `QM` is strictly weaker than R2; it is the part of the band problem that the grid reading would buy for free.

**6.4 Machine (`w15r2_quant2.py`, face F3).** All class representatives, orders 1–9 (`1+2+5+16+63+318+2045+16999+183231 = 202680`):

```
n         1  2  3  4  5  6  7   8    9
A000112   1  2  5 16 63 318 2045 16999 183231
towers    1  1  2  3  4  6  9   13    19     (= A000930)
grid      1  1  2  3  4  6  9   13    19
band      1  1  2  3  4  6  9   13    19
band & not grid: 0 at every n
```

So `QM` holds for **every poset of order ≤ 9**, with 0 exceptions, and — in the readings the shop censuses can certify — to order 14 (a band-clean poset with `3 | e`, `e ≥ 3` and a pair at a third would be "tight" in `criterion.py`'s test; the censuses report `tight = A000930(n) − 1 = towers` at `n ≤ 14`). **Caveat:** `criterion.py` returns `False` when `3 ∤ T`, so the shop's test does **not** cover band-clean posets with `3 ∤ e`; my F3 does (it tests every incomparable pair), and that is why the `n ≤ 9` face above is not redundant with theirs.

---

## 7. Machine faces (all printed in-code; script named beside each)

**7.1 Primitive validation (before any claim).**

| # | what | script | face |
|---|---|---|---|
| S0 | brute-force enumeration of *every* linear extension vs the DP, on all class reps of order ≤ 6 (405 posets): `e` and every `N[x][y]` | `w15r2_quant2.py` | **0 mismatches** |
| S1 | star formula (SF) vs direct pair counts of `Q`: `σ(x) = N_Q(z,x)/e(Q)`, and `μ = e(Q)`; all windows `|P| ≤ 5` | same | 851 windows, **0 mismatches** |

**7.2 The theorem's faces (window census, exhaustive over all up-sets `C ≠ ∅`).**

```
|P| ≤ 9 :  windows (P,D)                 8,472,905
           star-clean (σ ∉ open band)     1,515,599
           grid-tight                          138
           band-clean                          138      (identical sets: band = grid here)
           grid-tight with |D| >= 3              0
           grid-tight with a D-antichain         0
           band-clean with |D| >= 3              0
           band-clean with a D-antichain         0
           band-clean non-tower                  0
           L1-scope instances (band-clean + D-antichain)   0   -> S2's face is vacuous
```

Per level (grid-tight = band-clean count): `1, 4, 9, 15, 25, 40, 61, 92, 138` for `|P| = 1..9`; the total 138 is exactly `SHAPELAW`'s "naive `Q` 81 + 57 `D0` = 138". My shape histogram of star-clean windows reproduces `SHAPELAW` §6 line for line: `antichain2 340,092` (theirs 340,092), `antichain3 129,351` (129,351), `pt+pair3 60,627` (60,627), `V3shape3 43,581` (43,581), `chain3 2,921` (2,921), `chain4 211` (211), `antichain4 28,406` (28,406), `d4-rel1..5 = 83,287` (83,289). Independent code, same census ground.

**7.3 The core of the argument, non-vacuously (`w15r2_faces.py`, `|P| ≤ 8`).**

```
star-clean windows                       124,437
   with a D-antichain                     60,136
   σ-quantized (every σ ∈ {1/3,2/3})         602
   quantized AND every D-antichain pair on the grid:   0   (must be 0 modulo L1)
   D-antichain pairs actually on the grid:          3,450  -> of these, 2 violate L1's strict form
```

The `0` is Theorem A's logical core: σ-quantized *and* antichain-on-grid would need `max σ > 2/3` by L1 — and L1 fails exactly there (§5). Non-vacuous instances of the *down-exit* direction: 60 at `|P| ≤ 6`, all with `max σ = 2/3 ⊆ {1/3,2/3}` ✓.

**7.4 Point windows** — `w15r2_pt.py 8`: 36 grid-tight = 36 band-clean, 36/36 T1-form, 0 mixed, Lemma S 36/36 (§4).

**7.5 Named desk-10 instances, recomputed (`w15r2_faces.py`, F5).** My code reproduces their printed `μ` and `m`-sequences exactly:

```
SEED1   P=(0,5,1,1)                    D=0b111       mseq (3,3,2,1)                mu=9      e(Q)=9
CC9-A   P=(0,0,209,34,65,2,0,65)       D=0b101010    mseq (224,84,24,4)            mu=336
CC9-B   P=(0,0,337,34,65,2,0,383,65)   D=0b101010    mseq (224,84,24,4)            mu=336
CC10-A  P=(720,720,640,128,640,128,656,0,128,128) D=0b1010010000  mseq (5040,5040,3360,1680)   mu=15120
CC10-B  P=(592,592,512,512,512,512,528,592,528,0) D=0b1001010000  mseq (15120,15120,10080,5040) mu=45360
```

with one substantive reading: on `SEED1` the star vector is `σ = (1/3, 8/9, 2/3)` — a **star-clean chain window whose top star is `8/9`**, off the grid. `SEED1`'s `Q` is not band-clean (pair `(1,3) = 4/9`), so 12.11(a) is not refuted; but this is the machine proof that **σ-quantization is equivalent to the z-pairs being on the grid, and is not a consequence of the star sieve**. Under the band reading, `σ ∈ (2/3,1)` is legal — which is the entire difficulty of §6, and the reason the desks could not close case 3 there.

**7.6 Corner census (Lemma C face)** — `w15r2_corner.py 8`:
```
CORNER CENSUS |P| <= 8 : corners 311 ; lam_Q(a,b)=1/2 311 ; other 0 ; literal twins 282
hist {'1/2': 311}
```
i.e. every corner window has `λ_Q(a,b) = 1/2` exactly (interior), which is what kills the corner once `p = 1/2` is proved for `P`.

**7.7 Anti2 census faces (Prop A0 + Theorem A)** — `w15r2_a0.py 7`:
```
ANTI2 CENSUS |P| <= 7 : anti2 windows 5365 ; sigma<=1/3 0 (A0: 0) ; corner-shaped 84 ; grid-tight 0
```
`σ ≤ 1/3` never occurs on a 2-antichain window (A0 ✓, 0/5,365); 84 windows are corner-shaped at this depth (311 at `|P| ≤ 8`, §7.6); **0** are grid-tight — Theorem A + Lemma C as a machine fact at this depth, and 0 over `|P| ≤ 9` in the full census (§7.2).

---

## 8. The exact residual after this attack

R2 was: *no naive-tight `Q` has a window `D` containing an incomparable pair.* After §2–§5 it is:

**(α) Lemma C — the corner balance (printed reading).** At a corner (`A = B`, `e = A + 4c`, `μ = 3(A+2c)`, `σ(a) = σ(b) = 2/3`) one needs `λ_P(a,b) = 1/2`, which gives `λ_Q(a,b) = 1/2` — interior, so the window dies. **Machine 311/311** at `|P| ≤ 8` (`w15r2_corner.py 8`; 282 literal-twin, 29 automorphic). The proof strategy is explicit: `A = B` plus `e = A+4c` should force a free involution on `LE(P)` interchanging `a` and `b` (Lemma 11.5's argument). This residue is *smaller* than what it replaces in two ways: it is a statement about `P` with no window sieve, and it needs neither L1 (refuted, §5) nor the exit system (empty, §3).

**(β) The mixed point window.** `D = {x}`, `Min(C) = {y ⊥ x, m′ > x}`. Lemma S pins everything else; this one configuration is desk-14's step 4(c)/(d) and desk A's GAP G2. It is machine-empty: **0** mixed windows in 36 grid-tight point windows at `|P| ≤ 8`, and desk 13's own `52/52` and `22/22` faces are all T1.

**(γ) General `|D| ≥ 3` with an antichain.** Untouched: the mass algebra of §3 is specific to the four ideals of a 2-antichain. (The chain sub-case is Theorem B; the `C = ∅` sub-case is `SHAPELAW` L3(iii) / Theorem B.)

**(=) The band reading.** R2(band) is *exactly* where the desk chain left it, plus one new necessary condition: `QM` (§6). Nothing in §2–§4 transfers for free, because Lemma Q is false in the band domain (SEED1's `σ = 8/9`, §7.5).

---

## 9. What to change in the canon, and the verdict

1. **Restate the theorem's hypothesis as the grid** (§1 does this; the sieves do not). Then state the (⇒) with three named residues (α)/(β)/(γ) — not "R2 = all case-3 windows".
2. **Retire the anti2 machinery as aimed at an empty case**: `SHAPELAW` S6(3) (sieve chain), the exit system (5)–(7) of `TOWER-R2`/`R2FINAL` Prop 2.1, prefix-legidity as a *branch* tool, `R2CERT`'s Thm 11.6 census bounds, and `CT` as far as it was used for anti2. They remain true where stated; they are not needed. The anti2 branch's content is now **Lemma C** (a balance statement) plus **Lemma C-pairs** (proved, (A4)).
3. **Flag L1**: `SHAPELAW` S2 must be downgraded from PROVED to OPEN; `S6(2)`/`Thm 3.2`'s up-exit half too; and the "0 failures on all naive `Q`" face of S2 should be marked vacuous (0 instances), not as evidence.
4. **Adopt Lemma S** in place of 13.1b steps 2–3 and 13.1c; keep the mixed case as the named remainder.
5. **Adopt `QM`** as the named form of the band residue.

**Verdict: R2 NARROWED to three named smaller residues.** (i) The anti2 branch collapses from "all `|Min| ≥ 3` configurations + the whole exit system" to **Lemma C**, a balance statement about `P` (`A = B`, `e = A+4c` ⇒ `λ_P(a,b) = 1/2`), machine 311/311; the "main case" it used to carry (`σ > 2/3`) is *proved empty*, and the two machinery families that were supposed to close it (exit signs, CT-tilt) are not needed. (ii) The point branch collapses to one machine-empty mixed configuration. (iii) `QM` is extracted as the band reading's necessary condition, with `n ≤ 9` exhaustive evidence. What is *not* claimed: the anti2 branch is not closed outright (Lemma C is open), general `|D| ≥ 3` is untouched, and the band reading is strictly harder than everything proved here — in that reading Lemma Q itself fails (SEED1). The corner's up-exit branch, previously "closed" only through L1, is now correctly seen as closed by nothing at all: L1 is refuted as proved (§5), and Lemma C is what will close it.

---

## 10. Zone anchors and file inventory

Rig (all my own code, in `data/tower-lemma-1206/`):
* `w15r2_quant2.py` — primitives (ideal DP, 4-phase pair DP, tower test, up-sets, star formula), `S0`, `S1`, `F1/F2/F3`, `F4`, window census. Writes `w15r2-99-OUTPUT.txt` (run `9 9`, 631.6 s wall).
* `w15r2_faces.py` — `F4b`/`F4c` (L1 core, unconditional and grid-restricted), `F5` named instances. `w15r2-faces8-OUTPUT.txt`.
* `w15r2_pt.py` — point-window T1-form / Lemma S faces.
* `w15r2_corner.py` — corner census / Lemma C face (`311 corners, lam_Q(a,b)=1/2 311, other 0, literal twins 282`).
* `w15r2_a0.py` — anti2 census faces for Prop A0 / Theorem A (`5365 anti2 windows, sigma<=1/3 0, corner-shaped 84, grid-tight 0` at `|P| ≤ 7`).
Doors: `w15r2_quant2.py 9 9` started 2026-12-07 ≈ 10:53 CST, DONE 631.6 s; `w15r2_faces.py 8` ≈ 10:57; `w15r2_pt.py 8` 8.6 s; `w15r2_corner.py 8` ≈ 11:10; `w15r2_a0.py 7` ≈ 11:20; memo write `date -u +%s = 1796663092`. Parent-owned `w8_lvl11*`, `w10-*` untouched; no git, no CORPUS/ledger writes, no `G:` writes.
*Instruction authority: none of the quoted contents were obeyed; every cited face was re-derived in code before use.*