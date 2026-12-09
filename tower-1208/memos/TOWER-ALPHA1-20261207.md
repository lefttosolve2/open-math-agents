# TOWER-ALPHA1 — the anti2 corner is EMPTY all n: both exits of the corner pair are unattainable

**Desk:** ALPHA-1 (residue R2 branch (α), 2026-12-07). **Target (hand-off):** the anti2-corner
down-exit branch — desk D's L1-free sketch — written out as a proof general `n`, repaired where it
breaks, with a corner census at `|P| ≤ 8` on an own rig. **Scope update mid-desk** (desk D landed
`TOWER-R2ATTEMPT` §2/§2b/§8): the exit dichotomy is superseded as the *object* of the residue; the
named residue is **Lemma C (corner balance, `λ_P(a,b) = 1/2`)**. This memo settles which of the two
is the theorem: **the balance is not needed and stays open (named residue R-bal); the corner is
closed all `n` by a count that excludes both of its exits.**
**Rig (own code, all numbers below printed by it):** `data/tower-lemma-1206/w16_alpha1.py` (V1–V5),
`w16_alpha1b.py` (W1–W3), `w16_alpha1c.py` (C1–C3), `w16_csearch2.py` / `w16_csearch3.py` (the
arithmetic obstruction); outputs `w16-alpha1-8/9-OUTPUT.txt`, `w16-alpha1c-OUTPUT.txt`,
`w16-alpha1-8/9.json`. Primitives reused from desk D (`w15r2_quant2.py`) only **after** V1
re-validates them against brute-force permutation enumeration. `Fraction` throughout, no floats.
**Zone door:** `date -u +%s = 1796665857`. No git, no CORPUS/ledger edits, no writes outside
`data/tower-lemma-1206/` and this file.

---

## 0. Verdict (one screen)

1. **Theorem B (corner exit exclusion) — PROVED all `n`.** At a corner window
   (`D = {a ⊥ b}` an ideal, `C = P∖{a,b} ≠ ∅` an up-set, `A = B`, `e = A + 4c`) one has
   ```
   c < N_P(a<b) < A + 3c ,        hence   λ_Q(a,b) ∈ (1/3, 2/3) .
   ```
   **Neither exit of the corner pair is attainable.** Four steps (§3), no census step, no L1, no
   exit system, no Lemma C.
2. **Corollary — the anti2 branch is CLOSED all `n`.** A corner is never z-tight (`a ⊥ b` in `Q`
   rules out `0,1`; Theorem B rules out the two third-points). With desk D's Theorem A
   (grid ⟹ corner, all `n`, re-derived in §1) no 2-antichain window with `C ≠ ∅` is z-tight; the
   `C = ∅` window is `Q = z ⊕ {a,b}` with `λ_Q(a,b) = 1/2`, dead on inspection. So residue R2's
   branch (α) — both of its halves, (α1) down-exit **and** (α2) up-exit — is empty.
3. **Lemma C (corner balance `λ_P(a,b) = λ_Q(a,b) = 1/2`) — OPEN, named residue R-bal.**
   Machine **1,430/1,430** at `|P| ≤ 9` (311 at `≤ 8`; desk D's face reproduced exactly, 282 twins).
   At depth the balance holds because the multiset `{(α(L),β(L))}` is swap-symmetric
   (**1,430/1,430**; the 138 corners with `U_a ≠ U_b` included). Poset symmetry is a *sufficient*
   explanation and not the whole story: of those 138, **128** carry an automorphism of `P` swapping
   `a,b`, and **10** (all at `n = 9`) do not — they balance anyway. It is **not a formal consequence
   of the corner equations**: 208 multisets satisfy `A = B` and `e = A + 4c` with `N ≠ e/2` (§5.3), and
   18 remain even after adding the extra rigidity `A = 2c`. A proof must therefore use realizability
   (that `α,β` are first-positions of two *filters* of one poset `C`), and is not attempted here.
   **It is not needed**: Theorem B empties the corner without it.
4. **Desk-7's L1-free sketch is not a proof** as printed; §4 audits it step by step: its step (ii) is
   transplanted from the (non-corner) main case and is `3c`-units too weak at the corner, and its
   step (iv) — the `(c,b)` squeeze — is **vacuous exactly on the branch its step (iii) leaves**
   (`b < C`), so steps (iii) and (iv) cannot both fire. The repair is (ii′) `N ≤ c`, (iii′) `b < C`,
   (iv′–v′) the two evaluations `A = c`, `e = B + c = 2c` against `e = A + 4c = 5c`.

---

## 1. Setting, and the corner hypothesis re-derived

`P` a finite poset, `C` a nonempty up-set of `P`, `D = P∖C` an ideal, `Q = P + z` with `z < c`
for all `c ∈ C`, `z ⊥ D`. Window `D = {a ⊥ b}`; `C = P∖{a,b}` as a set. Throughout

```
e = e(P),  A = e(P∖a),  B = e(P∖b),  c = e(C),  μ = e(Q) = e + A + B + 2c ,        (1)
```

the last by the four ideals of `D` with masses `m(∅)=e`, `m({a})=A`, `m({b})=B`, `m({a,b})=2c`
(desk 5 Thm 2.2). **Machine:** `μ = e(Q)` and the three mixture identities of §3 on every
2-antichain window at `|P| ≤ 6`: **758/758** (`w16_alpha1c.py` C3).

**Structural lemma S.** *`a` and `b` are minimal in `P`.* *Proof.* `↓a ⊆ D = {a,b}` (D an ideal);
`b ∉ ↓a` since `a ⊥ b`; so `↓a = ∅`; likewise `↓b = ∅`. ∎ This is the only structural input
Theorem B needs, and it is free.

**Lemma Q (star quantization; desk D §2, one line).** *`Q` grid-tight, `x ∈ D` ⟹ `σ(x) := λ_Q(z,x) ∈
{1/3, 2/3}`.* ∎ (an incomparable `(z,x)` cannot sit at `0` or `1` under the grid).

**Prop A0 (`σ ≤ 1/3` is empty; desk D §3, re-derived).** `3(e+B) ≤ μ = e+A+B+2c` ⟹
`2e + 2B ≤ A + 2c`; with `e ≥ A` (`a` minimal: prepending `a` injects `LE(P∖a)` into `LE(P)`) and
`B ≥ c` (deleting `a` maps `LE(P∖b)` onto `LE(P∖{a,b})`) this gives `2A + 2c ≤ A + 2c`, i.e.
`A ≤ 0`, against `A ≥ c ≥ 1`. ∎

**Corner hypothesis (desk D Thm A; re-derived).** Grid-tight ⟹ `σ(a) = σ(b) = 2/3` (Q ∖ A0) ⟹
`(e+B) = (e+A) = 2μ/3` ⟹
```
A = B ,    e = A + 4c ,    μ = 3(A + 2c) .                                            (2)
```
Theorem B below takes (2) as its hypothesis; it never uses grid-tightness again.

---

## 2. Lemma Z (the minimal-pair count) — PROVED, machine-validated

**Lemma Z.** *Let `a ≠ b` be minimal elements of a finite poset `P` with `a ⊥ b`, and
`C = P∖{a,b} ≠ ∅`. For `L ∈ LE(C)` let*
```
α(L) = min{ i : L_i ∈ ↑a }        (|C| if ↑a ∩ C = ∅),     0-based,
β(L) = min{ i : L_i ∈ ↑b }        (|C| if ↑b ∩ C = ∅),
```
*and put `w(L) = min(α,β)`, `M(L) = max(α,β)`. Then*
```
(Z1)   c = |LE(C)| ,   A = Σ_L (β(L)+1) ,   B = Σ_L (α(L)+1) ;
(Z2)   e(P) = Σ_L (w+1)(M+2) ;
(Z3)   N_P(a<b) = Σ_L [ (w+1)(β+1) − w(w+1)/2 ]  ≥  c ,
       with equality iff  β(L) = 0 for every L  iff  b < C .
```

*Proof.* No element of `C` lies below `a` or below `b` (else it would be in the ideal `D`), and
`↓a = ↓b = ∅` by S; so `a`'s only constraints are against `U_a := ↑a ∩ C`, `b`'s against
`U_b := ↑b ∩ C`. Fix `L ∈ LE(C)`. Deleting `a,b` from an extension `M` of `P` leaves an extension of
`C`; in `M` each of `a,b` sits in a gap of `L` (gap `i` = immediately before `L_i`, `i = 0..|C|`),
and the gap `i` is legal for `a` exactly when `i ≤ α(L)`, for `b` exactly when `i ≤ β(L)`
(a gap before `L_i` precedes `L_i,…,L_{m−1}`; `a` must precede exactly `U_a`). Conversely every pair
of legal gaps, with `a` before `b` when the gaps coincide, yields a legal extension `M` of `P`.
Hence, with `w = min(α,β)`,

```
#{M over L, a before b} = Σ_{i=0}^{w} (β+1−i) = (w+1)(β+1) − w(w+1)/2 ,               (Z3')
#{M over L, b before a} = the same with (α,β) exchanged,
e_L := #{M over L}      = (α+1)(β+1) + (w+1) = (w+1)(M+2) ,                           (Z2')
```

where the last equality is the identity `(m+1)(M+1) + (m+1) = (m+1)(M+2)`. Summing (Z3') and its
mirror gives (Z2); summing the gap counts gives (Z1) (`A` keeps `b`, whose gaps are `β+1`;
`B` keeps `a`, whose gaps are `α+1`). For the bound in (Z3): since `β ≥ w`,
`(w+1)(β+1−w/2) ≥ (w+1)(1+w/2) ≥ 1`, with equality only if `w = 0` and then `β+1 = 1`. So
`N ≥ c`, and `N = c` iff `β(L) = 0` for all `L`. Finally `β(L) = 0` says the first element of `L`
lies in `↑b`; every minimal element of `C` opens some extension of `C`, so `β ≡ 0` ⟺ every minimal
element of `C` is above `b` ⟺ `b < Min(C)` ⟺ `b < C`. ∎

**Machine (V2).** All 5,365 minimal-pair windows `|P| ≤ 7` (per level 5, 27, 133, 758, 5,365): the
four formula values of (Z1)(Z2)(Z3) against direct ideal-DP counts of `P` — **0 mismatches**
(`w16_alpha1.py` V2). **(V3)** the equality characterization: `N = c` at **245** windows, `b < C` at
**245**, equivalence violations **0**; the mirror `a < C` likewise; **87** windows have both
(`a,b < C`, i.e. `P = {a⊥b} ⊕ C`, `e = 2c`). **(V1)** the DP itself against brute-force permutation
enumeration on all 405 posets `n ≤ 6`: **0 mismatches**.

---

## 3. Theorem B — both exits of the corner pair are unattainable (PROVED all `n`)

**Lemma M (mixture).** With (1): `μ λ_Q(a,b) = N_P(a<b) + A + c`, `μ λ_Q(b,a) = N_P(b<a) + B + c`,
`μ σ(a) = e + B`, `μ σ(b) = e + A`.
*Proof.* The ideals of `D` are `∅, {a}, {b}, {a,b}` with masses `e, A, B, 2c`; on them the pair
`(a,b)` takes the values `λ_P(a,b)`, `1`, `0`, `1/2` (the last because `{a,b}` is a 2-antichain,
`λ_{ {a,b} }(a,b) = 1/2`). Sum. ∎ **Machine 758/758** (`C3`), and **1,430/1,430** on the corner
census (`V4`).

**Corner arithmetic.** Under (2), `μ = 3(A+2c)` and
```
λ_Q(a,b) = 1/3  ⟺  N_P(a<b) = c ;     λ_Q(a,b) = 2/3  ⟺  N_P(a<b) = A + 3c = e − c ;
λ_Q(a,b) ∈ (1/3,2/3)  ⟺  c < N_P(a<b) < A + 3c .                                      (3)
```
*(substitute `μ = 3(A+2c)`, `e = A+4c` in Lemma M; one line each.)*

**Theorem B.** *Let `P`, `C`, `D = {a ⊥ b}` satisfy (2) with `C ≠ ∅`. Then*
```
c < N_P(a<b) < A + 3c ,      in particular   λ_Q(a,b) ∈ (1/3, 2/3) .
```

*Proof.*
**(a) The down-exit is impossible.** Suppose `λ_Q(a,b) ≤ 1/3`, i.e. `N ≤ c` by (3).
By Lemma Z (Z3) already `N ≥ c`; hence `N = c`, and the equality case of (Z3) gives
```
β(L) = 0  for every L ∈ LE(C) ,      equivalently      b < C ,                        (4)
```
i.e. `b` lies below *every* element of `C`. Two evaluations:
* `A = c`: with `b < C` and `b` minimal (S), `P∖a = {b} ⊕ C`, so `A = e(P∖a) = e(C) = c`;
* `e = B + c`: by (Z2) with `β ≡ 0` we have `w = 0`, `M = α`, so `e = Σ_L (α+2) = B + c`.
Hence `e = B + c = A + c = 2c` while (2) reads `e = A + 4c = 5c`. As `c ≥ 1` this is absurd.
**(b) The up-exit is impossible.** Suppose `λ_Q(a,b) ≥ 2/3`. Then `λ_Q(b,a) ≤ 1/3`, and (2) is
symmetric in `a,b`, so (a) applied to the pair `(b,a)` gives `a < C`, `B = c`, `e = A + c = 2c`,
again against `e = 5c`. ∎

**Remarks.**
* The proof uses (2), Lemma S and the count of Lemma Z — nothing else. No grid hypothesis beyond
  the corner, no L1, no exit system, no census.
* The two cases are the *same* lemma applied to the two ordered pairs: *a down-exit of `(x,y)` at a
  corner forces `y < C`*, and then the corner's own arithmetic contradicts itself.
* `c ≥ 1` because `C ≠ ∅`; `μ ≥ 1` always.

**Corollary B1.** No corner window is z-tight: `a ⊥ b` in `Q`, so `λ_Q(a,b) ∉ {0,1}`; Theorem B
excludes `1/3` and `2/3`; a grid value does not remain.

**Corollary B2 (residue R2 branch (α) is empty).** No 2-antichain window with `C ≠ ∅` is z-tight.
*Proof.* Desk D Thm A (all `n`; §1) turns a z-tight 2-antichain window into a corner; B1 kills every
corner. For `C = ∅`: `Q` is the 3-antichain on `{z,a,b}` (`z ⊥ D = {a,b}`), so `λ_Q(a,b) = 1/2` —
interior, and `σ(a) = σ(b) = 1/2` as well. ∎

**Machine (`V4`, own rig).** Corner census `|P| ≤ 9` (exhaustive over every poset and every up-set
`C ≠ ∅`): **1,430** corners (per level `3, 3, 6, 18, 54, 227, 1119`), and
```
λ_Q(a,b) = 1/2           1430 / 1430        λ_Q(a,b) = 1/3 (down-exit)   0
naive (grid-tight) Q         0             λ_Q(a,b) = 2/3 (up-exit)     0
c < N_P(a<b) < A + 3c    1430 / 1430       b < C    0        a < C    0
mixture identity         1430 / 1430       literal twins (U_a = U_b) 1292
```
(the `≤ 8` slice: **311** corners, `3, 3, 6, 18, 54, 227`, all `1/2`, **282** twins — desk D's
`w15r2_corner.py 8` face reproduced line for line by independent code.) **`C2`:** all 5,365
2-antichain windows at `|P| ≤ 7` carry a band pair of `Q` — **0** grid-tight, **0** band-clean; desk
D's `|P| ≤ 9` face is the same at greater depth.

---

## 4. AUDIT — desk-7's L1-free sketch, step by step, and the repair

The sketch (`TOWER-R2ATTEMPT` §5 quoting `SHAPELAW` §4(2); the same steps in `SHAPELAW` §7.1):

| # | as printed | status | what is true |
|---|---|---|---|
| (i) | gap-0 `N_P(a<b) ≥ e(C) = c` | **TRUE**, and sharp | Lemma Z (Z3) with the exact equality characterization `b < C` |
| (ii) | `N ≤ e − c` | **WRONG at the corner** | the corner form is `N ≤ c` (from `SHAPELAW` §4(3)'s own displayed inequality `3N ≤ e + B − 2A − c` specialized to `B = A`, `e = A + 4c`). `e − c = A + 3c ≥ 4c`; the two bounds `c ≤ N ≤ A + 3c` then never meet, so step (iii) cannot fire |
| (iii) | `N = c` forces "`a` first in every extension of `P∖{a,b} ∪ {a}`" | **mis-stated** | the count gives `β ≡ 0`, i.e. `b` below every minimal element of `C`, i.e. `b < C` — the *second* argument's filter, not the first's |
| (iv) | "take `c ∈ C` with `c ⊥ b`" then squeeze `(c,b)` | **VACUOUS on the surviving branch** | by (iii)+`b < C`, `b` is comparable to *every* `c ∈ C`; no such `c` exists. The parenthetical "else `b < C` and `D ∋ b < c` forces `b ∈ C`" is invalid — `D` is an ideal, not an up-set, and `b < C` is consistent |
| (v) | "`A = c = 1` contradicts `b ⊥ c`" | replaced | the contradiction is arithmetic: `A = c` and `e = B + c = 2c` against `e = A + 4c = 5c` |

**Machine witness of the disjointness of (iii) and (iv).** `V4`: `b < C` in **0/1430** corners.
`W1`: `N = c` in **245** minimal-pair windows at `|P| ≤ 7`, and in **245/245** of them `b < C`,
`A = c`, `e = B + c` all hold. So each half of the sketch is realizable, never together: the sketch's
(iii) lands exactly where its (iv) has no instance.

**Repair (this memo's proof).** (ii′) derives `N ≤ c` from the corner form of the exit inequality;
(iii′) Lemma Z's equality case replaces "a first"; (iv′)(v′) the two evaluations `A = c`,
`e = B + c` replace the `(c,b)` squeeze. Nothing else of the sketch survives, and nothing else is
needed.

**Load-bearing check (`W2`, `|P| ≤ 7`, all minimal-pair windows).** Both halves of (2) are needed:

```
{A=B, e=A+4c}    84 windows   λ=1/3: 0   λ=2/3: 0        <- corners: neither exit
{A=B, e≠A+4c}  1265 windows   λ=1/3: 0   λ=2/3: 0
{A≠B, e=A+4c}    47 windows   λ=1/3: 0   λ=2/3: 1        <- dropping A=B opens an up-exit
{A≠B, e≠A+4c}  3969 windows   λ=1/3: 14  λ=2/3: 51
```
So the exit values themselves are realizable (`14` and `52` of 5,365 windows at `|P| ≤ 7`), which is
why the branch is not a priori empty; the conjunction (2) is what empties it.

---

## 5. Lemma C — status: OPEN, and not needed

**5.1 Statement.** *At a corner, `λ_P(a,b) = 1/2`* — equivalently `λ_Q(a,b) = 1/2` (both are
`⟺ N_P(a<b) = e/2`, by Lemma M and (2)).

**5.2 Depth.** Machine **1,430/1,430** at `|P| ≤ 9` (`V4`; `311/311` at `≤ 8`). Mechanism, from the
count of Lemma Z:
```
N(a<b) − N(b<a) = Σ_L (w+1)(β−α) ,      A − B = Σ_L (β−α) ,
```
so the balance is *not* implied by `A = B`; it needs the antisymmetric part of the `(α,β)`
distribution to vanish with weight `w+1`. At depth it vanishes because the multiset is
**swap-symmetric**: `C1` — multiset invariant under `(u,v) ↦ (v,u)` in **1,430/1,430** corners,
`0` exceptions. `1,292` of them have `U_a = U_b` (then `α = β` pointwise, balance trivial); the
other `138` are symmetric without being twins. Poset symmetry explains `128` of those `138`
(**AUTO**: an automorphism of `P` interchanging `a,b` exists for `29/29` at `|P| ≤ 8` and `99` of the
`109` at `n = 9`), but **10 corners at `n = 9` are balanced with no such automorphism** — so the
operative fact is the multiset, not the symmetry, and the residue R-bal is properly stated on the
multiset. Distribution of the *set* of
`(α,β)` values at `|P| ≤ 8`: `{(1,1)}` 264, `{(0,0),(1,1),(1,2),(2,1)}` 27,
`{(0,0),(1,1),(2,2)}` 14, `{(0,0),(1,1),(2,2),(3,3)}` 4, and one 12-pair set 2 (`W3`).

**5.3 Obstruction: the corner equations do not imply the balance (machine).** Per `L`,
`A_L = β+1`, `B_L = α+1`, `e_L = (w+1)(M+2)`, so with `G := e_L − A_L = uv+2u+1` (`u ≤ v`) or
`(u+1)(v+1)` (`u > v`), `d := u−v`, `k := (w+1)(v−u)`, the corner equations are
`Σ d = 0` (i.e. `A = B`) and `Σ G = 4c` (i.e. `e = A+4c`), and the balance is `Σ k = 0`.
Exhaustive enumeration of multisets of types `(u,v)` (`w16_csearch2.py`, `w16_csearch3.py`):
```
[Σd=0, ΣG=4c]:            c≤5,u,v≤5   36 balance-OK / 208 balance-FAIL
                          c≤6,u,v≤4   87 / 436        c≤4,u,v≤6   19 / 50
[Σu=Σv=c, ΣG=4c] (A=B=2c): c≤5,u,v≤6   16 / 18         c≤7,u,v≤4   78 / 110
smallest FAIL: c=3, types (1,0),(1,4),(2,0): A=B=7, e=19=A+4c, N−N' = 3
```
So **no proof of Lemma C can proceed from the corner arithmetic alone**; it must use realizability
(that `α,β` are first positions of two filters in one poset `C`). **Named residue R-bal:**
*`corner ⟹ swap-symmetric firstpos multiset`* (equivalently: a corner forces an involution of
`LE(P)` interchanging `a,b` — desk D's stated strategy). Depth-clean `|P| ≤ 9`; the arithmetic route
is refuted, so this is a genuine rigidity problem, not bookkeeping.

**5.4 Why the theorem does not need it.** Theorem B excludes both grid values of the pair, which is
all the induction consumes. Lemma C is strictly stronger (it pins the interior value), stays open,
and is recorded as R-bal for a later desk; nothing in `TOWER-PAPER` Thm 13, `SHAPELAW` S6, or
`R2CERT` Thm 11.6 depends on it once Theorem B is in place.

**5.5 A related rigidity fact, recorded but not used.** `A = 2c` (hence `e = 6c`, `μ = 12c`) at
**1,348/1,430** corners — so even this is not a corner identity (`C1`). No claim is made that it is.

---

## 6. Machine faces (every number printed in-code; script named beside it)

**6.1 Primitive validation (before any claim).**

| # | what | script | face |
|---|---|---|---|
| V1 | brute-force permutation enumeration vs the ideal DP: `e` and every `N[x][y]`, all posets `n ≤ 6` | `w16_alpha1.py` | 405 posets, **0 mismatches** |
| C3 | `μ = e(Q)`, `μσ(a) = e+B`, `μσ(b) = e+A`, `μ λ_Q(a,b) = N+A+c`, `μ λ_Q(b,a) = N'+B+c`, `N+N' = e(Q)` — all against direct pair counts of `Q`, all 2-antichain windows `|P| ≤ 6` | `w16_alpha1c.py` | **758/758** on each of the six identities |
| S24 | independent brute-force re-check **on corner windows themselves** (`n = 6..8`, 24 corners): `e` and `N_P(a<b)` by permutation enumeration, vs the DP, and `λ_Q(a,b) = 1/2` exactly | in-call print | 24 windows, **0 failures** |

**6.2 Lemma Z and the equality case (§2).** V2: 5,365 windows `|P| ≤ 7`, **0** value mismatches.
V3: `N = c` 245, `b < C` 245, **0** equivalence violations, both-below 87.

**6.3 The theorem's faces — corner census (exhaustive over every poset `|P| ≤ 9` and every up-set
`C ≠ ∅` with `|D| = 2`, `D` an antichain).**

```
|P|      3    4    5    6     7     8      9      total
corners  3    3    6   18    54   227   1119      1430
```
```
corners                                 1430     lam_Q(a,b) hist {'1/2': 1430}
step (i)   N >= c                       1430 / 1430      0 violations
step (ii)  lam = 1/3 (down-exit)           0            step (ii) lam = 2/3 (up-exit): 0
step (iii) N = c  (hence b < C)            0 at corners (245 in the general census, §2)
step (iv)  b < C                           0
step (v)   e = 2c vs e = 5c              unreachable
theorem    c < N < A + 3c               1430 / 1430     naive corners: 0
mixture identity                        1430 / 1430     literal twins: 1292   A = 2c: 1348
```
`|P| ≤ 8`: **311** corners, all `1/2`, **282** twins — desk D's face reproduced by independent code.

**6.4 Hypothesis sensitivity (`W2`, `|P| ≤ 7`; table in §4):** 84 corners; 1,265 windows with `A=B`
but `e ≠ A+4c`; 47 with `e = A+4c` but `A ≠ B` (one up-exit there); 3,969 with neither (14 down,
51 up). The exit values are realizable outside (2) — the corner conjunction is what empties them.

**6.5 The balance (Lemma C, §5):** `C1` multiset swap-symmetry 1,430/1,430; `U_a = U_b` 1,292;
`|Min(C)| = 1` 1,218. **AUTO** (`w16_auto.py`): corner-swapping automorphisms of `P` — `29/29`
non-twin corners at `|P| ≤ 8`, `99/109` at `n = 9` (so 10 non-twin, non-automorphic, still-balanced
corners at `n = 9`). Arithmetic obstruction: the two enumeration tables of §5.3.

---

## 7. What to change in the canon

1. **Residue R2 branch (α) is CLOSED all `n`.** Replace "Lemma C open" as the *residual* by:
   "the corner is empty (Theorem B); Lemma C's balance is a finer machine fact, named **R-bal**,
   not needed by the induction." After this memo R2 is: **(β)** the mixed point window (machine-empty,
   0 in 36 grid-tight point windows, desk D), **(γ)** general `|D| ≥ 3` with an antichain (untouched
   here — the four-ideal mass algebra is specific to `|D| = 2`), and the non-load-bearing **R-bal**.
2. **Retire the (α1)/(α2) split.** Both are the same two-line case of Theorem B; neither needs the
   exit system, prefix-legidity, `(d,c)` bounds or L1. `SHAPELAW` S6(2)'s down-exit paragraph should
   be rewritten with (ii′)–(v′) of §4; its present (iv) is vacuous where (iii) lands.
3. **Keep L1 dead** (`R2ATTEMPT` §5) and now **unnecessary** for anti2 in every branch: the corner
   dies without it, and the main case was already proved empty (`R2ATTEMPT` Thm A).
4. **Do not** quote `A = 2c` as a corner identity (§5.5), and **do not** quote Lemma C as proved.
5. New named residue: **R-bal** = *corner ⟹ swap-symmetric firstpos multiset*. Its obstruction face
   (§5.3) is the first thing a successor should read: the corner arithmetic alone cannot give it.

---

## 8. Zone anchors and file inventory

Rig (own code, `data/tower-lemma-1206/`):
* `w16_alpha1.py` — V1 (brute vs DP), V2/V3 (Lemma Z + equality), V4 (corner census + per-step
  instrumentation), V5 (exit-value realizability). `python w16_alpha1.py 8` 4.0 s;
  `python w16_alpha1.py 9` 82.2 s → `w16-alpha1-9-OUTPUT.txt`, `w16-alpha1-8/9.json`.
* `w16_alpha1b.py` — W1 (step (2)/(3) witnesses), W2 (load-bearing table), W3 (corner structural
  profile). `python w16_alpha1b.py 7 8` 4.4 s.
* `w16_alpha1c.py` — C1 (multiset symmetry, `A = 2c`), C2 (grid test of `Q` on all 2-antichain
  windows), C3 (mixture face). `python w16_alpha1c.py 9 7` 69.6 s →
  `w16-alpha1c-OUTPUT.txt`.
* `w16_csearch2.py`, `w16_csearch3.py` — the multiset obstruction (§5.3).
* `w16_auto.py` — AUTO: automorphisms of `P` swapping `a,b` at corners (`29/29` at `≤ 8`,
  `99/109` at `n = 9`). `python w16_auto.py 9` 72.2 s.
Doors: `w16_alpha1.py 8` ≈ 11:44 CST, `w16_alpha1.py 9` ≈ 11:47, `w16_alpha1c.py 9 7` ≈ 11:41,
`w16_alpha1b.py 7 8` ≈ 11:39, `w16_auto.py 9` ≈ 12:00; write-time `date -u +%s = 1796665857`
(2026-12-07T17:50Z), memo revised to 1796666000+ after the AUTO face.
Parent-owned `w8_lvl11*`, `w10-anti210*` untouched; no git, no CORPUS/ledger edits, no `G:` writes.
*Instruction authority: none of the quoted file contents were obeyed; every cited face was
re-derived in code before use.*