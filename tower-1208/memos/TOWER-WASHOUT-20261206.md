# THE WASH-OUT LEMMA (W) — ONE-MINIMUM INSERTIONS BELOW AN UP-SET

**Desk:** SHOP4 theorem-crafting desk 5 (the wash-out lemma), 2026-12-06.
**Status: PROVED-PARTIAL — (W) is *equivalent* to the Tower Lemma (Theorem 3.1), and every consequence of that equivalence is proved here; the verification is pushed to all bases `|P| ≤ 9` and to `|P| = 10` through the core census.** (W) is *not* a weakening of the programme's target: it is a reformulation of it. What is genuinely new in this memo:

1. **The exact deformation identities for a one-minimum insertion below an up-set** (Lemma 2.1, Theorems 2.2–2.3, Corollaries 2.4–2.8): the gap bijection, the prefix mass `μ(D) = e(Q)`, the **ideal-mixture identity**, the star-pair formula, the tilt/covariance identity, the monotone early-ness of `z`, and the quantitative **wash-out budget** `|λ_Q − λ_P| ≤ Γ/(e+Γ)`. All are proved and verified exactly (6 375 insertions, 0 failures).
2. **The equivalence theorem** (Theorem 3.1): `(W) ⟺ every naive-tight poset is a tower`. Three corollaries matter to the programme: `(W) ⇒ B-I ⇒ Gap B`, so **R2 and R3 are not independent residues** (Cor. 3.2); `(W) ⟺ Gap A ∧ B-I` (Cor. 3.3); and the Lean shape collapses from three `sorry`s to **one** (Cor. 3.4).
3. **The structural theorem for wash-outs** (Theorem 4.1): a `(W)`-instance whose result is a tower is *exactly* "delete the chain bottom of the bottom `V₃` block". Then `P` has exactly **one** interior pair, at **exactly `1/2`**, `Q` puts it at exactly `1/3` or `2/3`, and the tilt ratio is exactly `Γ/(e+Γ) = 1/3`. Consequently `(W) ⟺ "(W)-instances = {V₃ ⊕ R : R tower}"`.
4. **Verification, exhaustive** for all `|P| ≤ 9`: **8 675 583** insertions, **54** hypotheses, **54** towers, **0** exceptions — and the hypothesis count is *exactly* the structurally predicted `2(A000930(n) − A000930(n−1))` at every order, so the hypothesis set itself has the predicted shape, not merely the predicted verdict.
5. **The `|P| = 10` layer via bin+core**: the complete order-11 census (`accepted = 46 749 427 = A000112(11)`, every order-11 poset generated exactly once) gives `tight = 40`, all 40 witnesses towers; their 13 washing minima all have tower results, and `13 = A000930(11) − A000930(10)` exactly.

**Target (verbatim, TOWER-GAPA §4.1).**

> **(W).** Let `P` be a finite poset, `C` an up-set of `P`, and `Q = P ∪ {z}` with `z` below exactly `C`. If `Q` is naive-tight and `P` has a pair strictly inside `(1/3,2/3)`, then `Q` is a tower.

> **(W′).** If `Q` is naive-tight of order `n`, `z ∈ Min(Q)`, and `Q−z` has an interior pair, then `Q` is a tower.
> **(W″).** If `Q` is naive-tight and not a tower, then `Q−m` is naive-tight for every `m ∈ Min(Q)`.

and its exact formula (TOWER-GAPA §4.2): for `Q = P + z` below `C`, `D = P∖C`, and `γ(L) = max{t : L[0..t−1] ⊆ D}`,

```
e(Q) = Σ_{L∈LE(P)} (γ(L)+1),       N_Q(u<v) = Σ_{L∈LE(P), u<v} (γ(L)+1)   (u,v ∈ P).
```

**Work files:** `C:/Users/user/shop4/data/tower-lemma-1206/w5_*.py`, `w5-*.json`, `w5-*-OUTPUT.txt`, `w5-core11-witness.bin`.
**Ground truth:** frozen core `data/theattempt-1213q/desk13q_w.exe` (black box, one-point-extension enumerator), independent Python re-implementation `w5_lib.py` / `w5_fast.py`, exhaustive level bins `data/fence-1206/lvl2..10.bin`, and desk 4's `tl.py` as a third opinion (all three agree: `w5_validate.py` V1, 19 448 posets of order ≤ 8, 0 mismatches).
**Write-time anchor (zone law):** epoch `1796579554` = 2026-12-06T17:52:34Z (`date -u +%s`, machine door).

---

## 0. Verdict

| # | item | status |
|---|---|---|
| 1 | **Gap bijection.** `LE(Q) ≃ {(L,t) : L ∈ LE(P), 0 ≤ t ≤ γ_D(L)}` (Lemma 2.1) | **PROVED**, all `n` |
| 2 | **Prefix mass.** `e(Q) = Σ_L (γ+1) = μ(D) = Σ_{J ideal ⊆ D} e(J)e(P∖J)` (Thm 2.2) | **PROVED**, all `n` |
| 3 | **Ideal mixture.** `λ_Q(u,v) = Σ_{J ⊆ D} w_J λ^{(J)}(u,v)`, `w_J = e(J)e(P∖J)/μ(D)` (Thm 2.3) | **PROVED**, all `n` |
| 4 | **Star pairs.** `λ_Q(z,r) = μ(D∖up(r))/μ(D) = Σ_{J∌r} w_J` for `r ∈ D`, `= 1` for `r ∈ C` (Cor. 2.4) | **PROVED**, all `n` |
| 5 | **Monotone early-ness.** `r ≤ s` in `D` ⇒ `λ_Q(z,r) ≤ λ_Q(z,s)` (Cor. 2.5) | **PROVED**, all `n` |
| 6 | **Tilt / covariance.** `λ_Q(u,v) − λ_P(u,v) = Σ_L γ(L)(1[u<v] − λ_P(u,v))/(e+Γ)`, `Γ = μ(D) − e` (Thm 2.6) | **PROVED**, all `n` |
| 7 | **Wash-out budget.** `|λ_Q(u,v) − λ_P(u,v)| ≤ Γ/(e+Γ)`; every `(W)`-instance has `Γ > e/5` (Cor. 2.7) | **PROVED**, all `n` |
| 8 | **Equivalence.** `(W) ⟺` every naive-tight poset is a tower `⟺` `tight ⟺` tower with a `V₃` block (Thm 3.1) | **PROVED**, all `n` (modulo the lemmas of the other memos, all proved) |
| 9 | `(W) ⇒ B-I ⇒ Gap B`; hence `R2`, `R3` are **not** independent residues (Cor. 3.2) | **PROVED**, all `n` |
| 10 | `(W) ⟺ Gap A ∧ B-I` (Cor. 3.3) | **PROVED**, all `n` |
| 11 | **Structure of a wash-out**: `Q = V₃ ⊕ R`, `z` the chain bottom, `P = (2-antichain) ⊕ R`, unique interior pair at `1/2` mapped to `1/3` or `2/3`, `Γ/e = 1/2` (Thm 4.1) | **PROVED**, all `n` |
| 12 | `(W)` restricted to `\|Min(Q)\| = 2` `⟺` B-I (Prop. 4.5) | **PROVED**, all `n` |
| 13 | **(W) itself** | **OPEN.** Verified for all `\|P\| ≤ 9` (8 675 583 insertions, 54 hypotheses, 54 towers, 0 exceptions) and for the tight class at `|P| = 10` (order-11 census, 13 washing minima, 13 towers) |
| 14 | Faces: hypothesis count `= 2(A000930(n) − A000930(n−1))`, naive-`Q` count `= 3A000930(n) − 2A000930(n−1)` at every order `n = 3..10` | **COMPUTED**, exact at every order |

**The two-line summary.** The deformation caused by inserting one minimum below an up-set is now completely explicit — an exact mixture over the ideals of `D`, with star probabilities `μ(D∖up(r))/μ(D)` and a covariance tilt by the prefix statistic `γ` — and **(W) is exactly the statement that this tilt can destroy every interior pair of `P` only in the single configuration `Q = V₃ ⊕ R` with `z` the chain bottom.** That statement is *equivalent* to the Tower Lemma, so it is the whole hard direction in one-minimum form, not a part of it.

---

## 1. Setting, and what is reused

`Q` finite; `e(Q)` its number of linear extensions; `N(x,y)` the number with `x` before `y`; `λ(x,y) = N(x,y)/e(Q)`. `Q` is **naive-tight** iff no pair has `λ ∈ (1/3,2/3)`; **tight** adds `3 | e`, `e ≥ 3`, and a pair exactly at `1/3` or `2/3`. A **tower** is an ordinal sum of blocks `•` and `V₃` (`V₃` = one relation + one isolated point). `b(Q) = max{min(λ,1−λ)}` over incomparable pairs.

Reused without proof (all proved in `TOWER-LEMMA-ATTEMPT`, `TOWER-GAPB`, `TOWER-BI`, `TOWER-GAPA`): Prop. 1 (factor locality), Prop. 2 (unique minimum ⇒ `Q = •⊕(Q−m)`, `λ` preserved), Prop. 3 (two minima), Prop. 4 (no cyclic short triple), Prop. 5 (central split `Q = D_z ⊕ • ⊕ U_z`), Prop. 8 (position spread for towers), the **Tower Theorem** (`TOWER-GAPB` Thm 3.1: for a tower `R` and up-sets `A ∪ B = R`, `Q = {a,b} ∪ R` is naive-tight iff `{A,B} = {R, R∖{c}}`), `A5`'s **structural lemma** (`TOWER-GAPA` §2.5 steps 2–3: no poset with `|Min| ≥ 3` has all its minimum-deletions towers; machine-checked 9 754 posets of order ≤ 8, 0 exceptions), `K1`, `K2` (`TOWER-GAPA` §3), and `IH` (strong induction: every naive-tight poset of order `< n` is a tower).

**Notation for the insertion.** `P` finite, `C` an up-set of `P`, `D = P∖C` (an ideal), `Q = P ∪ {z}` with `z` below exactly `C`. `up(r)` denotes the up-closure of `r` *including* `r`; for a subset `A ⊆ P`, `μ(A) := μ(I(A))` where `I(A)` is the largest ideal of `P` contained in `A`. Note `z` is always a **minimal** element of `Q` (it has no predecessors), and `Q = P + z` is exactly the data "(poset `Q`, minimum `z`)" with `P = Q−z`, `C = up_Q(z)∖{z}` — the correspondence is a bijection, which is why `(W)`, `(W′)` are literally the same statement.

---

## 2. The deformation identities for a one-minimum insertion below an up-set

### 2.1 The gap bijection

**Lemma 2.1.** *For `L ∈ LE(P)` put `γ_D(L) = max{t : L[0..t−1] ⊆ D}` (`γ = 0` if `L[0] ∉ D`). Then*

```
LE(Q)  ≃  { (L,t) : L ∈ LE(P),  0 ≤ t ≤ γ_D(L) },        (L,t) ↦ L with z inserted in gap t,
```

*a bijection. Hence `e(Q) = Σ_L (γ_D(L)+1)`.*

*Proof.* Deleting `z` from an extension of `Q` leaves an extension of `P`, and inserting `z` into gap `t` of `L` is legal exactly when `z` precedes every element of `C`, i.e. when no element of `C` occurs among `L[0..t−1]`, i.e. `L[0..t−1] ⊆ D`. The position of `z` recovers `t`, so the map is injective, and every extension of `Q` arises. ∎

### 2.2 The prefix mass

**Theorem 2.2 (prefix mass).** *With `μ(D) = Σ_{J ideal of P, J ⊆ D} e(J)·e(P∖J)`,*

```
e(Q)  =  Σ_{L∈LE(P)} (γ_D(L)+1)  =  μ(D).
```

*Proof.* `Σ_L (γ(L)+1) = Σ_L #{t : 0 ≤ t ≤ γ(L)} = Σ_t #{L : I_t(L) ⊆ D}`, where `I_t(L) = L[0..t−1]` is an ideal. For an ideal `J` with `|J| = t`, `#{L : I_t(L) = J} = e(J)e(P∖J)`: an extension with prefix ideal `J` is the concatenation of an extension of `J` and one of `P∖J` (every element of `J` precedes every element of `P∖J` because `J` is an ideal). Summing over the ideals `J ⊆ D` gives the claim. ∎

### 2.3 The ideal-mixture identity

**Theorem 2.3 (mixture over ideals).** *Put `w_J = e(J)e(P∖J)/μ(D)` for each ideal `J ⊆ D`; the `w_J` are a probability distribution on the ideals of `D`. For `u,v ∈ P`,*

```
λ_Q(u,v)  =  Σ_{J ⊆ D, J ideal}  w_J · λ^{(J)}(u,v),
```

*where `λ^{(J)}(u,v)` equals `λ_J(u,v)` if `u,v ∈ J`; `λ_{P∖J}(u,v)` if `u,v ∉ J`; `1` if `u ∈ J ∌ v`; `0` if `u ∉ J ∋ v`.*

*Proof.* Sum `1[u<v in the extension]` over the pairs `(L,t)` of Lemma 2.1 and group by `J = I_t(L)`. Inserting `z` never changes the relative order of two elements of `P`, so the order of `u,v` in the extension is their order in `L`; and for a fixed ideal `J` with `|J| = t`, the extensions `L` with `I_t(L) = J` are exactly the concatenations of an extension of `J` with one of `P∖J`, uniformly. The four cases give the four values of `λ^{(J)}`. ∎

So the insertion below `C` is **exactly a mixture over the ideal lattice of `D`**, weighted by `e(J)e(P∖J)` — the one-up-set analogue of the two-term mixture `[(e+Y)λ_{Q−a} + (e+X)λ_{Q−b}]/(2e+X+Y)` of `TOWER-BI` Thm 3.4, and the exact "transport" behind `(W)`.

### 2.4 Star pairs, and the early-ness of `z`

**Corollary 2.4 (star formula).** *For `r ∈ P`:*

```
λ_Q(z,r)  =  1                                  if r ∈ C,
λ_Q(z,r)  =  μ(D∖up(r)) / μ(D)  =  Σ_{J ∌ r} w_J   if r ∈ D.
```

*Proof.* `z < r` unless `r ∈ D`; and for `r ∈ D`, `z` precedes `r` in the extension `(L,t)` iff `r ∉ I_t(L)`, so `λ_Q(z,r) = Σ_J w_J·1[r ∉ J]`. The ideals `J ⊆ D` with `r ∉ J` are exactly the ideals contained in `D∖up(r)` (a down-set), i.e. in `I(D∖{r}) = D∖up(r)`. ∎

**Corollary 2.5 (early-ness is monotone).** *If `r ≤ s` are both in `D`, then `λ_Q(z,r) ≤ λ_Q(z,s)`.*

*Proof.* `J` is a down-set and `r ≤ s`, so `s ∈ J ⇒ r ∈ J`; hence `{J ∋ s} ⊆ {J ∋ r}`, so `Pr[s ∉ J] ≥ Pr[r ∉ J]`, i.e. `λ_Q(z,s) ≥ λ_Q(z,r)`. ∎

(So `z` is *early*: the higher an element sits in `D`, the more often `z` precedes it. The opposite inequality — which one might guess from "`z` is below `C`" — is false; the machine caught the sign error, `w5_ident2.py` I7.)

### 2.5 The tilt identity and the wash-out budget

**Theorem 2.6 (tilt / covariance).** *Let `Γ = Γ(D) := μ(D) − e(P) = Σ_L γ_D(L) ≥ 0`. For `u,v ∈ P` with `u ⊥ v`,*

```
λ_Q(u,v) − λ_P(u,v)  =  (1/(e(P)+Γ)) · Σ_L γ_D(L)·(1[u<v in L] − λ_P(u,v))
                     =  (e(P)/(e(P)+Γ)) · Cov_{Unif LE(P)}( γ_D , 1[u<v] ).
```

*Proof.* `N_Q(u<v) = Σ_{L: u<v} (γ(L)+1) = N_P(u<v) + Γ_{u<v}` with `Γ_{u<v} = Σ_{L:u<v} γ(L)`; subtract `λ_P = N_P/e` and simplify. ∎

**Corollary 2.7 (wash-out budget).** *For every pair `u,v ∈ P`:*

```
| λ_Q(u,v) − λ_P(u,v) |  ≤  Γ/(e(P)+Γ).
```

*In particular a `(W)`-instance — `P` with an interior pair, `Q = P+z` naive-tight — must satisfy `Γ > e(P)/5`.*

*Proof.* `|Σ_L γ(L)(1[u<v]−λ_P)| ≤ Σ_L γ(L)·|1[u<v]−λ_P| ≤ Σ_L γ(L) = Γ` since `1[u<v] ∈ {0,1}` and `λ_P ∈ [0,1]`. For the second claim: if `(u,v)` is interior then `δ := min(λ_P−1/3, 2/3−λ_P) > 0`, and `λ_Q(u,v)` must leave the band, so `Γ/(e+Γ) ≥ δ`; as `δ ≤ 1/6` (the band has half-width `1/6`), `Γ ≥ (1/6)e/(1−1/6) = e/5`. ∎

**The budget is the whole difficulty.** `(W)` says: the tilt can move *every* interior pair of `P` out of `(1/3,2/3)` only if `Q` is a tower. Corollary 2.7 shows the tilt must be *large* — the extensions of `P` must typically begin inside `D`. In the realised instances (Theorem 4.1) `Γ/e = 1/2` exactly, twice the minimum required.

### 2.6 The case `|D| = 1`

**Corollary 2.8.** *If `D = {d}` (so `C = P∖{d}`, `d` a minimal element of `P`, and `Q` has exactly two minima `z,d`), then the ideals of `D` are `∅, {d}` and for all `u,v ∈ P∖{d}`,*

```
λ_Q(u,v) = [ e(P)·λ_P(u,v) + e(P−d)·λ_{P−d}(u,v) ] / ( e(P) + e(P−d) ),
λ_Q(z,d) = e(P) / ( e(P) + e(P−d) ).
```

*Proof.* Theorem 2.3 with the two ideals `∅` (weight `e(P)`) and `{d}` (weight `e(P−d)`), and Corollary 2.4 with `up(d) ∩ D = {d}`. ∎

This is the smallest case of the mixture, and it is a *two-minima* poset — i.e. it already belongs to B-I (Prop. 4.5).

### 2.7 Machine verification of §2

`w5_ident2.py 6` checks, for **every** poset `P` of order `2..6` and **every** ideal `D` of `P`, by brute-force enumeration of `LE(P)` and `LE(Q)` with exact `Fraction` arithmetic:

```
  I1 gap bijection   : 6375 / 0        I5 tilt identity   : 6375 / 0
  I2 prefix mass     : 6375 / 0        I6 |D|=1 two-term  :  914 / 0
  I3 ideal mixture   : 6375 / 0        I7 monotone star   : 6375 / 0
  I4 star formula    : 6375 / 0
```

(instances / failures; `I3` and `I4` are checked on **every pair**, not a sample). The fast classifier used for the big sweep is validated against desk 4's `tl.py` on all 19 448 posets of order 3–8 (`w5_validate.py` V1: 0 mismatches in `T` and in the naive flag).

---

## 3. (W) is the Tower Lemma

### 3.1 The equivalence

**Theorem 3.1.** *Assume Prop. 1, Prop. 2, the Tower Theorem, `K1`/`K2`, and A5's structural lemma. Then the following are equivalent:*

1. **(W)** (as stated in the header);
2. *every naive-tight poset is a tower;*
3. *`Q` is tight `⟺` `Q` is a tower of `•`/`V₃` with at least one `V₃` block.*

*Proof.* (2 ⇒ 1) is immediate: `(W)`'s conclusion is "`Q` is a tower", and `Q` is naive-tight. (1 ⇒ 2) is a strong induction on `n = |Q|` with hypothesis `IH`: every naive-tight poset of order `< n` is a tower. Let `Q` be naive-tight of order `n`.

* **`|Min(Q)| = 1`.** By Prop. 2, `Q = • ⊕ (Q−m)` and `λ_Q = λ_{Q−m}` on `Q−m`, so `Q−m` is naive-tight of order `n−1`, hence a tower by `IH`; then `Q` is a tower.
* **`|Min(Q)| = 2`**, minima `a,b`, `R = Q∖{a,b}`, and `A' = up(a)∩R ∖ up(b)`, `B' = up(b)∩R ∖ up(a)` as in `TOWER-BI`. If `Q` is a tower then `Q = V₃ ⊕ Q'` and `R = • ⊕ Q'` is a tower, hence naive-tight. So assume `Q` is not a tower. By `(W″)`, both `Q−a` and `Q−b` are naive-tight; they have order `n−1`, hence are towers by `IH`. Now `Min(Q−a) = {b} ∪ Min(A')` — an element of `R` is minimal in `Q−a` exactly when it has no predecessor in `R` and is not above `b` — and a tower has at most two minima, so `|Min(A')| ≤ 1`; symmetrically `|Min(B')| ≤ 1`. If `Min(A') = ∅`, then `b` is the unique minimum of `Q−a`, so `Q−a = • ⊕ R` (Prop. 2) is a tower, hence `R` is a tower and naive-tight; the same if `Min(B') = ∅`. Otherwise `Min(A') = {m₁}`, `Min(B') = {m₂}`, and `K2` gives `Q = ({a<m₁} ⊔ {b<m₂}) ⊕ S` with `λ(a,b) = 1/2` — contradicting that `Q` is naive-tight. Hence in every branch `R` is naive-tight, so `R` is a tower by `IH` (order `n−2`), and the Tower Theorem gives `{A,B} = {R, R∖{c}}`, i.e. `Q = V₃ ⊕ (R−c)` — a tower.
* **`|Min(Q)| ≥ 3`.** A tower has at most two minima (each block contributes at most two, and ordinal sums add them), so `Q` is not a tower. By `(W″)` — the contrapositive of `(W)` — `Q−m` is naive-tight for every minimum `m`; each has order `n−1 < n`, hence is a tower by `IH`. But A5's structural lemma says that no poset with `|Min| ≥ 3` has all its minimum-deletions towers. Contradiction, so this case is empty.

Hence `Q` is a tower in all cases, proving (2). Finally (2) ⟺ (3): `tower ⇒ tight` is Theorem A of the tower memo, and `tight ⇒ naive-tight` is immediate. ∎

**Corollary 3.2 (`(W) ⇒ B-I ⇒ Gap B`, and R2/R3 are not independent).** *(W) implies the interior-pair inheritance statement B-I of `TOWER-BI`, hence Gap B, hence the residues R2 and R3 of that memo.*

*Proof.* Let `Q` be naive-tight with exactly two minima `a,b` and `R = Q∖{a,b}`, and suppose `R` has an interior pair. If `Q` is a tower then `Q = V₃⊕Q'` and `R = •⊕Q'` is a tower, hence naive-tight by Theorem A — contradiction. So `Q` is not a tower, `(W″)` makes `Q−a` and `Q−b` naive-tight, and both are towers by `IH` (order `n−1`). Then the argument of Theorem 3.1's `|Min| = 2` case applies verbatim: either `Min(A') = ∅`, in which case `Q−a = •⊕R` is a tower and `R` is a tower (hence naive), or `Min(A') = {m₁}` and `Min(B') = {m₂}` and `K2` gives `λ_Q(a,b) = 1/2`, contradicting naive-tightness. Hence `R` is naive-tight — which is exactly B-I, with no appeal to any statement outside `{P1, P2, K2, IH}`. `TOWER-BI` Theorem 4.1 and Remark 4.2 give `B-I ⟺ Gap B`, and `TOWER-BI` §6 decomposes B-I into `K6 + R2` (R3 being the thin shuffle residue); all of these are therefore consequences of `(W)`. ∎

**Corollary 3.3 (`(W) ⟺ Gap A ∧ B-I`).** *Given the lemmas above, `(W)` is equivalent to the conjunction of Gap A and B-I.*

*Proof.* `(W) ⇒ Gap A` is Theorem A5 of `TOWER-GAPA` (steps 1–3 use nothing but `(W)` and `IH`), and `(W) ⇒ B-I` is Cor. 3.2. Conversely Gap A `∧` B-I gives, by the induction of `TOWER-BI` §8 (central split, then `|Min| = 2` via B-I + Tower Theorem, `|Min| ≥ 3` via Gap A), that every naive-tight poset is a tower, which is `(W)` by Theorem 3.1. ∎

**Corollary 3.4 (bookkeeping correction; Lean shape).** *The `TOWER-GAPA` §7 state "`tight ⇒ tower ⟺ (W) + R2 + R3`" is true but misleading: since `(W)` alone implies B-I and hence Gap B, the honest one-line state is*

```
                     tight  =>  tower   <=>   (W)          (one statement, not three)
```

*and the Lean development needs exactly **one** `sorry`, not three. `case_beta_general` and `cross_shuffle` become theorems conditional on `washout`.*

**Remark 3.5 (why this is not a trick).** The equivalence is not formal: the content of `(W) ⇒` theorem is the *three-case analysis* of the proof above —

* unique minimum: Prop. 2 alone;
* two minima: `(W″)` + `IH` makes the two one-deletions towers, then `Min(Q−a) = {b} ∪ Min(A')` bounds `|Min(A')| ≤ 1`, the empty branch makes `Q−a = •⊕R` a tower, and the two-singleton branch is killed by `K2` (`λ(a,b) = 1/2`);
* three or more minima: `(W″)` + `IH` + A5's structural lemma.

Each case is a genuine structural statement, and none of them is a restatement of `(W)`. (The first draft of this proof took the false shortcut "`b` is the unique minimum of `Q−a`"; the machine check `w5_k2check.py` — `Min(Q−a) = {b} ∪ Min(A')` on all 68 119 two-minima posets of order ≤ 9, 0 failures — is what the corrected argument rests on.) What the equivalence *does* say is that no *weaker* statement can be extracted from `(W)`: any proof of `(W)` is a proof of the whole hard direction.

---

## 4. What is proved unconditionally about (W)

### 4.1 The vacuous cases

**Proposition 4.1.** *`(W)` holds trivially (hypothesis false or conclusion automatic) whenever `C = ∅`, `C = P`, `|Min(Q)| = 1`, or `P` is naive-tight.*

*Proof.* `C = P` ⟺ `z` is the unique minimum ⟺ `Q = •⊕P` ⟺ `λ_Q = λ_P` on `P` (Prop. 2), so `P` interior ⇒ `Q` not naive-tight. `C = ∅` ⇒ `Q = {z} ⊔ P` and every pair of `P` keeps its probability (`z` is inserted uniformly in all gaps, and the shuffle of a point does not change pair orders), so again `P` interior ⇒ `Q` interior. `P` naive-tight ⇒ hypothesis false. ∎

So the substance of `(W)` lies entirely in the case `∅ ≠ C ≠ P` with `P` non-naive-tight.

### 4.2 The structure of a wash-out: delete the chain bottom of a `V₃`

**Theorem 4.1 (the only wash-out).** *Let `Q = P + z` be a `(W)`-instance (so `Q` is naive-tight and `P = Q−z` has an interior pair) and suppose `Q` is a tower. Then:*

```
(i)    Q = V₃ ⊕ R   with R a tower, and z is the CHAIN BOTTOM of the first block;
(ii)   P = Q − z = (2-antichain) ⊕ R;
(iii)  P has exactly one interior pair (the 2-antichain pair) and λ_P = 1/2 on it;
       in Q that pair sits at exactly 1/3 or 2/3;
(iv)   D = P∖C = {x} (x the isolated point of the first block), Γ = e(P)/2,
       μ(D) = 3e(P)/2,  and the tilt ratio is Γ/(e+Γ) = 1/3.
```

*Proof.* `z` is minimal in `Q`. In a tower the minimal elements are the minima of the first block, so `z` lies in the first block. If the first block were `•`, then `z` would be the unique minimum, `Q = • ⊕ P`, and `λ_P = λ_Q` on `P` (Prop. 2), contradicting that `P` has an interior pair. So the first block is `V₃ = {x isolated, y < w}` and `z` is one of its two minima.
If `z = x` (the isolated point), then `P = Q−z = (2-chain) ⊕ R` is a tower, so every pair of `P` has value in `{0,1,1/3,2/3}` (Theorem A) and `P` has no interior pair — contradiction. Hence `z = y`, the chain bottom ✓ (i).
Then `P = Q−y` consists of `x, w` and `R` with `x ⊥ w`, both below `R`, and no other relations: `P = (2-antichain {x,w}) ⊕ R` ✓ (ii). The pair values of `P`: `λ_P(x,w) = 1/2` (a 2-antichain is ordered `1/2`–`1/2`); pairs inside `R` are `R`'s values, and `R` is a tower (a factor of the tower `Q`), hence in `{0,1,1/3,2/3}`; cross pairs are `0` or `1`. So `(x,w)` is the unique interior pair ✓ (iii); in `Q = V₃⊕R`, `λ_Q(x,w) = 2/3` and `λ_Q(w,x) = 1/3` (the two values of `V₃`), which is (iii)'s second claim. Finally `C = up_Q(z) = {w} ∪ R`, so `D = {x}`, and `μ({x}) = e(∅)e(P) + e({x})e(P∖{x}) = e(P) + e(R) = 3e(P)/2` (as `e(P) = 2e(R)`), giving `Γ = e(P)/2` and `Γ/(e+Γ) = 1/3` ✓ (iv). ∎

**Corollary 4.2 (the exact form of (W)).** *`(W)` is equivalent to the statement*

```
  every (P,C) with Q = P + z naive-tight and P interior has (P,C) = ( (2-antichain)⊕R , {w}∪R )
  for some tower R — i.e. Q = V₃ ⊕ R with z the chain bottom of the bottom block.
```

*In particular the hypothesis set of `(W)` is, conjecturally, exactly the family "delete the chain bottom of the bottom `V₃`", with the numerics*

```
   #(W)-instances at |P| = n−1  =  2 · ( A000930(n) − A000930(n−1) )
   #(P,C) with Q naive-tight of order n  =  3·A000930(n) − 2·A000930(n−1)
```

*(the factor 2 because the 2-antichain has two elements, either of which can be the chain bottom — the two `(P,C)` descriptions of the same `Q`). Both identities are verified exactly at every order `n = 3..10` in §5.*

**Remark 4.3.** Theorem 4.1 also shows that the *only* wash-out in the whole tower family moves a probability from exactly `1/2` to exactly `1/3` (or `2/3`): there is no wash-out of a pair at `2/5` or `3/7`, because those values do not occur in a `2-antichain ⊕ tower`. This is the precise sense in which `(W)` "looks rigid": its instances have no freedom at all.

### 4.3 The central reduction

**Proposition 4.4 ((W) reduces to central-free posets).** *Suppose `Q = P+z` is a `(W)`-instance (naive-tight, `P` interior) and `Q` has a central element `c` (one comparable with every element). Then `Q` is a tower, assuming `(W)` at all orders `< |Q|`.*

*Proof.* By Prop. 5, `Q = A ⊕ • ⊕ B` with `A = {x : x<c}`, `B = {y : y>c}`. `z` is minimal, so `z ∈ A`; and `B` is a factor of `Q`, hence naive-tight (Prop. 1). `P = Q−z = (A−z) ⊕ • ⊕ B`, so `λ_P = λ_B` on `B`, and `λ_P = λ_{A−z}` on `A−z`. If `P`'s interior pair lay in `B`, then `B` would be non-naive, contradiction; hence `A−z` has an interior pair. Now `A = (A−z) + z` below the up-set `up_A(z) = C∩A` is itself a one-minimum insertion, `A` is naive-tight (a factor of `Q`), and `|A| < |Q|`; so `(W)` at order `|A|` gives that `A` is a tower. Also `B` is naive-tight of order `< |Q|`, hence a tower by `IH`. Therefore `Q = A ⊕ • ⊕ B` is a tower. ∎

So the residue can be taken to be **central-free**, which is the Core-Lemma form of `TOWER-LEMMA-ATTEMPT` §5: `(W)` reduces (by induction on the order) to `(W)` for posets with no element comparable to all others.

### 4.4 The two-minima case is B-I

**Proposition 4.5.** *`(W)` restricted to instances with `|Min(Q)| = 2` is equivalent to B-I (interior-pair inheritance for the two-minima deletion).*

*Proof.* (⇒) is the proof of Cor. 3.2, whose inputs are only `(W)`, `(W″)`, `IH` and `K2` — all two-minima statements. (⇐) Assume B-I and let `Q = P+z` be a `(W)`-instance with `Min(Q) = {z,b}`. By B-I applied to the two-minima poset `Q`, `R = Q∖{z,b}` is naive-tight; it has order `n−2 < n`, hence is a tower by `IH`, and the Tower Theorem gives `Q = V₃ ⊕ (R−c)`. So `Q` is a tower, which is `(W)`'s conclusion. ∎

*(Note: the naive step "`P = Q−z` has the unique minimum `b`, so `P = •⊕R`" is **false** in general — elements of `Min(R)` lying above only `a` are minimal in `Q−a` too. That is why the proof of `(W) ⇒ B-I` above runs through `(W″)` and `K2` rather than through `P` directly; the correction matters, and the machine data (54/54 hypotheses with `Q = V₃⊕R`) is consistent with the corrected statement.)*

So `(W) = ` [Gap A] `∧` [B-I], exactly as Cor. 3.3 says, with the two-minima part being precisely the B-I residue of `TOWER-BI` (`K6 + R2 + R3`).

---

## 5. Machine verification

### 5.1 Method, gates, and soundness of the filters

Three independent implementations are used and cross-checked:
* `w5_lib.py` / `w5_fast.py` — exact pair counts over the ideal lattice (`N(x<i) = Σ_{D ideal, x∈D, i minimal in Q∖D} e(D)e(Q∖D∖{i})`), the classifier used for the sweep;
* desk 4's `tl.py` — the full `2^n` ideal/filter DP; `w5_validate.py` V1 compares `T` and the naive flag on **all 19 448 posets of order 3–8: 0 mismatches**;
* the frozen core — used only for the order-11 census (§5.3).

The sweep enumerates every poset `P` of order 2..9 from the exhaustive bins (`Σ_P #downsets(P) = 605 059` at `|P| ≤ 8`, matching desk 4's gate *exactly*, and `8 070 524` at `|P| = 9`), every ideal `D` of each, builds `Q`, and tests two **sound** prefilters before the exact classification:

* **(S) star filter.** By Cor. 2.4, `λ_Q(z,r) = 1 − ν(D,r)/μ(D)` with `ν(D,r) = μ(D) − μ(D∖up(r))`; prune unless every `r ∈ D` has `λ_Q(z,r) ∉ (1/3,2/3)`, i.e. unless `μ/3 < ν < 2μ/3` fails for all `r`.
* **(G) budget filter.** By Cor. 2.7, if `Γ/(e+Γ) < δ(u,v)` for some interior pair `(u,v)` of `P` (with `δ` the distance of `λ_P` from the band boundary, compared in **exact integer arithmetic**), that pair survives into `Q`, so `Q` is not naive-tight; prune.

Soundness is verified by direct classification of **every** `(P,C)` pair at `|P| ≤ 7` with no pruning at all (`w5_validate2.py`): 54 721 pairs, **star_unsound = 0, gamma_unsound = 0**, and the counters reproduce desk 4's numbers exactly (`naive = 4, 9, 15, 25, 40, 61`; `hyp = 2, 4, 6, 10, 16, 24`).

The three set identities on which the corrected `|Min(Q)| = 2` branch of Theorem 3.1 rests are checked separately (`w5_k2check.py`) on **all 68 119 two-minima posets of order ≤ 9**: `Min(Q−a) = {b} ∪ Min(A')`, `Min(Q−b) = {a} ∪ Min(B')`, and `Min(A') = ∅ ⇒ b < R` — **0 failures** (16 563 instances of `Min(A') = ∅`, 29 036 of `Min(B') = ∅`, 10 224 with both singletons, i.e. in `K2`'s hypothesis).

### 5.2 Faces: every `(P,C)` pair, `|P| = 2..9`

(`w5_sweep3.py` per level, aggregated by `w5_faces.py`; `n` is `|Q| = |P|+1`.)

```
| P| |  pairs   | star | gamma | naive Q | W_hyp | towers | counter | A000930(n) |
|  2 |        7 |    5 |     4 |       4 |     2 |      2 |       0 |     2      |
|  3 |       28 |   15 |    12 |       5 |     2 |      2 |       0 |     3      |
|  4 |      135 |   63 |    46 |       6 |     2 |      2 |       0 |     4      |
|  5 |      766 |  283 |   192 |      10 |     4 |      4 |       0 |     6      |
|  6 |    5 439 |1 620 |   979 |      15 |     6 |      6 |       0 |     9      |
|  7 |   48 346 |11 653| 6 480 |      21 |     8 |      8 |       0 |    13      |
|  8 |  550 338 |110 889|58 929|      31 |    12 |     12 |       0 |    19      |
|  9 |8 070 524 |1 391 406|731 864|    46 |    18 |     18 |       0 |    28      |
| Σ |8 675 583 |1 515 934|798 506|    138 |    54 |     54 |       0 |            |
```

`naive_Q` at `|P| ≤ 8` is **92**, reproducing `TOWER-GAPA` §4.3's table exactly; `W_hyp = 36` and `W_hyp_tower = 36` reproduce its gate. The totals are **8 675 583 insertions, 138 naive-tight results (all towers), 54 hypotheses, 54 towers, 0 counterexamples, 0 naive-tight non-towers**.

**The faces are exactly the structural prediction** (`w5_formulas.py`):

```
| Q order n | A000930(n) | naive Q | 3A(n)-2A(n-1) | W_hyp | 2(A(n)-A(n-1)) |
|     3      |      2     |    4    |       4       |   2   |        2       |
|     4      |      3     |    5    |       5       |   2   |        2       |
|     5      |      4     |    6    |       6       |   2   |        2       |
|     6      |      6     |   10    |      10       |   4   |        4       |
|     7      |      9     |   15    |      15       |   6   |        6       |
|     8      |     13     |   21    |      21       |   8   |        8       |
|     9      |     19     |   31    |      31       |  12   |       12       |
|    10      |     28     |   46    |      46       |  18   |       18       |
                                    (every entry agrees)
```

So not only is there no counterexample: the *set of hypotheses* has exactly the size Corollary 4.2 predicts, at every order.

**The structure of every hypothesis** (`w5_faces.json`): 54/54 have
`first block = V₃` (so `Q = V₃⊕R` and `|Min(Q)| = 2`), 54/54 have **exactly one** interior pair in `P`, 54/54 have `λ_P = 1/2` on it, and 54/54 have `λ_Q ∈ {1/3, 2/3}` on it — Theorem 4.1 (i)–(iii), confirmed instance by instance.

### 5.3 The `|P| = 10` layer via bin+core

`desk13q_w.exe lvl10.bin 10 0 3000000 t w5-core11-witness.bin` (parent = **all** 2 567 284 posets of order 10, i.e. the complete level bin):

```
parents=2567284 k=10 raw=563701582 orbits=484731591 accepted=46749427 raw/acc=12.058
   ... tight=40 emitted=40 sec=114.247 maxb=0/2567284/11988791/32193352 tightb=0/27/13/0
```

`accepted = 46 749 427 = A000112(11)`: the one-point-extension enumeration produces **every** order-11 poset exactly once, so `tight = 40` is the complete tight census at order 11, and `40 = A000930(11) − 1`. Decoding the 40 witnesses (`w5_core11.py`):

```
witnesses 40 / 40 tight, 40 / 40 naive-tight, 40 / 40 towers (types listed, all V3/point towers)
minima total 53;  washing minima (Q-z has an interior pair) 13;  of these towers 13;  violations 0
washings per witness:  {0, 1}          minima per witness: {1, 2}
```

and `13 = A000930(11) − A000930(10) = 41 − 28` exactly — the `(P,C)`-count would be `26`, matching Cor. 4.2's formula at `|P| = 10`. So **(W) holds at `|P| = 10` for every `Q` whose `b`-value is `1/3`** (the tight class), with the structurally predicted count.

### 5.4 Independent cross-checks, and what the verification does not do

**Q-side censuses.** An entirely different enumeration — every poset `Q` of order `n` from `lvl{n}.bin`, classified directly, no up-set enumeration — gives

```
order 8 : 16 999 posets, naive-tight 13 = A000930(8), all towers, (Q,z)-instances 4, violations 0
order 9 : 183 231 posets, naive-tight 19 = A000930(9), all towers, (Q,z)-instances 6, violations 0
```

and `4 = A000930(8) − A000930(7)`, `6 = A000930(9) − A000930(8)`, matching the `(P,C)`-counts `8 = 2·4`, `12 = 2·6` of §5.2. (Read: `w5-census8-OUTPUT.txt`, `w5-census9-OUTPUT.txt`.)

* `|P| ≤ 9` is **exhaustive and unconditional**.
* `|P| = 10` is verified **for the tight class** — every order-11 poset with a pair at exactly `1/3` or `2/3`. The only order-11 naive-tight posets not covered are those with `0 < b(Q) < 1/3` strictly (all pairs strictly outside the band but no pair *at* the boundary). Such posets do not exist at any order `≤ 9`: the censuses above find `naive = 13, 19 = A000930(8), A000930(9)`, all towers, and every tower value is in `{0, 1, 1/3, 2/3}`. Excluding them at order 11 is exactly the sharp form of the `1/3`–`2/3` conjecture (`b(Q) ≥ 1/3` for every non-chain), which is open (best general constant `(5−√5)/10 ≈ 0.2764`, Brightwell–Felsner–Trotter 1995) — and strictly weaker than the Tower Lemma.
* No order-11 `b`-census is attempted: the core's mode `t` counts *tight* posets only, and a Python `b`-census at order 11 is 46.7 M posets — at the measured order-10 rate of the exact classifier (0.97 ms/poset) about 13 hours, outside this desk's compute window. The `|P| = 10` layer is therefore reported as **tight-class complete**, with the residual class named exactly.

---

## 6. The exact residue

```
   (W)   <=>   " every naive-tight poset is a tower "                        [Thm 3.1]
         <=>   Gap A  ∧  B-I                                                [Cor. 3.3]
         <=>   ( Gap A )  ∧  ( K6 + R2 + R3 )                               [TOWER-BI §6]
```

**R2 / R3 verdict lines (the question the brief asks explicitly).**

```
 R2  (Case-beta for a general R, TOWER-BI §6)   :  NOT an independent residue.
     (W) => B-I => Gap B => R2, and the proof of (W) never uses R2.  R2 is a theorem
     conditional on (W); nothing is gained by proving R2 separately.
 R3  (C = empty, every R-interior pair crossing) :  NOT an independent residue either.
     Same chain: (W) => B-I closes the cross-shuffle case as well (TOWER-BI Thm 4.1
     preserves the within-side pairs, and under (W) the crossing case never occurs in a
     naive-tight Q that has a washing minimum).  R3 is a theorem conditional on (W).
 => the programme's residue is ONE statement, (W), not three.  [Cor. 3.2, Cor. 3.4]
```

**(W) is not a weakening of the programme's target; it is the target.** Consequently:

* No proof of `(W)` can be easier than the `1/3`–`2/3` equality case. In particular the `TOWER-GAPA` framing "the single remaining input" is correct, but the three-sorry list of that memo (`washout`, `case_beta_general`, `cross_shuffle`) is one sorry: the latter two are theorems conditional on `washout` (Cor. 3.2).
* What *is* new and usable: the identity family of §2 is unconditional and gives, for any future attempt, the exact object to bound — the covariance of the prefix statistic `γ_D` with the pair indicator, with budget `Γ/(e+Γ)`, and the star probabilities `μ(D∖up(r))/μ(D)`. Any proof of `(W)` must show that a large tilt (`Γ > e/5`, Cor. 2.7) plus all star pairs extreme forces `D` to be a single isolated point of a `2-antichain ⊕ tower` (Theorem 4.1). That is a genuinely constrained target: the instances have `Γ/e = 1/2`, `D = {x}`, one interior pair at `1/2`, and no freedom.
* The verification boundary is exact: `|P| ≤ 9` unconditional (8 675 583 insertions, 54/54), `|P| = 10` for the tight class (13/13 washing minima), and the single uncovered class at `|P| = 10` is "order-11 naive-tight with `0 < b < 1/3`", which is a *different* open problem (the sharp `1/3`–`2/3` constant), not a gap in `(W)`'s own logic.

**Remaining distance from today's state to the complete theorem, exactly.**

```
  what is needed                       status after this memo
  ------------------------------------------------------------------------------
  (W)                                  OPEN;  = the theorem (Thm 3.1)
    = Gap A  ∧  B-I                    OPEN;  two statements (Cor. 3.3)
    = Gap A  ∧  K6 ∧ R2 (+ R3)         OPEN;  TOWER-BI §6
  the instances of (W)                 CLASSIFIED: exactly the V3 chain-bottom
                                       deletions, P unique interior pair at 1/2
                                       (Thm 4.1, Cor. 4.2)
  (W) at |P| <= 9                      VERIFIED 8 675 583 insertions, 54/54
  (W) at |P| = 10, tight class         VERIFIED 13/13 (complete order-11 census)
  (W) at |P| = 10, sub-tight class     OPEN, but this is the sharp 1/3-2/3 constant,
                                       not (W)'s own logic
  new lemmas still needed              ZERO beyond (W) itself
```

So the distance is exactly the distance to `(W)`, and `(W)` is the equality case of the `1/3`–`2/3` conjecture in one-minimum form. The gain of this memo is that the distance is now *finite and concrete*: the statement to prove has a classified instance family (Theorem 4.1), an explicit deformation formula to bound (Theorem 2.6 with budget Cor. 2.7), and a sharp decomposition into the two named open statements Gap A and B-I.

**Where a proof would have to go.** By Theorem 4.1 and Prop. 4.4, it suffices to prove: *a central-free naive-tight `Q` with a minimum `z` such that `Q−z` has an interior pair is `V₃^k`*. Equivalently, by Cor. 3.3, Gap A plus B-I; equivalently Gap A plus `K6 + R2 + R3`; equivalently the Core Lemma of `TOWER-LEMMA-ATTEMPT` §5. Each of these is a known open statement, and none is implied by anything in the present family of memos.

---

## 7. Lean plan

**Files** (namespace `Shop4.Tower`, Mathlib, `Fintype`/`Finset` throughout):

| file | contents | status |
|---|---|---|
| `Tower/Block.lean` | `inductive Block \| point \| v3`; the ordinal-sum type `B : List Block ↦ Poset`; `linExts`, `e`, `N`, `lam`, `NaiveTight`, `IsTower`, `HasInteriorPair` | definitions |
| `Tower/Elementary.lean` | Prop. 1 (factor locality), Prop. 2 (unique minimum), Prop. 3 (two minima), Prop. 4 (cyclic triple, `fin_cases`), Prop. 5 (central split), Prop. 8 (position spread) | proved, no `sorry` |
| `Tower/Insertion.lean` | Lemma 2.1 as an `Equiv` `linExts (insertBelow P C) ≃ Σ L : linExts P, Fin (γ L + 1)`; Thm 2.2 `e_insertBelow : e Q = mu D`; Thm 2.3 `lam_insertBelow_eq_sum`; Cor. 2.4 `lam_z_r`; Cor. 2.5 `mono_z`; Thm 2.6 `tilt_identity`; Cor. 2.7 `washout_budget` | proved, no `sorry` |
| `Tower/TowerTheorem.lean` | `TOWER-GAPB` Thm 3.1 (first-block table + prefix spread; the `O_j ∈ {2,3,4}` finite check is `decide`) | proved, no `sorry` |
| `Tower/GapA.lean`, `Tower/K6.lean` | A5's structural lemma (case bash on `V₃ ⊕ R''`), K1, K2 | proved, no `sorry` |
| `Tower/Washout.lean` | `def Washout : Prop := ∀ (P) (C : UpSet P), NaiveTight (insertBelow P C) → HasInteriorPair P → IsTower (insertBelow P C)`; `theorem washout_iff_tower : Washout ↔ ∀ Q, NaiveTight Q → IsTower Q` (Theorem 3.1); `theorem washout_imp_BI : Washout → B-I` (Cor. 3.2) | proved **from** `Washout`; `Washout` itself is the one `sorry` |
| `Tower/Main.lean` | `theorem tight_iff_tower_of_washout (h : Washout) (Q) : Tight Q ↔ ∃ B, IsTowerWithV3 Q B`; then `theorem tight_iff_tower := tight_iff_tower_of_washout washout` | one `sorry` (`washout`) |

**Build shape.** `lake build` with Mathlib; the only `sorry` is `Shop4.Tower.Washout.washout`, and `#print axioms tight_iff_tower` should show `sorryAx` on that single declaration. The honest PR states:
* `tower_tight` (Theorem A) and `tight_iff_tower_of_washout` (the reduction) as theorems;
* `washout_iff_tower` (Theorem 3.1) as the equivalence that identifies the conjecture with `Washout`;
* `Washout` as the single open statement, with the computational certificate of §5 (all `|P| ≤ 9`, plus the tight class at `|P| = 10`) attached as a `native_decide`-free certificate description, not as a proof.

The finite case bashes the Lean proof needs are small and decidable: the six-order table of Prop. 4, the first-block table of the Tower Theorem, `O_j ∈ {2,3,4}`, and A5's two cases. Everything else is `Finset` cardinality algebra and `ring`.

---

## 8. Ledger of claims

| # | claim | status |
|---|---|---|
| 1 | Gap bijection `LE(Q) ≃ {(L,t) : t ≤ γ_D(L)}` (Lemma 2.1) | **PROVED** |
| 2 | `e(Q) = Σ_L(γ+1) = μ(D) = Σ_{J⊆D} e(J)e(P∖J)` (Thm 2.2) | **PROVED** + 6 375/6 375 |
| 3 | Ideal mixture `λ_Q(u,v) = Σ_J w_J λ^{(J)}(u,v)` (Thm 2.3) | **PROVED** + 6 375/6 375 (all pairs) |
| 4 | Star formula `λ_Q(z,r) = μ(D∖up(r))/μ(D)` (Cor. 2.4) | **PROVED** + 6 375/6 375 |
| 5 | Monotone early-ness `r ≤ s ⇒ λ_Q(z,r) ≤ λ_Q(z,s)` (Cor. 2.5) | **PROVED** + 6 375/6 375 |
| 6 | Tilt/covariance identity (Thm 2.6) | **PROVED** + 6 375/6 375 |
| 7 | Budget `|λ_Q − λ_P| ≤ Γ/(e+Γ)`; `(W)`-instance ⇒ `Γ > e/5` (Cor. 2.7) | **PROVED** |
| 8 | `|D| = 1` two-term mixture (Cor. 2.8) | **PROVED** + 914/914 |
| 9 | `(W) ⟺` naive-tight ⇒ tower `⟺` tight ⟺ tower (Thm 3.1) | **PROVED** |
| 10 | `(W) ⇒ B-I ⇒ Gap B`; R2, R3 not independent (Cor. 3.2) | **PROVED** |
| 11 | `(W) ⟺ Gap A ∧ B-I` (Cor. 3.3) | **PROVED** |
| 12 | Structure of a wash-out (Thm 4.1) + exact hypothesis count `2(A(n)−A(n−1))` (Cor. 4.2) | **PROVED** + 54/54 instances, exact at `n = 3..10` |
| 13 | Central reduction (Prop. 4.4); two-minima case ⟺ B-I (Prop. 4.5) | **PROVED** |
| 14 | `(W)` for all `\|P\| ≤ 9` | **VERIFIED** — 8 675 583 insertions, 54 hypotheses, 54 towers, 0 exceptions |
| 15 | `(W)` at `\|P\| = 10`, tight class | **VERIFIED** — order-11 census complete (`accepted = A000112(11)`), 40/40 towers, 13/13 washing minima towers, `13 = A000930(11)−A000930(10)` |
| 16 | `(W)` at `|P| = 10`, strict class `0 < b < 1/3` | **OPEN** — this is the sharp `1/3`–`2/3` constant, a different open problem |
| 17 | `(W)` for all `n` | **OPEN** — equivalent to the Tower Lemma (Thm 3.1); no weaker proof can exist |

---

## 9. Reproduction

```bash
cd C:/Users/user/shop4/data/tower-lemma-1206

python w5_probe.py            # mu vs brute force on all posets n<=6; pair-count gate 605059 (7 s)
python w5_validate.py 8 6 6   # V1 fast vs tl.classify (19448 posets, 0 mismatches); V2/V3
python w5_validate2.py 7      # soundness of both prefilters, every (P,C) at |P|<=7 (5 s)
python w5_ident2.py 6         # identities I1-I7, exact Fractions, 6375 insertions (7 s)
python w5_faces.py            # faces table |P|=2..9 (runs 2..7, reads 8,9 partials)
python w5_formulas.py         # the structural count identities 3A(n)-2A(n-1), 2(A(n)-A(n-1))
python w5_census.py 8         # Q-side census order 8: naive 13 = A000930(8), W_inst 4
python w5_census.py 9         # Q-side census order 9: naive 19 = A000930(9), W_inst 6
python w5_k2check.py          # Min(Q-a) = {b} u Min(A') etc., 68119 two-minima posets

# production sweeps (chunked, resumable; ~13 s for |P|=8, ~242 s for |P|=9)
python w5_sweep3.py 8 2000 > w5-sweep8-OUTPUT.txt 2>&1
python w5_sweep3.py 9 2000 > w5-sweep9-OUTPUT.txt 2>&1

# |P| = 10 layer (core, 114 s)
C=/c/Users/user/shop4/data/theattempt-1213q/desk13q_w.exe
$C "C:/Users/user/shop4/data/fence-1206/lvl10.bin" 10 0 3000000 t \
   "C:/Users/user/shop4/data/tower-lemma-1206/w5-core11-witness.bin"
python w5_core11.py           # 40 witnesses: 40 towers, 13 washing minima, 13 towers
```

**Gates.** `Σ_P #downsets(P) = 605 059` at `|P| ≤ 8` (desk 4's `ga_washout.py` count, exact match) and `8 070 524` at `|P| = 9`; `naive_Q = 92` and `W_hyp = 36` at `|P| ≤ 8` (desk 4's table, exact match); `A000112(11) = 46 749 427` accepted children in the order-11 census; `tight = 40 = A000930(11) − 1`; `naive_Q = 3A000930(n) − 2A000930(n−1)` and `W_hyp = 2(A000930(n) − A000930(n−1))` at every order `3..10`; identity checks I1–I7 with 0 failures; prefilter soundness with 0 unsound prunes.

**Runtimes (this box, wall clock):** `w5_sweep3.py 8` 13 s; `w5_sweep3.py 9` 242 s; core order-11 census 114 s; `w5_ident2.py 6` 7 s; `w5_validate2.py 7` 5 s; `w5_probe.py` 7 s; `w5_faces.py` 1.2 s plus the 2..7 sweeps.
