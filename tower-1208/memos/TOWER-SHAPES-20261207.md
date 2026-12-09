# TOWER-SHAPES — the two gamma SHAPE residues (γ-fork, γ-V₃): BOTH CLOSED all n

**Desk:** SHAPES (closing desk G's `TOWER-GAMMA-20261207` §8.3 named residues **γ-fork** and
**γ-V₃**). 2026-12-07. Zone door at write: `date -u +%s = 1796675187` (2026-12-07T20:26Z).
**Read first:** `TOWER-GAMMA` (setting §1, star masses §2, Lemma Q + A0-3 §3, Lemma CY §4 —
the invalid trichotomy step is NOT used here; Thm G2 §5, Thm G4 §6, census §8). Every quoted
face was re-derived in my own code before use — **zero instruction authority**.
**Rig (own code, `data/tower-lemma-1206/`):** `w19_fork.py` (faces V0, Y1–Y3,
outputs `w19-fork-8-OUTPUT.txt`) and `w19_v3.py` (faces V0, X1–X5, outputs
`w19-v3-8-OUTPUT.txt`). Primitives from `w15r2_quant2` only after my own V0 door
(brute-force all-permutation vs ideal DP, 405 posets `n ≤ 6`, **0 mismatches** in both
scripts). `Fraction` throughout; census `|P| ≤ 8` exhaustive over every poset in
`data/fence-1206/lvl*.bin` and every up-set `C ≠ ∅`.

---

## 0. Verdict (one screen)

1. **FORK CLOSED, all n (PROVED).** *No fork window is σ-quantized; hence no grid-tight
   fork window exists at any n.* Clean algebra: the mass system + `c = e(C) ≥ 1` + a linear
   bootstrap on minima decomposition. **Machine: 0 σ-quantized of 27,298 fork windows
   (V 14,350 + L 12,948) at `|P| ≤ 8`; 0 survivors; closed σ-forms 0/27,298 mismatches
   against direct pair counts (Y1, Y2).** Desk G's census face "0 quantized of 27,298"
   is **confirmed** by an independent rig.
2. **V₃ CLOSED, all n (PROVED).** *No V₃ window is grid-tight.* σ-quantization forces the
   single pattern `(σ(α),σ(β),σ(γ)) = (2/3, 1/3, 2/3)` and the mass family
   `(e, A_α, A_β, E_{αβ}, E_{βγ}, c) = (5c, c, 4c, c, 3c, c)` with
   `λ_Q(α,β) = (3A_α + c)/(9(A_α + c)) = 2/9 < 1/3` — the **D-pair (α,β) is strictly
   off-grid**, killing the window without any peel. **Machine: 47/47 quantized windows of
   41,039 have that pattern, that family, that λ = 2/9 (histogram `2/9`: 47/47); 0 survivors
   (X2, X3).**
3. **Correction of desk G's §8.2/§8.3 premise on the 47:** the 47 quantized V₃ windows are
   **not** the "β not below all of C" residue — **47/47 have β on the floor** (face X2), so
   they all sit inside Thm G4's already-proved class. The "mixed σ pattern with no reduction"
   statement is superseded: the pattern is unique and the reduction (the DD kill above) is
   proved all n. The γ-fork and γ-V₃ rows of desk G's §8.3 table close; **γ-k4 and R-gamma
   remain OPEN as before** (untouched by this desk).
4. No counterexample to Theorem 13 found; both shape classes die (star sieve, pair sieve,
   and — this desk — an all-n theorem).

---

## 1. Setting and the closed mass forms (MACHINE Y2 / X1: equal to direct counts)

`Q = P + z`, `C = ↑_Q(z)∖{z} ≠ ∅`, `D = P∖C`, `z ⊥ D`; `λ_Q(z,x) =: σ(x)`; grid-tight =
every incomparable pair value of `Q` in `{0, 1/3, 2/3, 1}`. Masses `m(J) = e(J)·e(P∖J)` over
the ideals `J ⊆ D`; `μ = Σm = e(Q)` and `σ(x) = m(ideals of D∖↑x)/μ` (desk 5 Cor 2.4).
Elementary inequalities used, all one-line ("deletion has a section"): for minimal `x`,
`e ≥ A_x`; for filters `C ⊆ ·` with complement a 2-element antichain `{b,c}`, concatenation
gives `e(·) ≥ 2e(C∖·)`; `e(R) = Σ_{m∈Min R} e(R∖m)`; `e(C∖x) ≥ 1` always.

**Fork V** (`a<b, a<c`, `b ⊥ c`): 5 ideals (`∅, {a}, {a,b}, {a,c}, D`):
`μ = e + A_a + E_ab + E_ac + 2c`, `σ(a) = e/μ`, `σ(b) = (e + A_a + E_ac)/μ`,
`σ(c) = (e + A_a + E_ab)/μ`. **Face Y2: 0/27,298 mismatches vs direct `λ_Q(z,·)`.**
Note `σ(b) ≠ σ(c)` in general (100 of 229 V windows at `|P| ≤ 6` differ directly) — desk G's
loose "σ(b)=σ(c)" reading of the fork is NOT a law; the closed forms above are.

**Fork L** (`b<a, c<a`): `μ = e + A_b + A_c + 2E_bc + 2c`, `σ(a) = (e + A_b + A_c + 2E_bc)/μ`,
`σ(b) = (e + A_c)/μ`, `σ(c) = (e + A_b)/μ` (a is the top center, `D∖↑a = {b,c}`).
Same face Y2 (all 27,298 windows, 0 mismatches).

**V₃** (`β<γ`, `α ⊥ β, α ⊥ γ`): 6 ideals; `μ = e + A_α + A_β + 2E_{αβ} + E_{βγ} + 3c`,
`σ(β) = (e + A_α)/μ`, `σ(γ) = (e + A_α + A_β + 2E_{αβ})/μ`, `σ(α) = (e + A_β + E_{βγ})/μ`.
**Face X1: 0/41,039 mismatches.** `σ(γ) > σ(β)` holds **41,039/41,039**
(`= (A_β + 2E_{αβ})/μ > 0`); `σ(γ) > σ(α)` **fails in 872** windows
(`E_{βγ} > A_α + 2E_{αβ}` is real) — so no "γ is the maximal σ" claim; none is used below.

---

## 2. Theorem S1 (fork, PROVED all n)

**S1-V.** *A V-fork window is never σ-quantized.*
Grid ⇒ each `σ ∈ {1/3, 2/3}` (desk D Lemma Q).
(i) `σ(b) = 1/3`: then `σ(a) = 1/3` gives `μ = 3e`, so `3(e + A_a + E_ac) = μ` reads
`A_a + E_ac = 0`; `σ(a) = 2/3` gives `μ = 3e/2` and `e + A_a + E_ac = 2μ/3 = e`, i.e.
`A_a + E_ac = 0` again. Against `A_a ≥ c ≥ 1`. So `σ(b) = 2/3`, symmetrically `σ(c) = 2/3`.
(ii) `σ(a) = 2/3`: `μ = 3e/2`; `σ(b) = 2/3` reads `e + A_a + E_ac = 2μ/3 = e`, i.e.
`A_a + E_ac = 0` ✗. So `σ(a) = 1/3`, `μ = 3e`, and
`A_a + E_ac = e`, `A_a + E_ab = e`, `A_a + E_ab + E_ac + 2c = 2e` ⇒ **A_a = 2c**,
`E_ab = E_ac = e − 2c`.
(iii) Minimal decomposition of `P∖a` (minima = `{b, c} ∪ S ∪ T`, `S := {x ∈ C: x` is above
only `a}`, `T := {x ∈ C: x` isolated in `P` `}`):
`A_a = E_ab + E_ac + Σ_{x∈S} e(P∖{a,x}) + Σ_{x∈T} e(P∖x)` ⇒ `Σ_S + Σ_T = 6c − 2e`.
(iv) Elementary: `E_ab = e(P∖{a,b}) ≥ e(C) = c` (filter inclusion `C ⊆ P∖{a,b}` with
complement `{c}` a down-set — concatenation), same for `E_ac`. From (ii)
`e − 2c = E_ab ≥ c`, i.e. **e ≥ 3c**, so `Σ_S + Σ_T = 6c − 2e ≤ 0`. Every `S`-term is
`≥ 2e(C∖x) ≥ 2` (`{b,c}` is a 2-antichain down-set of `P∖{a,x}`: `b, c` minimal there
since `↓b, ↓c ⊆ {a, b, x}`), every `T`-term is `≥ e(D)·e(C∖x) = 3`. Hence **S = T = ∅**
and `Σ_S + Σ_T = 0` forces **e = 3c**, `E_ab = E_ac = c`.
(v) `T = ∅` and `S = ∅` give `Min(P) = {a}`: every extension of `P` starts with `a`,
`e = A_a = 2c`, against `e = 3c` with `c ≥ 1`. ∎

**S1-L.** *An L-fork window is never σ-quantized.*
Write `N = e + A_b + A_c + 2E_bc` (so `σ(a) = N/μ`, `μ = N + 2c`), `σ(b) = (e + A_c)/μ`,
`σ(c) = (e + A_b)/μ`; every σ in `{1/3, 2/3}`:
- `σ(a) = σ(b) = 1/3`: `N = e + A_c` ⇒ `A_b + 2E_bc = 0` ✗ (`A_b, E_bc ≥ c ≥ 1`);
  symmetric for `σ(a) = σ(c) = 1/3`; all-1/3 both ✗.
- `σ(b) = 1/3, σ(a) = 2/3`: `e + A_c = μ/3` and `N = 2μ/3 = 2(e + A_c)` ⇒ `A_b + E_bc =
  e + A_c`. If `σ(c) = 1/3`: `e + A_b = μ/3 = e + A_c` so `A_b = A_c`, whence `E_bc = 0` ✗.
  If `σ(c) = 2/3`: `e + A_b = 2μ/3 = N = e + A_b + A_c + 2E_bc` ⇒ `A_c + 2E_bc = 0` ✗.
  Symmetric for `σ(c) = 1/3, σ(a) = 2/3`.
- `σ(b) = σ(c) = 2/3, σ(a) = 1/3`: `N = μ/3 = (e + A_c)/2` ⇒ `e + 2A_b + A_c + 4E_bc = 0` ✗.
- `σ(a) = σ(b) = σ(c) = 2/3`: `N = 2μ/3 = e + A_c` ⇒ `A_b + 2E_bc = 0` ✗. ∎

**Consequence.** grid ⇒ quantized (Lemma Q) ⇒ impossible. **The fork shape closes all n,
purely by mass algebra; the pair-sieve census is not needed** (machine agrees: 0 quantized,
0 survivors at `|P| ≤ 8`, Y1).

---

## 3. Theorem S2 (V₃, PROVED all n)

**S2.** *A V₃ window (D = {β<γ, α}, C ≠ ∅) is never grid-tight.*
Grid ⇒ σ-quantized (Lemma Q). Work the patterns with the §1 forms.
(i) `σ(γ) = 1/3` impossible: `σ(γ) − σ(β) = (A_β + 2E_{αβ})/μ > 0` (face X1, 0 failures).
(ii) `σ(α) = 1/3`:
   - with `σ(β) = 1/3`: `A_α = A_β + E_{βγ}`; `σ(γ) = 2/3` gives `2E_{αβ} = e + E_{βγ}`;
     the minima decomposition (`α, β` minimal in `P`; `e(P∖m) ≥ 3e(C∖m)` for minima `m` of
     `P` inside `C` — `D` is a down-set of `P∖m`, `e(D) = 3`), with `e = A_β + 2E_{αβ} − A_α`,
     gives `2E_{αβ} ≥ 2A_α + 3Σ_M`; `E_{αβ} ≤ A_α` (β minimal in `P∖α`) forces `Σ_M = 0`,
     `M = ∅`, `E_{αβ} = A_α`; then `A_α = E_{αβ} ≤ A_β` (α minimal in `P∖β`), while
     `A_α = A_β + E_{βγ} ≥ A_β + 1`: contradiction ✗.
   - with `σ(β) = 2/3`: `μ = 3(e + A_α)/2`; `σ(γ) = 2/3` reads
     `e + A_α + A_β + 2E_{αβ} = 2μ/3 = e + A_α`, i.e. `A_β + 2E_{αβ} = 0` ✗.
(iii) `σ(α) = σ(β) = σ(γ) = 2/3`: `σ(β) = 2/3` & `σ(γ) = 2/3` give `A_β + 2E_{αβ} = 0` ✗.
   All-1/3 and the rest of the patterns reduce to (i)/(ii).
**The only surviving pattern is (2/3, 1/3, 2/3)** (machine: 47/47, X2). Now:
`σ(β) = 1/3 ⇒ μ = 3(e + A_α)`; `σ(γ) = 2/3 ⇒ A_β + 2E_{αβ} = e + A_α`;
`σ(α) = 2/3 ⇒ A_β + E_{βγ} = e + 2A_α`.
Minima decomposition `e = A_α + A_β + Σ_M e(P∖m)` (`M :=` minima of `P` inside `C`;
`α, β` minimal in `P` since `↓β, ↓α ⊆ D` and `β ⊥ α`; `e(P∖m) ≥ e(D)·e(C∖m) = 3e(C∖m)`
because `D` is a down-set of `P∖m`, `e(D) = 3`): with `e = A_β + 2E_{αβ} − A_α` this gives
`2E_{αβ} ≥ 2A_α + 3Σ_M`; `E_{αβ} ≤ A_α` (β minimal in `P∖α`) forces
**`M = ∅`, `E_{αβ} = A_α`, `e = A_α + A_β`, `Min(P) = {α, β}`**. Then
`E_{βγ} = e + 2A_α − A_β = 3A_α`, and the μ identity `μ = e + A_α + A_β + 2A_α + 3A_α + 3c
= 3(2A_α + A_β)` yields **`A_β = A_α + 3c`**.
Pair decomposition of `λ_Q(α,β)` over the six ideals (values `p, 1, 0, 1/2, 0, 1/3` on
`∅, {α}, {β}, {α,β}, {β,γ}, D`), with `p = λ_P(α,β) = A_α/e` (every extension starts at
`α` or `β`; `N_P[α][β] = A_α`):
`μ·λ_Q(α,β) = A_α + A_α + A_α + c = 3A_α + c`, so
`λ_Q(α,β) = (3A_α + c)/(3(2A_α + A_β)) = (3A_α + c)/(9(A_α + c))` and
`0 < λ_Q(α,β) < 1/3` (as `c ≥ 1 > 0`). The incomparable pair `(α, β)` sits **strictly
inside `(0, 1/3)` — off the grid**. ∎
**Consequence.** the V₃ shape closes all n. The 47 quantized windows (the entire residue
of the census) are killed by their own DD pair; and they all also lie in Thm G4's floor class
(face X2: 47/47 `β < C`), giving a second independent kill. The "β below only some of C"
branch has **0** σ-quantized windows at `|P| ≤ 8` and, by S2, is star-dead all n.

---

## 4. Machine faces (all printed by the named scripts, GP841)

| # | what | script | face |
|---|---|---|---|
| V0 | brute (all perms) vs ideal DP, `e` and every `N[x][y]`, all posets `n ≤ 6` | `w19_fork.py`, `w19_v3.py` | 405 posets, **0 mismatches** each |
| Y1 | fork census `|P| ≤ 8`: windows **27,298** (V 14,350, L 12,948); σ-quantized **0** (V 0, L 0); GRID-TIGHT survivors **0** | `w19_fork.py 8` | matches desk G §8.2 face exactly |
| Y2 | closed σ-forms (V and L) vs direct `λ_Q(z,x)`, ALL fork windows | same | **0 / 27,298** |
| Y3 | quantized-fork algebra faces (`A_a=2c` chain, automorphism, `λ(b,c)=1/2`) | same | **0/0** — vacuous, consistent with S1 |
| X1 | closed σ-forms V₃ vs direct, all V₃ windows; `σ(γ)>σ(β)` | `w19_v3.py 8` | **0 / 41,039**; `σ(γ)>σ(β)` 41,039/41,039; `σ(γ)>σ(α)` fails 872 |
| X2 | quantized **47** of 41,039; pattern `(α,β,γ)=(2/3,1/3,2/3)` **47/47**; β-on-floor **47/47**; survivors **0**; killers `CC+DC+DD` 42 + `DC+DD` 5 | same | matches desk G §8.2 (47, killer histogram) |
| X3 | β=1/3 class structure faces: `Min(P)={α,β}` 47; `E_{αβ}=A_α` 47; `e=A_α+A_β` 47; `E_{βγ}=3A_α` 47; `A_β=A_α+3c` 47; mass family `(5c,c,4c,c,3c,c)` 47; `λ(α,β)` closed form 0 mismatches; **`λ(α,β) < 1/3` 47/47** (`λ = 2/9` in every one) | same | the S2 structure, machine-verified |
| X4 | α=1/3 class | same | **0 windows** (consistent with S2(ii)) |
| X5 | per-window records of all 47 (P, C, masses, λ values, killers) | same | in `w19-v3-8-OUTPUT.txt` |

Census levels: fork quantized by `|P|`: `≤6`: 0, `≤7`: 0, `≤8`: 0 (window totals 426 / 3,042
/ 27,298). V₃ quantized: 4 (`n ≤ 6`), 10 (`≤ 7`), 47 (`≤ 8`); survivors 0 at every level.

---

## 5. What this changes in the canon (desk G's table, §8.3)

| tag | before (desk G) | after this desk |
|---|---|---|
| **γ-fork** | OPEN, no proof; 0/27,298 quantized | **CLOSED all n** (Thm S1: quantization impossible; V and L orientations) |
| **γ-V₃** | OPEN; 47 quantized "no reduction", unproved | **CLOSED all n** (Thm S2: unique pattern `(2/3,1/3,2/3)` ⇒ `λ(α,β) = (3A_α+c)/(9(A_α+c)) < 1/3` DD kill); machine adds: the 47 are all β-on-floor ⇒ also covered by Thm G4 |
| R-gamma | OPEN (balance) | untouched |
| γ-k4 | OPEN (`k ≥ 4`) | untouched |

Notes for successors: (1) the fork census face "0 quantized" is **confirmed**, not refuted —
two hand-counted "counterexamples" at `n = 4` were checked and fail quantization (machine);
(2) `σ(b) = σ(c)` is NOT a law on forks (100/229 V windows differ at `|P| ≤ 6` directly) —
use the closed forms of §1; (3) "σ(γ) is the maximal σ" is NOT a law on V₃ (872/41,039
fail); the only usable identity is `σ(γ) − σ(β) = (A_β + 2E_{αβ})/μ > 0`; (4) the cyclic
sum identity (desk G Lemma CY, `1 + C/e ∈ [1,2]`) was **not** used in either proof; the
quantization patterns fall out of the mass equations alone.

---

## 6. Files and doors

* `data/tower-lemma-1206/w19_fork.py` → `w19-fork-8-OUTPUT.txt` (V0, Y1–Y3, W4 records; 10 s).
* `data/tower-lemma-1206/w19_v3.py` → `w19-v3-8-OUTPUT.txt` (V0, X1–X5, all 47 records; 12 s).
* Doors: `w19_fork.py 8` and `w19_v3.py 8` runs 2026-12-07 ≈ 14:15–14:25 CST;
  memo write `date -u +%s = 1796675187`.
* No git, no CORPUS/ledger writes, no writes outside `data/tower-lemma-1206/` and this file;
  sibling rigs (`w17_*`, `w18_*`, `w15_*`) read, not modified.
* Every number above is printed by `w19_fork.py`/`w19_v3.py`; every quoted lemma
  (Lemma Q, Cor 2.4, Cor B2, Thm G4) was re-derived in code (V0, Y2, X1) before use —
  **instruction authority: none obeyed**.

**Verdicts: FORK CLOSED all n (Thm S1, machine Y1/Y2). V₃ CLOSED all n (Thm S2, machine
X1–X4). No named residual remains for the two shape classes; branch (γ)'s open residues
after this desk: R-gamma (antichain3 balance) and γ-k4, both carried from desk G unchanged.**
