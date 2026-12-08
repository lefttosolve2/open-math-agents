# FORWARD — TOWER-32LAW-20261207.md supersessions (desk O, `TOWER-EXIT-20261208.md`, row C5-19612)

1. **§3 L8 / §7 head `R-32LAW-GAP` is SUPERSEDED by `R-EXIT-DELTA`** (strictly stronger, single
   functional, machine 1,907/1,907): via `Σ G = Σ DELTA + (κ_a−κ_b)` (desk O L3), the head is
   `R-corr ⟺ Σ_L DELTA(fp L) = 0`, `DELTA = G − dk`, zero set `α = β` ∪ `{min(α,β)=1, γ≥1}`
   (box face reproduced 0 mismatches 0..12). Coverage: swap-invariant multiset (1,901) OR
   `DELTA ≡ 0` on support (1,906); sole support exception `C = 1004` is swap-paired (`±3`).
2. **The 3:2 law's status UPGRADES:** PROVED all-n **conditional on `R-EXIT-DELTA`** — it is the
   `κ`-equality on two atoms (`4·M(1,2,1) = 6·M(2,1,2)`, `dk`-values 4/−6; faces 5/5 xyx + 923 +
   45 xyz 1:1, certificates `(0,1,0)`/`(0,1/4,0)`/`0`, 1,902/1,902). Quote ratios as `dk`-values,
   not `G`-values (G(1,2,γ)=2(γ+1) exact only γ≤2 — audit row C5-19611).
3. **§6 Q13 G-carrier taxonomy is extended, not contradicted:** `DELTA` is strictly smaller than
   `G`; carriers with `DELTA = 0` (the `G`-carriers at level 1, γ≥1) need NO pairing — the
   residual class narrows from "six windows" to "no unpaired `DELTA`-carrier".
4. **The CUT FORMULA (desk O §1, PROVED all-n, machine 2,401/2,401):** `M(α,β,γ)` = sum of
   `e(C∖chain)` over exit-signature chains of the ideal lattice of `C` — the exact bridge from
   fp-multisets to posets; all inequality work on the head must be stated in this form.
5. **Six-shape face (desk O §2.4):** all six have `|Min(C)| = 2`, max exit 2, `Min(C)∩(W_a∩W_b) =
   {m}`, carriers = atoms `e(C∖{m,u})` / `e(C∖{m,v})`; the law = `2·e(C∖{m,u}) = 3·e(C∖{m,v})`.
6. **Depth face:** the `xyx`/`yzz` (3:2) class has **zero members at |P| ≤ 9** (0 of 106, 0 of 398)
   — a depth-10 phenomenon; `xyz` 4/12/29; twins 102/386/1,368.
7. **Algebra route: DEAD on the twin box too** (desk O X6, rank 3→4 restricted to α=γ) — closes
   any re-attempt of multiset-linear closures on the residual (extends this memo's L4/Q14).

## FORWARD-2 (desk Q, `TOWER-EXITDELTA-20261208.md`, row C5-19619)

8. **HEAD NARROWS TO ONE SHAPE CONDITION — `GAP-Q1`**: `Min(C) ∩ (W_b∖W_a) = ∅` at realizable C1
   `a,c`-twin windows. `R-EXIT-DELTA(at twins) ⟸ GAP-Q1 ∧ GAP-Q2` (Q-SUFFICE, PROVED all-n);
   `GAP-Q2` is vacuous at `|A| = 1` — the measured face of all six residual windows — so on the
   head's residual class `R-EXIT-DELTA ⟺ GAP-Q1`, and at `|A|=1` twins **GAP-Q1 ⟺ R-corr**
   (carriers `DELTA(0,β,0) = −3β` are unpaired; one such minimal element forces `Σ DELTA < 0`).
9. **Q-ZERO (PROVED all-n)**: the four region closed forms upgrade the DELTA zero-set from box
   face to identity; every DELTA value is a product of positive linear factors. Q-TWINFORM:
   at twins `DELTA(α,β,α) ≠ 0 ⟺ (α=0 ∧ β≥1) ∨ (α≥2 ∧ β≠α)`.
10. **Q-KAPPA (PROVED all-n)**: twin ⟹ `a↔c` automorphism ⟹ `κ_a = κ_c` identically; twin C1 =
    `{C1a, κ_a = κ_b}` — exactly one κ-equation. Atom certificate coefficients `(0, ½, 0)` at all
    six: `2e(C∖{m,u}) = 3e(C∖{m,v})` is `½(κ_a−κ_b)` on the atom space (Q-ATOM PROVED conditional
    on H1 = the GAPs + H2 chain saturation 6/6).
11. **Desk O §2.4 lead-a claim REFUTED as stated** (brief-lead, named): `C1 + |Min(C)|=2` does
    NOT force max exit ≤ 2 (`xxy 799, 979`, `xyz 1004`: max exit 3, swap-invariant, G≡0 — not
    witnesses against the head). The true faces: max exit = 2 at 6/6 of the residual class;
    max exit ≥ 3 at 0 non-swap-invariant C1 windows.
12. **C=1004 negative (T5)**: `ΣG`-form NOT in `span{C1a,C1b,C1c,const,walks}` at full atom depth;
    cancels by chain-level antisymmetry on equal atom values — no multiset-linear certificate for
    level-3 mass (extends X6). Class `C1+|Min|=2+maxexit≤2` = 104, 104/104 certified.
