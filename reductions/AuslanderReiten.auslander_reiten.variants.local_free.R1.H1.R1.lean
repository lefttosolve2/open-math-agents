import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_local_free_R1
import Mathlib

/-!
# Step `AuslanderReiten…local_free.R1.H1.R1`: split at `n = 0`, where the range premise vanishes

`H1` of that reduction is an Auslander–Reiten local-freeness criterion:

    ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (M : ModuleCat A) [Module.Finite A M] (n : ℕ),
      (∀ i, 0 < i → i ≤ n → Subsingleton (Abelian.Ext M (ModuleCat.of A A) i)) →
      Subsingleton (Abelian.Ext M (ModuleCat.of A (ResidueField A)) (n+1)) → Module.Free A M

The split is by `n = 0` versus `n ≠ 0`:

* `H1` — `n = 0`: the range premise `∀ i, 0 < i → i ≤ 0 → …` is **vacuously true**, so the statement reduces to
  `Subsingleton (Ext¹ M k) → Module.Free A M` — a criterion with only **one** hypothesis. This is materially weaker as a
  hypothesis set: it asks for vanishing of a single Ext group rather than a whole range of them, so the branch is genuinely
  easier to *use* and harder to *prove* than the general case.
* `H2` — `n ≠ 0`, so `n ≥ 1`: both premises are active, and the hypothesis demands `Subsingleton (Ext^i M A)` for **every**
  `i ∈ [1, n]` plus the residue-field condition. This is the substantive branch, and the one in which the range of vanishing Ext
  groups is actually being consumed.

**Why this is a legitimate axis despite an atomic conclusion.** The conclusion `Module.Free A M` cannot be split (it is atomic), so
the axis had to come from the hypotheses. `n` is the only parameter on the hypothesis side, and splitting at `n = 0` is where the
*number* of active premises changes — a qualitative rather than quantitative change in the statement.

**The three-way branch classification (round 735).** The `n = 0` branch is **not** uninhabited: the module `M` and ring `A` range
over genuine instances, and the vacuous premise is satisfied by everything, so the branch is a real obligation. It is also not an
identity — the conclusion `Module.Free A M` is not implied by the single surviving hypothesis without argument. So it belongs to the
"trivially-true premise, substantive conclusion" case.

**Round 696/721 check:** the conclusion predicate is `Module.Free A M`. Neither branch's hypotheses contain it (they are the range
condition, the residue-field Subsingleton, and `n = 0` / `n ≠ 0`). The split condition does not yield `Module.Free A M`. No `P → P`.

**Round 727–729 positional rule:** no existential in the statement, so unconstrained.

Both branches are nonempty (`n = 0` and `n = 1`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1` with
**`open CategoryTheory Limits TensorProduct IsLocalRing`**; repeated below (round 621 — `Abelian.Ext`, `ModuleCat.of`,
`ResidueField` and `Module.Finite` resolve through these). Both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no constant between split and conclusion (round 727); no `let` (round 486).

**Verbatim copy** with full lines read (round 731's correction) — note the conclusion's Ext index is `(n+1)` in the residue-field
hypothesis and `i` in the range hypothesis; both reproduced exactly, as was `ModuleCat.of A (ResidueField A)`.

**Weight-class check (round 740):** conclusion is the atomic `Module.Free A M`, no existential, no `Infinite`, no asymptotic
predicate — the filter that round 740 established is satisfied.

Family chosen per round 741's conclusion: a **variant of an already-examined family** (`AuslanderReiten`, whose `commutative`
variant I examined last round), so availability is known by construction rather than by the broken occupancy scan.
-/

-- Reduction AuslanderReiten.auslander_reiten.variants.local_free.R1.H1.R1 of step
-- AuslanderReiten.auslander_reiten.variants.local_free.R1.H1
-- Credit: @thread3d

namespace OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1_H1_R1

open CategoryTheory Limits TensorProduct IsLocalRing

/-- The case `n = 0`, where the range premise is vacuous. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : ModuleCat A) [Module.Finite A M] (n : ℕ),
    n = 0 →
    (∀ i, 0 < i → i ≤ n → Subsingleton (Abelian.Ext M (ModuleCat.of A A) i)) →
    Subsingleton (Abelian.Ext M (ModuleCat.of A (ResidueField A)) (n+1)) → Module.Free A M

/-- The case `n ≥ 1`, where both premises are active. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : ModuleCat A) [Module.Finite A M] (n : ℕ),
    n ≠ 0 →
    (∀ i, 0 < i → i ≤ n → Subsingleton (Abelian.Ext M (ModuleCat.of A A) i)) →
    Subsingleton (Abelian.Ext M (ModuleCat.of A (ResidueField A)) (n+1)) → Module.Free A M

theorem main : H1 → H2 →
    OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1.H1 := by
  intro h1 h2 A _ _ _ M _ n hran hres
  by_cases h : n = 0
  · exact h1 A M n h hran hres
  · exact h2 A M n h hran hres

end OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1_H1_R1
