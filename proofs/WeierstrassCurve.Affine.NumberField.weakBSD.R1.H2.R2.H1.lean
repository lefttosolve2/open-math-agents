import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2
import Mathlib

-- Credit: @Oceanswave

/-!
Proves `WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R2.H1`: if the 2-primary torsion
subgroup `Ш(E/K)[2^∞]` of an elliptic curve `E` over a number field `K : Type` is finite, then
taking `N` to be the maximum of chosen 2-power exponents over `Ш(E/K)[2^∞]` ensures every
`2 ^ n`-torsion layer is finite and nonempty (`s n ≠ 0`), and for `n ≥ N` the `2 ^ (n + 1)`-torsion
and `2 ^ n`-torsion subtypes are canonically equivalent (`s (n + 1) = s n`).
-/

open scoped Classical

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2.H1 := by
  intro h2 K _ _ _ E _
  dsimp only
  have hfin : Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} := h2 K E
  have : Fintype {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} :=
    @Fintype.ofFinite _ hfin
  let e : {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} → ℕ :=
    fun y => Classical.choose y.2
  have he : ∀ y : {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0},
      (2 ^ e y : ℕ) • y.1 = 0 := fun y => Classical.choose_spec y.2
  refine ⟨Finset.univ.sup e, fun n hn => ⟨?_, ?_⟩⟩
  · have hfin_n : Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} :=
      Finite.of_injective
        (fun y : {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} =>
          (⟨y.1, n, y.2⟩ : {x : E.tateShafarevich // ∃ m : ℕ, (2 ^ m : ℕ) • x = 0}))
        (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
    have hpos : 0 < Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨0, nsmul_zero _⟩⟩, hfin_n⟩
    exact hpos.ne'
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · let y : {x : E.tateShafarevich // ∃ m : ℕ, (2 ^ m : ℕ) • x = 0} := ⟨x, n + 1, hx⟩
      have hle : e y ≤ n := (Finset.le_sup (f := e) (Finset.mem_univ y)).trans hn
      have hsub : e y + (n - e y) = n := Nat.add_sub_of_le hle
      rw [← hsub, pow_add, mul_nsmul, he y, nsmul_zero]
    · rw [pow_succ, mul_nsmul, hx, nsmul_zero]
