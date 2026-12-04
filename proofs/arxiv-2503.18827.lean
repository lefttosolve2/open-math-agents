import OMAStatements.S_arxiv_2503_18827
import Mathlib

/-!
The Artin-Schreier map y ↦ y ^ p - y is additive and ZMod p-linear in characteristic p, so it
sends β = ∑ c i • α i to the image of s = ∑ c i • a i. If β comes from K then s is in the image
of the operator on K (injectivity of algebraMap). Conversely if s = x ^ p - x then
γ = β - x is fixed by Frobenius, hence lies in the prime subfield, hence comes from K.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p _ K L ι _ _ _ _ _ _ _ _ _ a α hα
  have hpow : ∀ (c : ZMod p) (y : L), (c • y) ^ p = c • y ^ p := by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card]
  have hsm : ∀ (c : ZMod p) (y : K), algebraMap K L (c • y) = c • algebraMap K L y := by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have hsum : ∀ c : ι → ZMod p, (∑ i, c i • α i) ^ p - ∑ i, c i • α i =
      algebraMap K L (∑ i, c i • a i) := by
    intro c
    rw [sum_pow_char, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hpow, ← smul_sub, hα, hsm]
  have hiff : ∀ c : ι → ZMod p, (∑ i, c i • α i) ∈ Set.range (algebraMap K L) ↔
      (∑ i, c i • a i) ∈ Set.range (fun x : K => x ^ p - x) := by
    intro c
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, (algebraMap K L).injective ?_⟩
      show algebraMap K L (y ^ p - y) = _
      rw [map_sub, map_pow, hy, hsum]
    · rintro ⟨x, hx⟩
      have hx' : x ^ p - x = ∑ i, c i • a i := hx
      have e := hsum c
      rw [← hx', map_sub, map_pow] at e
      have hfix : ((∑ i, c i • α i) - algebraMap K L x) ^ p =
          (∑ i, c i • α i) - algebraMap K L x := by
        rw [sub_pow_char]
        linear_combination e
      have hbot : (∑ i, c i • α i) - algebraMap K L x ∈ (⊥ : Subfield L) :=
        (Subfield.mem_bot_iff_pow_eq_self L p).2 hfix
      obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.1
        ((bot_le : (⊥ : Subfield L) ≤ (algebraMap K L).fieldRange) hbot)
      exact ⟨x + z, by rw [map_add, hz]; ring⟩
  constructor
  · intro h c hc
    exact h c ((hiff c).2 hc)
  · intro h c hc
    exact h c ((hiff c).1 hc)
