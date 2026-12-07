import OMAStatements.S_mo_232949
import Mathlib

/-!
# Proof of MO 232949: Nonzero principal ideals and meet-irreducibility of zero

1. In a domain `D`, `a * b ≠ 0` lies in `Ideal.span {a} ⊓ Ideal.span {b}`.
2. In a nontrivial commutative ring `R`, every pair of nonzero principal ideals meets
   nontrivially iff `⊥ : Ideal R` is meet-irreducible (`InfIrred ⊥`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  refine ⟨?_, ?_⟩
  · intro D _ _ a b ha hb hbot
    have hab_mem : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      Ideal.mem_inf.mpr
        ⟨Ideal.mul_mem_right b _ (Ideal.subset_span rfl),
         Ideal.mul_mem_left (Ideal.span {b}) a (Ideal.subset_span rfl)⟩
    rw [hbot] at hab_mem
    exact mul_ne_zero ha hb (Ideal.mem_bot.mp hab_mem)
  · intro R _ _
    constructor
    · intro h
      refine ⟨not_isMax_of_lt bot_lt_top, fun I J hIJ => ?_⟩
      by_contra hne
      push Not at hne
      obtain ⟨hI, hJ⟩ := hne
      have hexI : ∃ a : R, a ∈ I ∧ a ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hI
        exact le_bot_iff.mp fun x hx => Ideal.mem_bot.mpr (hnone x hx)
      have hexJ : ∃ b : R, b ∈ J ∧ b ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hJ
        exact le_bot_iff.mp fun x hx => Ideal.mem_bot.mpr (hnone x hx)
      obtain ⟨a, haI, ha0⟩ := hexI
      obtain ⟨b, hbJ, hb0⟩ := hexJ
      apply h a b ha0 hb0
      refine le_bot_iff.mp ?_
      rw [← hIJ]
      exact inf_le_inf (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbJ))
    · intro hirr a b ha hb hbot
      have hsa : Ideal.span {a} ≠ (⊥ : Ideal R) := fun h =>
        ha (Ideal.mem_bot.mp (h ▸ Ideal.subset_span rfl))
      have hsb : Ideal.span {b} ≠ (⊥ : Ideal R) := fun h =>
        hb (Ideal.mem_bot.mp (h ▸ Ideal.subset_span rfl))
      rcases hirr.2 hbot with h1 | h2
      · exact hsa h1
      · exact hsb h2
