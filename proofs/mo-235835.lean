import OMAStatements.S_mo_235835
import Mathlib

open OMA.S_mo_235835 in
/-- For `n ≠ 0`, the image of the augmentation ideal in `ℚG / I^n` is the set of `x` with
`x ^ n = 0`. -/
theorem OMA.mem_aug_iff (G : Type) [Group G] (n : ℕ) (hn : n ≠ 0)
    (x : MonoidAlgebra ℚ G ⧸ augIdeal G ^ n) :
    x ∈ (augIdeal G).map (Ideal.Quotient.mk (augIdeal G ^ n)) ↔ x ^ n = 0 := by
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow ha n)
  · intro hx
    have hle : ∀ a : MonoidAlgebra ℚ G, a ∈ augIdeal G ^ n →
        (MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ) : MonoidAlgebra ℚ G →+* ℚ) a = 0 := by
      intro a ha
      exact (RingHom.mem_ker).1 (Ideal.pow_le_self hn ha)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : (Ideal.Quotient.lift (augIdeal G ^ n) _ hle) (Ideal.Quotient.mk _ a ^ n) = 0 := by
      rw [hx, map_zero]
    rw [map_pow, Ideal.Quotient.lift_mk] at h1
    have h2 := pow_eq_zero_iff hn |>.1 h1
    exact Ideal.mem_map_of_mem _ ((RingHom.mem_ker).2 h2)

theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _ n f x
  by_cases hn : n = 0
  · subst hn
    have hsub : Subsingleton (MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ 0) := by
      rw [Ideal.Quotient.subsingleton_iff, Submodule.pow_zero, Ideal.one_eq_top]
    rw [Subsingleton.elim (f x) 0, Subsingleton.elim x 0]
  · rw [OMA.mem_aug_iff G n hn, OMA.mem_aug_iff G n hn, ← map_pow]
    exact map_eq_zero_iff f f.injective
