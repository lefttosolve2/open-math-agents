import OMAReductions.R_wp_stable_field_conjecture_R1

/-!
The characteristic-zero stable field conjecture reduces to stability under
finite extensions and the exclusion of prime-degree Galois extensions.
A nontrivial splitting field has an automorphism of prime order, and the
fixed field of its cyclic subgroup supplies the base of a prime-degree extension.
-/
-- Credit: @para1lel

namespace OMA.R_wp_stable_field_conjecture_R1_H1_R1

open OMA.S_wp_stable_field_conjecture
open Polynomial

private theorem exists_prime_degree_fixedField (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hn : Module.finrank K L ≠ 1) :
    ∃ E : IntermediateField K L, (Module.finrank E L).Prime := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
  have hd' : q ∣ Nat.card (L ≃ₐ[K] L) := by
    rwa [IsGalois.card_aut_eq_finrank]
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hd'
  refine ⟨IntermediateField.fixedField (Subgroup.zpowers g), ?_⟩
  rwa [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hg]

/-- A finite extension of a stable field of characteristic zero is stable. -/
def H1 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
    [FiniteDimensional K L], IsStableField K → IsStableField L

/-- A stable field of characteristic zero has no Galois extension of prime degree. -/
def H2 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L], IsStableField K → ¬ (Module.finrank K L).Prime

theorem main : H1 → H2 → OMA.R_wp_stable_field_conjecture_R1.H1 := by
  intro hfinite hprime K _ _ hstable
  apply IsAlgClosed.of_exists_root K
  intro p _ hp
  let L := p.SplittingField
  let _ : IsGalois K L := IsGalois.of_separable_splitting_field hp.separable
  have hdegree : Module.finrank K L = 1 := by
    by_contra hn
    obtain ⟨E, hE⟩ := exists_prime_degree_fixedField K L hn
    exact hprime E L (hfinite K E hstable) hE
  obtain ⟨x, hx⟩ := (SplittingField.splits p).exists_eval_eq_zero
    (by rw [degree_map]; exact (degree_pos_of_irreducible hp).ne')
  obtain ⟨y, hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdegree).2 x
  rw [← eval₂_eq_eval_map, ← aeval_def, ← hy,
    aeval_algebraMap_apply_eq_algebraMap_eval] at hx
  exact ⟨y, (algebraMap K L).injective (by simpa only [map_zero] using hx)⟩

end OMA.R_wp_stable_field_conjecture_R1_H1_R1
