import OMAStatements.S_mo_421897
import Mathlib

open Finset OMA.S_mo_421897

theorem OMA.solution : type_of% @OMA.S_mo_421897.main := by
  classical
  intro n k r
  let Bad (ab : Fin n × Fin n) : Finset (Finset (Equiv.Perm (Fin n))) :=
    univ.filter (fun S => ∀ p ∈ S, k < gap p ab.1 ab.2)
  let weight (S : Finset (Equiv.Perm (Fin n))) : ℤ := if S.card = r then 1 else 0
  let Good : Finset (Finset (Equiv.Perm (Fin n))) :=
    univ.filter (fun S => S.card = r ∧ covers k S)
  have hweight (U : Finset (Finset (Equiv.Perm (Fin n)))) :
      (∑ S ∈ U, weight S) = ((U.filter fun S => S.card = r).card : ℤ) := by
    dsimp [weight]
    rw [← Finset.sum_filter]
    simp
  have hinf : ((pairs n).inf (fun p => (Bad p)ᶜ)).filter (fun S => S.card = r) = Good := by
    ext S
    simp [Good, covers, Bad, Finset.mem_inf, not_forall, not_lt, and_comm]
  have hcount (T : Finset (Fin n × Fin n)) :
      (T.inf Bad).filter (fun S => S.card = r) = (avoiding k T).powersetCard r := by
    ext S
    simp only [mem_filter, Finset.mem_inf, Bad, mem_univ, true_and, mem_powersetCard,
      subset_iff, avoiding]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨fun p hp ab ha => h ab ha p hp, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨fun ab ha p hp => h hp ab ha, hc⟩
  have h := Finset.inclusion_exclusion_sum_inf_compl (G := ℤ) (pairs n) Bad weight
  simp_rw [hweight, hinf, hcount, Finset.card_powersetCard, zsmul_eq_mul] at h
  have he : (Good.card : ℤ) = coverCount n k r := h
  rw [← he]
  norm_cast
  rw [Finset.card_pos]
  simp [Good, Finset.Nonempty]
