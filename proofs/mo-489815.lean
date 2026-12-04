import OMAStatements.S_mo_489815

open Ordinal OMA.S_mo_489815

namespace OMA.P_mo_489815

universe u

private lemma critical_isLimit {j : OrdinalRestriction.{u}} {κ : Ordinal.{u}}
    (hcrit : IsCritical j κ) : Order.IsSuccLimit κ := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit κ with heq | ⟨a, heq⟩ | hlimit
  · subst κ
    exact (hcrit.1 j.map_zero).elim
  · subst κ
    have ha : a < Order.succ a := Order.lt_succ a
    exact (hcrit.1 (by rw [j.map_succ, hcrit.2 a ha])).elim
  · exact hlimit

private lemma moves_block_end {j : OrdinalRestriction.{u}} {κ : Ordinal.{u}}
    (hcrit : IsCritical j κ) (β : Ordinal.{u})
    (hfix : ∀ i < κ, j.map (Ordinal.omega (β + i)) = Ordinal.omega (β + i)) :
    Ordinal.omega (β + κ) < j.map (Ordinal.omega (β + κ)) := by
  have hκ : κ < j.map κ := lt_of_le_of_ne (j.map.strictMono.id_le κ) hcrit.1.symm
  have hnormal : Order.IsNormal fun i : Ordinal.{u} => Ordinal.omega (β + i) :=
    Ordinal.isNormal_omega.comp (Ordinal.isNormal_add_right β)
  have hle : Ordinal.omega (β + κ) ≤ j.targetOmega (j.map β + κ) := by
    apply (hnormal.le_iff_forall_le (critical_isLimit hcrit)).2
    intro i hi
    calc
      Ordinal.omega (β + i) = j.map (Ordinal.omega (β + i)) := (hfix i hi).symm
      _ = j.targetOmega (j.map β + i) := by rw [j.map_omega, j.map_add, hcrit.2 i hi]
      _ ≤ j.targetOmega (j.map β + κ) :=
        j.targetOmega.monotone (((Ordinal.isNormal_add_right (j.map β)).strictMono hi).le)
  calc
    Ordinal.omega (β + κ) ≤ j.targetOmega (j.map β + κ) := hle
    _ < j.targetOmega (j.map β + j.map κ) :=
      j.targetOmega.strictMono ((Ordinal.isNormal_add_right (j.map β)).strictMono hκ)
    _ = j.map (Ordinal.omega (β + κ)) := by rw [j.map_omega, j.map_add]

end OMA.P_mo_489815

open OMA.P_mo_489815

theorem OMA.solution : type_of% @OMA.S_mo_489815.main := by
  intro j κ hcrit bound
  let β := Order.succ bound
  have hlarge (i : Ordinal) : bound < Ordinal.omega (β + i) :=
    calc
      bound < β := Order.lt_succ bound
      _ ≤ β + i := le_self_add
      _ ≤ Ordinal.omega (β + i) := Ordinal.omega.strictMono.id_le _
  by_cases h : ∃ i, i < κ ∧ j.map (Ordinal.omega (β + i)) ≠ Ordinal.omega (β + i)
  · obtain ⟨i, _, hmove⟩ := h
    exact ⟨Ordinal.omega (β + i), Ordinal.isInitial_omega _, hlarge i,
      lt_of_le_of_ne (j.map.strictMono.id_le _) hmove.symm⟩
  · have hfix (i : Ordinal) (hi : i < κ) :
        j.map (Ordinal.omega (β + i)) = Ordinal.omega (β + i) := by
      by_contra hne
      exact h ⟨i, hi, hne⟩
    exact ⟨Ordinal.omega (β + κ), Ordinal.isInitial_omega _, hlarge κ,
      moves_block_end hcrit β hfix⟩
