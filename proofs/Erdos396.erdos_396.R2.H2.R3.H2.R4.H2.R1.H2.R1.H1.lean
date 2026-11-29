import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! Finite inclusion-exclusion restricted to the universe of candidates. -/
open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1.H1 := by
  classical
  intro U P E
  let A (p : ℕ) := U.attach.filter fun t => t.val ∈ E p
  have count (S : Finset ℕ) (Q : ℕ → ℕ → Prop) [∀ p, DecidablePred (Q p)] :
      (S.inf fun p => U.attach.filter fun t => Q p t.val).card =
        (U.filter fun t => ∀ p ∈ S, Q p t).card := by
    have heq : (S.inf fun p => U.attach.filter fun t => Q p t.val) =
        U.attach.filter fun t => ∀ p ∈ S, Q p t.val := by
      induction S using Finset.induction_on with
      | empty => ext; simp
      | insert p S hp ih => rw [inf_insert, ih]; ext; simp
    rw [heq, filter_attach (fun t => ∀ p ∈ S, Q p t) U]
    simp
  have hc (p : ℕ) : (A p)ᶜ = U.attach.filter fun t => t.val ∉ E p := by
    ext
    simp [A]
  have h := inclusion_exclusion_card_inf_compl P A
  simp_rw [hc] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun n : ℕ => (n : ℤ)) (count P (fun p t => t ∉ E p)).symm
  · apply sum_congr rfl
    intro S _
    exact congrArg (fun n : ℕ => (-1 : ℤ) ^ S.card * (n : ℤ))
      (count S (fun p t => t ∈ E p))
