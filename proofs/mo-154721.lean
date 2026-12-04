import OMAStatements.S_mo_154721
import Mathlib

-- Proof against a statement another account has sent (pull request 133732); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154721.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_154721.main := by
  intro p _ r hr f hf hev
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsumr : ∑ x : ZMod p, r ^ x.val = ∑ i ∈ Finset.range p, r ^ i := by
    refine Finset.sum_nbij' (fun x => x.val) (fun i => (i : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro x _
      simp only [Finset.mem_coe, Finset.mem_range]
      exact ZMod.val_lt x
    · intro i _
      simp
    · intro x _
      simp
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      exact ZMod.val_cast_of_lt hi
    · intro x _
      rfl
  have hgeom : ∑ i ∈ Finset.range p, r ^ i ≠ 0 := by
    intro h0
    have h1 := geom_sum_mul r p
    rw [h0, zero_mul, ZMod.pow_card] at h1
    exact hr (sub_eq_zero.mp h1.symm)
  by_contra hne
  have hlt : f.natDegree < p - 1 := by omega
  have hsum0 : ∑ x : ZMod p, f.eval x = 0 := by
    simp only [Polynomial.eval_eq_sum_range]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by rw [hcard]; omega), mul_zero]
  apply hgeom
  rw [← hsumr, ← hsum0]
  exact Finset.sum_congr rfl (fun x _ => (hev x).symm)
