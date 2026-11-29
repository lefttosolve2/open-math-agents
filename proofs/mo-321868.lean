import OMAStatements.S_mo_321868
import Mathlib

namespace OMA.P_mo_321868

open scoped TensorProduct
open Module

variable {k : Type*} [CommRing k] {M N : Type*} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- Reduction step: a linear relation `∑ c i • g i = 0` among the right factors lets us rewrite
`c j • ∑ f i ⊗ g i` as a sum over the index set with `j` removed. -/
lemma smul_sum_eq_erase {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Dual k M)
    (g : ι → Dual k N) (c : ι → k) (hc : ∑ i ∈ s, c i • g i = 0) (j : ι) (hj : j ∈ s) :
    c j • ∑ i ∈ s, f i ⊗ₜ[k] g i
      = ∑ i ∈ s.erase j, (c j • f i - c i • f j) ⊗ₜ[k] g i := by
  have h1 : ∑ i ∈ s.erase j, -(c i • g i) = c j • g j := by
    rw [← Finset.add_sum_erase s _ hj] at hc
    rw [Finset.sum_neg_distrib, ← eq_neg_of_add_eq_zero_left hc]
  have h2 : ∑ i ∈ s.erase j, (c j • f i - c i • f j) ⊗ₜ[k] g i
      = c j • ∑ i ∈ s.erase j, f i ⊗ₜ[k] g i + f j ⊗ₜ[k] ∑ i ∈ s.erase j, -(c i • g i) := by
    rw [Finset.smul_sum, TensorProduct.tmul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.sub_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
      TensorProduct.smul_tmul, TensorProduct.tmul_neg, sub_eq_add_neg]
  rw [h2, h1, ← Finset.add_sum_erase s _ hj, smul_add, TensorProduct.tmul_smul, add_comm]

/-- The kernel of the canonical map contains no nonzero finite sum of pure tensors:
induction on the number of terms. -/
lemma sum_eq_zero_of_dualDistrib_eq_zero [IsDomain k]
    [IsTorsionFree k (Dual k M ⊗[k] Dual k N)] {ι : Type*} [DecidableEq ι] (n : ℕ) :
    ∀ (s : Finset ι) (f : ι → Dual k M) (g : ι → Dual k N), s.card = n →
      TensorProduct.dualDistrib k M N (∑ i ∈ s, f i ⊗ₜ[k] g i) = 0 →
      ∑ i ∈ s, f i ⊗ₜ[k] g i = 0 := by
  induction n with
  | zero =>
    intro s f g hs _
    rw [Finset.card_eq_zero] at hs
    rw [hs, Finset.sum_empty]
  | succ n ih =>
    intro s f g hs h0
    by_cases hdep : ∃ c : ι → k, ∑ i ∈ s, c i • g i = 0 ∧ ∃ j ∈ s, c j ≠ 0
    · -- the right factors are linearly dependent: remove one term
      obtain ⟨c, hc, j, hj, hcj⟩ := hdep
      have hrw := smul_sum_eq_erase s f g c hc j hj
      have hcard : (s.erase j).card = n := by
        rw [Finset.card_erase_of_mem hj, hs]; rfl
      have hz : TensorProduct.dualDistrib k M N
          (∑ i ∈ s.erase j, (c j • f i - c i • f j) ⊗ₜ[k] g i) = 0 := by
        rw [← hrw, map_smul, h0, smul_zero]
      have hsm := ih (s.erase j) (fun i => c j • f i - c i • f j) g hcard hz
      rw [← hrw] at hsm
      exact (smul_eq_zero_iff_right hcj).1 hsm
    · -- the right factors are linearly independent: every left factor vanishes
      have hind : ∀ c : ι → k, ∑ i ∈ s, c i • g i = 0 → ∀ j ∈ s, c j = 0 := by
        intro c hc j hj
        by_contra hne
        exact hdep ⟨c, hc, j, hj, hne⟩
      have hf : ∀ j ∈ s, f j = 0 := by
        intro j hj
        ext m
        have hm : ∑ i ∈ s, (f i m) • g i = 0 := by
          ext x
          have hx := congrArg (fun φ : Dual k (M ⊗[k] N) => φ (m ⊗ₜ[k] x)) h0
          simpa [map_sum, LinearMap.sum_apply] using hx
        simpa using hind (fun i => f i m) hm j hj
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hf i hi, TensorProduct.zero_tmul]

end OMA.P_mo_321868

open OMA.S_mo_321868 OMA.P_mo_321868 in
theorem OMA.solution : type_of% @OMA.S_mo_321868.main := by
  intro k _ _ M N _ _ _ _ _
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
  rw [hS] at ht ⊢
  exact sum_eq_zero_of_dualDistrib_eq_zero S.card S Prod.fst Prod.snd rfl ht
