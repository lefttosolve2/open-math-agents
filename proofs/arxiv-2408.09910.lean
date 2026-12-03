import OMAStatements.S_arxiv_2408_09910
import Mathlib

namespace OMA.P_arxiv_2408_09910

open Metric

instance instTwoPiPos' : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

lemma L (a : ℝ) (ha : Irrational (a / (2 * Real.pi))) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ y : AddCircle (2 * Real.pi), ∃ k : ℕ, 0 < k ∧ k < N ∧
      dist (k • (a : AddCircle (2 * Real.pi))) y < ε := by
  have hd : DenseRange (fun k : ℤ => k • (a : AddCircle (2 * Real.pi))) :=
    AddCircle.denseRange_zsmul_coe_iff.2 ha
  have cover : (Set.univ : Set (AddCircle (2 * Real.pi))) ⊆
      ⋃ k : ℤ, ball (k • (a : AddCircle (2 * Real.pi))) ε := by
    intro y _
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hd y ε hε
    exact Set.mem_iUnion.2 ⟨k, by rw [mem_ball]; exact hk⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun k : ℤ => ball (k • (a : AddCircle (2 * Real.pi))) ε) (fun _ => isOpen_ball) cover
  refine ⟨2 * t.sup Int.natAbs + 2, fun y => ?_⟩
  set K := t.sup Int.natAbs
  have hy := ht (Set.mem_univ (y - ((K + 1 : ℕ) : ℤ) • (a : AddCircle (2 * Real.pi))))
  rw [Set.mem_iUnion₂] at hy
  obtain ⟨k, hkt, hk⟩ := hy
  have hkK : k.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hkt
  have habs : |k| ≤ (K : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hkK
  have h1 := (abs_le.1 habs).1
  have h2 := (abs_le.1 habs).2
  refine ⟨(k + ((K + 1 : ℕ) : ℤ)).toNat, by omega, by omega, ?_⟩
  have e1 : ((k + ((K + 1 : ℕ) : ℤ)).toNat : ℕ) • (a : AddCircle (2 * Real.pi)) =
      (k + ((K + 1 : ℕ) : ℤ)) • (a : AddCircle (2 * Real.pi)) := by
    rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
  rw [e1, add_zsmul]
  rw [mem_ball] at hk
  calc dist (k • (a : AddCircle (2 * Real.pi)) + ((K + 1 : ℕ) : ℤ) • (a : AddCircle (2 * Real.pi))) y
      = dist (k • (a : AddCircle (2 * Real.pi)) + ((K + 1 : ℕ) : ℤ) • (a : AddCircle (2 * Real.pi)))
          ((y - ((K + 1 : ℕ) : ℤ) • (a : AddCircle (2 * Real.pi))) +
            ((K + 1 : ℕ) : ℤ) • (a : AddCircle (2 * Real.pi))) := by rw [sub_add_cancel]
    _ = dist (k • (a : AddCircle (2 * Real.pi)))
          (y - ((K + 1 : ℕ) : ℤ) • (a : AddCircle (2 * Real.pi))) := dist_add_right _ _ _
    _ < ε := by rw [dist_comm]; exact hk

end OMA.P_arxiv_2408_09910

open OMA.P_arxiv_2408_09910 Metric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  intro a ha e τ hτ
  have huc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuous_iff.1 huc τ hτ
  obtain ⟨N, hN⟩ := L a ha δ hδ
  refine ⟨N, fun r s => ?_⟩
  have step : ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ k < N ∧
      dist (e (r + (m + k) • (a : AddCircle (2 * Real.pi)))) s < τ := by
    intro m
    obtain ⟨k, hk0, hkN, hk⟩ := hN (e.symm s - (r + m • (a : AddCircle (2 * Real.pi))))
    refine ⟨k, hk0, hkN, ?_⟩
    have hd : dist (r + (m + k) • (a : AddCircle (2 * Real.pi))) (e.symm s) < δ := by
      rw [dist_eq_norm] at hk ⊢
      convert hk using 2
      rw [add_nsmul]
      abel
    have := hδe hd
    rwa [Homeomorph.apply_symm_apply] at this
  choose g hg0 hgN hgd using step
  let f : ℕ → ℕ := fun m => m + g m
  let visits : ℕ → ℕ := fun j => Nat.rec (f 0) (fun _ v => f v) j
  have hv0 : visits 0 = 0 + g 0 := rfl
  have hvs : ∀ j, visits (j + 1) = visits j + g (visits j) := fun j => rfl
  refine ⟨visits, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv0]; have := hg0 0; omega
  · rw [hv0]; have := hgN 0; omega
  · apply strictMono_nat_of_lt_succ
    intro j; rw [hvs]; have := hg0 (visits j); omega
  · intro j; rw [hvs]; have := hgN (visits j); omega
  · intro j
    cases j with
    | zero => exact hgd 0
    | succ j => exact hgd (visits j)
