import OMAReductions.R_Erdos950_erdos_950_parts_ii_R1
import Mathlib

-- Step Erdos950.erdos_950.parts.ii.R1.H1: hypothesis H1 of reduction Erdos950.erdos_950.parts.ii.R1
-- Credit: @shenxicao
-- Reindex p = n - d: f n = sum over d in [1, n] with n - d prime of 1/d. For any real y pick a natural
-- M > y; the hypothesis gives arbitrarily large n with that sum >= M, i.e. frequently M <= f n, so
-- y < M <= limsup f. Hence the limsup (in EReal) is top.

open Filter

lemma OMA.reindex950 (n : ℕ) : Erdos950.f n = ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℝ) / (d : ℝ) := by
  unfold Erdos950.f
  apply Finset.sum_nbij' (fun p => n - p) (fun d => n - d)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show n - (n - p) = p by omega]; exact Nat.prime_iff.mpr hp.2
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_iff.mp hd.2⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rw [Nat.cast_sub hp.1.le]
theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R1.H1 := by
  intro hyp
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  obtain ⟨M, hM⟩ := exists_nat_gt y
  calc (y : EReal) < ((M : ℝ) : EReal) := by exact_mod_cast hM
    _ ≤ atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal)) := by
      apply le_limsup_of_frequently_le'
      rw [frequently_atTop]
      intro N
      obtain ⟨n, hn, hsum⟩ := hyp M N
      refine ⟨n, hn, ?_⟩
      have hR : (M : ℝ) ≤ Erdos950.f n := by
        rw [OMA.reindex950]
        have h := (Rat.cast_le (K := ℝ)).mpr hsum
        push_cast at h
        exact h
      exact_mod_cast hR
