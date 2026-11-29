import OMAStatements.S_oeis_a139251
import Mathlib

namespace OMA.P_oeis_a139251

open OMA.S_oeis_a139251

private theorem added_pow_two (k : ℕ) : added (2 ^ k) = 2 ^ k := by
  rw [added]
  have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
  simp [hlog]

private theorem added_step {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j < 2 ^ k) :
    added (2 ^ k + j) = 2 * added j + added (j + 1) := by
  rw [added]
  have hlog : Nat.log 2 (2 ^ k + j) = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity) (by omega))
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hb1 : 1 < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have hb2 : 2 ^ k < 2 ^ k + j := by omega
  simp [hlog, hb1, hb2]

private theorem sum_shift (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 (m - 1), added (j + 1) + 1 =
      (∑ t ∈ Finset.Icc 1 (m - 1), added t) + added m := by
  have h1 : ∑ j ∈ Finset.Icc 1 (m - 1), added (j + 1) =
      ∑ u ∈ Finset.Icc 2 m, added u := by
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    · intro a _ b _ h; dsimp at h; omega
    · intro u hu
      simp only [Finset.mem_Icc, Finset.mem_coe, Set.mem_image] at hu ⊢
      exact ⟨u - 1, by omega, by omega⟩
    · intro _ _; rfl
  rw [h1]
  have hleft : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hright : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hadd1 : added 1 = 1 := by simpa using added_pow_two 0
  have hsumL : ∑ u ∈ Finset.Icc 1 m, added u = 1 + ∑ u ∈ Finset.Icc 2 m, added u := by
    rw [hleft, Finset.sum_insert (by simp), hadd1]
  have hsumR : ∑ u ∈ Finset.Icc 1 m, added u =
      added m + ∑ t ∈ Finset.Icc 1 (m - 1), added t := by
    rw [hright, Finset.sum_insert (by simp; omega)]
  omega

private theorem block_sum (k : ℕ) :
    (∑ t ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1), added t = 2 ^ k * (2 ^ (k + 1) - 1)) ∧
    (3 * (∑ t ∈ Finset.Icc 1 (2 ^ k - 1), added t) + 3 * 2 ^ k = 2 * 4 ^ k + 1) := by
  induction k with
  | zero =>
    have hadd1 : added 1 = 1 := by simpa using added_pow_two 0
    simp [hadd1]
  | succ k ih =>
    rcases ih with ⟨hT, hS⟩
    have hsplit : Finset.Icc 1 (2 ^ (k + 1) - 1) =
        Finset.Icc 1 (2 ^ k - 1) ∪ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ k - 1)) (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hS1 : ∑ t ∈ Finset.Icc 1 (2 ^ (k + 1) - 1), added t =
        (∑ t ∈ Finset.Icc 1 (2 ^ k - 1), added t) +
          ∑ t ∈ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1), added t := by
      rw [hsplit, Finset.sum_union hdisj]
    have hSnext : 3 * (∑ t ∈ Finset.Icc 1 (2 ^ (k + 1) - 1), added t) + 3 * 2 ^ (k + 1) =
        2 * 4 ^ (k + 1) + 1 := by
      rw [hS1, hT]
      have hp1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hsq : 2 ^ k * 2 ^ k = 4 ^ k := by
        rw [← mul_pow]; norm_num
      zify [hp1] at hS ⊢
      nlinarith
    have hIcc : Finset.Icc (2 ^ (k + 1)) (2 ^ (k + 2) - 1) =
        insert (2 ^ (k + 1)) (Finset.Icc (2 ^ (k + 1) + 1) (2 ^ (k + 2) - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      omega
    have hshift : ∑ t ∈ Finset.Icc (2 ^ (k + 1) + 1) (2 ^ (k + 2) - 1), added t =
        ∑ j ∈ Finset.Icc 1 (2 ^ (k + 1) - 1), (2 * added j + added (j + 1)) := by
      refine Finset.sum_nbij (· - 2 ^ (k + 1)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_Icc] at ht ⊢
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega
      · intro a ha b hb h
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp at h
        omega
      · intro j hj
        simp only [Finset.mem_Icc, Finset.mem_coe, Set.mem_image] at hj ⊢
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        exact ⟨2 ^ (k + 1) + j, by omega, by omega⟩
      · intro t ht
        simp only [Finset.mem_Icc] at ht
        have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        have ht_eq : t = 2 ^ (k + 1) + (t - 2 ^ (k + 1)) := by omega
        conv_lhs => rw [ht_eq]
        exact added_step (by omega) (by omega) (by omega)
    have hTnext : ∑ t ∈ Finset.Icc (2 ^ (k + 1)) (2 ^ (k + 2) - 1), added t =
        2 ^ (k + 1) * (2 ^ (k + 2) - 1) := by
      rw [hIcc, Finset.sum_insert (by simp), added_pow_two, hshift,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsh := sum_shift (2 ^ (k + 1)) Nat.one_le_two_pow
      rw [added_pow_two] at hsh
      have hp2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
      have h22 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      have hsq : 2 ^ (k + 1) * 2 ^ (k + 1) = 4 ^ (k + 1) := by
        rw [← mul_pow]; norm_num
      zify [hp2] at hSnext hsh ⊢
      nlinarith
    exact ⟨hTnext, hSnext⟩

end OMA.P_oeis_a139251

theorem OMA.solution : type_of% @OMA.S_oeis_a139251.main := by
  intro k _
  dsimp only
  intro hprime
  have he : 1 ≤ OMA.S_oeis_a139251.exponent k := by
    by_contra h
    have h0 : OMA.S_oeis_a139251.exponent k = 0 := by omega
    rw [h0] at hprime
    norm_num at hprime
  have h1 : OMA.S_oeis_a139251.exponent k = (OMA.S_oeis_a139251.exponent k - 1) + 1 := by omega
  conv_lhs => rw [h1]
  conv_rhs => rw [h1]
  exact (OMA.P_oeis_a139251.block_sum (OMA.S_oeis_a139251.exponent k - 1)).1
