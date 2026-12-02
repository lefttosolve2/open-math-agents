import OMAStatements.S_arxiv_2012_05118
import Mathlib

namespace OMA.S_arxiv_2012_05118

private lemma log_le_half_sub_inv {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ (t - t⁻¹) / 2 := by
  let g : ℝ → ℝ := fun x => (x - x⁻¹) / 2 - Real.log x
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hd1 : DifferentiableAt ℝ (fun y : ℝ => (y - y⁻¹) / 2) x :=
        ((differentiableAt_id.sub (differentiableAt_inv hxpos.ne')).div_const 2)
      have hd2 : DifferentiableAt ℝ Real.log x := Real.differentiableAt_log hxpos.ne'
      exact (hd1.sub hd2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      have hd1 : DifferentiableAt ℝ (fun y : ℝ => (y - y⁻¹) / 2) x :=
        ((differentiableAt_id.sub (differentiableAt_inv hxpos.ne')).div_const 2)
      have hd2 : DifferentiableAt ℝ Real.log x := Real.differentiableAt_log hxpos.ne'
      exact (hd1.sub hd2).differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      have hdg : HasDerivAt g ((1 - -(x ^ 2)⁻¹) / 2 - x⁻¹) x := by
        have h1 : HasDerivAt (fun y : ℝ => y - y⁻¹) (1 - -(x ^ 2)⁻¹) x :=
          (hasDerivAt_id x).sub (hasDerivAt_inv hxpos.ne')
        have h2 : HasDerivAt (fun y : ℝ => (y - y⁻¹) / 2) ((1 - -(x ^ 2)⁻¹) / 2) x :=
          h1.div_const 2
        have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
        exact h2.sub h3
      rw [hdg.deriv]
      have hsq : 0 ≤ (1 - x⁻¹) ^ 2 := sq_nonneg _
      have heq : (1 - -(x ^ 2)⁻¹) / 2 - x⁻¹ = (1 - x⁻¹) ^ 2 / 2 := by
        field_simp
        ring
      linarith
  have h1 := hmono (Set.mem_Ici.mpr (le_refl 1)) ht ht
  simp only [g, inv_one, sub_self, zero_div, Real.log_one] at h1
  linarith

private lemma log_ratio_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) / 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [one_le_div hkpos]
    exact_mod_cast Nat.le_succ k
  have h := log_le_half_sub_inv ht
  have heq : (((k + 1 : ℕ) : ℝ) / (k : ℝ) - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹) / 2 =
      (1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) / 2 := by
    rw [inv_div]
    push_cast
    field_simp
    ring
  linarith

private lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]
      ring
    · have ha : a = b + 1 := by omega
      subst ha
      simp

private lemma harmonic_cast_eq_sum_Ico (m : ℕ) :
    (harmonic m : ℝ) = ∑ k ∈ Finset.Ico 1 (m + 1), (1 / (k : ℝ)) := by
  induction m with
  | zero => simp [harmonic_zero]
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    simp [one_div]

lemma solution_aux :
    ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) + 1) * ((harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ)) >
          ((n : ℝ) - 1) * Real.log 2 ↔ 2 ≤ n) := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    simp
  · have hn2 : 2 ≤ n := by omega
    simp only [hn2, iff_true]
    have hsum_log : ∑ k ∈ Finset.Ico n (2 * n), Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
        Real.log 2 := by
      have hterm : ∀ k ∈ Finset.Ico n (2 * n),
          Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
            Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk1pos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact Real.log_div hk1pos hkpos
      rw [Finset.sum_congr rfl hterm,
        sum_Ico_telescope (fun k : ℕ => Real.log (k : ℝ)) (by omega : n ≤ 2 * n)]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Real.log_div (by positivity : ((2 * n : ℕ) : ℝ) ≠ 0) hn0]
      congr 1
      push_cast
      field_simp
    have hsum_le : Real.log 2 ≤
        ∑ k ∈ Finset.Ico n (2 * n), (1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) / 2 := by
      rw [← hsum_log]
      exact Finset.sum_le_sum fun k hk => log_ratio_le (by rw [Finset.mem_Ico] at hk; omega)
    have hdiff : (harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ) =
        ∑ k ∈ Finset.Ico (n + 2) (2 * n + 1), (1 / (k : ℝ)) := by
      rw [harmonic_cast_eq_sum_Ico (2 * n), harmonic_cast_eq_sum_Ico (n + 1)]
      have hsplit := Finset.sum_Ico_consecutive (f := fun k : ℕ => 1 / (k : ℝ))
        (by omega : 1 ≤ n + 2) (by omega : n + 2 ≤ 2 * n + 1)
      linarith
    have hsum_rhs : ∑ k ∈ Finset.Ico n (2 * n), (1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) / 2 =
        1 / (4 * (n : ℝ)) + 1 / ((n : ℝ) + 1) + ((harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ)) := by
      have h1 : ∑ k ∈ Finset.Ico n (2 * n), (1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) / 2 =
          ((∑ k ∈ Finset.Ico n (2 * n), (1 / (k : ℝ))) +
            (∑ k ∈ Finset.Ico n (2 * n), (1 / ((k + 1 : ℕ) : ℝ)))) / 2 := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      rw [h1]
      have hshift : ∑ k ∈ Finset.Ico n (2 * n), (1 / ((k + 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Ico (n + 1) (2 * n + 1), (1 / (k : ℝ)) := by
        rw [Finset.sum_Ico_add' (f := fun k : ℕ => 1 / (k : ℝ)) n (2 * n) 1]
      rw [hshift]
      have hA : ∑ k ∈ Finset.Ico n (2 * n), (1 / (k : ℝ)) =
          1 / (n : ℝ) + 1 / ((n : ℝ) + 1) +
            ∑ k ∈ Finset.Ico (n + 2) (2 * n), (1 / (k : ℝ)) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : n < 2 * n),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : n + 1 < 2 * n)]
        push_cast
        ring
      have hB : ∑ k ∈ Finset.Ico (n + 1) (2 * n + 1), (1 / (k : ℝ)) =
          1 / ((n : ℝ) + 1) + (∑ k ∈ Finset.Ico (n + 2) (2 * n), (1 / (k : ℝ))) +
            1 / (2 * (n : ℝ)) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : n + 1 < 2 * n + 1),
          Finset.sum_Ico_succ_top (by omega : n + 2 ≤ 2 * n)]
        push_cast
        ring
      have hC : (harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ) =
          (∑ k ∈ Finset.Ico (n + 2) (2 * n), (1 / (k : ℝ))) + 1 / (2 * (n : ℝ)) := by
        rw [hdiff, Finset.sum_Ico_succ_top (by omega : n + 2 ≤ 2 * n)]
        push_cast
        rfl
      rw [hA, hB, hC]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    rw [hsum_rhs] at hsum_le
    have hlog2 : (0.6931 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le hn1_pos.le
    have hterm1 : ((n : ℝ) + 1) * (1 / (4 * (n : ℝ))) ≤ 3 / 8 := by
      rw [show ((n : ℝ) + 1) * (1 / (4 * (n : ℝ))) = ((n : ℝ) + 1) / (4 * (n : ℝ)) by ring]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hterm2 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by
      field_simp
    linarith

end OMA.S_arxiv_2012_05118

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05118.main := OMA.S_arxiv_2012_05118.solution_aux
