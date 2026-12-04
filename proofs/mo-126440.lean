import OMAStatements.S_mo_126440
import Mathlib

namespace OMA.MO126440
end OMA.MO126440

open OMA.S_mo_126440 in
theorem OMA.solution : type_of% @OMA.S_mo_126440.main := by
  intro d hd
  have hd2' : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  refine ⟨Real.sqrt_lt_sqrt (by positivity) (by linarith), ?_⟩
  intro c hc0 hc
  have hc2 : c ^ 2 < 2 * (d:ℝ) - 1 := by
    have := (Real.lt_sqrt hc0).mp hc
    linarith
  set gap : ℝ := 2 * (d:ℝ) - 1 - c ^ 2 with hgap
  have hgpos : 0 < gap := by linarith
  refine ⟨⌈(d:ℝ) ^ 3 / gap⌉₊ + d + 1, ?_⟩
  intro m hm adj _ hreg
  obtain ⟨hout, hin⟩ := hreg
  have hm0 : 0 < m := by omega
  have hceil : (d:ℝ) ^ 3 / gap ≤ (m:ℝ) - d - 1 := by
    have h1 := Nat.le_ceil ((d:ℝ) ^ 3 / gap)
    have h2 : ((⌈(d:ℝ) ^ 3 / gap⌉₊ + d + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at h2
    linarith
  set w : Fin m := ⟨0, hm0⟩ with hw
  set dR : ℝ := (d : ℝ) with hdR
  set mR : ℝ := (m : ℝ) with hmR
  have hmR' : dR + 1 ≤ mR := by
    rw [hdR, hmR]
    have : d + 1 ≤ m := by omega
    exact_mod_cast this
  have hmgap : dR ^ 3 ≤ mR * gap := by
    have h5 : dR ^ 3 / gap ≤ mR := by linarith
    have := (div_le_iff₀ hgpos).mp h5
    linarith
  have hd2 : (2:ℝ) ≤ dR := by rw [hdR]; exact_mod_cast hd
  have hdpos : 0 < dR := by linarith
  have hsq4 : 4 ≤ dR ^ 2 := by nlinarith
  have hdm : dR < mR := by nlinarith
  have hmpos : 0 < mR := by linarith
  set y : Fin m → ℝ := fun i => if adj w i then 1 else 0 with hy
  set x : Fin m → ℝ := fun i => y i - dR / mR with hx
  have hy_sum : ∑ i, y i = dR := by
    simp only [hy, Finset.sum_boole, hout w, hdR]
  have hy_sq : ∑ i, y i ^ 2 = dR := by
    rw [← hy_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hy]
    split_ifs <;> norm_num
  have hx_sum : ∑ i, x i = 0 := by
    simp only [hx, Finset.sum_sub_distrib, hy_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← hmR]
    field_simp
    ring
  have hx_sq : ∑ i, x i ^ 2 = dR - dR ^ 2 / mR := by
    have : ∀ i, x i ^ 2 = y i ^ 2 - 2 * (dR / mR) * y i + (dR / mR) ^ 2 := fun i => by
      simp only [hx]; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_sq,
      hy_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hmR]
    field_simp
    ring
  set cnt : Fin m → ℕ := fun v => (Finset.univ.filter (fun u => adj v u ∧ adj w u)).card
    with hcnt
  have hAx : ∀ v, adjApply adj x v = (cnt v : ℝ) - dR ^ 2 / mR := by
    intro v
    simp only [adjApply, hx, Finset.sum_sub_distrib, Finset.sum_const, hout v, nsmul_eq_mul]
    have : ∑ u ∈ Finset.univ.filter (fun u => adj v u), y u = cnt v := by
      simp only [hy]
      rw [Finset.sum_boole, Finset.filter_filter]
    rw [this, ← hdR]
    ring
  have hcnt_sum : ∑ v, (cnt v : ℝ) = dR ^ 2 := by
    have h1 : ∀ v, (cnt v : ℝ) = ∑ u, (if adj v u then (1:ℝ) else 0) * y u := by
      intro v
      simp only [hcnt, hy, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_boole, Finset.filter_filter]
      congr 2
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have h2 : ∀ u : Fin m, (∑ v, (if adj v u then (1:ℝ) else 0)) = dR := by
      intro u
      rw [Finset.sum_boole, hin u]
    simp_rw [h2, ← Finset.mul_sum, hy_sum]
    ring
  have hcw : cnt w = d := by
    simp only [hcnt, and_self, hout w]
  have hcnt_sq : 2 * dR ^ 2 - dR ≤ ∑ v, (cnt v : ℝ) ^ 2 := by
    have hs := hcnt_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at hs ⊢
    rw [hcw] at hs ⊢
    have h1 : ∑ v ∈ Finset.univ.erase w, (cnt v : ℝ) ≤
        ∑ v ∈ Finset.univ.erase w, (cnt v : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro v _
      have h : (cnt v : ℝ) ≤ (cnt v : ℝ) ^ 2 := by
        have : (cnt v) ≤ (cnt v) ^ 2 := Nat.le_self_pow (by norm_num) _
        exact_mod_cast this
      exact h
    rw [← hdR] at hs ⊢
    nlinarith
  have hAx_sq : ∑ v, adjApply adj x v ^ 2 = ∑ v, (cnt v : ℝ) ^ 2 - dR ^ 4 / mR := by
    have : ∀ v, adjApply adj x v ^ 2 =
        (cnt v : ℝ) ^ 2 - 2 * (dR ^ 2 / mR) * (cnt v : ℝ) + (dR ^ 2 / mR) ^ 2 := fun v => by
      rw [hAx]; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcnt_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hmR]
    field_simp
    ring
  refine ⟨x, hx_sum, ?_, ?_⟩
  · intro h
    have h2 := hx_sq
    rw [h] at h2
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h2
    have : dR ^ 2 / mR < dR := by
      rw [div_lt_iff₀ hmpos]
      nlinarith [mul_lt_mul_of_pos_left hdm hdpos]
    linarith
  · rw [hx_sq, hAx_sq]
    have key : c ^ 2 * (dR - dR ^ 2 / mR) ≤ 2 * dR ^ 2 - dR - dR ^ 4 / mR := by
      have e1 : c ^ 2 * (dR - dR ^ 2 / mR) = (c ^ 2 * (dR * mR - dR ^ 2)) / mR := by field_simp
      have e2 : 2 * dR ^ 2 - dR - dR ^ 4 / mR = ((2 * dR ^ 2 - dR) * mR - dR ^ 4) / mR := by
        field_simp
      rw [e1, e2]
      apply div_le_div_of_nonneg_right _ hmpos.le
      have h3 : dR * dR ^ 3 ≤ dR * (mR * gap) := mul_le_mul_of_nonneg_left hmgap hdpos.le
      have h4 : 0 ≤ c ^ 2 * dR ^ 2 := by positivity
      rw [hgap] at h3
      nlinarith
    linarith
