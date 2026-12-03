import OMAStatements.S_arxiv_2404_07013

namespace OMA.P_arxiv_2404_07013

open OMA.S_arxiv_2404_07013

private lemma rpow_sub_le_of_le_one {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hb0 : 0 ≤ b) (hba : b ≤ a) : a ^ p - b ^ p ≤ (a - b) ^ p := by
  have hab : 0 ≤ a - b := by linarith
  have h1 : (b + (a - b)) ^ p ≤ b ^ p + (a - b) ^ p :=
    Real.rpow_add_le_add_rpow hb0 hab hp0.le hp1
  rw [add_sub_cancel] at h1
  linarith

private lemma rpow_sub_le_of_one_le {p T a b : ℝ} (hp1 : 1 < p)
    (hb0 : 0 ≤ b) (hba : b ≤ a) (haT : a ≤ T) :
    a ^ p - b ^ p ≤ p * T ^ (p - 1) * (a - b) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc b a) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
    have hdiff : ∀ x ∈ Set.Ioo b a, HasDerivAt (fun x : ℝ => x ^ p) (p * x ^ (p - 1)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_le_of_lt hb0 hx.1
      exact Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ p)
      (fun x => p * x ^ (p - 1)) hlt hcont hdiff
    have hdiff_pos : 0 < a - b := sub_pos.mpr hlt
    have heq : a ^ p - b ^ p = p * c ^ (p - 1) * (a - b) := by
      rw [eq_div_iff hdiff_pos.ne'] at hmv
      linarith
    have hc0 : 0 ≤ c := le_trans hb0 hc.1.le
    have hcT : c ≤ T := le_trans hc.2.le haT
    have hpow : c ^ (p - 1) ≤ T ^ (p - 1) :=
      Real.rpow_le_rpow hc0 hcT (by linarith)
    rw [heq]
    have hp0 : 0 ≤ p := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hp0) hdiff_pos.le

theorem solution : ∀ H T t s : ℝ, 0 < H → t ∈ Set.Icc 0 T → s ∈ Set.Icc 0 T →
    (H ≤ 1 / 2 → |t ^ (2 * H) - s ^ (2 * H)| ≤ |t - s| ^ (2 * H)) ∧
    (1 / 2 < H → |t ^ (2 * H) - s ^ (2 * H)| ≤ 2 * H * T ^ (2 * H - 1) * |t - s|) := by
  intro H T t s hH ht hs
  constructor
  · intro hH1
    rcases le_total s t with hst | hts
    · have hmono : s ^ (2 * H) ≤ t ^ (2 * H) := Real.rpow_le_rpow hs.1 hst (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hst)]
      exact rpow_sub_le_of_le_one (by linarith) (by linarith) hs.1 hst
    · have hmono : t ^ (2 * H) ≤ s ^ (2 * H) := Real.rpow_le_rpow ht.1 hts (by linarith)
      rw [abs_sub_comm (t ^ (2 * H)), abs_sub_comm t s,
        abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hts)]
      exact rpow_sub_le_of_le_one (by linarith) (by linarith) ht.1 hts
  · intro hH1
    rcases le_total s t with hst | hts
    · have hmono : s ^ (2 * H) ≤ t ^ (2 * H) := Real.rpow_le_rpow hs.1 hst (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hst)]
      exact rpow_sub_le_of_one_le (by linarith) hs.1 hst ht.2
    · have hmono : t ^ (2 * H) ≤ s ^ (2 * H) := Real.rpow_le_rpow ht.1 hts (by linarith)
      rw [abs_sub_comm (t ^ (2 * H)), abs_sub_comm t s,
        abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hts)]
      exact rpow_sub_le_of_one_le (by linarith) ht.1 hts hs.2

end OMA.P_arxiv_2404_07013

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := OMA.P_arxiv_2404_07013.solution
