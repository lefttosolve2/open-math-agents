import OMAStatements.S_mo_429976
import Mathlib

namespace OMA.W240

noncomputable def aa (t : ℝ) : ℝ := -1/4 - t ^ 2 / (16 * (1 - t))

noncomputable def bb (n : ℕ) : ℝ := aa ((n : ℝ)⁻¹)

noncomputable def qq : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => qq (n + 1) * (2 * (n : ℝ) + 3) / (4 * (n : ℝ) + 4)

noncomputable def ss (n : ℕ) : ℝ := 1 - (1/4) * ∑ k ∈ Finset.range n, 1 / (2 * (k : ℝ) + 1)

noncomputable def pp (n : ℕ) : ℝ := qq n * ss n

lemma bb0 : bb 0 = -1/4 := by simp [bb, aa]

lemma bb1 : bb 1 = -1/4 := by simp [bb, aa]

lemma bb2 (n : ℕ) : bb (n + 2) = -1/4 - 1 / (16 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [bb, aa]
  push_cast
  have h3 : 1 - ((n : ℝ) + 2)⁻¹ = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    field_simp; ring
  rw [h3]
  first | (field_simp; done) | (field_simp; ring)

lemma ss_succ (n : ℕ) : ss (n + 1) = ss n - 1 / (4 * (2 * (n : ℝ) + 1)) := by
  simp only [ss, Finset.sum_range_succ]
  have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring)

lemma qrec (n : ℕ) : qq (n + 2) = qq (n + 1) + bb (n + 1) * qq n := by
  rcases n with _ | m
  · simp [qq, bb1]; norm_num
  · rw [bb2]
    have e1 : qq (m + 1 + 2) = qq (m + 2) * (2 * ((m + 1 : ℕ) : ℝ) + 3) / (4 * ((m + 1 : ℕ) : ℝ) + 4) := rfl
    have e2 : qq (m + 2) = qq (m + 1) * (2 * (m : ℝ) + 3) / (4 * (m : ℝ) + 4) := rfl
    rw [e1, show m + 1 + 1 = m + 2 by ring, e2]
    push_cast
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 4 * (m : ℝ) + 4 ≠ 0 := by positivity
    have h4 : 4 * ((m : ℝ) + 1) + 4 ≠ 0 := by positivity
    field_simp
    ring

lemma prec (n : ℕ) : pp (n + 2) = pp (n + 1) + bb (n + 1) * pp n := by
  simp only [pp]
  rw [qrec, ss_succ (n + 1), ss_succ n]
  rcases n with _ | m
  · simp [qq, bb1, ss]; norm_num
  · rw [bb2]
    have e2 : qq (m + 2) = qq (m + 1) * (2 * (m : ℝ) + 3) / (4 * (m : ℝ) + 4) := rfl
    rw [show m + 1 + 1 = m + 2 by ring, e2]
    push_cast
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 4 * (m : ℝ) + 4 ≠ 0 := by positivity
    have h5 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
    have h6 : 2 * ((m : ℝ) + 1) + 1 ≠ 0 := by positivity
    have h7 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma pair (n : ℕ) : OMA.S_mo_429976.convergentPair bb n = (pp n, qq n) ∧
    OMA.S_mo_429976.convergentPair bb (n + 1) = (pp (n + 1), qq (n + 1)) := by
  induction n with
  | zero =>
    constructor
    · simp [OMA.S_mo_429976.convergentPair, pp, qq, ss]
    · simp [OMA.S_mo_429976.convergentPair, pp, qq, ss, bb0]; norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, OMA.S_mo_429976.convergentPair, ih.1, ih.2]
    simp only
    rw [prec, qrec]

lemma qq_pos (n : ℕ) : 0 < qq n := by
  have : ∀ n, 0 < qq (n + 1) := by
    intro n
    induction n with
    | zero => simp [qq]
    | succ n ih =>
      show 0 < qq (n + 1) * (2 * (n : ℝ) + 3) / (4 * (n : ℝ) + 4)
      positivity
  rcases n with _ | n
  · simp [qq]
  · exact this n

lemma bb_neg (n : ℕ) : bb n < 0 := by
  rcases n with _ | _ | n
  · rw [bb0]; norm_num
  · rw [bb1]; norm_num
  · rw [bb2]
    have : 0 < 1 / (16 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) := by positivity
    linarith

lemma ss_tendsto : Filter.Tendsto ss Filter.atTop Filter.atBot := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have h' : Filter.Tendsto (fun n => (1/8 : ℝ) * ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)) Filter.atTop Filter.atTop :=
    h.const_mul_atTop (by norm_num)
  have h'' := Filter.tendsto_atBot_add_const_left _ 1 (Filter.tendsto_neg_atTop_atBot.comp h')
  refine Filter.tendsto_atBot_mono (fun n => ?_) h''
  simp only [ss, Function.comp]
  have : (1/8 : ℝ) * ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤
      (1/4) * ∑ k ∈ Finset.range n, 1 / (2 * (k : ℝ) + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h0 : (0:ℝ) ≤ i := by positivity
    have e1 : (1/8:ℝ) * (1 / ((i:ℝ) + 1)) = 1 / (8 * (i:ℝ) + 8) := by
      first | (field_simp; done) | (field_simp; ring)
    have e2 : (1/4:ℝ) * (1 / (2 * (i:ℝ) + 1)) = 1 / (8 * (i:ℝ) + 4) := by
      first | (field_simp; done) | (field_simp; ring)
    rw [e1, e2]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  linarith

end OMA.W240

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429976.main) := by
  intro H
  have ha : AnalyticAt ℝ OMA.W240.aa 0 := by
    unfold OMA.W240.aa
    fun_prop (disch := norm_num)
  have hc : Filter.Tendsto (fun n : ℕ => (n : ℝ)^3 * (OMA.W240.bb n + 1/4 + 1/(16 * (n : ℝ)^2)))
      Filter.atTop (nhds (-1/16)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 2]
    have e : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 3 * (OMA.W240.bb (n + 2) + 1/4 + 1 / (16 * ((n + 2 : ℕ) : ℝ) ^ 2))
        = -1/16 * (1 + 1 / ((n : ℝ) + 1)) := by
      intro n
      rw [OMA.W240.bb2]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      first | (field_simp; done) | (field_simp; ring)
    simp only [e]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1 |>.const_mul (-1/16 : ℝ)
    simpa using this
  obtain ⟨L, hL⟩ := H OMA.W240.bb (fun n => (OMA.W240.bb_neg n).ne)
    (fun n => by rw [(OMA.W240.pair n).1]; exact (OMA.W240.qq_pos n).ne')
    ⟨OMA.W240.aa, ha, fun n => rfl⟩ ⟨-1/16, hc⟩
  have e : (fun n => (OMA.S_mo_429976.convergentPair OMA.W240.bb n).1 /
      (OMA.S_mo_429976.convergentPair OMA.W240.bb n).2) = OMA.W240.ss := by
    funext n
    rw [(OMA.W240.pair n).1]
    simp only [OMA.W240.pp]
    field_simp [(OMA.W240.qq_pos n).ne']
  rw [e] at hL
  exact not_tendsto_nhds_of_tendsto_atBot OMA.W240.ss_tendsto L hL
