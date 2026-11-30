import OMAStatements.S_arxiv_1910_02916
import Mathlib

open OMA.S_arxiv_1910_02916

namespace OMA.P_arxiv_1910_02916

lemma gain_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    gain a b c ≤ 2 * vol a b c + (vol a b c) ^ 2 / 3 ∨ gain a b c ≤ (vol a b c) ^ 2 := by
  unfold gain vol
  set T := 3 * a + 3 * b ^ 2 + c ^ 3 with hT
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc 3
  rcases le_total T 3 with h | h
  · left
    have hb1 : b ≤ 1 := by nlinarith
    have hc33 : c ^ 3 ≤ 3 := by nlinarith
    have e : 2 * T + T ^ 2 / 3 - (6 * a + 3 * a ^ 2 + 4 * b ^ 3 + 3 * b ^ 4 + c ^ 6) =
        2 * b ^ 2 * (3 - 2 * b) + (2 / 3) * c ^ 3 * (3 - c ^ 3) + 6 * a * b ^ 2 + 2 * a * c ^ 3
          + 2 * b ^ 2 * c ^ 3 := by rw [hT]; ring
    have p1 : 0 ≤ 2 * b ^ 2 * (3 - 2 * b) := by
      apply mul_nonneg (by positivity); linarith
    have p2 : 0 ≤ (2 / 3) * c ^ 3 * (3 - c ^ 3) := by
      apply mul_nonneg (by positivity); linarith
    have p3 : 0 ≤ 6 * a * b ^ 2 := by positivity
    have p4 : 0 ≤ 2 * a * c ^ 3 := by positivity
    have p5 : 0 ≤ 2 * b ^ 2 * c ^ 3 := by positivity
    linarith
  · right
    have h1 : 6 * a + 3 * a ^ 2 ≤ 3 * a * T := by
      have : 2 + a ≤ T := by nlinarith
      nlinarith
    have h2 : 4 * b ^ 3 + 3 * b ^ 4 ≤ 3 * b ^ 2 * T := by
      have : 4 * b + 3 * b ^ 2 ≤ 3 * T := by nlinarith [sq_nonneg (b - 1)]
      have := mul_le_mul_of_nonneg_left this hb2
      nlinarith
    have h3 : c ^ 6 ≤ c ^ 3 * T := by
      have : c ^ 3 ≤ T := by nlinarith
      have := mul_le_mul_of_nonneg_left this hc3
      nlinarith
    have : T ^ 2 = (3 * a + 3 * b ^ 2 + c ^ 3) * T := by rw [hT]; ring
    nlinarith

lemma lower {δ : ℝ} (v : ℝ) (hv : v ∈ feasibleVols δ) :
    min (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) ≤ v := by
  obtain ⟨a, b, c, ha, hb, hc, hg, rfl⟩ := hv
  have hT0 : 0 ≤ vol a b c := by unfold vol; positivity
  rcases gain_le ha hb hc with h | h
  · apply min_le_of_left_le
    have : Real.sqrt (9 + 3 * δ) ≤ vol a b c + 3 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  · apply min_le_of_right_le
    rw [Real.sqrt_le_left hT0]
    linarith

end OMA.P_arxiv_1910_02916

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  have hs : Real.sqrt (9 + 3 * δ) ^ 2 = 9 + 3 * δ := Real.sq_sqrt (by linarith)
  have hs3 : 3 ≤ Real.sqrt (9 + 3 * δ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hc6 : (δ ^ ((1:ℝ) / 6)) ^ 6 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hc3 : (δ ^ ((1:ℝ) / 6)) ^ 3 = Real.sqrt δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, Real.sqrt_eq_rpow]; norm_num
  have A1 : δ ≤ gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 := by
    unfold gain; nlinarith
  have A2 : vol ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 = Real.sqrt (9 + 3 * δ) - 3 := by
    unfold vol; ring
  have B1 : δ ≤ gain 0 0 (δ ^ ((1:ℝ) / 6)) := by
    unfold gain; rw [hc6]; norm_num
  have B2 : vol 0 0 (δ ^ ((1:ℝ) / 6)) = Real.sqrt δ := by
    unfold vol; rw [hc3]; norm_num
  refine ⟨?_, ⟨A1, A2⟩, ⟨B1, B2⟩⟩
  have mem1 : Real.sqrt (9 + 3 * δ) - 3 ∈ feasibleVols δ :=
    ⟨_, 0, 0, by linarith, le_refl _, le_refl _, A1, A2.symm⟩
  have mem2 : Real.sqrt δ ∈ feasibleVols δ :=
    ⟨0, 0, _, le_refl _, le_refl _, Real.rpow_nonneg hδ.le _, B1, B2.symm⟩
  apply IsLeast.csInf_eq
  refine ⟨?_, fun v hv => OMA.P_arxiv_1910_02916.lower v hv⟩
  rcases min_choice (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) with h | h <;> rw [h]
  · exact mem1
  · exact mem2
