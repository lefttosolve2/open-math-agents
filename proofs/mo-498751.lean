import OMAStatements.S_mo_498751
import Mathlib

namespace Aux498751

open OMA.S_mo_498751

/-- distance (times 991) from 827*c/991 to the nearest integer -/
def h (c : ℕ) : ℕ := min ((827*c) % 991) (991 - (827*c) % 991)

lemma h_congr (x y : ℕ) (hxy : x % 991 = y % 991) : h x = h y := by
  unfold h
  have : (827*x) % 991 = (827*y) % 991 := by omega
  rw [this]

lemma gap_ge7 (b : ℕ) (hb : 7 ≤ b) : gap b = h b := by
  unfold gap h
  rw [dif_pos (by omega)]
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · refine (Finset.inf'_le _ (b := (827*b)/991) (by rw [Finset.mem_Ico]; omega)).trans ?_
      omega
    · refine (Finset.inf'_le _ (b := (827*b)/991 + 1) (by rw [Finset.mem_Ico]; omega)).trans ?_
      omega
  · rw [Finset.le_inf'_iff]
    intro a ha
    rw [Finset.mem_Ico] at ha
    rcases le_or_gt a (827*b/991) with hle | hgt <;> omega

lemma gap_small (b : ℕ) (h2 : 2 ≤ b) (h6 : b ≤ 6) : gap b = 991 - 164*b := by
  unfold gap
  rw [dif_pos (by omega)]
  apply le_antisymm
  · refine (Finset.inf'_le _ (b := b - 1) (by rw [Finset.mem_Ico]; omega)).trans ?_
    omega
  · rw [Finset.le_inf'_iff]
    intro a ha
    rw [Finset.mem_Ico] at ha
    omega

lemma err_lt (b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    err b < err c ↔ gap b * c < gap c * b := by
  unfold err
  have hbR : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have hcR : (0:ℝ) < (c:ℝ) := by exact_mod_cast hc
  have hb' : (0:ℝ) < 991 * (b:ℝ) := mul_pos (by norm_num) hbR
  have hc' : (0:ℝ) < 991 * (c:ℝ) := mul_pos (by norm_num) hcR
  rw [div_lt_div_iff₀ hb' hc']
  constructor
  · intro hlt
    have : ((gap b * c : ℕ) : ℝ) < ((gap c * b : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  · intro hlt
    have : ((gap b * c : ℕ) : ℝ) < ((gap c * b : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this
    nlinarith

theorem key : ∀ c < 991,
    (c ∈ ([0,139,284,423,568,707,852] : List ℕ) →
      h c < h (c+985) ∧ h c < h (c+6) ∧ 6 * h c < (h (c+6) - h c) * max c 13) ∧
    (c ∉ ([0,139,284,423,568,707,852] : List ℕ) →
      h (c+6) ≤ h c ∨
      (h (c+985) < h c ∧ 6 * h c ≤ (h c - h (c+985)) * (c+991) ∧
        (6 * h c ≤ (h c - h (c+985)) * c ∨ h (c+6) * c ≤ h c * (c+6)))) := by
  decide +kernel

lemma L1 (a p b : ℕ) (hb : 6 ≤ b) (hlt : a < p) : a * (b-6) < p * b :=
  calc a * (b-6) ≤ a * b := Nat.mul_le_mul_left a (Nat.sub_le b 6)
    _ < p * b := Nat.mul_lt_mul_of_pos_right hlt (by omega)

lemma L2 (a n b e : ℕ) (hlt : a < n) (he : e ≤ b) (hh : 6*a < (n - a)*e) :
    a*(b+6) < n*b := by
  obtain ⟨t, rfl⟩ : ∃ t, n = a + t := ⟨n - a, by omega⟩
  rw [Nat.add_sub_cancel_left] at hh
  have := Nat.mul_le_mul_left t he
  nlinarith

lemma L3 (a n b : ℕ) (hle : n ≤ a) : ¬ a*(b+6) < n*b :=
  not_lt.mpr (calc n*b ≤ a*b := Nat.mul_le_mul_right b hle
    _ ≤ a*(b+6) := Nat.mul_le_mul_left a (by omega))

lemma L4 (a p b e : ℕ) (hb : 6 ≤ b) (hlt : p < a) (he : e ≤ b) (hh : 6*a ≤ (a - p)*e) :
    ¬ a*(b-6) < p*b := by
  obtain ⟨t, rfl⟩ : ∃ t, a = p + t := ⟨a - p, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 6 := ⟨b - 6, by omega⟩
  rw [Nat.add_sub_cancel_left] at hh
  rw [Nat.add_sub_cancel]
  have := Nat.mul_le_mul_left t he
  nlinarith

theorem hmain (b : ℕ) (hb : 13 ≤ b) :
    (h b * (b-6) < h (b-6) * b ∧ h b * (b+6) < h (b+6) * b) ↔
      b % 991 ∈ ([0,139,284,423,568,707,852] : List ℕ) := by
  obtain ⟨c, hc⟩ : ∃ c, c = b % 991 := ⟨_, rfl⟩
  have hc991 : c < 991 := by omega
  have e1 : h b = h c := h_congr _ _ (by omega)
  have e2 : h (b-6) = h (c+985) := h_congr _ _ (by omega)
  have e3 : h (b+6) = h (c+6) := h_congr _ _ (by omega)
  rw [e1, e2, e3, ← hc]
  have hcb : c ≤ b := by omega
  have hcases : b = c ∨ c + 991 ≤ b := by omega
  obtain ⟨k1, k2⟩ := key c hc991
  by_cases hL : c ∈ ([0,139,284,423,568,707,852] : List ℕ)
  · obtain ⟨g1, g2, g3⟩ := k1 hL
    refine iff_of_true ⟨L1 _ _ _ (by omega) g1, L2 _ _ _ (max c 13) g2 (by omega) g3⟩ hL
  · refine iff_of_false ?_ hL
    rintro ⟨c1, c2⟩
    rcases k2 hL with g | ⟨g1, g2, g3⟩
    · exact L3 _ _ _ g c2
    · rcases hcases with hbc | hbc
      · rcases g3 with g3 | g3
        · exact L4 _ _ _ c (by omega) g1 hcb g3 c1
        · subst hbc
          exact absurd c2 (not_lt.mpr g3)
      · exact L4 _ _ _ (c+991) (by omega) g1 hbc g2 c1

theorem part3 (b : ℕ) (hb : 8 ≤ b) :
    localMinimum b ↔ b % 991 ∈ ([0,139,284,423,568,707,852] : List ℕ) := by
  unfold localMinimum
  rw [err_lt b (b-6) (by omega) (by omega), err_lt b (b+6) (by omega) (by omega)]
  by_cases h13 : 13 ≤ b
  · rw [gap_ge7 b (by omega), gap_ge7 (b-6) (by omega), gap_ge7 (b+6) (by omega)]
    exact hmain b h13
  · have hb12 : b ≤ 12 := by omega
    rw [gap_ge7 b (by omega), gap_small (b-6) (by omega) (by omega), gap_ge7 (b+6) (by omega)]
    interval_cases b <;> decide +kernel

theorem cont (r : Fin 6) : ContinuousOn (branch r) (Set.Ioi 0) := by
  unfold branch
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    apply Continuous.max
    · apply continuous_norm.comp
      exact (AddCircle.continuous_mk' (1:ℝ)).comp (by fun_prop)
    · fun_prop
  · exact continuousOn_id
  · intro x hx
    exact ne_of_gt hx

lemma norm_formula (b : ℕ) :
    ‖((5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b:ℝ) / (6*991) : ℝ) : UnitAddCircle)‖
      = (h b : ℝ) / 991 := by
  have hx : (5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b:ℝ) / (6*991))
      = ((7*(b/6) + 827*(b%6) : ℕ) : ℝ) / ((991 : ℕ) : ℝ) := by
    have h6 : (b:ℝ) = 6 * ((b/6 : ℕ) : ℝ) + ((b%6 : ℕ) : ℝ) := by
      have := Nat.div_add_mod b 6
      exact_mod_cast this.symm
    push_cast
    rw [h6]
    ring
  rw [hx, UnitAddCircle.norm_eq, abs_sub_round_div_natCast_eq]
  have hm : (7*(b/6) + 827*(b%6)) % 991 = (827*b) % 991 := by omega
  rw [hm]
  simp [h]

theorem part2 (b : ℕ) (hb : 2 ≤ b) :
    err b = branch ⟨b%6, Nat.mod_lt _ (by decide)⟩ b := by
  unfold err branch
  dsimp only
  rw [norm_formula b]
  have hbR : (0:ℝ) < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  by_cases h7 : 7 ≤ b
  · rw [gap_ge7 b h7]
    have h7R : (7:ℝ) ≤ (b:ℝ) := by exact_mod_cast h7
    have hpos : (0:ℝ) ≤ (h b : ℝ) / 991 := by positivity
    rw [max_eq_left (by linarith), div_div]
  · have h6 : b ≤ 6 := by omega
    rw [gap_small b hb h6]
    have hle : h b ≤ 991 - 164*b := by
      unfold h
      omega
    have hcast : ((991 - 164*b : ℕ) : ℝ) = 991 - 164 * (b:ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hleR : (h b : ℝ) ≤ 991 - 164 * (b:ℝ) := by
      rw [← hcast]
      exact_mod_cast hle
    rw [max_eq_right (by rw [div_le_iff₀ (by norm_num)]; linarith), hcast]
    field_simp

end Aux498751

theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  exact ⟨Aux498751.cont, Aux498751.part2, Aux498751.part3⟩
