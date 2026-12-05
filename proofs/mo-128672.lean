import OMAStatements.S_mo_128672
import Mathlib

namespace OMA.S_mo_128672.Proof

private lemma term_strictAnti {x T₁ T₂ : ℝ} (hx : x ≠ 0) (hT₁ : 0 < T₁) (hlt : T₁ < T₂) :
    x * Real.exp (x / T₂) < x * Real.exp (x / T₁) := by
  have hinv : T₂⁻¹ < T₁⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt hT₁ hlt
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hdiv : x / T₁ < x / T₂ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_left hinv hx_neg
    exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr hdiv) hx_neg
  · have hdiv : x / T₂ < x / T₁ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_left hinv hx_pos
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hdiv) hx_pos

private lemma term_antitone (x : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hle : T₁ ≤ T₂) :
    x * Real.exp (x / T₂) ≤ x * Real.exp (x / T₁) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · by_cases hx : x = 0
    · simp [hx]
    · exact (term_strictAnti hx hT₁ hlt).le

private lemma sum_antitone (x : ℕ → ℝ) (n : ℕ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hle : T₁ ≤ T₂) :
    ∑ i ∈ Finset.range n, x i * Real.exp (x i / T₂) ≤
      ∑ i ∈ Finset.range n, x i * Real.exp (x i / T₁) :=
  Finset.sum_le_sum fun i _ => term_antitone (x i) hT₁ hle

private lemma sum_strictAnti (x : ℕ → ℝ) (n : ℕ) (hne : ∃ i < n, x i ≠ 0)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hlt : T₁ < T₂) :
    ∑ i ∈ Finset.range n, x i * Real.exp (x i / T₂) <
      ∑ i ∈ Finset.range n, x i * Real.exp (x i / T₁) := by
  rcases hne with ⟨i₀, hi₀, hx₀⟩
  exact Finset.sum_lt_sum
    (fun i _ => term_antitone (x i) hT₁ hlt.le)
    ⟨i₀, Finset.mem_range.mpr hi₀, term_strictAnti hx₀ hT₁ hlt⟩

private lemma exists_bracket :
    ∀ (m : ℕ) (f : Fin (m + 2) → ℝ) (C : ℝ),
      f (Fin.last (m + 1)) ≤ C → C ≤ f 0 →
      ∃ j : Fin (m + 1), f j.succ ≤ C ∧ C ≤ f j.castSucc
  | 0, f, C, hlast, hzero => ⟨0, hlast, hzero⟩
  | m + 1, f, C, hlast, hzero => by
    by_cases h1 : f (0 : Fin (m + 2)).succ ≤ C
    · exact ⟨0, h1, hzero⟩
    · have h1' : C ≤ f (0 : Fin (m + 2)).succ := le_of_not_ge h1
      obtain ⟨j, hj1, hj2⟩ := exists_bracket m (fun k => f k.succ) C hlast h1'
      refine ⟨j.succ, hj1, ?_⟩
      have hcast : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      rw [hcast]
      exact hj2

private lemma streamState_eq (m : ℕ) (grid : Fin (m + 2) → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ∀ k, streamState (fun _ => (0 : ℝ))
      (fun s x_new k => s k + x_new * Real.exp (x_new / grid k)) x n k =
      ∑ i ∈ Finset.range n, x i * Real.exp (x i / grid k) := by
  induction n with
  | zero =>
    intro k
    simp [streamState]
  | succ n ih =>
    intro k
    simp [streamState, Finset.sum_range_succ, ih k]

end OMA.S_mo_128672.Proof

open OMA.S_mo_128672 OMA.S_mo_128672.Proof

theorem OMA.solution : type_of% @OMA.S_mo_128672.main := by
  intro m grid hpos hmono
  refine ⟨fun _ => 0, fun s x_new k => s k + x_new * Real.exp (x_new / grid k), ?_⟩
  intro x n C
  dsimp only
  have hstate : ∀ k,
      streamState (fun _ => (0 : ℝ))
        (fun s x_new k => s k + x_new * Real.exp (x_new / grid k)) x n k =
        ∑ i ∈ Finset.range n, x i * Real.exp (x i / grid k) :=
    streamState_eq m grid x n
  refine ⟨hstate, ?_, ?_, ?_⟩
  · rintro ⟨hlast, hzero⟩
    obtain ⟨j, hj_lo, hj_hi⟩ := exists_bracket m _ C hlast hzero
    refine ⟨j, hj_lo, hj_hi, ?_⟩
    have hab : grid j.castSucc ≤ grid j.succ :=
      (hmono Fin.castSucc_lt_succ).le
    have ha_pos : 0 < grid j.castSucc := hpos j.castSucc
    have hcont : ContinuousOn (fun T => ∑ i ∈ Finset.range n, x i * Real.exp (x i / T))
        (Set.Icc (grid j.castSucc) (grid j.succ)) := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      refine continuousOn_const.mul ?_
      refine Real.continuous_exp.comp_continuousOn ?_
      exact continuousOn_const.div continuousOn_id fun T hT =>
        ne_of_gt (lt_of_lt_of_le ha_pos hT.1)
    have hmem : C ∈ Set.Icc
        (∑ i ∈ Finset.range n, x i * Real.exp (x i / grid j.succ))
        (∑ i ∈ Finset.range n, x i * Real.exp (x i / grid j.castSucc)) := by
      rw [← hstate j.succ, ← hstate j.castSucc]
      exact ⟨hj_lo, hj_hi⟩
    obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc' hab hcont hmem
    refine ⟨T, hT_mem, hT_eq, ?_, ?_⟩
    · exact abs_le.mpr ⟨by linarith [hT_mem.1, hT_mem.2], by linarith [hT_mem.1, hT_mem.2]⟩
    · intro hne T' hT'_pos hT'_eq
      have hT_pos : 0 < T := lt_of_lt_of_le ha_pos hT_mem.1
      rcases lt_trichotomy T' T with hlt | rfl | hgt
      · exfalso
        have hstrict := sum_strictAnti x n hne hT'_pos hlt
        linarith
      · rfl
      · exfalso
        have hstrict := sum_strictAnti x n hne hT_pos hgt
        linarith
  · intro hgt T hT
    rw [hstate 0] at hgt
    have hle := sum_antitone x n (hpos 0) hT
    linarith
  · intro hlt T hT_pos hT_le
    rw [hstate (Fin.last (m + 1))] at hlt
    have hle := sum_antitone x n hT_pos hT_le
    linarith
