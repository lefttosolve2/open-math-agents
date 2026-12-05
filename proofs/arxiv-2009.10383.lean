import OMAStatements.S_arxiv_2009_10383
import Mathlib

open OMA.S_arxiv_2009_10383

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L1 L2 m g h hM hL1 hL2 hL hm hg hh t y ynext
  have h0M : (0:ℝ) ∈ Set.Icc (0:ℝ) M := ⟨le_refl _, hM⟩
  have hbdd : BddAbove (Set.range fun p : Set.Icc (0:ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := hg.1 p.1 p.1.2 p.2
    have h2 := hh.1 p.1 p.1.2 p.2
    show |g p.1 p.2 - h p.1 p.2| ≤ M
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hA : ∀ x ∈ Set.Icc (0:ℝ) M, ∀ k : ℕ, |g x k - h x k| ≤ supDist M g h := by
    intro x hx k
    exact le_ciSup hbdd (⟨⟨x, hx⟩, k⟩ : Set.Icc (0:ℝ) M × ℕ)
  have hδ : 0 ≤ supDist M g h := (abs_nonneg _).trans (hA 0 h0M 0)
  have hBg : ∀ t, iter g 0 y t ∈ Set.Icc (0:ℝ) M := by
    intro t
    induction t with
    | zero => exact hg.1 0 h0M _
    | succ t ih => exact hg.1 _ ih _
  have hBh : ∀ t, iter h 0 y t ∈ Set.Icc (0:ℝ) M := by
    intro t
    induction t with
    | zero => exact hh.1 0 h0M _
    | succ t ih => exact hh.1 _ ih _
  have hL1' : 0 < 1 - L1 := by linarith
  have hC : ∀ t, |iter g 0 y t - iter h 0 y t| ≤ supDist M g h / (1 - L1) := by
    intro t
    induction t with
    | zero =>
      have e0 := hA 0 h0M (y 0)
      rw [le_div_iff₀ hL1']
      show |g 0 (y 0) - h 0 (y 0)| * (1 - L1) ≤ _
      nlinarith [abs_nonneg (g 0 (y 0) - h 0 (y 0)),
        mul_nonneg hL1 (abs_nonneg (g 0 (y 0) - h 0 (y 0)))]
    | succ t ih =>
      have e1 := hA _ (hBg t) (y (t + 1))
      have e2 := hh.2 _ (hBg t) _ (hBh t) (y (t + 1)) (y (t + 1))
      rw [sub_self, abs_zero, mul_zero, add_zero] at e2
      have e3 : |iter g 0 y (t + 1) - iter h 0 y (t + 1)|
          ≤ supDist M g h + L1 * |iter g 0 y t - iter h 0 y t| := by
        show |g (iter g 0 y t) (y (t + 1)) - h (iter h 0 y t) (y (t + 1))| ≤ _
        have e4 := abs_sub_le (g (iter g 0 y t) (y (t + 1))) (h (iter g 0 y t) (y (t + 1)))
          (h (iter h 0 y t) (y (t + 1)))
        linarith
      rw [le_div_iff₀ hL1'] at ih ⊢
      nlinarith [mul_le_mul_of_nonneg_right e3 hL1'.le, mul_le_mul_of_nonneg_left ih hL1]
  have hG := hBg t
  have hH := hBh t
  have hY : (0:ℝ) ≤ (ynext : ℝ) := Nat.cast_nonneg _
  have e : f m g t y ynext - f m h t y ynext
      = (iter g 0 y t - iter h 0 y t) * (2 * (ynext:ℝ) - iter g 0 y t - iter h 0 y t) := by
    unfold f
    ring
  rw [e, abs_mul]
  have e5 : |2 * (ynext:ℝ) - iter g 0 y t - iter h 0 y t| ≤ 2 * ((ynext:ℝ) + M) := by
    rw [abs_le]
    constructor <;> linarith [hG.1, hG.2, hH.1, hH.2]
  calc |iter g 0 y t - iter h 0 y t| * |2 * (ynext:ℝ) - iter g 0 y t - iter h 0 y t|
      ≤ (supDist M g h / (1 - L1)) * (2 * ((ynext:ℝ) + M)) :=
        mul_le_mul (hC t) e5 (abs_nonneg _) (div_nonneg hδ hL1'.le)
    _ = 2 * ((ynext:ℝ) + M) / (1 - L1) * supDist M g h := by ring
