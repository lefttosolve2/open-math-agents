import OMAStatements.S_arxiv_2009_10383
import Mathlib

open OMA.S_arxiv_2009_10383

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L1 L2 m g h hM hL1 hL2 hL12 _ hg hh t y ynext
  have h1L1 : 0 < 1 - L1 := by linarith
  have hiter_mem : ∀ (k : ℝ → ℕ → ℝ), InClass M L1 L2 k →
      ∀ s : ℕ, iter k 0 y s ∈ Set.Icc (0 : ℝ) M := by
    intro k hk s
    induction s with
    | zero => exact hk.1 0 ⟨le_rfl, hM⟩ (y 0)
    | succ s ih => exact hk.1 _ ih (y (s + 1))
  have hbdd : BddAbove (Set.range fun p : Set.Icc (0 : ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨⟨x, hx⟩, k⟩, rfl⟩
    have hgx := hg.1 x hx k
    have hhx := hh.1 x hx k
    rw [abs_le]
    constructor <;> linarith [hgx.1, hgx.2, hhx.1, hhx.2]
  have hle_sup : ∀ x ∈ Set.Icc (0 : ℝ) M, ∀ k : ℕ, |g x k - h x k| ≤ supDist M g h := by
    intro x hx k
    exact le_ciSup hbdd (⟨x, hx⟩, k)
  have hsup_nonneg : 0 ≤ supDist M g h :=
    le_trans (abs_nonneg _) (hle_sup 0 ⟨le_rfl, hM⟩ 0)
  have hiter_diff : ∀ s : ℕ, |iter g 0 y s - iter h 0 y s| ≤ supDist M g h / (1 - L1) := by
    intro s
    induction s with
    | zero =>
      dsimp only [iter]
      calc |g 0 (y 0) - h 0 (y 0)|
          ≤ supDist M g h := hle_sup 0 ⟨le_rfl, hM⟩ (y 0)
        _ ≤ supDist M g h / (1 - L1) := by
            rw [le_div_iff₀ h1L1]
            nlinarith
    | succ s ih =>
      dsimp only [iter]
      have hgm := hiter_mem g hg s
      have hhm := hiter_mem h hh s
      have htri := abs_sub_le (g (iter g 0 y s) (y (s + 1))) (g (iter h 0 y s) (y (s + 1)))
        (h (iter h 0 y s) (y (s + 1)))
      have hlip := hg.2 _ hgm _ hhm (y (s + 1)) (y (s + 1))
      simp only [sub_self, abs_zero, mul_zero, add_zero] at hlip
      have hsup := hle_sup _ hhm (y (s + 1))
      have hmul : L1 * |iter g 0 y s - iter h 0 y s| ≤ L1 * (supDist M g h / (1 - L1)) :=
        mul_le_mul_of_nonneg_left ih hL1
      have hcomb : L1 * (supDist M g h / (1 - L1)) + supDist M g h = supDist M g h / (1 - L1) := by
        field_simp [h1L1.ne']
        ring
      linarith
  have hfd : f m g t y ynext - f m h t y ynext =
      (iter g 0 y t - iter h 0 y t) * (2 * (ynext : ℝ) - iter g 0 y t - iter h 0 y t) := by
    unfold f; ring
  have hgt := hiter_mem g hg t
  have hht := hiter_mem h hh t
  have hfac : |2 * (ynext : ℝ) - iter g 0 y t - iter h 0 y t| ≤ 2 * ((ynext : ℝ) + M) := by
    rw [abs_le]
    have hy0 : (0 : ℝ) ≤ (ynext : ℝ) := Nat.cast_nonneg ynext
    constructor <;> linarith [hgt.1, hgt.2, hht.1, hht.2]
  rw [hfd, abs_mul]
  calc |iter g 0 y t - iter h 0 y t| * |2 * (ynext : ℝ) - iter g 0 y t - iter h 0 y t|
      ≤ (supDist M g h / (1 - L1)) * (2 * ((ynext : ℝ) + M)) :=
        mul_le_mul (hiter_diff t) hfac (abs_nonneg _) (by positivity)
    _ = 2 * ((ynext : ℝ) + M) / (1 - L1) * supDist M g h := by ring
