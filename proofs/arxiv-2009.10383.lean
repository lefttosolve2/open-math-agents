import OMAStatements.S_arxiv_2009_10383
import Mathlib

/-!
# Proof of arXiv:2009.10383 (Lemma 5.8 (i)): Lipschitz bound for iterated INGARCH(1,1) contrasts

For any link functions `g, h ∈ 𝒢(M, L₁, L₂)`, all iterates `iter g 0 y t` and `iter h 0 y t` stay
in `[0, M]`, and the supremum distance `supDist M g h` is bounded above by `M`. By induction on `t`,
using the contraction bound `L₁` in the first coordinate and the triangle inequality,
`|iter g 0 y t - iter h 0 y t| ≤ supDist M g h / (1 - L₁)`. Factoring the difference of squares
in `f m g t y ynext - f m h t y ynext` and bounding `|2 * ynext - iter g 0 y t - iter h 0 y t|` by
`2 * (ynext + M)` yields the desired Lipschitz bound.
-/

-- Credit: @Oceanswave

open OMA.S_arxiv_2009_10383

private lemma iter_mem {M L1 L2 : ℝ} {g : ℝ → ℕ → ℝ} (hg : InClass M L1 L2 g)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) M) (y : ℕ → ℕ) (t : ℕ) :
    iter g lam y t ∈ Set.Icc (0 : ℝ) M := by
  induction t with
  | zero => exact hg.1 lam hlam (y 0)
  | succ t ih => exact hg.1 _ ih (y (t + 1))

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L1 L2 m g h hM hL1 hL2 hL _ hg hh t y ynext
  have h1L1_pos : 0 < 1 - L1 := by linarith
  have h1L1_ne : 1 - L1 ≠ 0 := ne_of_gt h1L1_pos
  have hbdd : BddAbove (Set.range fun p : Set.Icc (0 : ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨⟨x, hx⟩, n⟩, rfl⟩
    have hgx := hg.1 x hx n
    have hhx := hh.1 x hx n
    exact abs_le.mpr ⟨by linarith [hgx.1, hhx.2], by linarith [hgx.2, hhx.1]⟩
  have hle_sup : ∀ x ∈ Set.Icc (0 : ℝ) M, ∀ n : ℕ, |g x n - h x n| ≤ supDist M g h :=
    fun x hx n => le_ciSup hbdd ⟨⟨x, hx⟩, n⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) M := ⟨le_rfl, hM⟩
  have hsup_nonneg : 0 ≤ supDist M g h := le_trans (abs_nonneg _) (hle_sup 0 h0_mem 0)
  have hiter_diff : ∀ s : ℕ, |iter g 0 y s - iter h 0 y s| ≤ supDist M g h / (1 - L1) := by
    intro s
    induction s with
    | zero =>
      dsimp only [iter]
      refine le_trans (hle_sup 0 h0_mem (y 0)) ?_
      rw [le_div_iff₀ h1L1_pos]
      linarith [mul_nonneg hsup_nonneg hL1]
    | succ s ih =>
      dsimp only [iter]
      have hgs := iter_mem hg h0_mem y s
      have hhs := iter_mem hh h0_mem y s
      have htri := abs_sub_le (g (iter g 0 y s) (y (s + 1)))
        (g (iter h 0 y s) (y (s + 1))) (h (iter h 0 y s) (y (s + 1)))
      have hlip : |g (iter g 0 y s) (y (s + 1)) - g (iter h 0 y s) (y (s + 1))| ≤
          L1 * |iter g 0 y s - iter h 0 y s| := by
        have h' := hg.2 (iter g 0 y s) hgs (iter h 0 y s) hhs (y (s + 1)) (y (s + 1))
        simpa only [sub_self, abs_zero, mul_zero, add_zero] using h'
      have hstep1 : L1 * |iter g 0 y s - iter h 0 y s| ≤ L1 * (supDist M g h / (1 - L1)) :=
        mul_le_mul_of_nonneg_left ih hL1
      have hstep2 : |g (iter h 0 y s) (y (s + 1)) - h (iter h 0 y s) (y (s + 1))| ≤
          supDist M g h :=
        hle_sup _ hhs (y (s + 1))
      have halg : L1 * (supDist M g h / (1 - L1)) + supDist M g h = supDist M g h / (1 - L1) := by
        field_simp [h1L1_ne]
        ring
      linarith
  have hgt := iter_mem hg h0_mem y t
  have hht := iter_mem hh h0_mem y t
  have hfac : f m g t y ynext - f m h t y ynext =
      (iter g 0 y t - iter h 0 y t) * (2 * (ynext : ℝ) - iter g 0 y t - iter h 0 y t) := by
    simp only [f]
    ring
  have hfactor2 : |2 * (ynext : ℝ) - iter g 0 y t - iter h 0 y t| ≤ 2 * ((ynext : ℝ) + M) := by
    have hyn : (0 : ℝ) ≤ (ynext : ℝ) := Nat.cast_nonneg ynext
    exact abs_le.mpr ⟨by linarith [hgt.2, hht.2], by linarith [hgt.1, hht.1]⟩
  calc |f m g t y ynext - f m h t y ynext|
      = |iter g 0 y t - iter h 0 y t| * |2 * (ynext : ℝ) - iter g 0 y t - iter h 0 y t| := by
        rw [hfac, abs_mul]
    _ ≤ (supDist M g h / (1 - L1)) * (2 * ((ynext : ℝ) + M)) :=
        mul_le_mul (hiter_diff t) hfactor2 (abs_nonneg _)
          (div_nonneg hsup_nonneg (le_of_lt h1L1_pos))
    _ = 2 * ((ynext : ℝ) + M) / (1 - L1) * supDist M g h := by ring
