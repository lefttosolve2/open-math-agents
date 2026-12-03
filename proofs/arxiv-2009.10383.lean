import OMAStatements.S_arxiv_2009_10383

open OMA.S_arxiv_2009_10383

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L₁ L₂ m g h hM hL₁ hL₂ hL _ hg hh t y yn
  let D := supDist M g h
  let B := D / (1 - L₁)
  have pos : 0 < 1 - L₁ := by linarith
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M := ⟨le_rfl, hM⟩
  have hbd : BddAbove (Set.range (fun p : Set.Icc (0:ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨x, j⟩, rfl⟩
    have hp := hg.1 x.val x.property j
    have hq := hh.1 x.val x.property j
    exact abs_le.mpr ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩
  have hb (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) M) (j : ℕ) : |g x j - h x j| ≤ D :=
    le_ciSup hbd (⟨⟨x, hx⟩, j⟩ : Set.Icc (0 : ℝ) M × ℕ)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hb 0 h0 0)
  have hB : 0 ≤ B := div_nonneg hD pos.le
  have hfix : L₁ * B + D = B := by
    dsimp [B]
    field_simp [pos.ne']
    ring
  have hrange (l : ℝ → ℕ → ℝ) (hl : InClass M L₁ L₂ l) (n : ℕ) :
      iter l 0 y n ∈ Set.Icc (0 : ℝ) M := by
    induction n with
    | zero => exact hl.1 0 h0 (y 0)
    | succ n ih => exact hl.1 _ ih (y (n + 1))
  have hdiff (n : ℕ) : |iter g 0 y n - iter h 0 y n| ≤ B := by
    induction n with
    | zero =>
      apply (hb 0 h0 (y 0)).trans
      change D ≤ D / (1 - L₁)
      exact (le_div_iff₀ pos).2 (by nlinarith [mul_nonneg hD hL₁])
    | succ n ih =>
      let a := iter g 0 y n
      let b := iter h 0 y n
      let j := y (n + 1)
      have hc : |g a j - g b j| ≤ L₁ * |a - b| := by
        simpa using hg.2 a (hrange g hg n) b (hrange h hh n) j j
      change |g a j - h b j| ≤ B
      calc
        _ ≤ |g a j - g b j| + |g b j - h b j| := abs_sub_le _ _ _
        _ ≤ L₁ * |a - b| + D := add_le_add hc (hb b (hrange h hh n) j)
        _ ≤ L₁ * B + D := add_le_add (mul_le_mul_of_nonneg_left ih hL₁) le_rfl
        _ = _ := hfix
  let a := iter g 0 y t
  let b := iter h 0 y t
  have ha := hrange g hg t
  have hb' := hrange h hh t
  have hy : (0 : ℝ) ≤ yn := Nat.cast_nonneg _
  have hab : |2 * (yn : ℝ) - a - b| ≤ 2 * ((yn : ℝ) + M) := by
    apply abs_le.mpr
    exact ⟨by linarith [ha.2, hb'.2], by linarith [ha.1, hb'.1]⟩
  have he : f m g t y yn - f m h t y yn = (a - b) * (2 * (yn : ℝ) - a - b) := by
    unfold f
    dsimp [a, b]
    ring
  rw [he, abs_mul]
  calc
    _ ≤ B * (2 * ((yn : ℝ) + M)) := mul_le_mul (hdiff t) hab (abs_nonneg _) hB
    _ = _ := by dsimp [B, D]; ring
