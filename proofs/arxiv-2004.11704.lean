import OMAStatements.S_arxiv_2004_11704

open OMA.S_arxiv_2004_11704
open Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_11704.main := by
  intro γ l ε ε' E hγ hl hε hE
  let S : ℝ → ℝ := fun t => sin (γ * l * t)
  let C : ℝ → ℝ := fun t => cos (γ * l * t)
  let A : ℝ → ℝ := fun t => ε t * S t ^ 2 / (8 * γ ^ 2)
  let F : ℝ → ℝ := fun t => exp (E t / (8 * γ ^ 2))
  have hS (t : ℝ) : HasDerivAt S (C t * (γ * l)) t := by
    simpa [S, C] using ((hasDerivAt_id t).const_mul (γ * l)).sin
  have hC (t : ℝ) : HasDerivAt C (-S t * (γ * l)) t := by
    simpa [S, C] using ((hasDerivAt_id t).const_mul (γ * l)).cos
  have hA (t : ℝ) :
      HasDerivAt A ((ε' t * S t ^ 2 + ε t * (2 * S t * (C t * (γ * l)))) /
        (8 * γ ^ 2)) t := by
    simpa [A, pow_one] using ((hε t).mul ((hS t).pow 2)).div_const (8 * γ ^ 2)
  have hF (t : ℝ) : HasDerivAt F (F t * A t) t := by
    simpa [F, A, S] using ((hE t).div_const (8 * γ ^ 2)).exp
  have hQ (t : ℝ) : HasDerivAt (fun x => S x / (γ * l)) (C t) t := by
    convert (hS t).div_const (γ * l) using 1 <;> try rfl
    field_simp [hγ, hl]
  refine ⟨fun t => (C t + S t / (γ * l) * A t) * F t, ?_, ?_⟩
  · intro t
    convert (hQ t).mul (hF t) using 1 <;> try rfl
    ring
  · intro t
    convert (((hC t).add ((hQ t).mul (hA t))).mul (hF t)) using 1 <;> try rfl
    dsimp [c, v, A, S, C, F]
    rw [show 2 * γ * l * t = 2 * (γ * l * t) by ring, sin_two_mul]
    field_simp [hγ, hl]
    <;> ring
