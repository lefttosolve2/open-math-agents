import OMAStatements.S_arxiv_1901_03458
import Mathlib

open OMA.S_arxiv_1901_03458

/-! Proof: with `f = P/Q` and `W = P'Q - PQ'` (the affine critical form), `f' = W/Q²`, and the
Schwarzian is the Möbius-invariant expression `S f = -6 Δ / W²`, where
`Δ = (ag - cd)² - (ae - bd)(bg - ce)` is the resultant. A binary quadratic form with two distinct
real zeros on the projective line has `Δ ≥ 0`, and `Δ ≠ 0` by hypothesis. -/

section
variable (a b c d e g : ℝ)

private def Qf (y : ℝ) : ℝ := d * y ^ 2 + e * y + g
private def Q1 (y : ℝ) : ℝ := 2 * d * y + e
private def Wf (y : ℝ) : ℝ := (a * e - b * d) * y ^ 2 + 2 * (a * g - c * d) * y + (b * g - c * e)
private def W1 (y : ℝ) : ℝ := 2 * (a * e - b * d) * y + 2 * (a * g - c * d)
private def N2 (y : ℝ) : ℝ := W1 a b c d e g y * Qf d e g y - 2 * Wf a b c d e g y * Q1 d e y
private def N3 (y : ℝ) : ℝ := 2 * (a * e - b * d) * Qf d e g y - W1 a b c d e g y * Q1 d e y
  - 2 * Wf a b c d e g y * (2 * d)
private noncomputable def g1 (y : ℝ) : ℝ := Wf a b c d e g y / Qf d e g y ^ 2
private noncomputable def g2 (y : ℝ) : ℝ := N2 a b c d e g y / Qf d e g y ^ 3
private noncomputable def g3 (y : ℝ) : ℝ :=
  (N3 a b c d e g y * Qf d e g y - 3 * N2 a b c d e g y * Q1 d e y) / Qf d e g y ^ 4

private theorem quad (p q r y : ℝ) : HasDerivAt (fun y => p * y ^ 2 + q * y + r) (2 * p * y + q) y :=
  ((((hasDerivAt_pow 2 y).const_mul p).add ((hasDerivAt_id y).const_mul q)).add_const r).congr_deriv
    (by simp <;> ring)

private theorem lin (p q y : ℝ) : HasDerivAt (fun y => p * y + q) p y :=
  (((hasDerivAt_id y).const_mul p).add_const q).congr_deriv (by simp)

private theorem hQ (y : ℝ) : HasDerivAt (Qf d e g) (Q1 d e y) y := quad d e g y
private theorem hW (y : ℝ) : HasDerivAt (Wf a b c d e g) (W1 a b c d e g y) y := by
  have := quad (a * e - b * d) (2 * (a * g - c * d)) (b * g - c * e) y
  exact this.congr_deriv (by simp only [W1]; try ring)
private theorem hW1 (y : ℝ) : HasDerivAt (W1 a b c d e g) (2 * (a * e - b * d)) y :=
  lin _ _ y
private theorem hQ1 (y : ℝ) : HasDerivAt (Q1 d e) (2 * d) y := lin _ _ y

private theorem hf (y : ℝ) (hy : Qf d e g y ≠ 0) :
    HasDerivAt (ratMap a b c d e g) (g1 a b c d e g y) y := by
  have h := (quad a b c y).div (hQ d e g y) hy
  refine h.congr_deriv ?_
  simp only [g1, Wf, Qf, Q1] at *
  field_simp
  ring

private theorem hg1 (y : ℝ) (hy : Qf d e g y ≠ 0) :
    HasDerivAt (g1 a b c d e g) (g2 a b c d e g y) y := by
  have h := (hW a b c d e g y).div ((hQ d e g y).pow 2) (pow_ne_zero 2 hy)
  refine h.congr_deriv ?_
  simp only [g2, N2, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

private theorem hg2 (y : ℝ) (hy : Qf d e g y ≠ 0) :
    HasDerivAt (g2 a b c d e g) (g3 a b c d e g y) y := by
  have hN : HasDerivAt (N2 a b c d e g) (N3 a b c d e g y) y := by
    have := ((hW1 a b c d e g y).mul (hQ d e g y)).sub
      (((hW a b c d e g y).const_mul 2).mul (hQ1 d e y))
    refine this.congr_deriv ?_
    simp only [N3]; ring
  have h := hN.div ((hQ d e g y).pow 3) (pow_ne_zero 3 hy)
  refine h.congr_deriv ?_
  simp only [g3, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

end

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03458.main := by
  intro a b c d e g hres ⟨p, q, r, s, hps, hW0, _⟩ x hx hdx
  have hU : IsOpen {y : ℝ | Qf d e g y ≠ 0} :=
    isOpen_ne_fun (by unfold Qf; fun_prop) continuous_const
  have d1 : ∀ y, Qf d e g y ≠ 0 → deriv (ratMap a b c d e g) y = g1 a b c d e g y :=
    fun y hy => (hf a b c d e g y hy).deriv
  have d2 : ∀ y, Qf d e g y ≠ 0 →
      deriv (deriv (ratMap a b c d e g)) y = g2 a b c d e g y := by
    intro y hy
    have : deriv (ratMap a b c d e g) =ᶠ[nhds y] g1 a b c d e g :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => d1 z hz
    rw [this.deriv_eq]
    exact (hg1 a b c d e g y hy).deriv
  have d3 : deriv (deriv (deriv (ratMap a b c d e g))) x = g3 a b c d e g x := by
    have : deriv (deriv (ratMap a b c d e g)) =ᶠ[nhds x] g2 a b c d e g :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => d2 z hz
    rw [this.deriv_eq]
    exact (hg2 a b c d e g x hx).deriv
  have hQx : Qf d e g x ≠ 0 := hx
  unfold schwarzian
  rw [d3, d2 x hx, d1 x hx]
  rw [d1 x hx] at hdx
  have hWx : Wf a b c d e g x ≠ 0 := by
    intro h0; apply hdx; simp [g1, h0]
  have hΔpos : 0 < (a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e) := by
    rcases lt_or_gt_of_ne hres with hneg | hpos
    · exfalso
      simp only [critForm] at hW0
      have hA : a * e - b * d ≠ 0 := by
        intro hA0; rw [hA0] at hneg; nlinarith [sq_nonneg (a * g - c * d)]
      have key : ((a * e - b * d) * p + (a * g - c * d) * q) ^ 2 +
          ((a * e - b * d) * (b * g - c * e) - (a * g - c * d) ^ 2) * q ^ 2 = 0 := by
        linear_combination (a * e - b * d) * hW0
      have hq : q = 0 := by
        by_contra hq
        have : 0 < ((a * e - b * d) * (b * g - c * e) - (a * g - c * d) ^ 2) * q ^ 2 :=
          mul_pos (by linarith) (by positivity)
        nlinarith [sq_nonneg ((a * e - b * d) * p + (a * g - c * d) * q)]
      have hp : p = 0 := by
        rw [hq] at key
        have h2 : ((a * e - b * d) * p) ^ 2 = 0 := by nlinarith
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hA
        · exact h
      apply hps; rw [hp, hq]; ring
    · exact hpos
  have hform : g3 a b c d e g x / g1 a b c d e g x -
      3 / 2 * (g2 a b c d e g x / g1 a b c d e g x) ^ 2 = -6 * ((a * g - c * d) ^ 2 - (a * e - b * d) * (b * g - c * e)) / Wf a b c d e g x ^ 2 := by
    simp only [g1, g2, g3, N2, N3, W1, Q1] at *
    field_simp
    simp only [Wf, Qf]
    ring
  rw [hform]
  apply div_neg_of_neg_of_pos (by linarith) (by positivity)
