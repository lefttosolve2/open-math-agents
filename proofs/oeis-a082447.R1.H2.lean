import OMAReductions.R_oeis_a082447_R1

/-!
The usual two Wallis inequalities imply
  π/(4J+4) ≤ weight(J)^2 ≤ π/(4J+2).
The error incurred before the crossing is at most i² in the original
variable, and the error in replacing the minimum by twice a square root
is quadratic in x-(J+1)i. Both are harmless at J = ⌊√n⌋+1.
-/

open Real Finset

private noncomputable def weight (j : ℕ) : ℝ :=
  ∏ i ∈ range j, (2 * (i:ℝ) + 2) / (2 * i + 3)

private lemma weight_sq (j : ℕ) : weight j ^ 2 * (2*(j:ℝ)+1) = Wallis.W j := by
  induction j with
  | zero => simp [weight, Wallis.W]
  | succ j ih =>
    have hw : weight (j+1) = weight j * ((2*(j:ℝ)+2)/(2*j+3)) := prod_range_succ _ _
    rw [hw,Wallis.W_succ,← ih]
    push_cast
    field_simp
    ring

private lemma wallis_bounds (j : ℕ) :
    π ≤ weight j ^ 2 * (4*(j:ℝ)+4) ∧ weight j ^ 2 * (4*(j:ℝ)+2) ≤ π := by
  have hi := Wallis.W_le j
  have lo := Wallis.le_W j
  rw [← weight_sq] at hi lo
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at lo
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(j:ℝ)+1)
    linarith
  · linarith

private lemma estimate (n j i x w : ℝ)
    (hj : 1 ≤ j) (hn : 1 ≤ n)
    (hi : 1 ≤ i) (hl : i*x ≤ n) (hu : n ≤ i*x+i^2)
    (hx : j*(i-1) ≤ x) (hx' : x ≤ j*(i+1))
    (hw : 0 ≤ w) (hw₁ : π ≤ w^2*(4*j+4)) (hw₂ : w^2*(4*j+2) ≤ π) :
    |w * (x+(j+1)*i) - √(π*n)| * (j * √n) ≤ 24*(j^2+n) := by
  have hj' : 0 < j := by linarith
  have hmid : j*(i*(i-1)) ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ i by linarith)]
  have hi₂ : j*i^2 ≤ 2*n+j := by
    nlinarith [mul_nonneg hj'.le (sq_nonneg (i-1))]
  have hi' : i^2 ≤ j*i^2 := le_mul_of_one_le_left (sq_nonneg _) hj
  have herr : (x - (j+1)*i)^2 ≤ 4*(j^2+n) := by
    have h₁ : 0 ≤ j+i + (x - (j+1)*i) := by linarith
    have h₂ : 0 ≤ j+i - (x - (j+1)*i) := by linarith
    nlinarith [mul_nonneg h₁ h₂, sq_nonneg (j-i)]
  let u := x + (j+1)*i
  have low : (4*j+4)*n ≤ u^2 + 24*(j^2+n) := by
    unfold u
    nlinarith [sq_nonneg (x-(j+1)*i),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ j+1 by linarith)]
  have high : u^2 ≤ (4*j+2)*n + 24*(j^2+n) := by
    unfold u
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ j+1 by linarith)]
  have hw' : w^2*j ≤ 1 := by linarith [Real.pi_lt_four,sq_nonneg w]
  have hn' : 0 ≤ n := by linarith
  have h₁ : π*n ≤ (w*u)^2 + 24*w^2*(j^2+n) := by
    nlinarith [mul_le_mul_of_nonneg_right hw₁ hn', mul_le_mul_of_nonneg_left low (sq_nonneg w)]
  have h₂ : (w*u)^2 ≤ π*n + 24*w^2*(j^2+n) := by
    nlinarith [mul_le_mul_of_nonneg_right hw₂ hn', mul_le_mul_of_nonneg_left high (sq_nonneg w)]
  have hp : 0 ≤ u := by
    unfold u
    linarith [mul_nonneg hj'.le (show 0 ≤ i-1 by linarith)]
  have hs : √n ≤ w*u + √(π*n) :=
    (Real.sqrt_le_sqrt (le_mul_of_one_le_left hn' (show 1 ≤ π by linarith [Real.pi_gt_three]))).trans
      (le_add_of_nonneg_left (mul_nonneg hw hp))
  change |w*u - √(π*n)| * (j * √n) ≤ _
  calc
    _ ≤ |w*u - √(π*n)| * (j * (w*u+√(π*n))) := by gcongr
    _ = |(w*u)^2 - π*n| * j := by
      have he : (w*u)^2 - π*n = (w*u-√(π*n))*(w*u+√(π*n)) := by
        linear_combination Real.sq_sqrt (show 0 ≤ π*n by positivity)
      rw [he,abs_mul,abs_of_nonneg (show 0 ≤ w*u+√(π*n) by positivity)]
      ring
    _ ≤ (24*w^2*(j^2+n))*j :=
      mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hj'.le
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right hw' (show 0 ≤ j^2+n by positivity)]

theorem OMA.solution : OMA.R_oeis_a082447_R1.H2 := by
  intro n J i x hn hJ hi hl hu hx hx'
  have hx₀ : (J:ℝ)*(i-1) ≤ x := by
    have hx₀' : ((J*(i-1):ℕ):ℝ) ≤ x := by exact_mod_cast hx
    simpa only [Nat.cast_mul,Nat.cast_sub hi,Nat.cast_one] using hx₀'
  obtain ⟨hw,hw'⟩ := wallis_bounds J
  push_cast
  exact estimate n J i x (weight J) (by exact_mod_cast hJ) (by exact_mod_cast hn)
    (by exact_mod_cast hi) (by exact_mod_cast hl) (by exact_mod_cast hu)
    hx₀ (by exact_mod_cast hx') (by unfold weight; positivity) hw hw'
