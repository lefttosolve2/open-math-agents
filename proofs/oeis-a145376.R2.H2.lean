import OMAReductions.R_oeis_a145376_R2

-- The factorization was also identified in Deldor14's desk note 1094141.
-- Credit: @ordinarybob

open OMA.S_oeis_a145376

private def triangle (n : ℕ) : ℕ := n * (n + 1) / 2

private theorem triangle_double (n : ℕ) : 2 * triangle n = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)

private theorem triangle_succ (n : ℕ) : triangle (n + 1) = triangle n + (n + 1) := by
  nlinarith only [triangle_double n, triangle_double (n + 1)]

private theorem self_le_triangle (n : ℕ) : n ≤ triangle n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [triangle_succ]; omega

/-- If an upper triangular ceiling has a triangular remainder T_t, then T_t is
strictly smaller than the index s of the ceiling, since the preceding triangle
is exactly s below it. -/
private theorem ceiling_parameters {x : ℕ} (hx : 0 < x)
    (hadm : IsTriangular (triCeil x - x)) :
    ∃ s t : ℕ, x + triangle t = triangle s ∧ triangle t < s := by
  have existsTriangle : {z : ℕ | IsTriangular z ∧ x ≤ z}.Nonempty :=
    ⟨triangle x, ⟨x, rfl⟩, self_le_triangle x⟩
  obtain ⟨⟨s, hs⟩, high⟩ : IsTriangular (triCeil x) ∧ x ≤ triCeil x :=
    Nat.sInf_mem existsTriangle
  obtain ⟨t, ht⟩ := hadm
  change triCeil x = triangle s at hs
  change triCeil x - x = triangle t at ht
  have sum : x + triangle t = triangle s := by omega
  have pos : 0 < s := by
    by_contra! h
    have zero : s = 0 := by omega
    rw [zero] at hs
    change triCeil x = 0 at hs
    omega
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have prev : triangle j < x := by
    by_contra! h
    have bound : triCeil x ≤ triangle j :=
      Nat.sInf_le (s := {z : ℕ | IsTriangular z ∧ x ≤ z}) ⟨⟨j, rfl⟩, h⟩
    rw [hs, triangle_succ] at bound
    omega
  refine ⟨j+1, t, sum, ?_⟩
  rw [triangle_succ] at sum
  omega

/-- Primality of the larger parameter alone forces the lower window. -/
private theorem lower_window {P q s t : ℕ} (hp : P.Prime) (hq : 0 < q)
    (sum : q * P + triangle t = triangle s) (gap : triangle t < s) :
    (P - (2*q+2)) ^ 2 < 16*q+1 := by
  by_cases near : P ≤ 2*q+2
  · rw [Nat.sub_eq_zero_of_le near]
    simp
  have ts : t ≤ s := (self_le_triangle t).trans gap.le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ts
  let e := t + d + t + 1
  have fac : d * e = 2*q*P := by
    dsimp [e]
    nlinarith only [triangle_double t, triangle_double (t+d), sum]
  have ep : 0 < e := by dsimp [e]; omega
  have dp : 0 < d := by
    by_contra! hd
    have zero : d = 0 := by omega
    rw [zero, zero_mul] at fac
    have hpq : 0 < 2*q*P := Nat.mul_pos (Nat.mul_pos (by decide) hq) hp.pos
    omega
  have de : d ≤ e := by dsimp [e]; omega
  have pd : P ∣ d*e := by rw [fac]; exact dvd_mul_left _ _
  have notLeft : ¬ P ∣ d := by
    intro hd
    have big := Nat.le_of_dvd dp hd
    have square := Nat.mul_le_mul big (big.trans de)
    have strict := Nat.mul_lt_mul_of_pos_right (show 2*q < P by omega) hp.pos
    omega
  have boundE := Nat.le_of_dvd ep ((hp.dvd_mul.mp pd).resolve_left notLeft)
  have boundD : d ≤ 2*q := by
    by_contra! h
    have low := Nat.mul_lt_mul_of_pos_right h hp.pos
    have high := Nat.mul_le_mul_left d boundE
    omega
  have eqE : e = 2*t + d + 1 := by dsimp [e]; omega
  have positive : 0 < t := by omega
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have width : P - (2*q+2) ≤ 2*b+1 := by omega
  have small : (2*b+1)^2 < 8*d+1 := by
    nlinarith only [triangle_double (b+1), gap]
  have square := Nat.pow_le_pow_left width 2
  omega

theorem OMA.solution : OMA.R_oeis_a145376_R2.H2 := by
  intro P q hp _ hq hadm
  obtain ⟨s, t, sum, gap⟩ := ceiling_parameters (Nat.mul_pos hq.pos hp.pos) hadm
  exact lower_window hp hq.pos sum gap

