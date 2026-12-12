import OMAReductions.R_oeis_a349931_R3

-- Credit: @Aranduil
/-!
# Complementary Bell numbers on the progression 98 modulo 156

Weight the alternating Stirling sum by falling factorials of degree j.
The resulting moments satisfy a tridiagonal recurrence. The degree-9
weight is pointwise zero modulo 27, so only 9 moments are needed.
Their initial vector returns after 234 steps. This excludes the entire
progression, independently of the extra condition modulo 5.

The weighted-sum identity and modular window lemma below are adapted
from the parent reduction by @TheBeems (Apache-2.0).
-/

namespace BellProgression98

private theorem wilf_weighted_succ {R : Type*} [CommRing R] (f : R → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1+1), f (k : R) * (-1)^k * (Nat.stirlingSecond (n+1) k : R)) =
    ∑ k ∈ Finset.range (n+1), ((k : R) * f (k : R) - f ((k : R)+1)) *
      (-1)^k * (Nat.stirlingSecond n k : R) := by
  let action (f : R → R) (x : R) : R :=
      x * f x - f (x + 1)

  let weighted (f : R → R) (n : ℕ) : R :=
      ∑ k ∈ Finset.range (n+1), f (k : R) * (-1)^k * (Nat.stirlingSecond n k : R)

  let A (k : ℕ) : R :=
    f (k : R) * (-1)^k * ((k : R) * (Nat.stirlingSecond n k : R))
  let B (k : ℕ) : R :=
    f ((k : R) + 1) * (-1)^k * (Nat.stirlingSecond n k : R)
  have f₀ : A 0 = 0 := by simp [A]
  have f₁ : A (n+1) = 0 := by
    simp [A, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
  have shifted : (∑ k ∈ Finset.range (n+1), A (k+1)) =
      ∑ k ∈ Finset.range (n+1), A k := by
    have s₁ := Finset.sum_range_succ' A (n+1)
    have s₂ := Finset.sum_range_succ A (n+1)
    rw [f₀, add_zero] at s₁
    rw [f₁, add_zero] at s₂
    exact s₁.symm.trans s₂
  change weighted f (n+1) = weighted (action f) n
  calc
    weighted f (n+1) =
        ∑ k ∈ Finset.range (n+1), (A (k+1) - B k) := by
      simp only [weighted]
      rw [Finset.sum_range_succ']
      simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.stirlingSecond_succ_succ]
      simp only [A, B, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ]
      ring
    _ = (∑ k ∈ Finset.range (n+1), A k) -
        ∑ k ∈ Finset.range (n+1), B k := by rw [Finset.sum_sub_distrib, shifted]
    _ = weighted (action f) n := by
      simp only [weighted]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [A, B, action]
      ring

private theorem modular_window_period {A : Type*} (shift : A → A)
    (s : ℕ → A) (hs : ∀ n, s (n+1) = shift (s n)) (p : ℕ)
    (hp : s p = s 0) : ∀ n, s n = s (n % p) := by
  have per (n : ℕ) : s (n+p) = s n := by
    induction n with
    | zero => simpa only [zero_add] using hp
    | succ n ih =>
      rw [show n+1+p = (n+p)+1 by omega, hs, hs, ih]
  have move (q r : ℕ) : s (q*p+r) = s r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, show q*p+p+r = (q*p+r)+p by omega, per, ih]
  intro n
  exact (congrArg s (by
    calc
      n = n % p + p * (n/p) := (Nat.mod_add_div n p).symm
      _ = (n/p)*p + (n%p) := by ac_rfl)).trans (move _ _)


private def fall : ℕ → ZMod 27 → ZMod 27
  | 0, _ => 1
  | j+1, x => fall j x * (x - (j : ZMod 27))

private lemma translated (j : ℕ) (x : ZMod 27) :
    fall (j+1) (x+1) = fall (j+1) x + (j+1 : ZMod 27) * fall j x := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    rw [fall, ih]
    conv => rhs; lhs; rw [fall]
    rw [show fall (j+1) x = fall j x * (x - (j : ZMod 27)) from rfl]
    push_cast
    ring

private def moment (n j : ℕ) : ZMod 27 :=
  ∑ k ∈ Finset.range (n+1), fall j k * (-1)^k * (Nat.stirlingSecond n k : ZMod 27)

private lemma top_zero (n : ℕ) : moment n 9 = 0 := by
  have vanish : ∀ x : ZMod 27, fall 9 x = 0 := by decide
  simp [moment, vanish]

private lemma first_step (n : ℕ) :
    moment (n+1) 0 = moment n 1 - moment n 0 := by
  unfold moment
  rw [wilf_weighted_succ, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [fall]
  ring

private lemma moment_step (n j : ℕ) :
    moment (n+1) (j+1) = moment n (j+2) + (j : ZMod 27) * moment n (j+1) -
      (j+1 : ZMod 27) * moment n j := by
  unfold moment
  rw [wilf_weighted_succ, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [translated, show fall (j+2) k = fall (j+1) k * ((k : ZMod 27) - ((j+1 : ℕ) : ZMod 27)) from rfl]
  push_cast
  ring

private abbrev Window := ZMod 27 × ZMod 27 × ZMod 27 × ZMod 27 × ZMod 27 × ZMod 27 × ZMod 27 × ZMod 27 × ZMod 27

private def step : Window → Window
  | (a, b, c, d, e, f, g, h, i) => (b - a, c + 0 * b - 1 * a, d + 1 * c - 2 * b, e + 2 * d - 3 * c, f + 3 * e - 4 * d, g + 4 * f - 5 * e, h + 5 * g - 6 * f, i + 6 * h - 7 * g, 0 + 7 * i - 8 * h)

private def orbit : ℕ → Window :=
  Nat.rec (1, 0, 0, 0, 0, 0, 0, 0, 0) (fun _ s => step s)

private lemma orbit_step (n : ℕ) : orbit (n+1) = step (orbit n) := rfl

private lemma orbit_correct (n : ℕ) :
    (moment n 0, moment n 1, moment n 2, moment n 3, moment n 4, moment n 5, moment n 6, moment n 7, moment n 8) = orbit n := by
  induction n with
  | zero => simp [orbit, moment, fall]
  | succ n ih =>
    rw [orbit_step, ← ih]
    norm_num [step, first_step, moment_step, top_zero]

set_option maxRecDepth 18000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 6000000 in
private lemma certificate : orbit 234 = orbit 0 ∧
    (orbit 20).1 = 9 ∧ (orbit 98).1 = 9 ∧ (orbit 176).1 = 9 := by
  decide +kernel

private theorem nonzero (m : ℕ) (hm : m % 156 = 98)
    (hz : (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)) = 0) : False := by
  have hx : moment m 0 = 0 := by
    have hc := congrArg (fun t : ℤ => (t : ZMod 27)) hz
    simpa [moment, fall] using hc
  have hfirst : moment m 0 = (orbit m).1 :=
    congrArg Prod.fst (orbit_correct m)
  obtain ⟨hp,h20,h98,h176⟩ := certificate
  rw [hfirst, modular_window_period step orbit orbit_step 234 hp m] at hx
  have hr : (orbit (m % 234)).1 = 9 := by
    have h : m % 234 = 20 ∨ m % 234 = 98 ∨ m % 234 = 176 := by omega
    rcases h with h | h | h
    · rw [h]; exact h20
    · rw [h]; exact h98
    · rw [h]; exact h176
  exact (by decide : (9 : ZMod 27) ≠ 0) (hr.symm.trans hx)

end BellProgression98

theorem OMA.solution : OMA.R_oeis_a349931_R3.H3 := by
  intro m hm _ hz
  exact False.elim (BellProgression98.nonzero m hm hz)
