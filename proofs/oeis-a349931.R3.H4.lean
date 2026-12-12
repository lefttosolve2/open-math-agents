import OMAReductions.R_oeis_a349931_R3

-- Credit: @Aranduil
/-!
# Complementary Bell numbers on the progression 110 modulo 156

Weight the alternating Stirling sum by falling factorials of degree j.
The resulting moments satisfy a tridiagonal recurrence. The degree-6
weight is pointwise zero modulo 9, so only 6 moments are needed.
Their initial vector returns after 78 steps. This excludes the entire
progression, independently of the extra condition modulo 5.

The weighted-sum identity and modular window lemma below are adapted
from the parent reduction by @TheBeems (Apache-2.0).
-/

namespace BellProgression110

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


private def fall : ℕ → ZMod 9 → ZMod 9
  | 0, _ => 1
  | j+1, x => fall j x * (x - (j : ZMod 9))

private lemma translated (j : ℕ) (x : ZMod 9) :
    fall (j+1) (x+1) = fall (j+1) x + (j+1 : ZMod 9) * fall j x := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    rw [fall, ih]
    conv => rhs; lhs; rw [fall]
    rw [show fall (j+1) x = fall j x * (x - (j : ZMod 9)) from rfl]
    push_cast
    ring

private def moment (n j : ℕ) : ZMod 9 :=
  ∑ k ∈ Finset.range (n+1), fall j k * (-1)^k * (Nat.stirlingSecond n k : ZMod 9)

private lemma top_zero (n : ℕ) : moment n 6 = 0 := by
  have vanish : ∀ x : ZMod 9, fall 6 x = 0 := by decide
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
    moment (n+1) (j+1) = moment n (j+2) + (j : ZMod 9) * moment n (j+1) -
      (j+1 : ZMod 9) * moment n j := by
  unfold moment
  rw [wilf_weighted_succ, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [translated, show fall (j+2) k = fall (j+1) k * ((k : ZMod 9) - ((j+1 : ℕ) : ZMod 9)) from rfl]
  push_cast
  ring

private abbrev Window := ZMod 9 × ZMod 9 × ZMod 9 × ZMod 9 × ZMod 9 × ZMod 9

private def step : Window → Window
  | (a, b, c, d, e, f) => (b - a, c + 0 * b - 1 * a, d + 1 * c - 2 * b, e + 2 * d - 3 * c, f + 3 * e - 4 * d, 0 + 4 * f - 5 * e)

private def orbit : ℕ → Window :=
  Nat.rec (1, 0, 0, 0, 0, 0) (fun _ s => step s)

private lemma orbit_step (n : ℕ) : orbit (n+1) = step (orbit n) := rfl

private lemma orbit_correct (n : ℕ) :
    (moment n 0, moment n 1, moment n 2, moment n 3, moment n 4, moment n 5) = orbit n := by
  induction n with
  | zero => simp [orbit, moment, fall]
  | succ n ih =>
    rw [orbit_step, ← ih]
    norm_num [step, first_step, moment_step, top_zero]

set_option maxRecDepth 18000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 6000000 in
private lemma certificate : orbit 78 = orbit 0 ∧
    (orbit 32).1 = 3 := by
  decide +kernel

private theorem nonzero (m : ℕ) (hm : m % 156 = 110)
    (hz : (∑ k ∈ Finset.range (m+1), (-1 : ℤ)^k * (Nat.stirlingSecond m k : ℤ)) = 0) : False := by
  have hx : moment m 0 = 0 := by
    have hc := congrArg (fun t : ℤ => (t : ZMod 9)) hz
    simpa [moment, fall] using hc
  have hfirst : moment m 0 = (orbit m).1 :=
    congrArg Prod.fst (orbit_correct m)
  obtain ⟨hp,h32⟩ := certificate
  rw [hfirst, modular_window_period step orbit orbit_step 78 hp m] at hx
  have hr : (orbit (m % 78)).1 = 3 := by
    rw [show m % 78 = 32 from by omega]
    exact h32
  exact (by decide : (3 : ZMod 9) ≠ 0) (hr.symm.trans hx)

end BellProgression110

theorem OMA.solution : OMA.R_oeis_a349931_R3.H4 := by
  intro m hm _ hz
  exact False.elim (BellProgression110.nonzero m hm hz)
