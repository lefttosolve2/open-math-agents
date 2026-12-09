import OMAStatements.S_mo_226227

open OMA.S_mo_226227

lemma exists_w {Q : Type} [CommRing Q] (p : ℕ) (hp : p.Prime) (x : Q) :
    ∃ r : Q, (1 + x) ^ p = 1 + x ^ p + (p : Q) * x * (1 + x * r) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hc : ∀ i, i + 1 < q + 2 → (q + 2) * (Nat.choose (q + 2) (i + 1) / (q + 2))
      = Nat.choose (q + 2) (i + 1) := by
    intro i hi
    exact Nat.mul_div_cancel' (hp.dvd_choose_self (Nat.succ_ne_zero i) hi)
  have hc0 : Nat.choose (q + 2) (0 + 1) / (q + 2) = 1 := by
    simp
  refine ⟨∑ i ∈ Finset.range q, ((Nat.choose (q + 2) (i + 1 + 1) / (q + 2) : ℕ) : Q) * x ^ i, ?_⟩
  rw [add_comm 1 x, add_pow, Finset.sum_range_succ' _ (q + 2), Finset.sum_range_succ _ (q + 1)]
  have h1 : ∑ i ∈ Finset.range (q + 1), x ^ (i + 1) * 1 ^ (q + 2 - (i + 1))
      * (Nat.choose (q + 2) (i + 1) : Q)
      = ((q + 2 : ℕ) : Q) * x * (1 + x * ∑ i ∈ Finset.range q,
        ((Nat.choose (q + 2) (i + 1 + 1) / (q + 2) : ℕ) : Q) * x ^ i) := by
    have : ∀ i ∈ Finset.range (q + 1), x ^ (i + 1) * 1 ^ (q + 2 - (i + 1))
        * (Nat.choose (q + 2) (i + 1) : Q)
        = ((q + 2 : ℕ) : Q) * x * (((Nat.choose (q + 2) (i + 1) / (q + 2) : ℕ) : Q) * x ^ i) := by
      intro i hi
      have hi' : i + 1 < q + 2 := by have := Finset.mem_range.mp hi; omega
      have := congrArg (fun n : ℕ => (n : Q)) (hc i hi')
      simp only [Nat.cast_mul] at this
      rw [one_pow, mul_one, ← this]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_range_succ', Finset.mul_sum]
    rw [hc0]
    simp [mul_assoc, pow_succ, mul_comm]
    ring
  rw [h1]
  simp
  ring

lemma ring_key {Q : Type} [CommRing Q] (p : ℕ) (hp : p.Prime) (d m : ℕ)
    (hm : d ≤ m * (p - 1)) (x : Q) (hx : x ^ (d + 1) = 0) (h1 : (1 + x) ^ p = 1) :
    (p : Q) ^ m * x = 0 := by
  obtain ⟨r, hr⟩ := exists_w p hp x
  have hw : (p : Q) * x * (1 + x * r) = - x ^ p := by
    rw [hr] at h1
    linear_combination h1
  have key : ∀ k : ℕ, (p : Q) ^ k * (1 + x * r) ^ k * x = (-1) ^ k * x ^ (1 + k * (p - 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : x ^ (1 + (k + 1) * (p - 1)) = x ^ (k * (p - 1)) * x ^ p := by
        rw [← pow_add]
        congr 1
        obtain ⟨t, ht⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
        subst ht
        simp only [Nat.add_sub_cancel]
        ring
      have e2 : (p : Q) ^ (k + 1) * (1 + x * r) ^ (k + 1) * x
          = ((p : Q) * (1 + x * r)) * ((p : Q) ^ k * (1 + x * r) ^ k * x) := by ring
      rw [e2, ih, e]
      linear_combination ((-1 : Q) ^ k * x ^ (k * (p - 1))) * hw
  have hz : x ^ (1 + m * (p - 1)) = 0 := pow_eq_zero_of_le (by linarith) hx
  have hu : IsUnit (1 + x * r) := by
    apply IsNilpotent.isUnit_one_add
    exact ⟨d + 1, by rw [mul_pow, hx, zero_mul]⟩
  have h2 : (1 + x * r) ^ m * ((p : Q) ^ m * x) = 0 := by
    have := key m
    rw [hz] at this
    linear_combination this
  exact ((hu.pow m).mul_right_eq_zero).mp h2

open Polynomial in
lemma poly_key (p : ℕ) (hp : p.Prime) (d m : ℕ) (hm : d ≤ m * (p - 1)) :
    ∃ a b : ℤ[X], a * X ^ (d + 1) + b * ((1 + X) ^ p - 1) = ((p ^ m : ℕ) : ℤ[X]) * X := by
  set I : Ideal ℤ[X] := Ideal.span {X ^ (d + 1), (1 + X) ^ p - 1} with hI
  have hx : (Ideal.Quotient.mk I X) ^ (d + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have h1 : (1 + Ideal.Quotient.mk I X) ^ p = 1 := by
    have : Ideal.Quotient.mk I ((1 + X) ^ p - 1) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    rw [map_sub, sub_eq_zero] at this
    simpa using this
  have := ring_key p hp d m hm _ hx h1
  have h3 : Ideal.Quotient.mk I (((p ^ m : ℕ) : ℤ[X]) * X) = 0 := by
    simpa using this
  rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_pair] at h3
  exact h3

lemma end_mul_app {M : Type} [AddCommGroup M] (A B : AddMonoid.End M) (x : M) :
    (A * B) x = A (B x) := rfl

lemma end_sub_app {M : Type} [AddCommGroup M] (A B : AddMonoid.End M) (x : M) :
    (A - B) x = A x - B x := rfl

lemma end_add_app {M : Type} [AddCommGroup M] (A B : AddMonoid.End M) (x : M) :
    (A + B) x = A x + B x := rfl

lemma end_nat_app {M : Type} [AddCommGroup M] (n : ℕ) (x : M) :
    (n : AddMonoid.End M) x = n • x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, end_add_app, ih, succ_nsmul]
    rfl

/-- the shift endomorphism of `ℤ → G` -/
def shiftE (G : Type) [AddCommGroup G] : AddMonoid.End (ℤ → G) :=
  AddMonoidHom.mk' (fun g t => g (t + 1)) (fun _ _ => rfl)

lemma shiftE_pow_apply {G : Type} [AddCommGroup G] (n : ℕ) (g : ℤ → G) (t : ℤ) :
    ((shiftE G) ^ n) g t = g (t + n) := by
  induction n generalizing g t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, end_mul_app]
    rw [ih]
    show g (t + (n : ℤ) + 1) = g (t + ((n + 1 : ℕ) : ℤ))
    rw [Nat.cast_succ, add_assoc]

lemma delta_apply {G : Type} [AddCommGroup G] (g : ℤ → G) (t : ℤ) :
    ((shiftE G - 1) g) t = g (t + 1) - g t := by
  rfl

lemma delta_pow_zero {G : Type} [AddCommGroup G] (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∀ (n : ℕ) (f : (Fin k → ZMod p) → G), Vanish n f → ∀ (x h : Fin k → ZMod p),
      ((shiftE G - 1) ^ n) (fun t : ℤ => f (x + (t : ZMod p) • h)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hf x h
    funext t
    simpa using hf _
  | succ n ih =>
    intro f hf x h
    rw [pow_succ, end_mul_app]
    have : (shiftE G - 1) (fun t : ℤ => f (x + (t : ZMod p) • h))
        = fun t : ℤ => (fun y => f (y + h) - f y) (x + (t : ZMod p) • h) := by
      funext t
      rw [delta_apply]
      simp only [Int.cast_add, Int.cast_one, add_smul, one_smul]
      rw [add_assoc]
    rw [this]
    exact ih _ (hf h) x h

lemma shift_part {G : Type} [AddCommGroup G] (p : ℕ) [Fact p.Prime] (k d : ℕ)
    (f : (Fin k → ZMod p) → G) (hf : Vanish (d + 1) f) (v : Fin k → ZMod p) (m : ℕ)
    (hm : d ≤ m * (p - 1)) : (p ^ m) • (f v - f 0) = 0 := by
  obtain ⟨a, b, hab⟩ := poly_key p (Fact.out) d m hm
  have hφ := congrArg (Polynomial.aeval (R := ℤ) (shiftE G - 1)) hab
  simp only [map_add, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X, map_natCast] at hφ
  set g : ℤ → G := fun t : ℤ => f (0 + (t : ZMod p) • v) with hg
  have h1 := congrArg (fun T => T g) hφ
  have hD : ((shiftE G - 1) ^ (d + 1)) g = 0 := delta_pow_zero p k (d + 1) f hf 0 v
  have hS : ((1 + (shiftE G - 1)) ^ p - 1) g = 0 := by
    rw [add_sub_cancel]
    funext t
    rw [end_sub_app]
    simp only [Pi.sub_apply, Pi.zero_apply, shiftE_pow_apply, AddMonoid.End.one_apply]
    rw [sub_eq_zero]
    simp [hg]
  rw [end_add_app, end_mul_app, end_mul_app, hD, hS, map_zero, map_zero, add_zero,
    end_mul_app, end_nat_app] at h1
  have h2 := congrFun h1 0
  simp only [Pi.zero_apply, Pi.smul_apply, delta_apply] at h2
  have h3 : g 1 = f v := by simp [hg]
  have h4 : g 0 = f 0 := by simp [hg]
  rw [zero_add, h3, h4] at h2
  simpa using h2.symm

lemma div_aux (p d : ℕ) (hp : 2 ≤ p) : d ≤ ((d + p - 2) / (p - 1)) * (p - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 0 < q := by omega
  have e1 : d + (q + 1) - 2 = d + q - 1 := by omega
  have e2 : q + 1 - 1 = q := by omega
  rw [e1, e2]
  have h1 := Nat.div_add_mod (d + q - 1) q
  have h2 := Nat.mod_lt (d + q - 1) hq
  have h3 : d + q - 1 + 1 = d + q := by omega
  generalize (d + q - 1) / q = c at *
  generalize (d + q - 1) % q = r at *
  have : d + q ≤ q * c + q := by omega
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_226227.main := by
  intro p _ k d G _ f hf x
  exact shift_part p k d f hf x _ (div_aux p d (Fact.out : p.Prime).two_le)
