import OMAReductions.R_oeis_a001605_R1

namespace FibonacciSign

-- The five helper lemmas below are due to @julianibarz.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9730831b4e0f8bfd2c9ee0e8c04d89496a32fd9/proofs/mo-368139.lean (via LTS Wiki)
lemma root_power_fib {K : Type*} [Field K] (a : K) (ha : a ^ 2 = a + 1) (n : ℕ) :
    a ^ (n + 1) = (Nat.fib (n + 1) : K) * a + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, show n.succ + 1 = n + 2 by omega, Nat.fib_add_two]
    push_cast
    linear_combination (Nat.fib (n + 1) : K) * ha

lemma fib_eq_zero_of_powers {K : Type*} [Field K] {a b : K} (ha : a ^ 2 = a + 1)
    (hb : b ^ 2 = b + 1) (hne : a ≠ b) {n : ℕ} (heq : a ^ n = b ^ n) :
    (Nat.fib n : K) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [root_power_fib a ha, root_power_fib b hb] at heq
    exact (mul_eq_zero.mp (show (Nat.fib (n + 1) : K) * (a - b) = 0 by
      linear_combination heq)).resolve_right (sub_ne_zero.mpr hne)

lemma fib_prime_from_sqrt {K : Type*} [Field K] {q : ℕ} [Fact q.Prime] [CharP K q]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {z : K} (hz : z ^ 2 = 5) :
    ((frobenius K q) z = z → q ∣ Nat.fib (q - 1)) ∧
    ((frobenius K q) z = -z → q ∣ Nat.fib (q + 1)) := by
  let a := (1 + z) / 2
  let b := (1 - z) / 2
  have ha : a ^ 2 = a + 1 := by dsimp [a]; field_simp; linear_combination hz
  have hb : b ^ 2 = b + 1 := by dsimp [b]; field_simp; linear_combination hz
  have hn : a ≠ b := by
    intro h
    have hz0 : z = 0 := by
      have hh := (div_left_inj' h2).mp h
      exact (mul_eq_zero.mp (show (2 : K) * z = 0 by linear_combination hh)).resolve_left h2
    simp [hz0, h5.symm] at hz
  have htwo : frobenius K q 2 = 2 := map_natCast (frobenius K q) 2
  have hq := (Fact.out : q.Prime).two_le
  constructor
  · intro h
    have he (x : K) (hfixed : (frobenius K q) x = x) (hquad : x ^ 2 = x + 1) :
        x ^ (q - 1) = 1 := by
      have hx : x ≠ 0 := by rintro rfl; simp at hquad
      apply mul_right_cancel₀ hx
      rw [← pow_succ, show q - 1 + 1 = q by omega, one_mul]
      exact hfixed
    have haf : (frobenius K q) a = a := by simp [a, h, htwo]
    have hbf : (frobenius K q) b = b := by simp [b, h, htwo]
    exact (CharP.cast_eq_zero_iff K q _).mp
      (fib_eq_zero_of_powers ha hb hn ((he a haf ha).trans (he b hbf hb).symm))
  · intro h
    have haf : a ^ q = b := by
      change frobenius K q a = b
      simp [a, b, h, htwo, sub_eq_add_neg]
    have hbf : b ^ q = a := by
      change frobenius K q b = a
      simp [a, b, h, htwo]
    exact (CharP.cast_eq_zero_iff K q _).mp
      (fib_eq_zero_of_powers ha hb hn (show a ^ (q + 1) = b ^ (q + 1) by
        simp only [pow_succ, haf, hbf, mul_comm]))

lemma apparition (q : ℕ) (hq : q.Prime) (hn2 : q ≠ 2) (hn5 : q ≠ 5) :
    (IsSquare (5 : ZMod q) → q ∣ Nat.fib (q - 1)) ∧
      (¬ IsSquare (5 : ZMod q) → q ∣ Nat.fib (q + 1)) := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 (K : Type) [Field K] [CharP K q] : (2 : K) ≠ 0 :=
    (CharP.cast_eq_zero_iff K q 2).not.mpr
      ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).not.mpr hn2)
  have h5 (K : Type) [Field K] [CharP K q] : (5 : K) ≠ 0 :=
    (CharP.cast_eq_zero_iff K q 5).not.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide)).not.mpr hn5)
  constructor
  · rintro ⟨z, hz⟩
    have hr : z ^ 2 = 5 := by simpa [sq] using hz.symm
    exact ((fib_prime_from_sqrt (q := q) (h2 _) (h5 _) hr).1 (ZMod.pow_card z))
  · intro hs
    let K := AlgebraicClosure (ZMod q)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < 2)
    have hpow : (5 : ZMod q) ^ (q / 2) = -1 :=
      (ZMod.pow_div_two_eq_neg_one_or_one q (h5 (ZMod q))).resolve_left
        (fun h => hs ((ZMod.euler_criterion q (h5 (ZMod q))).mpr h))
    have hpowK : (5 : K) ^ (q / 2) = -1 := by
      change ((5 : ℕ) : ZMod q) ^ (q / 2) = -1 at hpow
      change ((5 : ℕ) : K) ^ (q / 2) = -1
      simpa only [map_pow, map_natCast, map_neg, map_one] using
        congrArg (algebraMap (ZMod q) K) hpow
    have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two hn2)
    have hfr : frobenius K q z = -z := by
      change z ^ q = -z
      calc
        z ^ q = z ^ (2 * (q / 2) + 1) := congrArg (z ^ ·) (by omega)
        _ = -z := by rw [pow_succ, pow_mul, hz, hpowK, neg_one_mul]
    exact (fib_prime_from_sqrt (q := q) (h2 _) (h5 _) hz).2 hfr

lemma square_five_iff {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) :
    IsSquare (5 : ZMod q) ↔ q % 5 = 1 ∨ q % 5 = 4 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hqr := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p := 5) (q := q) (by decide) h2).symm
  have h0 : q % 5 ≠ 0 := fun h =>
    h5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp (by omega)).symm
  have htable : ∀ x : ZMod 5, (∃ y : ZMod 5, x = y * y) ↔
      x.val = 0 ∨ x.val = 1 ∨ x.val = 4 := by decide
  change IsSquare ((5 : ℕ) : ZMod q) ↔ _
  rw [hqr, show IsSquare (q : ZMod 5) ↔
      ∃ y : ZMod 5, (q : ZMod 5) = y * y by rfl, htable, ZMod.val_natCast]
  simp [h0]

end FibonacciSign

theorem OMA.solution : OMA.R_oeis_a001605_R1.H1 := by
  intro q hq h2 h5
  have hsign := FibonacciSign.apparition q hq h2 h5
  rw [FibonacciSign.square_five_iff hq h2 h5] at hsign
  -- Both cannot hold, since the two indices differ by two and F₂ = 1.
  have excl (hm : q ∣ Nat.fib (q - 1)) (hp : q ∣ Nat.fib (q + 1)) : False := by
    have h := Nat.dvd_gcd hm hp
    have := hq.two_le
    rw [show q + 1 = 2 + (q - 1) by omega, Nat.gcd_fib_add_self,
      Nat.fib_two, Nat.gcd_one_right] at h
    exact hq.ne_one (Nat.eq_one_of_dvd_one h)
  exact ⟨⟨fun hm => Classical.byContradiction fun hn => excl hm (hsign.2 hn), hsign.1⟩,
    ⟨fun hp hy => excl (hsign.1 hy) hp, hsign.2⟩⟩
