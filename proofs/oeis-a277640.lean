import OMAStatements.S_oeis_a277640

namespace OMA.P_oeis_a277640

open Finset Polynomial OMA.S_oeis_a277640

/-! ### Section 1: p-adic divisibility in ℚ (`PMul`) and reduction mod p (`toZMod`) -/

/-- `PMul p e x` means `x = p^e * u / v` for integers `u, v` with `p ∤ v`. -/
def PMul (p e : ℕ) (x : ℚ) : Prop :=
  ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ e * u / v

lemma pmul_zero_iff (p : ℕ) (x : ℚ) : PMul p 0 x ↔ IsPInt x p := by
  simp [PMul, IsPInt]

lemma qcong_iff_pmul (p e : ℕ) (x y : ℚ) : QCong x y p e ↔ PMul p e (x - y) := Iff.rfl

lemma pmul_zero_val {p : ℕ} (hp : p.Prime) (e : ℕ) : PMul p e 0 := by
  refine ⟨0, 1, ?_, by simp⟩
  intro h
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)

lemma pmul_int {p : ℕ} (hp : p.Prime) (z : ℤ) : PMul p 0 (z : ℚ) := by
  refine ⟨z, 1, ?_, by simp⟩
  intro h
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)

lemma pmul_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : PMul p 0 (n : ℚ) := by
  simpa using pmul_int hp (n : ℤ)

lemma pmul_pow_nat {p : ℕ} (hp : p.Prime) (e : ℕ) : PMul p e ((p : ℚ) ^ e) := by
  refine ⟨1, 1, ?_, by simp⟩
  intro h
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)

lemma pmul_of_dvd_int {p e : ℕ} (hp : p.Prime) {z : ℤ} (h : (p : ℤ) ^ e ∣ z) :
    PMul p e (z : ℚ) := by
  rcases h with ⟨k, rfl⟩
  refine ⟨k, 1, ?_, by push_cast; ring⟩
  intro hd
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)

lemma pmul_of_dvd_nat {p e : ℕ} (hp : p.Prime) {n : ℕ} (h : p ^ e ∣ n) :
    PMul p e (n : ℚ) := by
  apply pmul_of_dvd_int hp
  exact_mod_cast h

lemma pmul_mono {p e₁ e₂ : ℕ} {x : ℚ} (hle : e₁ ≤ e₂) (hx : PMul p e₂ x) : PMul p e₁ x := by
  rcases hx with ⟨u, v, hv, rfl⟩
  refine ⟨(p : ℤ) ^ (e₂ - e₁) * u, v, hv, ?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

lemma int_ne_zero_of_not_dvd {p : ℕ} {v : ℤ} (hv : ¬ (p : ℤ) ∣ v) : (v : ℚ) ≠ 0 := by
  intro h
  have hv0 : v = 0 := by exact_mod_cast h
  exact hv (by simp [hv0])

lemma pmul_add {p e : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PMul p e x) (hy : PMul p e y) :
    PMul p e (x + y) := by
  rcases hx with ⟨u₁, v₁, hv₁, rfl⟩
  rcases hy with ⟨u₂, v₂, hv₂, rfl⟩
  have hv₁0 : (v₁ : ℚ) ≠ 0 := int_ne_zero_of_not_dvd hv₁
  have hv₂0 : (v₂ : ℚ) ≠ 0 := int_ne_zero_of_not_dvd hv₂
  refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, ?_, ?_⟩
  · intro h
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
    · exact hv₁ h1
    · exact hv₂ h2
  · push_cast
    field_simp

lemma pmul_neg {p e : ℕ} {x : ℚ} (hx : PMul p e x) : PMul p e (-x) := by
  rcases hx with ⟨u, v, hv, rfl⟩
  exact ⟨-u, v, hv, by push_cast; ring⟩

lemma pmul_sub {p e : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PMul p e x) (hy : PMul p e y) :
    PMul p e (x - y) := by
  rw [sub_eq_add_neg]
  exact pmul_add hp hx (pmul_neg hy)

lemma pmul_mul {p e₁ e₂ : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PMul p e₁ x) (hy : PMul p e₂ y) :
    PMul p (e₁ + e₂) (x * y) := by
  rcases hx with ⟨u₁, v₁, hv₁, rfl⟩
  rcases hy with ⟨u₂, v₂, hv₂, rfl⟩
  refine ⟨u₁ * u₂, v₁ * v₂, ?_, ?_⟩
  · intro h
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
    · exact hv₁ h1
    · exact hv₂ h2
  · push_cast
    rw [pow_add]
    ring

lemma pmul_sum {ι : Type*} {p e : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PMul p e (f i)) : PMul p e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pmul_zero_val hp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pmul_add hp (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma pmul_div_pow {p e d : ℕ} (hp : p.Prime) {x : ℚ} (hx : PMul p (e + d) x) :
    PMul p e (x / (p : ℚ) ^ d) := by
  rcases hx with ⟨u, v, hv, rfl⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨u, v, hv, ?_⟩
  rw [pow_add]
  field_simp

lemma pmul_div_unit_int {p e : ℕ} (hp : p.Prime) {x : ℚ} {d : ℤ} (hx : PMul p e x)
    (hd : ¬ (p : ℤ) ∣ d) : PMul p e (x / (d : ℚ)) := by
  rcases hx with ⟨u, v, hv, rfl⟩
  refine ⟨u, v * d, ?_, ?_⟩
  · intro h
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
    · exact hv h1
    · exact hd h2
  · push_cast
    ring

lemma pmul_div_unit {p e : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PMul p e x)
    (hy : ∃ a b : ℤ, ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ y = a / b) :
    PMul p e (x / y) := by
  rcases hx with ⟨u, v, hv, rfl⟩
  rcases hy with ⟨a, b, ha, hb, rfl⟩
  have hb0 : (b : ℚ) ≠ 0 := int_ne_zero_of_not_dvd hb
  have ha0 : (a : ℚ) ≠ 0 := int_ne_zero_of_not_dvd ha
  refine ⟨u * b, v * a, ?_, ?_⟩
  · intro h
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
    · exact hv h1
    · exact ha h2
  · push_cast
    field_simp

lemma pmul_pow_zero {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PMul p 0 x) (n : ℕ) :
    PMul p 0 (x ^ n) := by
  induction n with
  | zero => simpa using pmul_nat hp 1
  | succ n ih =>
    rw [pow_succ]
    simpa using pmul_mul hp ih hx

lemma pmul_prod_zero {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PMul p 0 (f i)) : PMul p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pmul_nat hp 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using pmul_mul hp (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma pmul_unit_of_pmul_one_sub {p : ℕ} {y : ℚ} (hy : PMul p 1 (y - 1)) :
    ∃ a b : ℤ, ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ y = a / b := by
  rcases hy with ⟨u, v, hv, huv⟩
  have hv0 : (v : ℚ) ≠ 0 := int_ne_zero_of_not_dvd hv
  refine ⟨v + p * u, v, ?_, hv, ?_⟩
  · intro h
    have hpu : (p : ℤ) ∣ (p : ℤ) * u := dvd_mul_right _ _
    have : (p : ℤ) ∣ v := by
      have := dvd_sub h hpu
      simpa using this
    exact hv this
  · have hy1 : y = 1 + (p : ℚ) ^ 1 * u / v := by linarith
    rw [hy1]
    push_cast
    field_simp

lemma pmul_of_congr_right {p e : ℕ} (hp : p.Prime) {x y : ℚ}
    (hxy : PMul p e (x - y)) (hy : PMul p 0 y) : PMul p 0 x := by
  have h1 : PMul p 0 (x - y) := pmul_mono (Nat.zero_le e) hxy
  have h2 := pmul_add hp h1 hy
  simpa using h2

/-- Reduction of a rational number to `ZMod p`. -/
def toZMod (p : ℕ) (x : ℚ) : ZMod p :=
  (x.num : ZMod p) * ((x.den : ZMod p))⁻¹

lemma not_dvd_den_of_pmul {p e : ℕ} (hp : p.Prime) {x : ℚ} (hx : PMul p e x) :
    ¬ (p ∣ x.den) := by
  rcases hx with ⟨u, v, hv, hxv⟩
  intro hpd
  have hv0 : (v : ℚ) ≠ 0 := int_ne_zero_of_not_dvd hv
  have hmul : (x.num : ℚ) * (v : ℚ) = (p : ℚ) ^ e * (u : ℚ) * (x.den : ℚ) := by
    have h1 := x.num_div_den
    rw [← h1] at hxv
    have hd0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    field_simp at hxv
    linarith
  have hmulZ : x.num * v = (p : ℤ) ^ e * u * (x.den : ℤ) := by exact_mod_cast hmul
  have hp_dvd_lhs : (p : ℤ) ∣ x.num * v := by
    rw [hmulZ]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) _
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp hp_dvd_lhs with hnum | hv'
  · have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    have hp_num : p ∣ x.num.natAbs := Int.natCast_dvd.mp hnum
    have hp_gcd : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hp_num hpd
    rw [hcop.gcd_eq_one] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  · exact hv hv'

lemma toZMod_eq_of_frac {p : ℕ} [Fact p.Prime] {x : ℚ} {u v : ℤ}
    (hv : ¬ (p : ℤ) ∣ v) (hxv : x = u / v) :
    toZMod p x = (u : ZMod p) * ((v : ZMod p))⁻¹ := by
  have hp : p.Prime := Fact.out
  have hpd : ¬ p ∣ x.den := not_dvd_den_of_pmul hp (e := 0) ⟨u, v, hv, by simpa using hxv⟩
  have hv0 : (v : ZMod p) ≠ 0 := fun h => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp h)
  have hd0 : (x.den : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff x.den p).mp h)
  have hvq : (v : ℚ) ≠ 0 := int_ne_zero_of_not_dvd hv
  have hdq : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hmul : (x.num : ℚ) * v = u * x.den := by
    have h1 := x.num_div_den
    rw [← h1] at hxv
    field_simp at hxv
    linarith
  have hmulZ : x.num * v = u * (x.den : ℤ) := by exact_mod_cast hmul
  have hmulM : (x.num : ZMod p) * (v : ZMod p) = (u : ZMod p) * (x.den : ZMod p) := by
    have := congr_arg (Int.cast : ℤ → ZMod p) hmulZ
    simpa using this
  unfold toZMod
  rw [eq_mul_inv_iff_mul_eq₀ hv0]
  calc (x.num : ZMod p) * (x.den : ZMod p)⁻¹ * (v : ZMod p)
      = ((x.num : ZMod p) * (v : ZMod p)) * (x.den : ZMod p)⁻¹ := by ring
    _ = ((u : ZMod p) * (x.den : ZMod p)) * (x.den : ZMod p)⁻¹ := by rw [hmulM]
    _ = (u : ZMod p) := by rw [mul_assoc, mul_inv_cancel₀ hd0, mul_one]

lemma toZMod_int {p : ℕ} [Fact p.Prime] (z : ℤ) : toZMod p (z : ℚ) = (z : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h1 : ¬ (p : ℤ) ∣ 1 := fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)
  simpa using toZMod_eq_of_frac (p := p) (x := (z : ℚ)) (u := z) (v := 1) h1 (by simp)

lemma toZMod_nat {p : ℕ} [Fact p.Prime] (n : ℕ) : toZMod p (n : ℚ) = (n : ZMod p) := by
  simpa using toZMod_int (p := p) (n : ℤ)

lemma toZMod_add {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : PMul p 0 x) (hy : PMul p 0 y) :
    toZMod p (x + y) = toZMod p x + toZMod p y := by
  have hp : p.Prime := Fact.out
  rcases hx with ⟨u₁, v₁, hv₁, hx'⟩
  rcases hy with ⟨u₂, v₂, hv₂, hy'⟩
  simp only [pow_zero, one_mul] at hx' hy'
  have hv₁0 : (v₁ : ZMod p) ≠ 0 := fun h => hv₁ ((ZMod.intCast_zmod_eq_zero_iff_dvd v₁ p).mp h)
  have hv₂0 : (v₂ : ZMod p) ≠ 0 := fun h => hv₂ ((ZMod.intCast_zmod_eq_zero_iff_dvd v₂ p).mp h)
  have hv₁q : (v₁ : ℚ) ≠ 0 := int_ne_zero_of_not_dvd hv₁
  have hv₂q : (v₂ : ℚ) ≠ 0 := int_ne_zero_of_not_dvd hv₂
  have hv12 : ¬ (p : ℤ) ∣ (v₁ * v₂) := by
    intro h
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
    · exact hv₁ h1
    · exact hv₂ h2
  have hsum : x + y = ((u₁ * v₂ + u₂ * v₁ : ℤ) : ℚ) / ((v₁ * v₂ : ℤ) : ℚ) := by
    rw [hx', hy']; push_cast; field_simp
  rw [toZMod_eq_of_frac hv₁ hx', toZMod_eq_of_frac hv₂ hy', toZMod_eq_of_frac hv12 hsum]
  push_cast
  field_simp

lemma toZMod_mul {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : PMul p 0 x) (hy : PMul p 0 y) :
    toZMod p (x * y) = toZMod p x * toZMod p y := by
  have hp : p.Prime := Fact.out
  rcases hx with ⟨u₁, v₁, hv₁, hx'⟩
  rcases hy with ⟨u₂, v₂, hv₂, hy'⟩
  simp only [pow_zero, one_mul] at hx' hy'
  have hv12 : ¬ (p : ℤ) ∣ (v₁ * v₂) := by
    intro h
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
    · exact hv₁ h1
    · exact hv₂ h2
  have hprod : x * y = ((u₁ * u₂ : ℤ) : ℚ) / ((v₁ * v₂ : ℤ) : ℚ) := by
    rw [hx', hy']; push_cast; ring
  rw [toZMod_eq_of_frac hv₁ hx', toZMod_eq_of_frac hv₂ hy', toZMod_eq_of_frac hv12 hprod]
  push_cast
  ring

lemma toZMod_neg {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : PMul p 0 x) :
    toZMod p (-x) = -toZMod p x := by
  rcases hx with ⟨u, v, hv, hx'⟩
  simp only [pow_zero, one_mul] at hx'
  have hneg : -x = ((-u : ℤ) : ℚ) / (v : ℚ) := by rw [hx']; push_cast; ring
  rw [toZMod_eq_of_frac hv hx', toZMod_eq_of_frac hv hneg]
  push_cast
  ring

lemma toZMod_sub {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : PMul p 0 x) (hy : PMul p 0 y) :
    toZMod p (x - y) = toZMod p x - toZMod p y := by
  rw [sub_eq_add_neg, toZMod_add hx (pmul_neg hy), toZMod_neg hy, sub_eq_add_neg]

lemma toZMod_pow {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : PMul p 0 x) (n : ℕ) :
    toZMod p (x ^ n) = (toZMod p x) ^ n := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero => simpa using toZMod_nat (p := p) 1
  | succ n ih =>
    rw [pow_succ, pow_succ, toZMod_mul (pmul_pow_zero hp hx n) hx, ih]

lemma toZMod_sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PMul p 0 (f i)) :
    toZMod p (∑ i ∈ s, f i) = ∑ i ∈ s, toZMod p (f i) := by
  classical
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simpa using toZMod_nat (p := p) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      toZMod_add (hf a (mem_insert_self a s)) (pmul_sum hp s f fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

lemma pmul_one_iff_toZMod_eq_zero {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : PMul p 0 x) :
    PMul p 1 x ↔ toZMod p x = 0 := by
  constructor
  · rintro ⟨u, v, hv, rfl⟩
    rw [toZMod_eq_of_frac hv (u := (p : ℤ) * u) (by push_cast; ring)]
    simp
  · intro h0
    rcases hx with ⟨u, v, hv, hx'⟩
    simp only [pow_zero, one_mul] at hx'
    rw [toZMod_eq_of_frac hv hx'] at h0
    have hv0 : (v : ZMod p) ≠ 0 := fun h => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp h)
    have hu0 : (u : ZMod p) = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd (inv_eq_zero.mp h) hv0
    have hdvd : (p : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu0
    rcases hdvd with ⟨k, rfl⟩
    exact ⟨k, v, hv, by rw [hx']; push_cast; ring⟩

lemma qcong_one_of_toZMod_eq {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : PMul p 0 x) (hy : PMul p 0 y) (heq : toZMod p x = toZMod p y) :
    QCong x y p 1 := by
  have hp : p.Prime := Fact.out
  rw [qcong_iff_pmul, pmul_one_iff_toZMod_eq_zero (pmul_sub hp hx hy), toZMod_sub hx hy, heq, sub_self]

/-! ### Section 2: Lemma 2.1 (Central trinomial identity via Eisenstein ring) -/

/-- `T n` is the coefficient of `X^n` in `(X^2 + X + 1)^n`. -/
lemma T_eq_coeff (n : ℕ) : (T n : ℤ) = ((X ^ 2 + X + 1 : ℤ[X]) ^ n).coeff n := by
  have h1 : (X ^ 2 + X + 1 : ℤ[X]) ^ n =
      ∑ k ∈ range (n + 1), C (n.choose k : ℤ) * X ^ (n - k) * (X ^ 2 + 1) ^ k := by
    have heq : (X ^ 2 + X + 1 : ℤ[X]) = (X ^ 2 + 1) + X := by ring
    rw [heq, add_pow]
    apply sum_congr rfl
    intro k _
    rw [← Polynomial.C_eq_natCast]
    ring
  rw [h1, finsetSum_coeff]
  have h2 : ∀ k ∈ range (n + 1),
      (C (n.choose k : ℤ) * X ^ (n - k) * (X ^ 2 + 1) ^ k).coeff n =
        if 2 ∣ k then (n.choose k : ℤ) * (k.choose (k / 2) : ℤ) else 0 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ (n - k)), coeff_mul_X_pow']
    rw [if_pos (Nat.sub_le n k), Nat.sub_sub_self hkn]
    rw [add_pow]
    simp only [one_pow, mul_one, finsetSum_coeff, ← pow_mul]
    have hterm : ∀ b : ℕ, ((X : ℤ[X]) ^ (2 * b) * (k.choose b : ℤ[X])).coeff k =
        if 2 * b = k then (k.choose b : ℤ) else 0 := by
      intro b
      rw [← Polynomial.C_eq_natCast, coeff_mul_C, coeff_X_pow]
      split_ifs with h1 h2
      · ring
      · exact absurd h1.symm h2
      · omega
      · ring
    simp_rw [hterm]
    split_ifs with h2k
    · rcases h2k with ⟨j, rfl⟩
      rw [sum_eq_single j]
      · simp
      · intro b _ hbj
        rw [if_neg (by omega)]
      · intro hj
        exfalso; apply hj; rw [mem_range]; omega
    · have hz : ∑ b ∈ range (k + 1), (if 2 * b = k then (k.choose b : ℤ) else 0) = 0 := by
        apply sum_eq_zero
        intro b _
        rw [if_neg (fun h => h2k ⟨b, h.symm⟩)]
      rw [hz, mul_zero]
  rw [sum_congr rfl h2]
  rw [← sum_filter]
  unfold T
  push_cast
  apply Finset.sum_bij (fun j _ => 2 * j)
  · intro j hj
    rw [mem_filter, mem_range]
    rw [mem_range] at hj
    exact ⟨by omega, ⟨j, rfl⟩⟩
  · intro j₁ _ j₂ _ h; omega
  · intro k hk
    rw [mem_filter, mem_range] at hk
    rcases hk.2 with ⟨j, rfl⟩
    exact ⟨j, mem_range.mpr (by omega), rfl⟩
  · intro j _
    simp

/-- The integer sequence `c3 m = ω^m + ω̄^m` (`2` if `3 ∣ m`, `-1` otherwise). -/
def c3 (m : ℤ) : ℤ := if (3 : ℤ) ∣ m then 2 else -1

lemma c3_mod_three {a b : ℤ} (h : (3 : ℤ) ∣ a - b) : c3 a = c3 b := by
  unfold c3
  have : (3 : ℤ) ∣ a ↔ (3 : ℤ) ∣ b := by
    constructor
    · intro ha; have := dvd_sub ha h; simpa using this
    · intro hb; have := dvd_add hb h; simpa using this
  simp [this]

lemma c3_neg (m : ℤ) : c3 (-m) = c3 m := by
  simp [c3]

lemma c3_mul_of_not_dvd {p : ℕ} (hp : ¬ 3 ∣ p) (m : ℤ) : c3 ((p : ℤ) * m) = c3 m := by
  unfold c3
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun h => hp (Int.natCast_dvd_natCast.mp h)
  have h3prime : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hiff : (3 : ℤ) ∣ (p : ℤ) * m ↔ (3 : ℤ) ∣ m := by
    constructor
    · intro h
      rcases h3prime.dvd_mul.mp h with h1 | h2
      · exact absurd h1 hp3
      · exact h2
    · intro hm
      exact dvd_mul_of_dvd_right hm _
  simp [hiff]

/-- Minimal Eisenstein ring `ℤ[ω]` represented as pairs `(a, b)` for `a + b * ω`, `ω^2 = -1 - ω`. -/
structure Eis where
  re : ℤ
  im : ℤ

namespace Eis

lemma ext_eq {x y : Eis} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

def ω : Eis := ⟨0, 1⟩

instance : Zero Eis := ⟨⟨0, 0⟩⟩
instance : One Eis := ⟨⟨1, 0⟩⟩
instance : Add Eis := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg Eis := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul Eis := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

@[simp] lemma zero_re : (0 : Eis).re = 0 := rfl
@[simp] lemma zero_im : (0 : Eis).im = 0 := rfl
@[simp] lemma one_re : (1 : Eis).re = 1 := rfl
@[simp] lemma one_im : (1 : Eis).im = 0 := rfl
@[simp] lemma add_re (x y : Eis) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : Eis) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : Eis) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : Eis) : (-x).im = -x.im := rfl
@[simp] lemma mul_re (x y : Eis) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : Eis) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

instance : CommRing Eis where
  add_assoc a b c := by apply ext_eq <;> simp [add_assoc]
  zero_add a := by apply ext_eq <;> simp
  add_zero a := by apply ext_eq <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext_eq <;> simp
  add_comm a b := by apply ext_eq <;> simp [add_comm]
  mul_assoc a b c := by apply ext_eq <;> simp <;> ring
  one_mul a := by apply ext_eq <;> simp
  mul_one a := by apply ext_eq <;> simp
  left_distrib a b c := by apply ext_eq <;> simp <;> ring
  right_distrib a b c := by apply ext_eq <;> simp <;> ring
  zero_mul a := by apply ext_eq <;> simp
  mul_zero a := by apply ext_eq <;> simp
  mul_comm a b := by apply ext_eq <;> simp <;> ring

/-- Trace `tr(a + b ω) = 2a - b` (equals `x + x̄`). -/
def tr (x : Eis) : ℤ := 2 * x.re - x.im

lemma tr_add (x y : Eis) : tr (x + y) = tr x + tr y := by
  simp only [tr, add_re, add_im]; ring

lemma tr_zero : tr 0 = 0 := rfl

lemma intCast_eq (z : ℤ) : (z : Eis) = ⟨z, 0⟩ := by
  induction z using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ih]
    apply ext_eq <;> simp
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, ih]
    apply ext_eq <;> simp [sub_eq_add_neg]

lemma tr_intCast (z : ℤ) : tr (z : Eis) = 2 * z := by
  rw [intCast_eq]; simp [tr]

lemma tr_intCast_mul (z : ℤ) (x : Eis) : tr ((z : Eis) * x) = z * tr x := by
  rw [intCast_eq]
  simp only [tr, mul_re, mul_im]
  ring

lemma tr_sum {ι : Type*} (s : Finset ι) (f : ι → Eis) :
    tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tr_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, tr_add, ih]

lemma ω_sq_add_ω_add_one : ω ^ 2 + ω + 1 = 0 := by
  apply ext_eq <;> simp [sq, ω]

lemma ω_cube : ω ^ 3 = 1 := by
  apply ext_eq <;> simp [pow_succ, ω]

lemma ω_pow_mod_three (m : ℕ) : ω ^ m = ω ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, ω_cube, one_pow, one_mul]

lemma tr_ω_pow (m : ℕ) : tr (ω ^ m) = c3 (m : ℤ) := by
  rw [ω_pow_mod_three]
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm with h | h | h
  · rw [h]
    have hd : (3 : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h)
    simp [c3, hd, tr]
  · rw [h]
    have hd : ¬ (3 : ℤ) ∣ (m : ℤ) := by
      intro hd'; have := Int.natCast_dvd_natCast.mp hd'; omega
    simp [c3, hd, tr, ω]
  · rw [h]
    have hd : ¬ (3 : ℤ) ∣ (m : ℤ) := by
      intro hd'; have := Int.natCast_dvd_natCast.mp hd'; omega
    have h2 : tr (ω ^ 2) = -1 := by simp [sq, tr, ω]
    simp [c3, hd, h2]

end Eis

/-- Lemma 2.1: `2 * (-1)^n * T_n = ∑_{k=0}^n C(n,k)^2 * c3(2k - n)`. -/
lemma lemma_2_1 (n : ℕ) :
    2 * (-1 : ℤ) ^ n * (T n : ℤ) =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) ^ 2 * c3 (2 * (k : ℤ) - (n : ℤ)) := by
  have hpoly : (C (Eis.ω ^ 2) * X + 1 : Eis[X]) * (X + 1) =
      (X ^ 2 + X + 1 : Eis[X]).comp (C (-Eis.ω) * X) := by
    have hω : Eis.ω ^ 2 + 1 = -Eis.ω := by
      have := Eis.ω_sq_add_ω_add_one
      linear_combination this
    simp only [add_comp, pow_comp, X_comp, one_comp, mul_pow, ← C_pow]
    calc (C (Eis.ω ^ 2) * X + 1) * (X + 1)
        = C (Eis.ω ^ 2) * X ^ 2 + C (Eis.ω ^ 2 + 1) * X + 1 := by simp only [map_add, map_one]; ring
      _ = C (Eis.ω ^ 2) * X ^ 2 + C (-Eis.ω) * X + 1 := by rw [hω]
      _ = C ((-Eis.ω) ^ 2) * X ^ 2 + C (-Eis.ω) * X + 1 := by simp
  have hpow : ((C (Eis.ω ^ 2) * X + 1 : Eis[X]) ^ n * (X + 1) ^ n).coeff n =
      ((-Eis.ω) ^ n) * ((T n : ℤ) : Eis) := by
    rw [← mul_pow, hpoly, ← pow_comp]
    have hmap : ((X ^ 2 + X + 1 : ℤ[X]) ^ n).map (Int.castRingHom Eis) =
        (X ^ 2 + X + 1 : Eis[X]) ^ n := by
      simp [Polynomial.map_pow, Polynomial.map_add]
    rw [← hmap]
    have hcomp_coeff : ∀ (P : Eis[X]) (a : Eis) (m : ℕ),
        (P.comp (C a * X)).coeff m = a ^ m * P.coeff m := by
      intro P a m
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simp [add_comp, hp, hq, mul_add]
      | monomial k b =>
        simp only [monomial_comp, coeff_C_mul, coeff_monomial, mul_pow, ← C_pow,
          ← mul_assoc, ← C_mul, coeff_X_pow]
        split_ifs with h1 h2
        · subst h1; ring
        · exact absurd h1.symm h2
        · omega
        · ring
    rw [hcomp_coeff, coeff_map, ← T_eq_coeff]
    simp
  have hlhs : ((C (Eis.ω ^ 2) * X + 1 : Eis[X]) ^ n * (X + 1) ^ n).coeff n =
      ∑ k ∈ range (n + 1), (((n.choose k : ℤ) ^ 2 : ℤ) : Eis) * Eis.ω ^ (2 * k) := by
    rw [coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((C (Eis.ω ^ 2) * X + 1 : Eis[X]) ^ n).coeff i * ((X + 1 : Eis[X]) ^ n).coeff j) n]
    apply sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h1 : ((C (Eis.ω ^ 2) * X + 1 : Eis[X]) ^ n).coeff k =
        (n.choose k : Eis) * Eis.ω ^ (2 * k) := by
      rw [add_pow]
      simp only [one_pow, mul_one, finsetSum_coeff, mul_pow, ← C_pow, ← pow_mul]
      have hterm : ∀ b : ℕ, (C (Eis.ω ^ (2 * b)) * X ^ b * (n.choose b : Eis[X])).coeff k =
          if b = k then (n.choose b : Eis) * Eis.ω ^ (2 * b) else 0 := by
        intro b
        rw [← Polynomial.C_eq_natCast, mul_comm (C (Eis.ω ^ (2 * b)) * X ^ b), ← mul_assoc,
          ← C_mul, coeff_C_mul, coeff_X_pow]
        split_ifs with h1 h2
        · ring
        · exact absurd h1.symm h2
        · omega
        · ring
      simp_rw [hterm]
      rw [sum_eq_single k]
      · simp
      · intro b _ hbk; rw [if_neg hbk]
      · intro hk'; exact absurd hk hk'
    have h2 : ((X + 1 : Eis[X]) ^ n).coeff (n - k) = (n.choose k : Eis) := by
      rw [add_pow]
      simp only [one_pow, mul_one, finsetSum_coeff]
      have hterm : ∀ b : ℕ, ((X : Eis[X]) ^ b * (n.choose b : Eis[X])).coeff (n - k) =
          if b = n - k then (n.choose b : Eis) else 0 := by
        intro b
        rw [← Polynomial.C_eq_natCast, coeff_mul_C, coeff_X_pow]
        split_ifs with h1 h2
        · ring
        · exact absurd h1.symm h2
        · omega
        · ring
      simp_rw [hterm]
      rw [sum_eq_single (n - k)]
      · simp [Nat.choose_symm hkn]
      · intro b _ hb; rw [if_neg hb]
      · intro h'; exfalso; apply h'; rw [mem_range]; omega
    rw [h1, h2]
    push_cast
    ring
  have heq_eis : (((-1 : ℤ) ^ n * (T n : ℤ) : ℤ) : Eis) =
      ∑ k ∈ range (n + 1), (((n.choose k : ℤ) ^ 2 : ℤ) : Eis) * Eis.ω ^ (2 * k + 2 * n) := by
    have h0 := hpow.symm.trans hlhs
    have hmul := congr_arg (fun z => Eis.ω ^ (2 * n) * z) h0
    have hl : Eis.ω ^ (2 * n) * ((-Eis.ω) ^ n * ((T n : ℤ) : Eis)) = ((-1 : ℤ) ^ n * (T n : ℤ) : ℤ) := by
      have h3 : Eis.ω ^ (2 * n) * Eis.ω ^ n = 1 := by
        rw [← pow_add, show 2 * n + n = 3 * n by omega, pow_mul, Eis.ω_cube, one_pow]
      calc Eis.ω ^ (2 * n) * ((-Eis.ω) ^ n * ((T n : ℤ) : Eis))
          = (Eis.ω ^ (2 * n) * Eis.ω ^ n) * ((-1 : Eis) ^ n * ((T n : ℤ) : Eis)) := by
              rw [neg_eq_neg_one_mul, mul_pow]; ring
        _ = (-1 : Eis) ^ n * ((T n : ℤ) : Eis) := by rw [h3, one_mul]
        _ = (((-1 : ℤ) ^ n * (T n : ℤ) : ℤ) : Eis) := by push_cast; rfl
    rw [hl] at hmul
    rw [Finset.mul_sum] at hmul
    rw [hmul]
    apply sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  have htr := congr_arg Eis.tr heq_eis
  rw [Eis.tr_intCast, Eis.tr_sum] at htr
  calc 2 * (-1 : ℤ) ^ n * (T n : ℤ)
      = 2 * ((-1 : ℤ) ^ n * (T n : ℤ)) := by ring
    _ = ∑ k ∈ range (n + 1), Eis.tr ((((n.choose k : ℤ) ^ 2 : ℤ) : Eis) * Eis.ω ^ (2 * k + 2 * n)) := htr
    _ = ∑ k ∈ range (n + 1), (n.choose k : ℤ) ^ 2 * c3 (2 * (k : ℤ) - (n : ℤ)) := by
      apply sum_congr rfl
      intro k _
      rw [Eis.tr_intCast_mul, Eis.tr_ω_pow]
      congr 1
      apply c3_mod_three
      refine ⟨n, ?_⟩
      push_cast; ring

/-! ### Section 3: Lemma 2.2 (Bernoulli polynomial congruence mod p) -/

lemma jacobiSym_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    jacobiSym (p : ℤ) 3 = if p % 3 = 1 then 1 else -1 := by
  have hnd : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rw [jacobiSym.mod_left (p : ℤ) 3]
  have hcast : ((p : ℤ) % (3 : ℕ)) = ((p % 3 : ℕ) : ℤ) := by omega
  rw [hcast]
  rcases hmod with h | h
  · rw [h, if_pos rfl]; simp
  · rw [h, if_neg (by omega)]
    norm_num [jacobiSym.at_two]

lemma sum_inv_sq_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p) ^ 2)⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  have hbi : ∑ k ∈ Ico 1 p, ((k : ZMod p) ^ 2)⁻¹ =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (x ^ 2)⁻¹ := by
    apply Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod p))
    · intro k hk
      rw [mem_Ico] at hk
      rw [mem_erase]
      refine ⟨?_, mem_univ _⟩
      intro h0
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      exact absurd (Nat.le_of_dvd hk.1 hdvd) (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [mem_Ico] at hk₁ hk₂
      have h1 : k₁ % p = k₂ % p := by
        have := congr_arg ZMod.val heq
        simpa [ZMod.val_natCast] using this
      rwa [Nat.mod_eq_of_lt hk₁.2, Nat.mod_eq_of_lt hk₂.2] at h1
    · intro x hx
      rw [mem_erase] at hx
      refine ⟨x.val, mem_Ico.mpr ⟨?_, x.val_lt⟩, ZMod.natCast_zmod_val x⟩
      by_contra h
      have hv0 : x.val = 0 := by omega
      exact hx.1 (by rw [← ZMod.natCast_zmod_val x, hv0]; simp)
    · intro k _; rfl
  rw [hbi]
  set S : ZMod p := ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (x ^ 2)⁻¹
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hscale : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (((2 : ZMod p) * x) ^ 2)⁻¹ = S := by
    apply Finset.sum_bij (fun x _ => (2 : ZMod p) * x)
    · intro x hx
      rw [mem_erase] at hx ⊢
      exact ⟨mul_ne_zero h2ne hx.1, mem_univ _⟩
    · intro x₁ _ x₂ _ heq
      exact mul_left_cancel₀ h2ne heq
    · intro y hy
      rw [mem_erase] at hy
      refine ⟨(2 : ZMod p)⁻¹ * y, mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero h2ne) hy.1, mem_univ _⟩, ?_⟩
      rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    · intro x _; rfl
  have hmul : ((2 : ZMod p) ^ 2)⁻¹ * S = S := by
    calc ((2 : ZMod p) ^ 2)⁻¹ * S
        = ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, ((2 : ZMod p) ^ 2)⁻¹ * (x ^ 2)⁻¹ := Finset.mul_sum _ _ _
      _ = ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (((2 : ZMod p) * x) ^ 2)⁻¹ := by
          apply sum_congr rfl; intro x _; rw [mul_pow, mul_inv]
      _ = S := hscale
  have h4 : ((2 : ZMod p) ^ 2) * (((2 : ZMod p) ^ 2)⁻¹ * S) = (2 : ZMod p) ^ 2 * S :=
    congr_arg ((2 : ZMod p) ^ 2 * ·) hmul
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h2ne), one_mul] at h4
  have h3S : (3 : ZMod p) * S = 0 := by
    have h4' : ((2 : ZMod p) ^ 2 - 1) * S = 0 := by linear_combination -h4
    have h23 : (2 : ZMod p) ^ 2 - 1 = (3 : ZMod p) := by norm_num
    rwa [h23] at h4'
  rcases mul_eq_zero.mp h3S with h | h
  · exact absurd h h3ne
  · exact h

lemma bernoulli_isPInt {p : ℕ} (hp : p.Prime) :
    ∀ k < p - 1, PMul p 0 (_root_.bernoulli k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hsum := _root_.sum_bernoulli (k + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at hsum
    have hsol : _root_.bernoulli k =
        ((if k + 1 = 1 then (1 : ℚ) else 0) -
          ∑ i ∈ range k, (((k + 1).choose i : ℕ) : ℚ) * _root_.bernoulli i) /
          (((k + 1 : ℕ) : ℤ) : ℚ) := by
      have hk1 : (((k + 1 : ℕ) : ℤ) : ℚ) ≠ 0 := by positivity
      have hsum' : ∑ i ∈ range k, ((k + 1).choose i : ℚ) * _root_.bernoulli i +
          ((k : ℚ) + 1) * _root_.bernoulli k = if k = 0 then 1 else 0 := by
        simpa [Nat.succ_eq_add_one] using hsum
      field_simp
      push_cast
      linarith
    rw [hsol]
    apply pmul_div_unit_int hp
    · apply pmul_sub hp
      · split_ifs
        · simpa using pmul_nat hp 1
        · exact pmul_zero_val hp 0
      · apply pmul_sum hp
        intro i hi
        have hik : i < k := mem_range.mp hi
        simpa using pmul_mul hp (pmul_nat hp ((k + 1).choose i)) (ih i hik (by omega))
    · intro hdvd
      have hd : p ∣ k + 1 := Int.natCast_dvd_natCast.mp hdvd
      have hle := Nat.le_of_dvd (Nat.succ_pos k) hd
      omega

lemma bernoulli_poly_isPInt {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x : ℚ} (hx : PMul p 0 x) :
    PMul p 0 ((Polynomial.bernoulli (p - 2)).eval x) := by
  rw [Polynomial.bernoulli_def, eval_finsetSum]
  apply pmul_sum hp
  intro k hk
  rw [eval_monomial]
  have hkle : k ≤ p - 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 : PMul p 0 (_root_.bernoulli (p - 2 - k)) := bernoulli_isPInt hp (p - 2 - k) (by omega)
  have h2 : PMul p 0 (((p - 2).choose k : ℕ) : ℚ) := pmul_nat hp _
  have h3 : PMul p 0 (x ^ k) := pmul_pow_zero hp hx k
  simpa using pmul_mul hp (pmul_mul hp h1 h2) h3

lemma bernoulli_poly_eval_toZMod_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) {x y : ℚ}
    (hx : PMul p 0 x) (hy : PMul p 0 y) (heq : toZMod p x = toZMod p y) :
    toZMod p ((Polynomial.bernoulli (p - 2)).eval x) =
      toZMod p ((Polynomial.bernoulli (p - 2)).eval y) := by
  have hp : p.Prime := Fact.out
  rw [Polynomial.bernoulli_def, eval_finsetSum, eval_finsetSum]
  have hterm : ∀ z : ℚ, PMul p 0 z → ∀ k ∈ range (p - 2 + 1),
      PMul p 0 ((monomial k (_root_.bernoulli (p - 2 - k) * ((p - 2).choose k : ℚ))).eval z) := by
    intro z hz k hk
    rw [eval_monomial]
    have hkle : k ≤ p - 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simpa using pmul_mul hp (pmul_mul hp (bernoulli_isPInt hp (p - 2 - k) (by omega)) (pmul_nat hp _))
      (pmul_pow_zero hp hz k)
  rw [toZMod_sum _ _ (hterm x hx), toZMod_sum _ _ (hterm y hy)]
  apply sum_congr rfl
  intro k hk
  have hkle : k ≤ p - 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_monomial]
  have hc : PMul p 0 (_root_.bernoulli (p - 2 - k) * ((p - 2).choose k : ℚ)) := by
    simpa using pmul_mul hp (bernoulli_isPInt hp (p - 2 - k) (by omega)) (pmul_nat hp _)
  rw [toZMod_mul hc (pmul_pow_zero hp hx k), toZMod_mul hc (pmul_pow_zero hp hy k),
    toZMod_pow hx, toZMod_pow hy, heq]

/-- Lemma 2.2 in `ZMod p`:
`∑_{0 < k < p, 3 ∣ k + p} k⁻² = -(1/9) * (p/3) * B_{p-2}(1/3)` in `ZMod p`. -/
lemma lemma_2_2_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ k ∈ (Ico 1 p).filter (fun k => 3 ∣ k + p), ((k : ZMod p) ^ 2)⁻¹) =
      toZMod p (-(1 / 9 : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hnd3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  have h3Z : ¬ (p : ℤ) ∣ 3 := by
    intro h
    have hd : p ∣ 3 := Int.natCast_dvd_natCast.mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h2Z : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have hd : p ∣ 2 := Int.natCast_dvd_natCast.mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  -- Step 1: Partition Ico 1 p into 3 ∣ k, 3 ∣ p - k, and 3 ∣ k + p
  set s0 := (Ico 1 p).filter (fun k => 3 ∣ k)
  set s1 := (Ico 1 p).filter (fun k => 3 ∣ p - k)
  set s2 := (Ico 1 p).filter (fun k => 3 ∣ k + p)
  have hdisj01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_filter]
    intro k hk h0 h1
    rw [mem_Ico] at hk
    have : 3 ∣ p := by omega
    exact hnd3 this
  have hdisj02 : Disjoint s0 s2 := by
    rw [Finset.disjoint_filter]
    intro k hk h0 h2
    have : 3 ∣ p := by omega
    exact hnd3 this
  have hdisj12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]
    intro k hk h1 h2
    rw [mem_Ico] at hk
    have : 3 ∣ 2 * p := by omega
    have : 3 ∣ p := by omega
    exact hnd3 this
  have hunion : s0 ∪ s1 ∪ s2 = Ico 1 p := by
    ext k
    simp only [s0, s1, s2, mem_union, mem_filter, mem_Ico]
    constructor
    · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
    · intro hk
      have hmod : (3 ∣ k) ∨ (3 ∣ p - k) ∨ (3 ∣ k + p) := by
        have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
        have hkmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hpmod with h1 | h2 <;> rcases hkmod with k0 | k1 | k2 <;> omega
      rcases hmod with h | h | h
      · exact Or.inl (Or.inl ⟨hk, h⟩)
      · exact Or.inl (Or.inr ⟨hk, h⟩)
      · exact Or.inr ⟨hk, h⟩
  have hsum_all : (∑ k ∈ s0, ((k : ZMod p) ^ 2)⁻¹) +
      (∑ k ∈ s1, ((k : ZMod p) ^ 2)⁻¹) +
      (∑ k ∈ s2, ((k : ZMod p) ^ 2)⁻¹) = 0 := by
    rw [← Finset.sum_union hdisj01, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
      hunion, sum_inv_sq_zmod hp3]
  -- Step 2: ∑_{s1} k⁻² = ∑_{s0} k⁻² via k ↦ p - k
  have hs1_eq_s0 : ∑ k ∈ s1, ((k : ZMod p) ^ 2)⁻¹ = ∑ k ∈ s0, ((k : ZMod p) ^ 2)⁻¹ := by
    apply Finset.sum_bij (fun k _ => p - k)
    · intro k hk
      simp only [s1, s0, mem_filter, mem_Ico] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [s1, mem_filter, mem_Ico] at hk₁ hk₂
      omega
    · intro j hj
      simp only [s0, s1, mem_filter, mem_Ico] at hj ⊢
      exact ⟨p - j, ⟨⟨by omega, by omega⟩, by rw [Nat.sub_sub_self (by omega)]; exact hj.2⟩, Nat.sub_sub_self (by omega)⟩
    · intro k hk
      simp only [s1, mem_filter, mem_Ico] at hk
      rw [Nat.cast_sub (le_of_lt hk.1.2), ZMod.natCast_self, zero_sub, neg_sq]
  -- Step 3: ∑_{s0} k⁻² = (9 : ZMod p)⁻¹ * ∑_{j ∈ Ico 1 ((p-1)/3 + 1)} j⁻²
  set m : ℕ := (p - 1) / 3 + 1
  have hs0_eq : ∑ k ∈ s0, ((k : ZMod p) ^ 2)⁻¹ =
      ((3 : ZMod p) ^ 2)⁻¹ * ∑ j ∈ Ico 1 m, ((j : ZMod p) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun k _ => k / 3)
    · intro k hk
      simp only [s0, mem_filter, mem_Ico] at hk
      rw [mem_Ico]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [s0, mem_filter, mem_Ico] at hk₁ hk₂
      omega
    · intro j hj
      rw [mem_Ico] at hj
      refine ⟨3 * j, ?_, by omega⟩
      simp only [s0, mem_filter, mem_Ico]
      exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
    · intro k hk
      simp only [s0, mem_filter, mem_Ico] at hk
      rcases hk.2 with ⟨j, rfl⟩
      have hdiv : 3 * j / 3 = j := by omega
      rw [hdiv, Nat.cast_mul, mul_pow, mul_inv]
      simp
  -- Step 4: ∑_{j ∈ Ico 1 m} j⁻² = ∑_{j ∈ range m} j^{p-3} in ZMod p
  have hpow_eq : ∑ j ∈ Ico 1 m, ((j : ZMod p) ^ 2)⁻¹ =
      ∑ j ∈ range m, (j : ZMod p) ^ (p - 3) := by
    have h0 : ∑ j ∈ range m, (j : ZMod p) ^ (p - 3) =
        ∑ j ∈ Ico 1 m, (j : ZMod p) ^ (p - 3) := by
      have hm1 : 1 ≤ m := by omega
      have : range m = insert 0 (Ico 1 m) := by
        ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [this, sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
    rw [h0]
    apply sum_congr rfl
    intro j hj
    rw [mem_Ico] at hj
    have hjp : (j : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h0
      have := Nat.le_of_dvd hj.1 hd
      omega
    have hflt : (j : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hjp
    have hexp : (j : ZMod p) ^ 2 * (j : ZMod p) ^ (p - 3) = 1 := by
      rw [← pow_add, show 2 + (p - 3) = p - 1 by omega, hflt]
    exact (eq_inv_of_mul_eq_one_right hexp).symm
  -- Step 5: Faulhaber's formula for ∑_{j ∈ range m} j^{p-3}
  have hfaul : ((p - 2 : ℕ) : ℚ) * (∑ j ∈ range m, (j : ℚ) ^ (p - 3)) =
      (Polynomial.bernoulli (p - 2)).eval (m : ℚ) := by
    have hf := Polynomial.sum_range_pow_eq_bernoulli_sub m (p - 3)
    have hp2 : (p - 3).succ = p - 2 := by omega
    rw [hp2] at hf
    have hodd : Odd (p - 2) := by
      rcases hp_odd with ⟨k, rfl⟩
      exact ⟨k - 1, by omega⟩
    have hb0 : _root_.bernoulli (p - 2) = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
    rw [hb0, sub_zero] at hf
    have hcast : ((p - 3 : ℕ) : ℚ) + 1 = ((p - 2 : ℕ) : ℚ) := by
      have : (p - 3) + 1 = p - 2 := by omega
      exact_mod_cast this
    rwa [hcast] at hf
  have hsum_zmod : (-2 : ZMod p) * (∑ j ∈ range m, (j : ZMod p) ^ (p - 3)) =
      toZMod p ((Polynomial.bernoulli (p - 2)).eval (m : ℚ)) := by
    have h1 := congr_arg (toZMod p) hfaul
    have hpm_sum : PMul p 0 (∑ j ∈ range m, (j : ℚ) ^ (p - 3)) :=
      pmul_sum hp _ _ fun j _ => pmul_pow_zero hp (pmul_nat hp j) _
    rw [toZMod_mul (pmul_nat hp (p - 2)) hpm_sum, toZMod_nat,
      toZMod_sum _ _ fun j _ => pmul_pow_zero hp (pmul_nat hp j) _] at h1
    have hp2m : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      norm_num
    rw [hp2m] at h1
    convert h1 using 2
    apply sum_congr rfl
    intro j _
    rw [toZMod_pow (pmul_nat hp j), toZMod_nat]
  -- Step 6: Compare B_{p-2}(m) with (p/3) * B_{p-2}(1/3) in ZMod p
  have h13_pmul : PMul p 0 (1 / 3 : ℚ) := by
    simpa using pmul_div_unit_int hp (pmul_nat hp 1) h3Z
  have h23_pmul : PMul p 0 (2 / 3 : ℚ) := by
    simpa using pmul_div_unit_int hp (pmul_nat hp 2) h3Z
  have hB_eq : toZMod p ((Polynomial.bernoulli (p - 2)).eval (m : ℚ)) =
      - (jacobiSym (p : ℤ) 3 : ZMod p) * toZMod p ((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) := by
    rw [jacobiSym_three hp hp3]
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · rw [if_pos h1]
      have hm_eq : (m : ℚ) - (2 / 3 : ℚ) = (p : ℚ) * (1 : ℚ) / 3 := by
        have hm3 : 3 * m = p + 2 := by omega
        have hm3q : (3 : ℚ) * m = p + 2 := by exact_mod_cast hm3
        linarith
      have htz : toZMod p (m : ℚ) = toZMod p (2 / 3 : ℚ) := by
        have hpm1 : PMul p 1 ((m : ℚ) - (2 / 3 : ℚ)) := ⟨1, 3, h3Z, by simpa using hm_eq⟩
        have h0 := (pmul_one_iff_toZMod_eq_zero (pmul_sub hp (pmul_nat hp m) h23_pmul)).mp hpm1
        rw [toZMod_sub (pmul_nat hp m) h23_pmul] at h0
        exact sub_eq_zero.mp h0
      rw [bernoulli_poly_eval_toZMod_eq hp3 (pmul_nat hp m) h23_pmul htz]
      have hrefl : (Polynomial.bernoulli (p - 2)).eval (2 / 3 : ℚ) =
          -((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) := by
        have h := Polynomial.bernoulli_eval_one_sub (p - 2) (1 / 3 : ℚ)
        have hodd : Odd (p - 2) := by
          rcases hp_odd with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
        rw [hodd.neg_one_pow] at h
        norm_num at h
        linarith
      rw [hrefl, toZMod_neg (bernoulli_poly_isPInt hp hp3 h13_pmul)]
      simp
    · rw [if_neg (by omega)]
      have hm_eq : (m : ℚ) - (1 / 3 : ℚ) = (p : ℚ) * (1 : ℚ) / 3 := by
        have hm3 : 3 * m = p + 1 := by omega
        have hm3q : (3 : ℚ) * m = p + 1 := by exact_mod_cast hm3
        linarith
      have htz : toZMod p (m : ℚ) = toZMod p (1 / 3 : ℚ) := by
        have hpm1 : PMul p 1 ((m : ℚ) - (1 / 3 : ℚ)) := ⟨1, 3, h3Z, by simpa using hm_eq⟩
        have h0 := (pmul_one_iff_toZMod_eq_zero (pmul_sub hp (pmul_nat hp m) h13_pmul)).mp hpm1
        rw [toZMod_sub (pmul_nat hp m) h13_pmul] at h0
        exact sub_eq_zero.mp h0
      rw [bernoulli_poly_eval_toZMod_eq hp3 (pmul_nat hp m) h13_pmul htz]
      simp
  -- Step 7: Combine everything!
  have hs2_eq : ∑ k ∈ s2, ((k : ZMod p) ^ 2)⁻¹ =
      -(2 : ZMod p) * ((3 : ZMod p) ^ 2)⁻¹ * (∑ j ∈ range m, (j : ZMod p) ^ (p - 3)) := by
    rw [hs1_eq_s0] at hsum_all
    rw [← hpow_eq]
    have h0 : ∑ k ∈ s2, ((k : ZMod p) ^ 2)⁻¹ = -2 * ∑ k ∈ s0, ((k : ZMod p) ^ 2)⁻¹ := by
      linear_combination hsum_all
    rw [h0, hs0_eq]
    ring
  rw [hs2_eq]
  have h19_pmul : PMul p 0 (-(1 / 9 : ℚ)) := by
    have h9Z : ¬ (p : ℤ) ∣ 9 := by
      intro h
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp (show (p : ℤ) ∣ 3 * 3 by simpa using h) with h1 | h2
      · exact h3Z h1
      · exact h3Z h2
    exact ⟨-1, 9, h9Z, by norm_num⟩
  have hB_pmul : PMul p 0 ((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) :=
    bernoulli_poly_isPInt hp hp3 h13_pmul
  rw [toZMod_mul (pmul_mul hp h19_pmul (pmul_int hp _)) hB_pmul,
    toZMod_mul h19_pmul (pmul_int hp _), toZMod_int]
  have h19_zmod : toZMod p (-(1 / 9 : ℚ)) = -((3 : ZMod p) ^ 2)⁻¹ := by
    have h9Z : ¬ (p : ℤ) ∣ 9 := by
      intro h
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp (show (p : ℤ) ∣ 3 * 3 by simpa using h) with h1 | h2
      · exact h3Z h1
      · exact h3Z h2
    rw [toZMod_eq_of_frac h9Z (u := -1) (by norm_num)]
    have : ((9 : ℤ) : ZMod p) = (3 : ZMod p) ^ 2 := by norm_num
    rw [this]; push_cast; ring
  rw [h19_zmod]
  calc -(2 : ZMod p) * ((3 : ZMod p) ^ 2)⁻¹ * ∑ j ∈ range m, (j : ZMod p) ^ (p - 3)
      = ((3 : ZMod p) ^ 2)⁻¹ * ((-2 : ZMod p) * ∑ j ∈ range m, (j : ZMod p) ^ (p - 3)) := by ring
    _ = ((3 : ZMod p) ^ 2)⁻¹ * (-(jacobiSym (p : ℤ) 3 : ZMod p) *
          toZMod p ((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ))) := by rw [hsum_zmod, hB_eq]
    _ = -((3 : ZMod p) ^ 2)⁻¹ * (jacobiSym (p : ℤ) 3 : ZMod p) *
          toZMod p ((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) := by ring


/-! ### Section 4: Non-multiples of `p` sum (Equations 2.4 and 2.5) -/

lemma choose_eq_mul_prod (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (Nat.choose N k : ℚ) = ((N : ℚ) / (k : ℚ)) * ∏ j ∈ Ico 1 k, (((N : ℚ) - j) / j) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hrec : (Nat.choose N (m + 1) : ℚ) * (m + 1 : ℚ) =
          (Nat.choose N m : ℚ) * ((N : ℚ) - m) := by
        have hnat := Nat.choose_succ_right_eq N m
        have hq : (Nat.choose N (m + 1) : ℚ) * (m + 1 : ℚ) =
            (Nat.choose N m : ℚ) * ((N - m : ℕ) : ℚ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega)] at hq
        exact hq
      have hm10 : (m + 1 : ℚ) ≠ 0 := by positivity
      have hm0 : (m : ℚ) ≠ 0 := by positivity
      rw [Finset.prod_Ico_succ_top hm1]
      have ih' := ih hm1 (by omega)
      calc (Nat.choose N (m + 1) : ℚ)
          = (Nat.choose N m : ℚ) * ((N : ℚ) - m) / (m + 1 : ℚ) := by
              rw [eq_div_iff hm10]; exact hrec
        _ = (((N : ℚ) / (m : ℚ)) * ∏ j ∈ Ico 1 m, (((N : ℚ) - j) / j)) *
              ((N : ℚ) - m) / (m + 1 : ℚ) := by rw [ih']
        _ = ((N : ℚ) / ((m + 1 : ℕ) : ℚ)) *
              ((∏ j ∈ Ico 1 m, (((N : ℚ) - j) / j)) * (((N : ℚ) - m) / m)) := by
              push_cast; field_simp

lemma choose_pred_eq_prod (n q : ℕ) (hn : 1 ≤ n) (hq : q ≤ n - 1) :
    (Nat.choose (n - 1) q : ℚ) = ∏ i ∈ Ico 1 (q + 1), (((n : ℚ) - i) / i) := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega)]
    have hrec : (Nat.choose (n - 1) (m + 1) : ℚ) * (m + 1 : ℚ) =
        (Nat.choose (n - 1) m : ℚ) * ((n : ℚ) - (m + 1 : ℕ)) := by
      have hnat := Nat.choose_succ_right_eq (n - 1) m
      have hq' : (Nat.choose (n - 1) (m + 1) : ℚ) * (m + 1 : ℚ) =
          (Nat.choose (n - 1) m : ℚ) * (((n - 1) - m : ℕ) : ℚ) := by exact_mod_cast hnat
      have hsub : (((n - 1) - m : ℕ) : ℚ) = (n : ℚ) - (m + 1 : ℕ) := by
        have : (n - 1) - m = n - (m + 1) := by omega
        rw [this, Nat.cast_sub (by omega)]
      rwa [hsub] at hq'
    have hm10 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [← ih (by omega)]
    field_simp
    push_cast at hrec ⊢
    linarith

lemma pmul_prod_neg_one {ι : Type*} {p e : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ j ∈ s, PMul p e (f j - (-1))) :
    PMul p e ((∏ j ∈ s, f j) - (-1 : ℚ) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pmul_zero_val hp]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hfa : PMul p e (f a - (-1)) := hf a (mem_insert_self a s)
    have hfs : PMul p e ((∏ j ∈ s, f j) - (-1 : ℚ) ^ s.card) :=
      ih fun j hj => hf j (mem_insert_of_mem hj)
    have hfa0 : PMul p 0 (f a) :=
      pmul_of_congr_right hp hfa (pmul_int hp (-1))
    have hneg0 : PMul p 0 ((-1 : ℚ) ^ s.card) :=
      pmul_pow_zero hp (pmul_int hp (-1)) s.card
    have hsplit : f a * (∏ j ∈ s, f j) - (-1 : ℚ) * (-1 : ℚ) ^ s.card =
        f a * ((∏ j ∈ s, f j) - (-1 : ℚ) ^ s.card) + (f a - (-1 : ℚ)) * (-1 : ℚ) ^ s.card := by ring
    rw [hsplit]
    exact pmul_add hp
      (by simpa [zero_add] using pmul_mul hp hfa0 hfs)
      (by simpa [add_zero] using pmul_mul hp hfa hneg0)

lemma choose_pn_k_sq_congr {p n k : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k < p * n) (hnd : ¬ p ∣ k) :
    PMul p (3 + 2 * padicValNat p n)
      ((Nat.choose (p * n) k : ℚ) ^ 2 -
        ((p * n : ℚ) ^ 2 * ((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2))) := by
  set v := padicValNat p n
  have hdv : p ^ v ∣ n := pow_padicValNat_dvd
  have hdpn : p ^ (1 + v) ∣ p * n := by
    rw [pow_add, pow_one]; exact Nat.mul_dvd_mul_left p hdv
  have hpn_pmul : PMul p (1 + v) ((p * n : ℚ)) := by
    have := pmul_of_dvd_nat hp hdpn
    simpa [Nat.cast_mul] using this
  have hndZ : ¬ (p : ℤ) ∣ (k : ℤ) := fun h => hnd (Int.natCast_dvd_natCast.mp h)
  -- Split Ico 1 k into p ∣ j and ¬ p ∣ j
  rw [choose_eq_mul_prod (p * n) k hk1 (le_of_lt hkn)]
  have hsplit : ∏ j ∈ Ico 1 k, ((((p * n : ℕ) : ℚ) - j) / j) =
      (∏ j ∈ (Ico 1 k).filter (fun j => p ∣ j), ((((p * n : ℕ) : ℚ) - j) / j)) *
      (∏ j ∈ (Ico 1 k).filter (fun j => ¬ p ∣ j), ((((p * n : ℕ) : ℚ) - j) / j)) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  have hdiv_prod : ∏ j ∈ (Ico 1 k).filter (fun j => p ∣ j), ((((p * n : ℕ) : ℚ) - j) / j) =
      (Nat.choose (n - 1) (k / p) : ℚ) := by
    have hqle : k / p ≤ n - 1 := by
      have : k / p < n := Nat.div_lt_of_lt_mul hkn
      omega
    rw [choose_pred_eq_prod n (k / p) hn hqle]
    apply Finset.prod_bij (fun j _ => j / p)
    · intro j hj
      simp only [mem_filter, mem_Ico] at hj
      rw [mem_Ico]
      rcases hj.2 with ⟨i, rfl⟩
      have hp0 : 0 < p := hp.pos
      have hi1 : 1 ≤ i := by nlinarith
      have hi2 : i ≤ k / p := by
        rw [Nat.le_div_iff_mul_le hp0]; linarith [hj.1.2, mul_comm i p]
      rw [Nat.mul_div_cancel_left i hp0]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [mem_filter] at hj₁ hj₂
      rcases hj₁.2 with ⟨i₁, rfl⟩
      rcases hj₂.2 with ⟨i₂, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at heq
      rw [heq]
    · intro i hi
      rw [mem_Ico] at hi
      refine ⟨p * i, ?_, Nat.mul_div_cancel_left i hp.pos⟩
      simp only [mem_filter, mem_Ico]
      have hpi_le : p * i ≤ k := by
        have := Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp hi.2)
        exact le_trans this (Nat.mul_div_le k p)
      have hpi_lt : p * i < k := by
        rcases lt_or_eq_of_le hpi_le with h | h
        · exact h
        · exfalso; exact hnd ⟨i, h.symm⟩
      exact ⟨⟨by nlinarith [hp.pos], hpi_lt⟩, ⟨i, rfl⟩⟩
    · intro j hj
      simp only [mem_filter, mem_Ico] at hj
      rcases hj.2 with ⟨i, rfl⟩
      rw [Nat.mul_div_cancel_left i hp.pos]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      push_cast
      field_simp
  set P := ∏ j ∈ (Ico 1 k).filter (fun j => ¬ p ∣ j), ((((p * n : ℕ) : ℚ) - j) / j)
  set δ := ((Ico 1 k).filter (fun j => ¬ p ∣ j)).card
  have hP_congr : PMul p (1 + v) (P - (-1 : ℚ) ^ δ) := by
    apply pmul_prod_neg_one hp
    intro j hj
    simp only [mem_filter, mem_Ico] at hj
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : ((((p * n : ℕ) : ℚ) - j) / j) - (-1 : ℚ) = (p * n : ℚ) / (j : ℚ) := by
      push_cast; field_simp; ring
    rw [heq]
    have hjZ : ¬ (p : ℤ) ∣ (j : ℤ) := fun h => hj.2 (Int.natCast_dvd_natCast.mp h)
    exact pmul_div_unit_int hp hpn_pmul hjZ
  have hP0 : PMul p 0 P := pmul_of_congr_right hp hP_congr (pmul_pow_zero hp (pmul_int hp (-1)) δ)
  set C := ((p * n : ℚ) / (k : ℚ)) * (Nat.choose (n - 1) (k / p) : ℚ)
  have hC_pmul : PMul p (1 + v) C := by
    have h1 := pmul_div_unit_int hp hpn_pmul hndZ
    simpa [C, add_zero] using pmul_mul hp h1 (pmul_nat hp (Nat.choose (n - 1) (k / p)))
  rw [hsplit, hdiv_prod]
  have hlhs_eq : (((p * n : ℕ) : ℚ) / (k : ℚ)) * ((Nat.choose (n - 1) (k / p) : ℚ) * P) = C * P := by
    simp only [C, Nat.cast_mul]; ring
  rw [hlhs_eq]
  have hsq_eq : (C * P) ^ 2 - (p * n : ℚ) ^ 2 * ((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2) =
      C ^ 2 * (P - (-1 : ℚ) ^ δ) * (P + (-1 : ℚ) ^ δ) := by
    have h1 : ((-1 : ℚ) ^ δ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hC2 : C ^ 2 = (p * n : ℚ) ^ 2 * ((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2) := by
      simp only [C]; ring
    rw [← hC2]
    linear_combination C ^ 2 * h1
  rw [hsq_eq]
  have hC2_pmul : PMul p (2 + 2 * v) (C ^ 2) := by
    rw [sq]
    have := pmul_mul hp hC_pmul hC_pmul
    simpa [show (1 + v) + (1 + v) = 2 + 2 * v by omega] using this
  have h1 := pmul_mul hp hC2_pmul hP_congr
  have h2 := pmul_mul hp h1 (pmul_add hp hP0 (pmul_pow_zero hp (pmul_int hp (-1)) δ))
  exact pmul_mono (by omega) h2

/-- Exact Eisenstein-shifted identity in `ℤ`:
`∑_{q=0}^n C(n,q)^2 * c3(p*(2q - n) + m) = (-1)^n * T_n * c3(m)` for `3 ∤ p`. -/
lemma c3_shift {p : ℕ} (hp3 : ¬ 3 ∣ p) (n : ℕ) (m : ℤ) :
    ∑ q ∈ range (n + 1), (n.choose q : ℤ) ^ 2 * c3 ((p : ℤ) * (2 * (q : ℤ) - (n : ℤ)) + m) =
      (-1 : ℤ) ^ n * (T n : ℤ) * c3 m := by
  -- First establish the Eis identity with ω and with ω^2
  have heq_ω : ∀ ζ : Eis, ζ ^ 2 + ζ + 1 = 0 → ζ ^ 3 = 1 →
      (((-1 : ℤ) ^ n * (T n : ℤ) : ℤ) : Eis) =
        ∑ q ∈ range (n + 1), (((n.choose q : ℤ) ^ 2 : ℤ) : Eis) * ζ ^ (2 * q + 2 * n) := by
    intro ζ hζ2 hζ3
    have hpoly : (C (ζ ^ 2) * X + 1 : Eis[X]) * (X + 1) =
        (X ^ 2 + X + 1 : Eis[X]).comp (C (-ζ) * X) := by
      have hζ : ζ ^ 2 + 1 = -ζ := by linear_combination hζ2
      simp only [add_comp, pow_comp, X_comp, one_comp, mul_pow, ← C_pow]
      calc (C (ζ ^ 2) * X + 1) * (X + 1)
          = C (ζ ^ 2) * X ^ 2 + C (ζ ^ 2 + 1) * X + 1 := by simp only [map_add, map_one]; ring
        _ = C (ζ ^ 2) * X ^ 2 + C (-ζ) * X + 1 := by rw [hζ]
        _ = C ((-ζ) ^ 2) * X ^ 2 + C (-ζ) * X + 1 := by simp
    have hpow : ((C (ζ ^ 2) * X + 1 : Eis[X]) ^ n * (X + 1) ^ n).coeff n =
        ((-ζ) ^ n) * ((T n : ℤ) : Eis) := by
      rw [← mul_pow, hpoly, ← pow_comp]
      have hmap : ((X ^ 2 + X + 1 : ℤ[X]) ^ n).map (Int.castRingHom Eis) =
          (X ^ 2 + X + 1 : Eis[X]) ^ n := by
        simp [Polynomial.map_pow, Polynomial.map_add]
      rw [← hmap]
      have hcomp_coeff : ∀ (P : Eis[X]) (a : Eis) (k : ℕ),
          (P.comp (C a * X)).coeff k = a ^ k * P.coeff k := by
        intro P a k
        induction P using Polynomial.induction_on' with
        | add f g hf hg => simp [add_comp, hf, hg, mul_add]
        | monomial j b =>
          simp only [monomial_comp, coeff_C_mul, coeff_monomial, mul_pow, ← C_pow,
            ← mul_assoc, ← C_mul, coeff_X_pow]
          split_ifs with h1 h2
          · subst h1; ring
          · exact absurd h1.symm h2
          · omega
          · ring
      rw [hcomp_coeff, coeff_map, ← T_eq_coeff]
      simp
    have hlhs : ((C (ζ ^ 2) * X + 1 : Eis[X]) ^ n * (X + 1) ^ n).coeff n =
        ∑ q ∈ range (n + 1), (((n.choose q : ℤ) ^ 2 : ℤ) : Eis) * ζ ^ (2 * q) := by
      rw [coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => ((C (ζ ^ 2) * X + 1 : Eis[X]) ^ n).coeff i * ((X + 1 : Eis[X]) ^ n).coeff j) n]
      apply sum_congr rfl
      intro q hq
      have hqn : q ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hq)
      have h1 : ((C (ζ ^ 2) * X + 1 : Eis[X]) ^ n).coeff q = (n.choose q : Eis) * ζ ^ (2 * q) := by
        rw [add_pow]
        simp only [one_pow, mul_one, finsetSum_coeff, mul_pow, ← C_pow, ← pow_mul]
        have hterm : ∀ b : ℕ, (C (ζ ^ (2 * b)) * X ^ b * (n.choose b : Eis[X])).coeff q =
            if b = q then (n.choose b : Eis) * ζ ^ (2 * b) else 0 := by
          intro b
          rw [← Polynomial.C_eq_natCast, mul_comm (C (ζ ^ (2 * b)) * X ^ b), ← mul_assoc,
            ← C_mul, coeff_C_mul, coeff_X_pow]
          split_ifs with h1 h2
          · ring
          · exact absurd h1.symm h2
          · omega
          · ring
        simp_rw [hterm]
        rw [sum_eq_single q]
        · simp
        · intro b _ hbq; rw [if_neg hbq]
        · intro hq'; exact absurd hq hq'
      have h2 : ((X + 1 : Eis[X]) ^ n).coeff (n - q) = (n.choose q : Eis) := by
        rw [add_pow]
        simp only [one_pow, mul_one, finsetSum_coeff]
        have hterm : ∀ b : ℕ, ((X : Eis[X]) ^ b * (n.choose b : Eis[X])).coeff (n - q) =
            if b = n - q then (n.choose b : Eis) else 0 := by
          intro b
          rw [← Polynomial.C_eq_natCast, coeff_mul_C, coeff_X_pow]
          split_ifs with h1 h2
          · ring
          · exact absurd h1.symm h2
          · omega
          · ring
        simp_rw [hterm]
        rw [sum_eq_single (n - q)]
        · simp [Nat.choose_symm hqn]
        · intro b _ hb; rw [if_neg hb]
        · intro h'; exfalso; apply h'; rw [mem_range]; omega
      rw [h1, h2]; push_cast; ring
    have h0 := hpow.symm.trans hlhs
    have hmul := congr_arg (fun z => ζ ^ (2 * n) * z) h0
    have hl : ζ ^ (2 * n) * ((-ζ) ^ n * ((T n : ℤ) : Eis)) = (((-1 : ℤ) ^ n * (T n : ℤ) : ℤ) : Eis) := by
      have h3 : ζ ^ (2 * n) * ζ ^ n = 1 := by
        rw [← pow_add, show 2 * n + n = 3 * n by omega, pow_mul, hζ3, one_pow]
      calc ζ ^ (2 * n) * ((-ζ) ^ n * ((T n : ℤ) : Eis))
          = (ζ ^ (2 * n) * ζ ^ n) * ((-1 : Eis) ^ n * ((T n : ℤ) : Eis)) := by
              rw [neg_eq_neg_one_mul, mul_pow]; ring
        _ = (-1 : Eis) ^ n * ((T n : ℤ) : Eis) := by rw [h3, one_mul]
        _ = (((-1 : ℤ) ^ n * (T n : ℤ) : ℤ) : Eis) := by push_cast; rfl
    rw [hl, Finset.mul_sum] at hmul
    rw [hmul]
    apply sum_congr rfl
    intro q _; rw [pow_add]; ring
  -- Apply to ζ = Eis.ω ^ p
  have hζ2 : (Eis.ω ^ p) ^ 2 + Eis.ω ^ p + 1 = 0 := by
    rw [Eis.ω_pow_mod_three]
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h | h
    · rw [h, pow_one]; exact Eis.ω_sq_add_ω_add_one
    · rw [h]
      have h4 : (Eis.ω ^ 2) ^ 2 = Eis.ω := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, Eis.ω_cube, one_mul, pow_one]
      rw [h4]
      linear_combination Eis.ω_sq_add_ω_add_one
  have hζ3 : (Eis.ω ^ p) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, Eis.ω_cube, one_pow]
  have hid := heq_ω (Eis.ω ^ p) hζ2 hζ3
  -- Multiply by Eis.ω ^ r where r = (m % 3).toNat ∈ {0, 1, 2}
  set r : ℕ := (m % 3).toNat
  have hr_eq : (r : ℤ) = m % 3 := Int.toNat_of_nonneg (Int.emod_nonneg m (by decide))
  have hmul := congr_arg (fun z => z * Eis.ω ^ r) hid
  rw [Finset.sum_mul] at hmul
  have htr := congr_arg Eis.tr hmul
  rw [Eis.tr_intCast_mul, Eis.tr_ω_pow, Eis.tr_sum] at htr
  have hm3 : (3 : ℤ) ∣ (r : ℤ) - m := by
    rw [hr_eq]
    exact ⟨-(m / 3), by linarith [Int.mul_ediv_add_emod m 3]⟩
  have hcr : c3 (r : ℤ) = c3 m := c3_mod_three hm3
  rw [hcr] at htr
  rw [htr]
  apply sum_congr rfl
  intro q _
  rw [mul_assoc, Eis.tr_intCast_mul, ← pow_mul, ← pow_add, Eis.tr_ω_pow]
  congr 1
  apply c3_mod_three
  rcases hm3 with ⟨t, ht⟩
  refine ⟨-(p : ℤ) * (n : ℤ) - t, ?_⟩
  push_cast
  linarith


/-- Equation (2.5): The non-multiples-of-`p` sum modulo `p^{3 + 2 * v_p(n)}`. -/
lemma sum_not_dvd_congr {p n : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hn : 1 ≤ n) :
    PMul p (3 + 2 * padicValNat p n)
      ((∑ k ∈ (range (p * n + 1)).filter (fun k => ¬ p ∣ k),
          (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)) -
        (2 * (-1 : ℚ) ^ n * (T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
          ((p : ℚ) * n) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ))) := by
  have hp : p.Prime := Fact.out
  have hnd3 : ¬ 3 ∣ p := by
    intro h; rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  set v := padicValNat p n
  set S_nd := (range (p * n + 1)).filter (fun k => ¬ p ∣ k)
  -- Step 1: Replace C(pn, k)^2 by (pn)^2 * C(n-1, k/p)^2 / k^2
  set approx : ℚ := ∑ k ∈ S_nd,
    ((p * n : ℚ) ^ 2 * ((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2)) *
      (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)
  have hstep1 : PMul p (3 + 2 * v)
      ((∑ k ∈ S_nd, (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)) - approx) := by
    rw [← Finset.sum_sub_distrib]
    apply pmul_sum hp
    intro k hk
    simp only [S_nd, mem_filter, mem_range] at hk
    have hk1 : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      exact hk.2 (by simp [hk0])
    have hkn : k < p * n := by
      by_contra h
      have hkeq : k = p * n := by omega
      exact hk.2 ⟨n, hkeq⟩
    rw [← sub_mul]
    have h1 := choose_pn_k_sq_congr hp hn hk1 hkn hk.2
    simpa [add_zero] using pmul_mul hp h1 (pmul_int hp _)
  -- Step 2: Factor out (p * n)^2 from approx and compare the inner sum in ZMod p
  set inner : ℚ := ∑ k ∈ S_nd,
    ((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2) * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)
  have happrox_eq : approx = ((p : ℚ) * n) ^ 2 * inner := by
    simp only [approx, inner, Finset.mul_sum]
    apply sum_congr rfl; intro k _; ring
  have hinner_pmul : PMul p 0 inner := by
    apply pmul_sum hp
    intro k hk
    simp only [S_nd, mem_filter] at hk
    have hkZ : ¬ (p : ℤ) ∣ (k : ℤ) := fun h => hk.2 (Int.natCast_dvd_natCast.mp h)
    have hk2Z : ¬ (p : ℤ) ∣ ((k : ℤ) ^ 2) := by
      intro h
      rw [sq] at h
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
      · exact hkZ h1
      · exact hkZ h2
    have h1 : PMul p 0 ((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2) := by
      simpa using pmul_div_unit_int hp (pmul_pow_zero hp (pmul_nat hp _) 2) hk2Z
    simpa using pmul_mul hp h1 (pmul_int hp _)
  -- Compute toZMod p inner
  have hinner_zmod : toZMod p inner =
      toZMod p (2 * (-1 : ℚ) ^ n * (T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) := by
    have hterm_pmul : ∀ k ∈ S_nd,
        PMul p 0 (((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2) *
          (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)) := by
      intro k hk
      simp only [S_nd, mem_filter] at hk
      have hkZ : ¬ (p : ℤ) ∣ (k : ℤ) := fun h => hk.2 (Int.natCast_dvd_natCast.mp h)
      have hk2Z : ¬ (p : ℤ) ∣ ((k : ℤ) ^ 2) := by
        intro h; rw [sq] at h
        rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
        · exact hkZ h1
        · exact hkZ h2
      have h1 : PMul p 0 ((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2) := by
        simpa using pmul_div_unit_int hp (pmul_pow_zero hp (pmul_nat hp _) 2) hk2Z
      simpa using pmul_mul hp h1 (pmul_int hp _)
    rw [toZMod_sum S_nd _ hterm_pmul]
    have hterm_zmod : ∀ k ∈ S_nd,
        toZMod p (((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2) *
          (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)) =
          ((Nat.choose (n - 1) (k / p) : ZMod p) ^ 2) * ((k : ZMod p) ^ 2)⁻¹ *
            (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ZMod p) := by
      intro k hk
      simp only [S_nd, mem_filter] at hk
      have hkZ : ¬ (p : ℤ) ∣ (k : ℤ) := fun h => hk.2 (Int.natCast_dvd_natCast.mp h)
      have hk2Z : ¬ (p : ℤ) ∣ ((k : ℤ) ^ 2) := by
        intro h; rw [sq] at h
        rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
        · exact hkZ h1
        · exact hkZ h2
      have h1 : PMul p 0 ((Nat.choose (n - 1) (k / p) : ℚ) ^ 2 / (k : ℚ) ^ 2) := by
        simpa using pmul_div_unit_int hp (pmul_pow_zero hp (pmul_nat hp _) 2) hk2Z
      rw [toZMod_mul h1 (pmul_int hp _), toZMod_int]
      rw [toZMod_eq_of_frac hk2Z (u := ((Nat.choose (n - 1) (k / p) : ℤ) ^ 2)) (by push_cast; rfl)]
      push_cast; rfl
    rw [sum_congr rfl hterm_zmod]
    -- Reindex k = p * q + j for q ∈ range n, j ∈ Ico 1 p
    have hreindex : ∑ k ∈ S_nd,
        ((Nat.choose (n - 1) (k / p) : ZMod p) ^ 2) * ((k : ZMod p) ^ 2)⁻¹ *
          (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ZMod p) =
        ∑ q ∈ range n, ∑ j ∈ Ico 1 p,
          ((Nat.choose (n - 1) q : ZMod p) ^ 2) * ((j : ZMod p) ^ 2)⁻¹ *
            (c3 ((p : ℤ) * (2 * (q : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - (p : ℤ))) : ZMod p) := by
      rw [← Finset.sum_product']
      apply Finset.sum_bij (fun k _ => (k / p, k % p))
      · intro k hk
        simp only [S_nd, mem_filter, mem_range] at hk
        rw [mem_product, mem_range, mem_Ico]
        have hklt : k < p * n := by
          by_contra h; exact hk.2 ⟨n, by omega⟩
        have hrem : 0 < k % p := Nat.pos_of_ne_zero (fun h => hk.2 (Nat.dvd_of_mod_eq_zero h))
        exact ⟨Nat.div_lt_of_lt_mul hklt, ⟨hrem, Nat.mod_lt k hp.pos⟩⟩
      · intro k₁ _ k₂ _ heq
        have h1 : k₁ / p = k₂ / p := congr_arg Prod.fst heq
        have h2 : k₁ % p = k₂ % p := congr_arg Prod.snd heq
        rw [← Nat.div_add_mod k₁ p, ← Nat.div_add_mod k₂ p, h1, h2]
      · intro qj hqj
        rw [mem_product, mem_range, mem_Ico] at hqj
        refine ⟨p * qj.1 + qj.2, ?_, ?_⟩
        · simp only [S_nd, mem_filter, mem_range]
          refine ⟨by nlinarith, ?_⟩
          intro hdvd
          have hmod : (p * qj.1 + qj.2) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqj.2.2] at hmod
          omega
        · ext
          · dsimp; rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hqj.2.2, add_zero]
          · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqj.2.2]
      · intro k _
        have hdivmod : p * (k / p) + k % p = k := Nat.div_add_mod k p
        have hkz : (k : ZMod p) = ((k % p : ℕ) : ZMod p) := by
          conv_lhs => rw [← hdivmod]
          simp
        rw [hkz]
        congr 2
        have h1 : (p : ℤ) * (2 * ((k / p : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) +
            (2 * ((k % p : ℕ) : ℤ) - (p : ℤ)) = 2 * (k : ℤ) - (p * n : ℤ) := by
          have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          have hdm : (p : ℤ) * ((k / p : ℕ) : ℤ) + ((k % p : ℕ) : ℤ) = (k : ℤ) := by
            exact_mod_cast hdivmod
          rw [hn1]; linarith
        rw [h1]
    rw [hreindex, Finset.sum_comm]
    -- Apply c3_shift for each j ∈ Ico 1 p
    have hinner_j : ∀ j ∈ Ico 1 p,
        ∑ q ∈ range n,
          ((Nat.choose (n - 1) q : ZMod p) ^ 2) * ((j : ZMod p) ^ 2)⁻¹ *
            (c3 ((p : ℤ) * (2 * (q : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - (p : ℤ))) : ZMod p) =
          ((-1 : ZMod p) ^ (n - 1) * (T (n - 1) : ZMod p)) *
            (((j : ZMod p) ^ 2)⁻¹ * (c3 (2 * (j : ℤ) - (p : ℤ)) : ZMod p)) := by
      intro j _
      have hsh := c3_shift hnd3 (n - 1) (2 * (j : ℤ) - (p : ℤ))
      have hn_eq : n - 1 + 1 = n := by omega
      rw [hn_eq] at hsh
      have hshM : (∑ q ∈ range n, ((Nat.choose (n - 1) q : ZMod p) ^ 2) *
            (c3 ((p : ℤ) * (2 * (q : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - (p : ℤ))) : ZMod p)) =
          (-1 : ZMod p) ^ (n - 1) * (T (n - 1) : ZMod p) * (c3 (2 * (j : ℤ) - (p : ℤ)) : ZMod p) := by
        have := congr_arg (Int.cast : ℤ → ZMod p) hsh
        simpa [Int.cast_sum] using this
      calc ∑ q ∈ range n,
            ((Nat.choose (n - 1) q : ZMod p) ^ 2) * ((j : ZMod p) ^ 2)⁻¹ *
              (c3 ((p : ℤ) * (2 * (q : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - (p : ℤ))) : ZMod p)
          = ((j : ZMod p) ^ 2)⁻¹ * ∑ q ∈ range n, ((Nat.choose (n - 1) q : ZMod p) ^ 2) *
              (c3 ((p : ℤ) * (2 * (q : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - (p : ℤ))) : ZMod p) := by
              rw [Finset.mul_sum]; apply sum_congr rfl; intro q _; ring
        _ = ((j : ZMod p) ^ 2)⁻¹ *
              ((-1 : ZMod p) ^ (n - 1) * (T (n - 1) : ZMod p) * (c3 (2 * (j : ℤ) - (p : ℤ)) : ZMod p)) := by
              rw [hshM]
        _ = ((-1 : ZMod p) ^ (n - 1) * (T (n - 1) : ZMod p)) *
              (((j : ZMod p) ^ 2)⁻¹ * (c3 (2 * (j : ℤ) - (p : ℤ)) : ZMod p)) := by ring
    rw [sum_congr rfl hinner_j, ← Finset.mul_sum]
    -- Evaluate ∑_{j ∈ Ico 1 p} j⁻² * c3(2j - p) = 3 * ∑_{3 ∣ j + p} j⁻²
    have hc3_sum : ∑ j ∈ Ico 1 p, ((j : ZMod p) ^ 2)⁻¹ * (c3 (2 * (j : ℤ) - (p : ℤ)) : ZMod p) =
        (3 : ZMod p) * ∑ j ∈ (Ico 1 p).filter (fun j => 3 ∣ j + p), ((j : ZMod p) ^ 2)⁻¹ := by
      have hterm : ∀ j ∈ Ico 1 p,
          ((j : ZMod p) ^ 2)⁻¹ * (c3 (2 * (j : ℤ) - (p : ℤ)) : ZMod p) =
            (if 3 ∣ j + p then (3 : ZMod p) * ((j : ZMod p) ^ 2)⁻¹ else 0) - ((j : ZMod p) ^ 2)⁻¹ := by
        intro j _
        unfold c3
        have hiff : (3 : ℤ) ∣ 2 * (j : ℤ) - (p : ℤ) ↔ 3 ∣ j + p := by
          constructor
          · intro h
            have h1 : (3 : ℤ) ∣ (j : ℤ) + (p : ℤ) := by
              rcases h with ⟨t, ht⟩
              refine ⟨(j : ℤ) - t, by linarith⟩
            exact Int.natCast_dvd_natCast.mp (by simpa using h1)
          · intro h
            have h1 : (3 : ℤ) ∣ ((j + p : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
            rcases h1 with ⟨t, ht⟩
            refine ⟨(j : ℤ) - t, by push_cast at ht; linarith⟩
        split_ifs with h1 h2
        · push_cast; ring
        · exact absurd (hiff.mp h1) h2
        · omega
        · push_cast; ring
      rw [sum_congr rfl hterm, Finset.sum_sub_distrib, sum_inv_sq_zmod hp3, sub_zero,
        ← Finset.sum_filter, ← Finset.mul_sum]
    rw [hc3_sum, lemma_2_2_zmod hp3]
    -- Match the rational constant in ZMod p
    have h3Z : ¬ (p : ℤ) ∣ 3 := by intro h; have hd : p ∣ 3 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
    have h2Z : ¬ (p : ℤ) ∣ 2 := by
      intro h; have hd : p ∣ 2 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
    have h6Z : ¬ (p : ℤ) ∣ 6 := by
      intro h
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp (show (p : ℤ) ∣ 2 * 3 by simpa using h) with h1 | h2
      · exact h2Z h1
      · exact h3Z h2
    have h9Z : ¬ (p : ℤ) ∣ 9 := by
      intro h
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp (show (p : ℤ) ∣ 3 * 3 by simpa using h) with h1 | h2
      · exact h3Z h1
      · exact h3Z h2
    have h13_pmul : PMul p 0 (1 / 3 : ℚ) := by simpa using pmul_div_unit_int hp (pmul_nat hp 1) h3Z
    have hB_pmul : PMul p 0 ((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) :=
      bernoulli_poly_isPInt hp hp3 h13_pmul
    have h19_pmul : PMul p 0 (-(1 / 9 : ℚ)) := ⟨-1, 9, h9Z, by norm_num⟩
    have h26_pmul : PMul p 0 (2 * (-1 : ℚ) ^ n * (T (n - 1) : ℚ) / 6) := by
      apply pmul_div_unit_int hp _ h6Z
      simpa using pmul_mul hp (pmul_mul hp (pmul_nat hp 2) (pmul_pow_zero hp (pmul_int hp (-1)) n))
        (pmul_nat hp (T (n - 1)))
    rw [toZMod_mul (pmul_mul hp h19_pmul (pmul_int hp _)) hB_pmul,
      toZMod_mul h19_pmul (pmul_int hp _), toZMod_int]
    rw [toZMod_mul (pmul_mul hp h26_pmul (pmul_int hp _)) hB_pmul,
      toZMod_mul h26_pmul (pmul_int hp _), toZMod_int]
    have h19z : toZMod p (-(1 / 9 : ℚ)) = -((3 : ZMod p) ^ 2)⁻¹ := by
      rw [toZMod_eq_of_frac h9Z (u := -1) (by norm_num)]
      have : ((9 : ℤ) : ZMod p) = (3 : ZMod p) ^ 2 := by norm_num
      rw [this]; push_cast; ring
    have h26z : toZMod p (2 * (-1 : ℚ) ^ n * (T (n - 1) : ℚ) / 6) =
        (2 : ZMod p) * (-1 : ZMod p) ^ n * (T (n - 1) : ZMod p) * (6 : ZMod p)⁻¹ := by
      rw [toZMod_eq_of_frac h6Z (u := 2 * (-1 : ℤ) ^ n * (T (n - 1) : ℤ)) (by push_cast; rfl)]
      push_cast; rfl
    rw [h19z, h26z]
    have h3ne : (3 : ZMod p) ≠ 0 := fun h => h3Z ((ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by simpa using h))
    have h6eq : (6 : ZMod p) = 2 * 3 := by norm_num
    have h2ne : (2 : ZMod p) ≠ 0 := fun h => h2Z ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h))
    have hsign : (-1 : ZMod p) ^ n = -((-1 : ZMod p) ^ (n - 1)) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hsign, h6eq]
    field_simp
  -- Step 3: Multiply by (p * n)^2 (which is PMul p (2 + 2 * v))
  set rhs_inner : ℚ := 2 * (-1 : ℚ) ^ n * (T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
    (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)
  have h3Z : ¬ (p : ℤ) ∣ 3 := by intro h; have hd : p ∣ 3 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
  have h2Z : ¬ (p : ℤ) ∣ 2 := by
    intro h; have hd : p ∣ 2 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
  have h6Z : ¬ (p : ℤ) ∣ 6 := by
    intro h
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp (show (p : ℤ) ∣ 2 * 3 by simpa using h) with h1 | h2
    · exact h2Z h1
    · exact h3Z h2
  have hrhs_pmul : PMul p 0 rhs_inner := by
    have h13_pmul : PMul p 0 (1 / 3 : ℚ) := by simpa using pmul_div_unit_int hp (pmul_nat hp 1) h3Z
    have hB_pmul : PMul p 0 ((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) :=
      bernoulli_poly_isPInt hp hp3 h13_pmul
    have h26_pmul : PMul p 0 (2 * (-1 : ℚ) ^ n * (T (n - 1) : ℚ) / 6) := by
      apply pmul_div_unit_int hp _ h6Z
      simpa using pmul_mul hp (pmul_mul hp (pmul_nat hp 2) (pmul_pow_zero hp (pmul_int hp (-1)) n))
        (pmul_nat hp (T (n - 1)))
    simpa [rhs_inner] using pmul_mul hp (pmul_mul hp h26_pmul (pmul_int hp _)) hB_pmul
  have hdiff1 : PMul p 1 (inner - rhs_inner) := by
    rw [pmul_one_iff_toZMod_eq_zero (pmul_sub hp hinner_pmul hrhs_pmul),
      toZMod_sub hinner_pmul hrhs_pmul, hinner_zmod, sub_self]
  have hpn2_pmul : PMul p (2 + 2 * v) (((p : ℚ) * n) ^ 2) := by
    have hdv : p ^ v ∣ n := pow_padicValNat_dvd
    have hdpn : p ^ (1 + v) ∣ p * n := by
      rw [pow_add, pow_one]; exact Nat.mul_dvd_mul_left p hdv
    have h1 : PMul p (1 + v) ((p : ℚ) * n) := by simpa [Nat.cast_mul] using pmul_of_dvd_nat hp hdpn
    rw [sq]
    simpa [show (1 + v) + (1 + v) = 2 + 2 * v by omega] using pmul_mul hp h1 h1
  have hstep2 : PMul p (3 + 2 * v) (approx - ((p : ℚ) * n) ^ 2 * rhs_inner) := by
    rw [happrox_eq, ← mul_sub]
    have := pmul_mul hp hpn2_pmul hdiff1
    simpa [show (2 + 2 * v) + 1 = 3 + 2 * v by omega] using this
  have hcombine := pmul_add hp hstep1 hstep2
  have hsimp : ((∑ k ∈ S_nd, (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)) - approx) +
      (approx - ((p : ℚ) * n) ^ 2 * rhs_inner) =
      (∑ k ∈ S_nd, (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)) -
        (2 * (-1 : ℚ) ^ n * (T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
          ((p : ℚ) * n) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) := by
    simp only [rhs_inner]; ring
  rwa [hsimp] at hcombine


/-! ### Section 5: Elementary Kazandzidis congruence (`C(pn, pk) ≡ C(n, k) (mod p^{3 + 2 v_p(n)})`) -/

lemma poly_mul_pmul {p e₁ e₂ : ℕ} (hp : p.Prime) {f g : ℚ[X]}
    (hf : ∀ d, PMul p e₁ (f.coeff d)) (hg : ∀ d, PMul p e₂ (g.coeff d)) :
    ∀ d, PMul p (e₁ + e₂) ((f * g).coeff d) := by
  intro d
  rw [Polynomial.coeff_mul]
  apply pmul_sum hp
  intro x _
  exact pmul_mul hp (hf x.1) (hg x.2)

lemma poly_add_pmul {p e : ℕ} (hp : p.Prime) {f g : ℚ[X]}
    (hf : ∀ d, PMul p e (f.coeff d)) (hg : ∀ d, PMul p e (g.coeff d)) :
    ∀ d, PMul p e ((f + g).coeff d) := by
  intro d
  rw [Polynomial.coeff_add]
  exact pmul_add hp (hf d) (hg d)

lemma poly_sub_pmul {p e : ℕ} (hp : p.Prime) {f g : ℚ[X]}
    (hf : ∀ d, PMul p e (f.coeff d)) (hg : ∀ d, PMul p e (g.coeff d)) :
    ∀ d, PMul p e ((f - g).coeff d) := by
  intro d
  rw [Polynomial.coeff_sub]
  exact pmul_sub hp (hf d) (hg d)

lemma poly_C_mul_pmul {p e₁ e₂ : ℕ} (hp : p.Prime) {c : ℚ} {f : ℚ[X]}
    (hc : PMul p e₁ c) (hf : ∀ d, PMul p e₂ (f.coeff d)) :
    ∀ d, PMul p (e₁ + e₂) ((C c * f).coeff d) := by
  intro d
  rw [Polynomial.coeff_C_mul]
  exact pmul_mul hp hc (hf d)

lemma poly_comp_X_add_int_pmul {p e : ℕ} (hp : p.Prime) {f : ℚ[X]} (z : ℤ)
    (hf : ∀ d, PMul p e (f.coeff d)) :
    ∀ d, PMul p e ((f.comp (X + C (z : ℚ))).coeff d) := by
  intro d
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
  apply pmul_sum hp
  intro i _
  rw [Polynomial.coeff_C_mul]
  have hpow : ∀ n m : ℕ, PMul p 0 (((X + C (z : ℚ)) ^ n).coeff m) := by
    intro n m
    rw [add_pow, Polynomial.finsetSum_coeff]
    apply pmul_sum hp
    intro j _
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    split_ifs
    · simpa using pmul_mul hp (pmul_pow_zero hp (pmul_int hp z) _) (pmul_nat hp _)
    · simpa using pmul_zero_val hp 0
  simpa [add_zero] using pmul_mul hp (hf i) (hpow i d)

lemma poly_prod_one_add_pmul {ι : Type*} {p e : ℕ} (hp : p.Prime) (s : Finset ι) (g : ι → ℚ[X])
    (hg : ∀ i ∈ s, ∀ d, PMul p e ((g i - 1).coeff d)) :
    ∀ d, PMul p e (((∏ i ∈ s, g i) - 1).coeff d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d; simp [pmul_zero_val hp]
  | insert a s ha ih =>
    intro d
    rw [Finset.prod_insert ha]
    set P := ∏ i ∈ s, g i
    have hP : ∀ m, PMul p e ((P - 1).coeff m) := ih fun i hi => hg i (mem_insert_of_mem hi)
    have hga : ∀ m, PMul p e ((g a - 1).coeff m) := hg a (mem_insert_self a s)
    have hdecomp : g a * P - 1 = (g a - 1) * (P - 1) + (g a - 1) + (P - 1) := by ring
    rw [hdecomp]
    have hprod : ∀ m, PMul p e (((g a - 1) * (P - 1)).coeff m) := fun m =>
      pmul_mono (by omega) (poly_mul_pmul hp hga hP m)
    exact poly_add_pmul hp (poly_add_pmul hp hprod hga) hP d

lemma poly_eval_split_quad (F : ℚ[X]) (x : ℚ) :
    F.eval x - F.eval 0 = F.coeff 1 * x +
      x ^ 2 * ∑ i ∈ Ico 2 (F.natDegree + 1), F.coeff i * x ^ (i - 2) := by
  rw [Polynomial.eval_eq_sum_range]
  have h0 : F.eval 0 = F.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero F).symm
  rw [h0]
  by_cases hd0 : F.natDegree = 0
  · have h1 : F.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hd0, h1]
  · by_cases hd1 : F.natDegree = 1
    · simp [hd1, Finset.sum_range_succ]
    · have h2 : 2 ≤ F.natDegree + 1 := by omega
      have hsplit : range (F.natDegree + 1) = insert 0 (insert 1 (Ico 2 (F.natDegree + 1))) := by
        ext i; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsplit, sum_insert (by simp), sum_insert (by simp), pow_zero, mul_one, pow_one,
        Finset.mul_sum]

      have hsum2 : ∑ i ∈ Ico 2 (F.natDegree + 1), F.coeff i * x ^ i =
          ∑ i ∈ Ico 2 (F.natDegree + 1), x ^ 2 * (F.coeff i * x ^ (i - 2)) := by
        apply sum_congr rfl
        intro i hi
        rw [mem_Ico] at hi
        calc F.coeff i * x ^ i = F.coeff i * (x ^ 2 * x ^ (i - 2)) := by
                rw [← pow_add, show 2 + (i - 2) = i by omega]
          _ = x ^ 2 * (F.coeff i * x ^ (i - 2)) := by ring
      rw [hsum2]; ring

lemma derivative_prod_eval {ι : Type*} (s : Finset ι) (g : ι → ℚ[X]) (x : ℚ)
    (hne : ∀ i ∈ s, (g i).eval x ≠ 0) :
    (Polynomial.derivative (∏ i ∈ s, g i)).eval x =
      ((∏ i ∈ s, g i).eval x) * ∑ i ∈ s, ((Polynomial.derivative (g i)).eval x / (g i).eval x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.sum_insert ha, mul_add]
    have ha0 : (g a).eval x ≠ 0 := hne a (mem_insert_self a s)
    have hsne : ∀ i ∈ s, (g i).eval x ≠ 0 := fun i hi => hne i (mem_insert_of_mem hi)
    have ih' := ih hsne
    rw [Polynomial.eval_prod] at ih'
    rw [ih']
    field_simp

/-- Elementary Kazandzidis congruence:
`C(pn, pk) ≡ C(n, k) (mod p^{3 + 2 * v_p(n)})` for prime `p > 3` and `k ≤ n`. -/
lemma kazandzidis_congr {p n k : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hn : 1 ≤ n) (hkn : k ≤ n) :
    PMul p (3 + 2 * padicValNat p n) ((Nat.choose (p * n) (p * k) : ℚ) - (Nat.choose n k : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  by_cases hk0 : k = 0
  · subst hk0; simp [pmul_zero_val hp]
  by_cases hkeq : k = n
  · subst hkeq; simp [pmul_zero_val hp]
  have hk1 : 1 ≤ k := by omega
  have hklt : k < n := by omega
  set v := padicValNat p n
  set r := padicValNat p k
  set half := (p - 1) / 2
  have h2half : 2 * half = p - 1 := by
    rcases hp_odd with ⟨t, ht⟩; omega
  set S : Finset ℕ := Ico 1 (half + 1)
  set u : ℕ → ℚ := fun s => (p : ℚ) ^ 2 / ((s : ℚ) * ((p : ℚ) - s))
  -- Step 1: Properties of u s and ∑ u s
  have hu_pmul : ∀ s ∈ S, PMul p 2 (u s) := by
    intro s hs
    simp only [S, mem_Ico] at hs
    have hsZ : ¬ (p : ℤ) ∣ (s : ℤ) := by
      intro h; have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h); omega
    have hpsZ : ¬ (p : ℤ) ∣ ((p - s : ℕ) : ℤ) := by
      intro h; have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h); omega
    have hprodZ : ¬ (p : ℤ) ∣ ((s : ℤ) * ((p - s : ℕ) : ℤ)) := by
      intro h
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
      · exact hsZ h1
      · exact hpsZ h2
    have heq : u s = (p : ℚ) ^ 2 / (((s : ℤ) * ((p - s : ℕ) : ℤ) : ℤ) : ℚ) := by
      simp only [u]; push_cast; rw [Nat.cast_sub (by omega)]
    rw [heq]
    exact pmul_div_unit_int hp (pmul_pow_nat hp 2) hprodZ
  have hsum_u_pmul : PMul p 3 (∑ s ∈ S, u s) := by
    set S1 : ℚ := ∑ s ∈ S, (1 : ℚ) / ((s : ℚ) * ((p : ℚ) - s))
    have hS1_eq : ∑ s ∈ S, u s = (p : ℚ) ^ 2 * S1 := by
      simp only [S1, u, Finset.mul_sum]
      apply sum_congr rfl; intro s _; ring
    have hS1_0 : PMul p 0 S1 := by
      apply pmul_sum hp
      intro s hs
      simp only [S, mem_Ico] at hs
      have hsZ : ¬ (p : ℤ) ∣ (s : ℤ) := by
        intro h; have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h); omega
      have hpsZ : ¬ (p : ℤ) ∣ ((p - s : ℕ) : ℤ) := by
        intro h; have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h); omega
      have hprodZ : ¬ (p : ℤ) ∣ ((s : ℤ) * ((p - s : ℕ) : ℤ)) := by
        intro h
        rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
        · exact hsZ h1
        · exact hpsZ h2
      have heq : (1 : ℚ) / ((s : ℚ) * ((p : ℚ) - s)) = (1 : ℚ) / (((s : ℤ) * ((p - s : ℕ) : ℤ) : ℤ) : ℚ) := by
        push_cast; rw [Nat.cast_sub (by omega)]
      rw [heq]
      exact pmul_div_unit_int hp (pmul_nat hp 1) hprodZ
    have hS1_zmod : toZMod p S1 = 0 := by
      have hterm_0 : ∀ s ∈ S, PMul p 0 ((1 : ℚ) / ((s : ℚ) * ((p : ℚ) - s))) := by
        intro s hs
        simp only [S, mem_Ico] at hs
        have hsZ : ¬ (p : ℤ) ∣ (s : ℤ) := by
          intro h; have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h); omega
        have hpsZ : ¬ (p : ℤ) ∣ ((p - s : ℕ) : ℤ) := by
          intro h; have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h); omega
        have hprodZ : ¬ (p : ℤ) ∣ ((s : ℤ) * ((p - s : ℕ) : ℤ)) := by
          intro h
          rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
          · exact hsZ h1
          · exact hpsZ h2
        have heq : (1 : ℚ) / ((s : ℚ) * ((p : ℚ) - s)) = (1 : ℚ) / (((s : ℤ) * ((p - s : ℕ) : ℤ) : ℤ) : ℚ) := by
          push_cast; rw [Nat.cast_sub (by omega)]
        rw [heq]
        exact pmul_div_unit_int hp (pmul_nat hp 1) hprodZ
      rw [toZMod_sum S _ hterm_0]
      have htz : ∀ s ∈ S, toZMod p ((1 : ℚ) / ((s : ℚ) * ((p : ℚ) - s))) = -((s : ZMod p) ^ 2)⁻¹ := by
        intro s hs
        simp only [S, mem_Ico] at hs
        have hsZ : ¬ (p : ℤ) ∣ (s : ℤ) := by
          intro h; have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h); omega
        have hpsZ : ¬ (p : ℤ) ∣ ((p - s : ℕ) : ℤ) := by
          intro h; have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h); omega
        have hprodZ : ¬ (p : ℤ) ∣ ((s : ℤ) * ((p - s : ℕ) : ℤ)) := by
          intro h
          rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp h with h1 | h2
          · exact hsZ h1
          · exact hpsZ h2
        rw [toZMod_eq_of_frac hprodZ (u := 1) (by push_cast; rw [Nat.cast_sub (by omega)])]
        push_cast
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        have hs0 : (s : ZMod p) ≠ 0 := fun h => hsZ ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp (by simpa using h))
        field_simp
      rw [sum_congr rfl htz, Finset.sum_neg_distrib]
      have h2sum : (2 : ZMod p) * ∑ s ∈ S, ((s : ZMod p) ^ 2)⁻¹ = 0 := by
        have hpart : Ico 1 p = S ∪ Ico (half + 1) p := by
          ext j; simp only [S, mem_Ico, mem_union]; omega
        have hdisj : Disjoint S (Ico (half + 1) p) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [S, mem_Ico] at hj1 hj2; omega
        have hrev : ∑ j ∈ Ico (half + 1) p, ((j : ZMod p) ^ 2)⁻¹ = ∑ s ∈ S, ((s : ZMod p) ^ 2)⁻¹ := by
          apply Finset.sum_bij (fun j _ => p - j)
          · intro j hj; simp only [S, mem_Ico] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_Ico] at hj₁ hj₂; omega
          · intro s hs; simp only [S, mem_Ico] at hs ⊢
            exact ⟨p - s, ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; simp only [mem_Ico] at hj
            rw [Nat.cast_sub (le_of_lt hj.2), ZMod.natCast_self, zero_sub, neg_sq]
        have hall := sum_inv_sq_zmod (p := p) hp3
        rw [hpart, Finset.sum_union hdisj, hrev] at hall
        linear_combination hall
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h; have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
        have := Nat.le_of_dvd (by decide) hd; omega
      have hsum0 : ∑ s ∈ S, ((s : ZMod p) ^ 2)⁻¹ = 0 := by
        rcases mul_eq_zero.mp h2sum with h | h
        · exact absurd h h2ne
        · exact h
      simp [hsum0]
    have hS1_1 : PMul p 1 S1 := (pmul_one_iff_toZMod_eq_zero hS1_0).mpr hS1_zmod
    rw [hS1_eq]
    exact pmul_mul hp (pmul_pow_nat hp 2) hS1_1
  -- Step 2: Define h(X) and F(X), show coeffs of h - 1 and F - 1 are PMul p 3
  set P2 : ℚ[X] := X * (X + 1)
  have hP2_0 : ∀ d, PMul p 0 (P2.coeff d) := by
    intro d
    have hP2_eq : P2 = X ^ 2 + X := by simp only [P2]; ring
    rw [hP2_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    apply pmul_add hp <;> split_ifs <;> first | exact pmul_nat hp 1 | exact pmul_zero_val hp 0
  set h : ℚ[X] := ∏ s ∈ S, (1 + C (u s) * P2)
  have hh_sub1 : ∀ d, PMul p 3 ((h - 1).coeff d) := by
    have hprod_exp : ∀ t : Finset ℕ, t ⊆ S →
        ∃ Q : ℚ[X], (∀ d, PMul p 4 (Q.coeff d)) ∧
          (∏ s ∈ t, (1 + C (u s) * P2)) = 1 + C (∑ s ∈ t, u s) * P2 + Q := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, fun d => by simp [pmul_zero_val hp], by simp⟩
      | insert a t ha ih =>
        intro htS
        have haS : a ∈ S := htS (mem_insert_self a t)
        have htS' : t ⊆ S := fun x hx => htS (mem_insert_of_mem hx)
        rcases ih htS' with ⟨Q, hQ4, hQt⟩
        rw [Finset.prod_insert ha, hQt, Finset.sum_insert ha]
        set Q' : ℚ[X] := Q + C (u a) * P2 * (C (∑ s ∈ t, u s) * P2) + C (u a) * P2 * Q
        refine ⟨Q', ?_, ?_⟩
        · intro d
          have hua : PMul p 2 (u a) := hu_pmul a haS
          have hst : PMul p 2 (∑ s ∈ t, u s) := pmul_sum hp t u fun s hs => hu_pmul s (htS' hs)
          have h1 : ∀ m, PMul p 2 ((C (u a) * P2).coeff m) := fun m => by
            simpa [add_zero] using poly_C_mul_pmul hp hua hP2_0 m
          have h2 : ∀ m, PMul p 2 ((C (∑ s ∈ t, u s) * P2).coeff m) := fun m => by
            simpa [add_zero] using poly_C_mul_pmul hp hst hP2_0 m
          have h12 : ∀ m, PMul p 4 (((C (u a) * P2) * (C (∑ s ∈ t, u s) * P2)).coeff m) :=
            poly_mul_pmul hp h1 h2
          have h1Q : ∀ m, PMul p 4 (((C (u a) * P2) * Q).coeff m) := fun m =>
            pmul_mono (by omega) (poly_mul_pmul hp h1 hQ4 m)
          exact poly_add_pmul hp (poly_add_pmul hp hQ4 h12) h1Q d
        · simp only [Q', map_add]; ring
    rcases hprod_exp S (Subset.refl S) with ⟨Q, hQ4, hQeq⟩
    intro d
    have hsub : h - 1 = C (∑ s ∈ S, u s) * P2 + Q := by
      show (∏ s ∈ S, (1 + C (u s) * P2)) - 1 = _; rw [hQeq]; ring
    rw [hsub]
    exact poly_add_pmul hp
      (fun m => by simpa [add_zero] using poly_C_mul_pmul hp hsum_u_pmul hP2_0 m)
      (fun m => pmul_mono (by omega) (hQ4 m)) d
  set F : ℚ[X] := ∏ m ∈ range k, h.comp (X + C (((m : ℤ) - (k : ℤ) : ℤ) : ℚ))
  have hF_sub1 : ∀ d, PMul p 3 ((F - 1).coeff d) := by
    apply poly_prod_one_add_pmul hp
    intro m _ d
    have h1 : h.comp (X + C (((m : ℤ) - (k : ℤ) : ℤ) : ℚ)) - 1 =
        (h - 1).comp (X + C (((m : ℤ) - (k : ℤ) : ℤ) : ℚ)) := by
      simp [Polynomial.sub_comp]
    rw [h1]
    exact poly_comp_X_add_int_pmul hp ((m : ℤ) - (k : ℤ)) hh_sub1 d
  -- Step 3: Exact ratio C(pn, pk) * F.eval 0 = C(n, k) * F.eval n
  have hh_symm : ∀ x : ℚ, h.eval (-1 - x) = h.eval x := by
    intro x
    simp only [h, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, P2, Polynomial.eval_X]
    apply prod_congr rfl; intro s _; ring
  have hF_eval0 : F.eval 0 = ∏ j ∈ range k, h.eval (j : ℚ) := by
    simp only [F, Polynomial.eval_prod, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add]
    apply Finset.prod_bij (fun m _ => k - 1 - m)
    · intro m hm; rw [mem_range] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ heq; rw [mem_range] at hm₁ hm₂; omega
    · intro j hj; rw [mem_range] at hj
      exact ⟨k - 1 - j, mem_range.mpr (by omega), by omega⟩
    · intro m hm
      rw [mem_range] at hm
      have heq : (((m : ℤ) - (k : ℤ) : ℤ) : ℚ) = -1 - ((k - 1 - m : ℕ) : ℚ) := by
        have : (k - 1 - m : ℕ) + m + 1 = k := by omega
        have hq : ((k - 1 - m : ℕ) : ℚ) + (m : ℚ) + 1 = (k : ℚ) := by exact_mod_cast this
        push_cast; linarith
      rw [heq, hh_symm]
  have hF_evaln : F.eval (n : ℚ) = ∏ m ∈ range k, h.eval ((n - k + m : ℕ) : ℚ) := by
    simp only [F, Polynomial.eval_prod, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    apply prod_congr rfl
    intro m _
    have heq : (n : ℚ) + (((m : ℤ) - (k : ℤ) : ℤ) : ℚ) = ((n - k + m : ℕ) : ℚ) := by
      push_cast; rw [Nat.cast_sub (le_of_lt hklt)]; ring
    rw [heq]
  -- Pair t and p - t in ∏ t ∈ Ico 1 p, (p * a + t)
  set C0 : ℚ := ∏ s ∈ S, ((s : ℚ) * ((p : ℚ) - s))
  have hC0_ne : C0 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    simp only [S, mem_Ico] at hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : (p : ℚ) - (s : ℚ) ≠ 0 := by
      intro h; have : (p : ℚ) = s := by linarith
      have : p = s := by exact_mod_cast this
      omega
    exact mul_ne_zero hs0 hps0
  have hblock : ∀ a : ℕ, (∏ t ∈ Ico 1 p, ((p * a + t : ℕ) : ℚ)) = C0 * h.eval (a : ℚ) := by
    intro a
    have hpart : Ico 1 p = S ∪ Ico (half + 1) p := by
      ext t; simp only [S, mem_Ico, mem_union]; omega
    have hdisj : Disjoint S (Ico (half + 1) p) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [S, mem_Ico] at ht1 ht2; omega
    rw [hpart, Finset.prod_union hdisj]
    have hrev : ∏ t ∈ Ico (half + 1) p, ((p * a + t : ℕ) : ℚ) =
        ∏ s ∈ S, ((p * a + (p - s) : ℕ) : ℚ) := by
      apply Finset.prod_bij (fun t _ => p - t)
      · intro t ht; simp only [S, mem_Ico] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; simp only [mem_Ico] at ht₁ ht₂; omega
      · intro s hs; simp only [S, mem_Ico] at hs ⊢
        exact ⟨p - s, ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; simp only [mem_Ico] at ht
        rw [Nat.sub_sub_self (le_of_lt ht.2)]
    rw [hrev, ← Finset.prod_mul_distrib]
    simp only [C0, h, Polynomial.eval_prod, ← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro s hs
    simp only [S, mem_Ico] at hs
    simp only [u, P2, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hps0 : (p : ℚ) - (s : ℚ) ≠ 0 := by
      intro h; have : p = s := by exact_mod_cast (show (p : ℚ) = s by linarith)
      omega
    push_cast
    rw [Nat.cast_sub (by omega)]
    field_simp
    ring
  have hratio : (Nat.choose (p * n) (p * k) : ℚ) * F.eval 0 =
      (Nat.choose n k : ℚ) * F.eval (n : ℚ) := by
    -- Express C(N, K) * ∏_{j ∈ range K} (j + 1) = ∏_{j ∈ range K} (N - K + j + 1)
    have hdesc : ∀ N K : ℕ, K ≤ N →
        (Nat.choose N K : ℚ) * (∏ j ∈ range K, ((j + 1 : ℕ) : ℚ)) =
          ∏ j ∈ range K, ((N - K + j + 1 : ℕ) : ℚ) := by
      intro N K hKN
      have hnat : Nat.choose N K * K.factorial = ∏ j ∈ range K, (N - K + j + 1) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose N K
        have h2 : N.descFactorial K = ∏ j ∈ range K, (N - K + j + 1) := by
          rw [Nat.descFactorial_eq_prod_range]
          apply Finset.prod_bij (fun i _ => K - 1 - i)
          · intro i hi; rw [mem_range] at hi ⊢; omega
          · intro i₁ hi₁ i₂ hi₂ heq; rw [mem_range] at hi₁ hi₂; omega
          · intro j hj; rw [mem_range] at hj
            exact ⟨K - 1 - j, mem_range.mpr (by omega), by omega⟩
          · intro i hi; rw [mem_range] at hi; omega
        linarith
      have hfac : ∀ M : ℕ, (M.factorial : ℚ) = ∏ j ∈ range M, ((j + 1 : ℕ) : ℚ) := by
        intro M; induction M with
        | zero => simp
        | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]; ring
      have hq : (Nat.choose N K : ℚ) * (K.factorial : ℚ) =
          ∏ j ∈ range K, ((N - K + j + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      rwa [hfac K] at hq
    -- Split ∏_{j ∈ range (p * K)} f (j + 1) into multiples of p and non-multiples of p
    have hsplit_prod : ∀ A : ℕ,
        (∏ j ∈ range (p * k), ((p * A + j + 1 : ℕ) : ℚ)) =
          (∏ m ∈ range k, ((p * (A + m + 1) : ℕ) : ℚ)) *
            (∏ m ∈ range k, ∏ t ∈ Ico 1 p, ((p * (A + m) + t : ℕ) : ℚ)) := by
      intro A
      -- Reindex j ∈ range (p * k) as (m, r) ∈ range k ×ˢ range p via j = p * m + r
      have hbi : ∏ j ∈ range (p * k), ((p * A + j + 1 : ℕ) : ℚ) =
          ∏ m ∈ range k, ∏ r ∈ range p, ((p * A + (p * m + r) + 1 : ℕ) : ℚ) := by
        rw [← Finset.prod_product']
        apply Finset.prod_bij (fun j _ => (j / p, j % p))
        · intro j hj; rw [mem_range] at hj; rw [mem_product, mem_range, mem_range]
          exact ⟨Nat.div_lt_of_lt_mul hj, Nat.mod_lt j hp.pos⟩
        · intro j₁ _ j₂ _ heq
          have h1 : j₁ / p = j₂ / p := congr_arg Prod.fst heq
          have h2 : j₁ % p = j₂ % p := congr_arg Prod.snd heq
          rw [← Nat.div_add_mod j₁ p, ← Nat.div_add_mod j₂ p, h1, h2]
        · intro mr hmr; rw [mem_product, mem_range, mem_range] at hmr
          refine ⟨p * mr.1 + mr.2, mem_range.mpr (by nlinarith), ?_⟩
          ext
          · dsimp; rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hmr.2, add_zero]
          · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmr.2]
        · intro j _; rw [Nat.div_add_mod]
      rw [hbi, ← Finset.prod_mul_distrib]
      apply prod_congr rfl
      intro m _
      -- Split r ∈ range p into r = p - 1 and r ∈ range (p - 1)
      have hp1 : p = (p - 1) + 1 := by omega
      have hrange : range p = insert (p - 1) (range (p - 1)) := by
        ext r; simp only [mem_range, mem_insert]; omega
      rw [hrange, Finset.prod_insert (by simp)]
      congr 1
      · congr 1
        have : p * (A + m + 1) = p * A + (p * m + (p - 1)) + 1 := by
          have : p - 1 + 1 = p := by omega
          zify [hp.pos]; ring
        exact this.symm
      · apply Finset.prod_bij (fun r _ => r + 1)
        · intro r hr; rw [mem_range] at hr; rw [mem_Ico]; omega
        · intro r₁ _ r₂ _ heq; omega
        · intro t ht; rw [mem_Ico] at ht
          exact ⟨t - 1, mem_range.mpr (by omega), by omega⟩
        · intro r _; congr 1; ring
    have hpn := hdesc (p * n) (p * k) (Nat.mul_le_mul_left p hkn)
    have hnk := hdesc n k hkn
    have hsub_eq : p * n - p * k = p * (n - k) := (Nat.mul_sub_left_distrib p n k).symm
    rw [hsub_eq] at hpn
    have hL := hsplit_prod 0
    simp only [mul_zero, zero_add] at hL
    have hR := hsplit_prod (n - k)
    rw [hL, hR] at hpn
    -- Factor out p^k from the multiples-of-p products
    have hpmul : ∀ A : ℕ, (∏ m ∈ range k, ((p * (A + m + 1) : ℕ) : ℚ)) =
        (p : ℚ) ^ k * ∏ m ∈ range k, ((A + m + 1 : ℕ) : ℚ) := by
      intro A
      simp only [Nat.cast_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hpmul0 : (∏ x ∈ range k, ((p * (x + 1) : ℕ) : ℚ)) = (p : ℚ) ^ k * ∏ x ∈ range k, ((x + 1 : ℕ) : ℚ) := by
      simpa using hpmul 0
    rw [hpmul0, hpmul (n - k)] at hpn
    -- Replace inner blocks using hblock
    have hB0 : (∏ m ∈ range k, ∏ t ∈ Ico 1 p, ((p * m + t : ℕ) : ℚ)) = C0 ^ k * F.eval 0 := by
      rw [hF_eval0]
      simp_rw [hblock]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hBn : (∏ m ∈ range k, ∏ t ∈ Ico 1 p, ((p * (n - k + m) + t : ℕ) : ℚ)) = C0 ^ k * F.eval (n : ℚ) := by
      rw [hF_evaln]
      simp_rw [hblock]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hB0, hBn] at hpn
    have hden_ne : (p : ℚ) ^ k * (∏ m ∈ range k, ((m + 1 : ℕ) : ℚ)) * C0 ^ k ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)) _)
        (pow_ne_zero k hC0_ne)
      apply Finset.prod_ne_zero_iff.mpr
      intro m _; positivity
    apply mul_right_cancel₀ hden_ne
    calc (Nat.choose (p * n) (p * k) : ℚ) * F.eval 0 *
            ((p : ℚ) ^ k * (∏ m ∈ range k, ((m + 1 : ℕ) : ℚ)) * C0 ^ k)
        = (Nat.choose (p * n) (p * k) : ℚ) *
            ((p : ℚ) ^ k * (∏ m ∈ range k, ((m + 1 : ℕ) : ℚ)) * (C0 ^ k * F.eval 0)) := by ring
      _ = (p : ℚ) ^ k * (∏ m ∈ range k, ((n - k + m + 1 : ℕ) : ℚ)) * (C0 ^ k * F.eval (n : ℚ)) := hpn
      _ = (p : ℚ) ^ k * ((Nat.choose n k : ℚ) * (∏ m ∈ range k, ((m + 1 : ℕ) : ℚ))) *
            (C0 ^ k * F.eval (n : ℚ)) := by rw [← hnk]
      _ = (Nat.choose n k : ℚ) * F.eval (n : ℚ) *
            ((p : ℚ) ^ k * (∏ m ∈ range k, ((m + 1 : ℕ) : ℚ)) * C0 ^ k) := by ring
  -- Step 4: Bound F.coeff 1 by PMul p (3 + r) via logarithmic derivative & pairing j ↦ k - 1 - j
  have hh_eval_unit : ∀ z : ℚ, PMul p 0 z →
      PMul p 2 (h.eval z - 1) ∧ h.eval z ≠ 0 := by
    intro z hz
    have hsub : h.eval z - 1 = (h - 1).eval z := by simp
    have hpm : PMul p 3 (h.eval z - 1) := by
      rw [hsub, Polynomial.eval_eq_sum_range]
      apply pmul_sum hp
      intro d _
      simpa [add_zero] using pmul_mul hp (hh_sub1 d) (pmul_pow_zero hp hz d)
    have hpm2 : PMul p 2 (h.eval z - 1) := pmul_mono (by omega) hpm
    have hne : h.eval z ≠ 0 := by
      rcases pmul_unit_of_pmul_one_sub (pmul_mono (by omega) hpm) with ⟨a, b, ha, hb, heq⟩
      rw [heq]
      exact div_ne_zero (int_ne_zero_of_not_dvd ha) (int_ne_zero_of_not_dvd hb)
    exact ⟨hpm2, hne⟩
  have hF0_pmul1 : PMul p 3 (F.eval 0 - 1) := by
    have hsub : F.eval 0 - 1 = (F - 1).coeff 0 := by rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [hsub]; exact hF_sub1 0
  have hF0_unit : ∃ a b : ℤ, ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ F.eval 0 = a / b :=
    pmul_unit_of_pmul_one_sub (pmul_mono (by omega) hF0_pmul1)
  have hF0_pmul0 : PMul p 0 (F.eval 0) :=
    pmul_of_congr_right hp hF0_pmul1 (pmul_nat hp 1)
  have hFcoeff1_pmul : PMul p (3 + r) (F.coeff 1) := by
    have hc1 : F.coeff 1 = (Polynomial.derivative F).eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    rw [hc1]
    have hF_deriv := derivative_prod_eval (range k)
      (fun m => h.comp (X + C (((m : ℤ) - (k : ℤ) : ℤ) : ℚ))) 0 (by
        intro m _
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
        exact (hh_eval_unit _ (pmul_int hp _)).2)
    rw [hF_deriv]
    -- Simplify each summand via derivative_comp
    have hcomp_deriv : ∀ m ∈ range k,
        (Polynomial.derivative (h.comp (X + C (((m : ℤ) - (k : ℤ) : ℤ) : ℚ)))).eval 0 /
          (h.comp (X + C (((m : ℤ) - (k : ℤ) : ℤ) : ℚ))).eval 0 =
        (Polynomial.derivative h).eval (((m : ℤ) - (k : ℤ) : ℤ) : ℚ) /
          h.eval (((m : ℤ) - (k : ℤ) : ℤ) : ℚ) := by
      intro m _
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_comp, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [sum_congr rfl hcomp_deriv]
    -- Reindex m ↦ k - 1 - m and use h'(-1 - x) = -h'(x)
    have hh_deriv_symm : ∀ x : ℚ, (Polynomial.derivative h).eval (-1 - x) = -(Polynomial.derivative h).eval x := by
      intro x
      have hcomp : h.comp (-1 - X) = h := by
        apply Polynomial.funext
        intro y
        rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_one,
          Polynomial.eval_X, hh_symm]
      have hd := congr_arg (fun q => (Polynomial.derivative q).eval x) hcomp
      rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp] at hd
      have hdx : (Polynomial.derivative (-1 - X : ℚ[X])).eval x = -1 := by
        simp [sub_eq_add_neg]
      have hx' : (-1 - X : ℚ[X]).eval x = -1 - x := by simp
      rw [hdx, hx'] at hd
      linarith
    have hsum_neg : ∑ m ∈ range k,
        (Polynomial.derivative h).eval (((m : ℤ) - (k : ℤ) : ℤ) : ℚ) /
          h.eval (((m : ℤ) - (k : ℤ) : ℤ) : ℚ) =
        -(∑ j ∈ range k, (Polynomial.derivative h).eval (j : ℚ) / h.eval (j : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_bij (fun m _ => k - 1 - m)
      · intro m hm; rw [mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [mem_range] at hm₁ hm₂; omega
      · intro j hj; rw [mem_range] at hj
        exact ⟨k - 1 - j, mem_range.mpr (by omega), by omega⟩
      · intro m hm
        rw [mem_range] at hm
        have heq : (((m : ℤ) - (k : ℤ) : ℤ) : ℚ) = -1 - ((k - 1 - m : ℕ) : ℚ) := by
          have : (k - 1 - m : ℕ) + m + 1 = k := by omega
          have hq : ((k - 1 - m : ℕ) : ℚ) + (m : ℚ) + 1 = (k : ℚ) := by exact_mod_cast this
          push_cast; linarith
        rw [heq, hh_deriv_symm, hh_symm, neg_div]
    rw [hsum_neg]
    -- Expand h'(j) / h(j) using derivative_prod_eval
    have hlog_h : ∀ j : ℕ, (Polynomial.derivative h).eval (j : ℚ) / h.eval (j : ℚ) =
        ∑ s ∈ S, u s * (2 * (j : ℚ) + 1) / (1 + u s * (j : ℚ) * ((j : ℚ) + 1)) := by
      intro j
      have hfne : ∀ s ∈ S, (1 + C (u s) * P2).eval (j : ℚ) ≠ 0 := by
        intro s hs
        have hpm2 : PMul p 2 ((1 + C (u s) * P2).eval (j : ℚ) - 1) := by
          simp only [P2, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, add_sub_cancel_left]
          simpa [add_zero] using pmul_mul hp (hu_pmul s hs)
            (pmul_mul hp (pmul_nat hp j) (pmul_add hp (pmul_nat hp j) (pmul_nat hp 1)))
        rcases pmul_unit_of_pmul_one_sub (pmul_mono (by omega) hpm2) with ⟨a, b, ha, hb, heq⟩
        rw [heq]; exact div_ne_zero (int_ne_zero_of_not_dvd ha) (int_ne_zero_of_not_dvd hb)
      have hd := derivative_prod_eval S (fun s => 1 + C (u s) * P2) (j : ℚ) hfne
      have hh0 : h.eval (j : ℚ) ≠ 0 := (hh_eval_unit _ (pmul_nat hp j)).2
      rw [hd, mul_div_cancel_left₀ _ hh0]
      apply sum_congr rfl
      intro s _
      have hd1 : Polynomial.derivative (1 + C (u s) * P2) = C (u s) * (2 * X + 1) := by
        have hP2d : Polynomial.derivative P2 = 2 * X + 1 := by
          simp only [P2]; rw [show X * (X + 1) = X ^ 2 + X by ring]
          simp [Polynomial.derivative_pow, Polynomial.C_ofNat]
        simp [Polynomial.derivative_add, hP2d]
      rw [hd1]
      simp only [P2, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
      ring_nf
    -- Pair j with k - 1 - j after doubling
    set L : ℚ := ∑ j ∈ range k, (Polynomial.derivative h).eval (j : ℚ) / h.eval (j : ℚ)
    have h2L : 2 * L = ∑ j ∈ range k,
        ((Polynomial.derivative h).eval (j : ℚ) / h.eval (j : ℚ) +
         (Polynomial.derivative h).eval ((k - 1 - j : ℕ) : ℚ) / h.eval ((k - 1 - j : ℕ) : ℚ)) := by
      rw [Finset.sum_add_distrib, two_mul]
      congr 1
      apply Finset.sum_bij (fun j _ => k - 1 - j)
      · intro j hj; rw [mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂; omega
      · intro j hj; rw [mem_range] at hj
        exact ⟨k - 1 - j, mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [mem_range] at hj; rw [show k - 1 - (k - 1 - j) = j by omega]
    have hk_pmul : PMul p r (k : ℚ) := pmul_of_dvd_nat hp pow_padicValNat_dvd
    have h2L_pmul : PMul p (3 + r) (2 * L) := by
      rw [h2L]
      apply pmul_sum hp
      intro j hj
      rw [mem_range] at hj
      rw [hlog_h j, hlog_h (k - 1 - j), ← Finset.sum_add_distrib]
      set j' : ℕ := k - 1 - j
      have hj'_eq : (j' : ℚ) = (k : ℚ) - 1 - (j : ℚ) := by
        have : j' + j + 1 = k := by omega
        have hq : (j' : ℚ) + (j : ℚ) + 1 = (k : ℚ) := by exact_mod_cast this
        linarith
      -- Split each term as u s * (2 * k) + (PMul p (4 + r) remainder)
      have hterm_split : ∀ s ∈ S,
          u s * (2 * (j : ℚ) + 1) / (1 + u s * (j : ℚ) * ((j : ℚ) + 1)) +
          u s * (2 * (j' : ℚ) + 1) / (1 + u s * (j' : ℚ) * ((j' : ℚ) + 1)) =
          u s * (2 * (k : ℚ)) +
          (u s ^ 2 * (k : ℚ) * (((2 * (j : ℚ) + 1) * ((k : ℚ) - (2 * (j : ℚ) + 1)) + 2 * (j : ℚ) * ((j : ℚ) + 1)) -
            2 * ((j : ℚ) * ((j : ℚ) + 1) + (j' : ℚ) * ((j' : ℚ) + 1) + u s * (j : ℚ) * ((j : ℚ) + 1) * (j' : ℚ) * ((j' : ℚ) + 1)))) /
            ((1 + u s * (j : ℚ) * ((j : ℚ) + 1)) * (1 + u s * (j' : ℚ) * ((j' : ℚ) + 1))) := by
        intro s hs
        have hD1 : 1 + u s * (j : ℚ) * ((j : ℚ) + 1) ≠ 0 := by
          have hpm : PMul p 2 ((1 + u s * (j : ℚ) * ((j : ℚ) + 1)) - 1) := by
            rw [add_sub_cancel_left, mul_assoc]
            simpa [add_zero] using pmul_mul hp (hu_pmul s hs)
              (pmul_mul hp (pmul_nat hp j) (pmul_add hp (pmul_nat hp j) (pmul_nat hp 1)))
          rcases pmul_unit_of_pmul_one_sub (pmul_mono (by omega) hpm) with ⟨a, b, ha, hb, heq⟩
          rw [heq]; exact div_ne_zero (int_ne_zero_of_not_dvd ha) (int_ne_zero_of_not_dvd hb)
        have hD2 : 1 + u s * (j' : ℚ) * ((j' : ℚ) + 1) ≠ 0 := by
          have hpm : PMul p 2 ((1 + u s * (j' : ℚ) * ((j' : ℚ) + 1)) - 1) := by
            rw [add_sub_cancel_left, mul_assoc]
            simpa [add_zero] using pmul_mul hp (hu_pmul s hs)
              (pmul_mul hp (pmul_nat hp j') (pmul_add hp (pmul_nat hp j') (pmul_nat hp 1)))
          rcases pmul_unit_of_pmul_one_sub (pmul_mono (by omega) hpm) with ⟨a, b, ha, hb, heq⟩
          rw [heq]; exact div_ne_zero (int_ne_zero_of_not_dvd ha) (int_ne_zero_of_not_dvd hb)
        field_simp
        rw [hj'_eq]
        ring
      rw [sum_congr rfl hterm_split, Finset.sum_add_distrib, ← Finset.sum_mul]
      apply pmul_add hp
      · have h1 := pmul_mul hp hsum_u_pmul (by simpa [zero_add] using pmul_mul hp (pmul_nat hp 2) hk_pmul)
        exact h1
      · apply pmul_sum hp
        intro s hs
        have hu2 : PMul p 4 (u s ^ 2) := by
          rw [sq]; exact pmul_mul hp (hu_pmul s hs) (hu_pmul s hs)
        have hu0 : PMul p 0 (u s) := pmul_mono (by omega) (hu_pmul s hs)
        have hnum0 : PMul p 0 (((2 * (j : ℚ) + 1) * ((k : ℚ) - (2 * (j : ℚ) + 1)) + 2 * (j : ℚ) * ((j : ℚ) + 1)) -
            2 * ((j : ℚ) * ((j : ℚ) + 1) + (j' : ℚ) * ((j' : ℚ) + 1) + u s * (j : ℚ) * ((j : ℚ) + 1) * (j' : ℚ) * ((j' : ℚ) + 1))) := by
          have h2j1 : PMul p 0 (2 * (j : ℚ) + 1) := pmul_add hp (by simpa using pmul_mul hp (pmul_nat hp 2) (pmul_nat hp j)) (pmul_nat hp 1)
          have hjj1 : PMul p 0 ((j : ℚ) * ((j : ℚ) + 1)) := by simpa using pmul_mul hp (pmul_nat hp j) (pmul_add hp (pmul_nat hp j) (pmul_nat hp 1))
          have hj'j'1 : PMul p 0 ((j' : ℚ) * ((j' : ℚ) + 1)) := by simpa using pmul_mul hp (pmul_nat hp j') (pmul_add hp (pmul_nat hp j') (pmul_nat hp 1))
          apply pmul_sub hp
          · apply pmul_add hp
            · simpa using pmul_mul hp h2j1 (pmul_sub hp (pmul_nat hp k) h2j1)
            · simpa [mul_assoc] using pmul_mul hp (pmul_nat hp 2) hjj1
          · have hprod : PMul p 0 (u s * (j : ℚ) * ((j : ℚ) + 1) * (j' : ℚ) * ((j' : ℚ) + 1)) := by
              have h1 := pmul_mul hp hu0 (pmul_mul hp hjj1 hj'j'1)
              simpa [mul_assoc] using h1
            simpa using pmul_mul hp (pmul_nat hp 2) (pmul_add hp (pmul_add hp hjj1 hj'j'1) hprod)
        have hnum : PMul p (3 + r) (u s ^ 2 * (k : ℚ) * (((2 * (j : ℚ) + 1) * ((k : ℚ) - (2 * (j : ℚ) + 1)) + 2 * (j : ℚ) * ((j : ℚ) + 1)) -
            2 * ((j : ℚ) * ((j : ℚ) + 1) + (j' : ℚ) * ((j' : ℚ) + 1) + u s * (j : ℚ) * ((j : ℚ) + 1) * (j' : ℚ) * ((j' : ℚ) + 1)))) := by
          have h4r := pmul_mul hp (pmul_mul hp hu2 hk_pmul) hnum0
          exact pmul_mono (by omega) h4r
        have hD_unit : ∃ a b : ℤ, ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧
            (1 + u s * (j : ℚ) * ((j : ℚ) + 1)) * (1 + u s * (j' : ℚ) * ((j' : ℚ) + 1)) = a / b := by
          apply pmul_unit_of_pmul_one_sub
          have h1 : PMul p 2 (u s * (j : ℚ) * ((j : ℚ) + 1)) := by
            rw [mul_assoc]
            simpa [add_zero] using pmul_mul hp (hu_pmul s hs)
              (pmul_mul hp (pmul_nat hp j) (pmul_add hp (pmul_nat hp j) (pmul_nat hp 1)))
          have h2 : PMul p 2 (u s * (j' : ℚ) * ((j' : ℚ) + 1)) := by
            rw [mul_assoc]
            simpa [add_zero] using pmul_mul hp (hu_pmul s hs)
              (pmul_mul hp (pmul_nat hp j') (pmul_add hp (pmul_nat hp j') (pmul_nat hp 1)))
          have hexp : (1 + u s * (j : ℚ) * ((j : ℚ) + 1)) * (1 + u s * (j' : ℚ) * ((j' : ℚ) + 1)) - 1 =
              u s * (j : ℚ) * ((j : ℚ) + 1) + u s * (j' : ℚ) * ((j' : ℚ) + 1) +
              (u s * (j : ℚ) * ((j : ℚ) + 1)) * (u s * (j' : ℚ) * ((j' : ℚ) + 1)) := by ring
          rw [hexp]
          exact pmul_mono (by omega) (pmul_add hp (pmul_add hp h1 h2) (pmul_mono (by omega) (pmul_mul hp h1 h2)))
        exact pmul_div_unit hp hnum hD_unit
    have h2Z : ¬ (p : ℤ) ∣ 2 := by
      intro h; have hd : p ∣ 2 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
    have hL_pmul : PMul p (3 + r) L := by
      have heq : L = (2 * L) / (2 : ℤ) := by push_cast; ring
      rw [heq]; exact pmul_div_unit_int hp h2L_pmul h2Z
    change PMul p (3 + r) (F.eval 0 * -L)
    simpa [zero_add] using pmul_mul hp hF0_pmul0 (pmul_neg hL_pmul)
  -- Step 5: Combine everything via poly_eval_split_quad!
  have hdiff_eq : (Nat.choose (p * n) (p * k) : ℚ) - (Nat.choose n k : ℚ) =
      ((Nat.choose n k : ℚ) * (F.eval (n : ℚ) - F.eval 0)) / F.eval 0 := by
    have hF0_ne : F.eval 0 ≠ 0 := by
      rcases hF0_unit with ⟨a, b, ha, hb, heq⟩
      rw [heq]; exact div_ne_zero (int_ne_zero_of_not_dvd ha) (int_ne_zero_of_not_dvd hb)
    rw [eq_div_iff hF0_ne]
    linear_combination hratio
  rw [hdiff_eq]
  apply pmul_div_unit hp _ hF0_unit
  rw [poly_eval_split_quad F (n : ℚ), mul_add]
  have hn_pmul : PMul p v (n : ℚ) := pmul_of_dvd_nat hp pow_padicValNat_dvd
  have hn2_pmul : PMul p (2 * v) ((n : ℚ) ^ 2) := by
    rw [sq]; simpa [two_mul] using pmul_mul hp hn_pmul hn_pmul
  apply pmul_add hp
  · -- First term: C(n, k) * (F.coeff 1 * n) = n^2 * C(n-1, k-1) * (F.coeff 1 / k)
    have hkc : (Nat.choose n k : ℚ) * (k : ℚ) = (n : ℚ) * (Nat.choose (n - 1) (k - 1) : ℚ) := by
      have hnat := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1' : k - 1 + 1 = k := by omega
      rw [hn1, hk1'] at hnat
      have hq : (n : ℚ) * (Nat.choose (n - 1) (k - 1) : ℚ) = (Nat.choose n k : ℚ) * (k : ℚ) := by
        exact_mod_cast hnat
      exact hq.symm
    have hk0q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hrewrite : (Nat.choose n k : ℚ) * (F.coeff 1 * (n : ℚ)) =
        (n : ℚ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℚ) * (F.coeff 1 / (k : ℚ)) := by
      rw [mul_div_assoc', eq_div_iff hk0q]
      linear_combination F.coeff 1 * (n : ℚ) * hkc
    rw [hrewrite]
    -- Show F.coeff 1 / k is PMul p 3
    have hdiv_k : PMul p 3 (F.coeff 1 / (k : ℚ)) := by
      rcases (pow_padicValNat_dvd (p := p) (n := k)) with ⟨k', hk'⟩
      have hk'nd : ¬ p ∣ k' := by
        intro hd
        have hpr1 : p ^ (r + 1) ∣ k := by
          rcases hd with ⟨m, rfl⟩
          exact ⟨m, by rw [hk', pow_succ]; ring⟩
        have hle := padicValNat_dvd_iff_le hk0 |>.mp hpr1
        omega
      have hk'Z : ¬ (p : ℤ) ∣ (k' : ℤ) := fun h => hk'nd (Int.natCast_dvd_natCast.mp h)
      have hkeq' : (k : ℚ) = (p : ℚ) ^ r * (k' : ℚ) := by exact_mod_cast hk'
      rw [hkeq', ← div_div]
      exact pmul_div_unit_int hp (pmul_div_pow hp hFcoeff1_pmul) hk'Z
    have h1 := pmul_mul hp hn2_pmul (pmul_nat hp (Nat.choose (n - 1) (k - 1)))
    have h2 := pmul_mul hp h1 hdiv_k
    simpa [add_zero, Nat.add_comm] using h2
  · -- Second term: C(n, k) * (n^2 * ∑_{i ≥ 2} F.coeff i * n^{i-2})
    have hsum3 : PMul p 3 (∑ i ∈ Ico 2 (F.natDegree + 1), F.coeff i * (n : ℚ) ^ (i - 2)) := by
      apply pmul_sum hp
      intro i hi
      rw [mem_Ico] at hi
      have hFi : F.coeff i = (F - 1).coeff i := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg (by omega), sub_zero]
      rw [hFi]
      simpa [add_zero] using pmul_mul hp (hF_sub1 i) (pmul_pow_zero hp (pmul_nat hp n) _)
    have h1 := pmul_mul hp (pmul_nat hp (Nat.choose n k)) (pmul_mul hp hn2_pmul hsum3)
    simpa [zero_add, Nat.add_comm] using h1

/-! ### Section 6: Theorem 1.1 (Pan–Sun 2026) and Part (i) -/

theorem thm_1_1 {p n : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hn : 1 ≤ n) :
    QCong (((T (p * n) : ℚ) - (T n : ℚ)) / ((p : ℚ) * n) ^ 2)
      ((T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hnd3 : ¬ 3 ∣ p := by
    intro h; rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  set v := padicValNat p n
  -- Step 1: Use Lemma 2.1 for p*n and n, split range (p*n + 1) into p ∣ k and ¬ p ∣ k
  have hLpn : 2 * (-1 : ℚ) ^ n * (T (p * n) : ℚ) =
      ∑ k ∈ range (p * n + 1), (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ) := by
    have h := lemma_2_1 (p * n)
    have hq : 2 * (-1 : ℚ) ^ (p * n) * (T (p * n) : ℚ) =
        ∑ k ∈ range (p * n + 1), (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ) := by
      exact_mod_cast h
    have hsign : (-1 : ℚ) ^ (p * n) = (-1 : ℚ) ^ n := by
      rw [pow_mul, hp_odd.neg_one_pow]
    rwa [hsign] at hq
  have hLn : 2 * (-1 : ℚ) ^ n * (T n : ℚ) =
      ∑ k ∈ range (n + 1), (Nat.choose n k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (n : ℤ)) : ℚ) := by
    exact_mod_cast lemma_2_1 n
  have hsplit : ∑ k ∈ range (p * n + 1), (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ) =
      (∑ k ∈ (range (p * n + 1)).filter (fun k => p ∣ k),
        (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)) +
      (∑ k ∈ (range (p * n + 1)).filter (fun k => ¬ p ∣ k),
        (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hdiv_sum : ∑ k ∈ (range (p * n + 1)).filter (fun k => p ∣ k),
      (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ) =
      ∑ k ∈ range (n + 1), (Nat.choose (p * n) (p * k) : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (n : ℤ)) : ℚ) := by
    apply Finset.sum_bij (fun k _ => k / p)
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      rw [mem_range]
      rcases hk.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hp.pos]
      have : p * j ≤ p * n := Nat.lt_succ_iff.mp hk.1
      have : j ≤ n := Nat.le_of_mul_le_mul_left this hp.pos
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [mem_filter] at hk₁ hk₂
      rcases hk₁.2 with ⟨j₁, rfl⟩
      rcases hk₂.2 with ⟨j₂, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos] at heq
      rw [heq]
    · intro j hj
      rw [mem_range] at hj
      refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp.pos⟩
      simp only [mem_filter, mem_range]
      have : p * j ≤ p * n := Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp hj)
      exact ⟨by omega, ⟨j, rfl⟩⟩
    · intro k hk
      simp only [mem_filter] at hk
      rcases hk.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hp.pos]
      congr 2
      have : 2 * ((p * j : ℕ) : ℤ) - (p * n : ℤ) = (p : ℤ) * (2 * (j : ℤ) - (n : ℤ)) := by
        push_cast; ring
      rw [this, c3_mul_of_not_dvd hnd3]
  -- Step 2: Bound the multiples-of-p difference using kazandzidis_congr
  have hmult_pmul : PMul p (3 + 2 * v)
      ((∑ k ∈ range (n + 1), (Nat.choose (p * n) (p * k) : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (n : ℤ)) : ℚ)) -
       (∑ k ∈ range (n + 1), (Nat.choose n k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (n : ℤ)) : ℚ))) := by
    rw [← Finset.sum_sub_distrib]
    apply pmul_sum hp
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sub_mul, sq_sub_sq]
    have h1 := kazandzidis_congr (p := p) hp3 hn hkn
    have h2 : PMul p 0 ((Nat.choose (p * n) (p * k) : ℚ) + (Nat.choose n k : ℚ)) :=
      pmul_add hp (pmul_nat hp _) (pmul_nat hp _)
    simpa [add_zero] using pmul_mul hp (pmul_mul hp h2 h1) (pmul_int hp _)
  -- Step 3: Combine with sum_not_dvd_congr
  have htot := pmul_add hp hmult_pmul (sum_not_dvd_congr (p := p) hp3 hn)
  have htot_eq :
      (((∑ k ∈ range (n + 1), (Nat.choose (p * n) (p * k) : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (n : ℤ)) : ℚ)) -
        (∑ k ∈ range (n + 1), (Nat.choose n k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (n : ℤ)) : ℚ))) +
       ((∑ k ∈ (range (p * n + 1)).filter (fun k => ¬ p ∣ k),
          (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ)) -
        (2 * (-1 : ℚ) ^ n * (T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
          ((p : ℚ) * n) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)))) =
      2 * (-1 : ℚ) ^ n * ((p : ℚ) * n) ^ 2 *
        (((T (p * n) : ℚ) - (T n : ℚ)) / ((p : ℚ) * n) ^ 2 -
          (T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
            (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) := by
    have hpn0 : ((p : ℚ) * n) ^ 2 ≠ 0 := by
      apply pow_ne_zero 2 (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr (by omega)))
    have hsub : 2 * (-1 : ℚ) ^ n * ((T (p * n) : ℚ) - (T n : ℚ)) =
        (∑ k ∈ range (n + 1), (Nat.choose (p * n) (p * k) : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (n : ℤ)) : ℚ)) -
        (∑ k ∈ range (n + 1), (Nat.choose n k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (n : ℤ)) : ℚ)) +
        ∑ k ∈ (range (p * n + 1)).filter (fun k => ¬ p ∣ k),
          (Nat.choose (p * n) k : ℚ) ^ 2 * (c3 (2 * (k : ℤ) - (p * n : ℤ)) : ℚ) := by
      rw [mul_sub, hLpn, hLn, hsplit, hdiv_sum]; ring
    have h6 : (2 * (-1 : ℚ) ^ n * ((p : ℚ) * n) ^ 2) * (((T (p * n) : ℚ) - (T n : ℚ)) / ((p : ℚ) * n) ^ 2) =
        2 * (-1 : ℚ) ^ n * ((T (p * n) : ℚ) - (T n : ℚ)) := by field_simp
    rw [mul_sub, h6, hsub]; ring
  rw [htot_eq] at htot
  -- Step 4: Divide out 2 * (-1)^n * (p * n)^2
  rw [qcong_iff_pmul]
  rcases (pow_padicValNat_dvd (p := p) (n := n)) with ⟨m, hm⟩
  have hmnd : ¬ p ∣ m := by
    intro hd
    have hpr1 : p ^ (v + 1) ∣ n := by
      rcases hd with ⟨t, rfl⟩
      exact ⟨t, by rw [hm, pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le (by omega)).mp hpr1
    omega
  have hmZ : ¬ (p : ℤ) ∣ (m : ℤ) := fun h => hmnd (Int.natCast_dvd_natCast.mp h)
  have h2Z : ¬ (p : ℤ) ∣ 2 := by
    intro h; have hd : p ∣ 2 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
  have hunitZ : ¬ (p : ℤ) ∣ (2 * (-1 : ℤ) ^ n * (m : ℤ) ^ 2) := by
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    intro h
    rcases hpZ.dvd_mul.mp h with h1 | h2
    · rcases hpZ.dvd_mul.mp h1 with h2' | hneg
      · exact h2Z h2'
      · have h1dvd : (p : ℤ) ∣ 1 := by
          rcases hneg with ⟨t, ht⟩
          refine ⟨(-1 : ℤ) ^ n * t, ?_⟩
          have : ((-1 : ℤ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
          calc (1 : ℤ) = ((-1 : ℤ) ^ n) ^ 2 := this.symm
            _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ n := sq _
            _ = (-1 : ℤ) ^ n * ((p : ℤ) * t) := by rw [ht]
            _ = (p : ℤ) * ((-1 : ℤ) ^ n * t) := by ring
        exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1dvd)
    · rw [sq] at h2
      rcases hpZ.dvd_mul.mp h2 with h3 | h3 <;> exact hmZ h3
  have hfac : 2 * (-1 : ℚ) ^ n * ((p : ℚ) * n) ^ 2 =
      (p : ℚ) ^ (2 + 2 * v) * ((2 * (-1 : ℤ) ^ n * (m : ℤ) ^ 2 : ℤ) : ℚ) := by
    have hnq : (n : ℚ) = (p : ℚ) ^ v * (m : ℚ) := by exact_mod_cast hm
    rw [hnq]; push_cast; rw [pow_add, pow_mul]; ring
  have hdiv_step : ((T (p * n) : ℚ) - (T n : ℚ)) / ((p : ℚ) * n) ^ 2 -
      (T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ) =
      (2 * (-1 : ℚ) ^ n * ((p : ℚ) * n) ^ 2 *
        (((T (p * n) : ℚ) - (T n : ℚ)) / ((p : ℚ) * n) ^ 2 -
          (T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
            (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ))) /
        (p : ℚ) ^ (2 + 2 * v) / ((2 * (-1 : ℤ) ^ n * (m : ℤ) ^ 2 : ℤ) : ℚ) := by
    rw [hfac]
    have hp0 : (p : ℚ) ^ (2 + 2 * v) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hu0 : ((2 * (-1 : ℤ) ^ n * (m : ℤ) ^ 2 : ℤ) : ℚ) ≠ 0 := int_ne_zero_of_not_dvd hunitZ
    field_simp
  rw [hdiv_step]
  apply pmul_div_unit_int hp _ hunitZ
  exact pmul_div_pow hp (by simpa [show 1 + (2 + 2 * v) = 3 + 2 * v by omega] using htot)

/-! ### Section 7: Corollary 1.1 (`T_{p^r - 1} ≡ (p/3)^r (mod p)`) & `OMA.solution` -/

lemma T_p_sub_one_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (T (p - 1) : ZMod p) = (jacobiSym (p : ℤ) 3 : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by rcases hp_odd with ⟨t, ht⟩; omega
  -- 1. C(p - 1, i) ≡ (-1)^i (mod p) for i ≤ p - 1
  have hchoose_p1 : ∀ i ≤ p - 1, ((p - 1).choose i : ZMod p) = (-1 : ZMod p) ^ i := by
    intro i hi
    induction i with
    | zero => simp
    | succ m ih =>
      have hrec : ((p - 1).choose (m + 1) : ZMod p) * ((m + 1 : ℕ) : ZMod p) =
          ((p - 1).choose m : ZMod p) * (((p - 1 - m : ℕ) : ZMod p)) := by
        have hnat := congr_arg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p - 1) m)
        simpa using hnat
      have hm10 : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ m + 1 := (ZMod.natCast_eq_zero_iff (m + 1) p).mp h0
        have := Nat.le_of_dvd (Nat.succ_pos m) hd; omega
      have hsub : ((p - 1 - m : ℕ) : ZMod p) = -((m + 1 : ℕ) : ZMod p) := by
        have : p - 1 - m = p - (m + 1) := by omega
        rw [this, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [hsub, ih (by omega)] at hrec
      apply mul_right_cancel₀ hm10
      rw [hrec, pow_succ]; ring
  -- 2. C(2j, j) ≡ (-4)^j * C(h, j) (mod p) for j ≤ h
  have hchoose_2j : ∀ j ≤ h, ((2 * j).choose j : ZMod p) =
      (-4 : ZMod p) ^ j * (h.choose j : ZMod p) := by
    intro j hj
    induction j with
    | zero => simp
    | succ m ih =>
      have hm10 : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ m + 1 := (ZMod.natCast_eq_zero_iff (m + 1) p).mp h0
        have := Nat.le_of_dvd (Nat.succ_pos m) hd; omega
      have hnat1 : (2 * (m + 1)).choose (m + 1) * (m + 1) = (2 * m).choose m * (2 * (2 * m + 1)) := by
        have h2 : (2 * m + 2).choose (m + 1) * (m + 1) = (2 * m + 1).choose m * (2 * m + 2) := by
          have h := Nat.add_one_mul_choose_eq (2 * m + 1) m
          linarith
        have h3 : (2 * m + 1).choose m * (m + 1) = (2 * m).choose m * (2 * m + 1) := by
          have hsym := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
          have hsub : 2 * m + 1 - m = m + 1 := by omega
          rw [hsub] at hsym
          rw [← hsym]
          linarith [Nat.add_one_mul_choose_eq (2 * m) m]
        have hm1pos : 0 < m + 1 := Nat.succ_pos m
        have h4 : (2 * (m + 1)).choose (m + 1) * (m + 1) * (m + 1) =
            (2 * m).choose m * (2 * (2 * m + 1)) * (m + 1) := by
          have : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [this]
          calc (2 * m + 2).choose (m + 1) * (m + 1) * (m + 1)
              = (2 * m + 1).choose m * (2 * m + 2) * (m + 1) := by rw [h2]
            _ = ((2 * m + 1).choose m * (m + 1)) * (2 * (m + 1)) := by ring
            _ = ((2 * m).choose m * (2 * m + 1)) * (2 * (m + 1)) := by rw [h3]
            _ = (2 * m).choose m * (2 * (2 * m + 1)) * (m + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_right hm1pos h4
      have hnat2 : h.choose (m + 1) * (m + 1) = h.choose m * (h - m) :=
        Nat.choose_succ_right_eq h m
      have hmod1 : ((2 * (m + 1)).choose (m + 1) : ZMod p) * ((m + 1 : ℕ) : ZMod p) =
          ((2 * m).choose m : ZMod p) * (2 * (2 * (m : ZMod p) + 1)) := by
        have := congr_arg (Nat.cast : ℕ → ZMod p) hnat1
        simpa using this
      have hmod2 : (h.choose (m + 1) : ZMod p) * ((m + 1 : ℕ) : ZMod p) =
          (h.choose m : ZMod p) * ((h - m : ℕ) : ZMod p) := by
        have := congr_arg (Nat.cast : ℕ → ZMod p) hnat2
        simpa using this
      have hhm : (2 : ZMod p) * ((h - m : ℕ) : ZMod p) = -(2 * (m : ZMod p) + 1) := by
        have h1 : 2 * (h - m) + (2 * m + 1) = p := by omega
        have h2 : (2 : ZMod p) * ((h - m : ℕ) : ZMod p) + (2 * (m : ZMod p) + 1) = (p : ZMod p) := by
          have := congr_arg (Nat.cast : ℕ → ZMod p) h1
          simpa using this
        rw [ZMod.natCast_self] at h2
        linear_combination h2
      apply mul_right_cancel₀ hm10
      rw [hmod1, ih (by omega), pow_succ]
      calc (-4 : ZMod p) ^ m * (h.choose m : ZMod p) * (2 * (2 * (m : ZMod p) + 1))
          = (-4 : ZMod p) ^ m * (-4 : ZMod p) * ((h.choose m : ZMod p) * ((h - m : ℕ) : ZMod p)) := by
              linear_combination 2 * (-4 : ZMod p) ^ m * (h.choose m : ZMod p) * hhm
        _ = (-4 : ZMod p) ^ m * (-4 : ZMod p) * ((h.choose (m + 1) : ZMod p) * ((m + 1 : ℕ) : ZMod p)) := by
              rw [hmod2]
        _ = (-4 : ZMod p) ^ m * (-4 : ZMod p) * (h.choose (m + 1) : ZMod p) * ((m + 1 : ℕ) : ZMod p) := by ring
  -- 3. Sum T(p - 1) in ZMod p = (-3)^h
  have hT_eq : (T (p - 1) : ZMod p) = (-3 : ZMod p) ^ h := by
    unfold T
    push_cast
    have hsum : ∑ j ∈ range (h + 1), (((p - 1).choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p)) =
        ∑ j ∈ range (h + 1), (-4 : ZMod p) ^ j * (1 : ZMod p) ^ (h - j) * (h.choose j : ZMod p) := by
      apply sum_congr rfl
      intro j hj
      have hjh : j ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [hchoose_p1 (2 * j) (by omega), hchoose_2j j hjh, pow_mul, neg_one_sq, one_pow,
        one_mul, one_pow, mul_one]
    rw [hsum, ← add_pow]
    norm_num
  rw [hT_eq]
  -- 4. (-3)^h = legendreSym p (-3) = jacobiSym p 3
  have hleg : ((-3 : ℤ) : ZMod p) ^ (p / 2) = (legendreSym p (-3) : ZMod p) := by
    have := legendreSym.eq_pow p (-3)
    simpa using this.symm
  have hpdiv2 : p / 2 = h := by omega
  rw [hpdiv2] at hleg
  have hcast3 : ((-3 : ℤ) : ZMod p) = (-3 : ZMod p) := by norm_num
  rw [hcast3] at hleg
  rw [hleg]
  -- Show legendreSym p (-3) = jacobiSym p 3 via quadratic reciprocity
  have hrec : legendreSym p (-3) = jacobiSym (p : ℤ) 3 := by
    rw [show (-3 : ℤ) = -1 * 3 by norm_num, legendreSym.mul, legendreSym.at_neg_one (by omega)]
    rw [jacobiSym.legendreSym.to_jacobiSym]
    have hqr : jacobiSym (3 : ℕ) p = (-1) ^ (3 / 2 * (p / 2)) * jacobiSym (p : ℕ) 3 :=
      jacobiSym.quadratic_reciprocity (by decide : Odd 3) hp_odd
    simp only [Nat.cast_ofNat] at hqr
    rw [hqr]
    have hchi : ZMod.χ₄ p = (-1 : ℤ) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hp_odd)
    rw [hchi]
    have h1 : (3 / 2 : ℕ) = 1 := rfl
    rw [h1, one_mul, ← mul_assoc, ← pow_add, show p / 2 + p / 2 = 2 * (p / 2) by omega,
      pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hrec]

lemma T_pow_sub_one_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (r : ℕ) :
    (T (p ^ r - 1) : ZMod p) = (jacobiSym (p : ℤ) 3 : ZMod p) ^ r := by
  have hp : p.Prime := Fact.out
  induction r with
  | zero => simp [T]
  | succ m ih =>
    -- Use Frobenius in (ZMod p)[X]: (X^2 + X + 1)^(p^(m+1) - 1) = (X^2 + X + 1)^(p - 1) * ((X^2 + X + 1)^(p^m - 1))^p
    have hT_coeff : ∀ N : ℕ, (T N : ZMod p) = ((X ^ 2 + X + 1 : (ZMod p)[X]) ^ N).coeff N := by
      intro N
      have hZ := congr_arg (Int.cast : ℤ → ZMod p) (T_eq_coeff N)
      have hmap : ((X ^ 2 + X + 1 : ℤ[X]) ^ N).map (Int.castRingHom (ZMod p)) =
          (X ^ 2 + X + 1 : (ZMod p)[X]) ^ N := by
        simp [Polynomial.map_pow, Polynomial.map_add]
      rw [← hmap, Polynomial.coeff_map]
      simpa using hZ
    rw [hT_coeff (p ^ (m + 1) - 1)]
    conv_rhs => rw [pow_succ']
    rw [← ih, ← T_p_sub_one_zmod hp3, hT_coeff (p - 1), hT_coeff (p ^ m - 1)]
    have hexp : p ^ (m + 1) - 1 = (p - 1) + p * (p ^ m - 1) := by
      have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      zify [h1, Nat.one_le_pow (m + 1) p hp.pos, hp.pos]
      rw [pow_succ']; ring
    set Q : (ZMod p)[X] := (X ^ 2 + X + 1 : (ZMod p)[X]) ^ (p - 1)
    set R : (ZMod p)[X] := (X ^ 2 + X + 1 : (ZMod p)[X]) ^ (p ^ m - 1)
    have hpow_eq : (X ^ 2 + X + 1 : (ZMod p)[X]) ^ (p ^ (m + 1) - 1) = Q * R ^ p := by
      rw [hexp, pow_add, mul_comm p, pow_mul]
    rw [hpow_eq, Polynomial.coeff_mul]
    have hRp : ∀ (P : (ZMod p)[X]) (j : ℕ), (P ^ p).coeff j = if p ∣ j then P.coeff (j / p) else 0 := by
      intro P
      induction P using Polynomial.induction_on' with
      | add f g hf hg =>
        intro j
        rw [add_pow_char, Polynomial.coeff_add, hf j, hg j, Polynomial.coeff_add]
        split_ifs <;> simp
      | monomial k c =>
        intro j
        rw [Polynomial.monomial_pow, ZMod.pow_card, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
        by_cases h1 : k * p = j
        · have hdiv : p ∣ j := ⟨k, by linarith⟩
          have hq : k = j / p := by rw [← h1, Nat.mul_div_cancel k hp.pos]
          rw [if_pos h1, if_pos hdiv, if_pos hq]
        · by_cases hdiv : p ∣ j
          · have hq : k ≠ j / p := by
              intro heq
              rcases hdiv with ⟨t, rfl⟩
              rw [Nat.mul_div_cancel_left t hp.pos] at heq
              exact h1 (by rw [heq, mul_comm])
            simp [h1, hdiv, hq]
          · simp [h1, hdiv]
    have hdegQ : Q.natDegree ≤ 2 * (p - 1) := by
      calc Q.natDegree ≤ (p - 1) * (X ^ 2 + X + 1 : (ZMod p)[X]).natDegree := Polynomial.natDegree_pow_le
        _ ≤ (p - 1) * 2 := by
            apply Nat.mul_le_mul_left
            compute_degree!
        _ = 2 * (p - 1) := by ring
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Q.coeff a * (R ^ p).coeff b)]
    rw [Finset.sum_eq_single (p - 1)]
    · have hsub : p ^ (m + 1) - 1 - (p - 1) = p * (p ^ m - 1) := by omega
      rw [hsub, hRp R (p * (p ^ m - 1)), if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp.pos]
    · intro a ha hne
      rw [mem_range] at ha
      rw [hRp R (p ^ (m + 1) - 1 - a)]
      split_ifs with hdiv
      · rcases hdiv with ⟨t, ht⟩
        have hQ0 : Q.coeff a = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have h1 : a + p * t = (p - 1) + p * (p ^ m - 1) := by omega
          by_contra hle
          have ha_le : a ≤ 2 * (p - 1) := by omega
          have hmod : a % p = (p - 1) % p := by
            have hm := congr_arg (· % p) h1
            simp only [Nat.add_mul_mod_self_left] at hm
            exact hm
          rw [Nat.mod_eq_of_lt (show p - 1 < p by omega)] at hmod
          have ha_eq : a = p - 1 := by
            have hdm := Nat.div_add_mod a p
            have hq : a / p = 0 := by
              by_contra hq0
              have : 1 ≤ a / p := Nat.pos_of_ne_zero hq0
              have : p * (a / p) ≥ p := Nat.le_mul_of_pos_right p this
              omega
            rw [hq, mul_zero, zero_add] at hdm
            omega
          exact hne ha_eq
        rw [hQ0, zero_mul]
      · rw [mul_zero]
    · intro hnot
      exfalso; apply hnot
      rw [mem_range]; omega

end OMA.P_oeis_a277640

theorem OMA.solution : type_of% @OMA.S_oeis_a277640.main := by
  open OMA.S_oeis_a277640 OMA.P_oeis_a277640 in
  constructor
  · intro p hp hp3 n hn
    have : Fact p.Prime := ⟨hp⟩
    have h1 := thm_1_1 (p := p) (n := n) hp3 hn
    rw [qcong_iff_pmul] at h1
    rw [← pmul_zero_iff]
    have hnd3 : ¬ 3 ∣ p := by
      intro h; rcases hp.eq_one_or_self_of_dvd 3 h with h1' | h2' <;> omega
    have h3Z : ¬ (p : ℤ) ∣ 3 := by
      intro h; have hd : p ∣ 3 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
    have h2Z : ¬ (p : ℤ) ∣ 2 := by
      intro h; have hd : p ∣ 2 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
    have h6Z : ¬ (p : ℤ) ∣ 6 := by
      intro h
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp (show (p : ℤ) ∣ 2 * 3 by simpa using h) with h1' | h2'
      · exact h2Z h1'
      · exact h3Z h2'
    have h13 : PMul p 0 (1 / 3 : ℚ) := by simpa using pmul_div_unit_int hp (pmul_nat hp 1) h3Z
    have hB : PMul p 0 ((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) :=
      bernoulli_poly_isPInt hp hp3 h13
    have hrhs : PMul p 0 ((T (n - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) := by
      have hT6 : PMul p 0 ((T (n - 1) : ℚ) / 6) := pmul_div_unit_int hp (pmul_nat hp _) h6Z
      simpa using pmul_mul hp (pmul_mul hp hT6 (pmul_int hp _)) hB
    exact pmul_of_congr_right hp h1 hrhs
  · intro p hp hp3 k hk
    have : Fact p.Prime := ⟨hp⟩
    have hn : 1 ≤ p ^ (k - 1) := Nat.one_le_pow (k - 1) p hp.pos
    have h1 := thm_1_1 (p := p) (n := p ^ (k - 1)) hp3 hn
    have hpow_eq : p * p ^ (k - 1) = p ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpow2_eq : ((p : ℚ) * (p ^ (k - 1) : ℕ)) ^ 2 = (p : ℚ) ^ (2 * k) := by
      have h1' : (p : ℚ) * (p ^ (k - 1) : ℕ) = (p : ℚ) ^ k := by
        exact_mod_cast hpow_eq
      rw [h1', ← pow_mul, mul_comm]
    rw [hpow_eq, hpow2_eq] at h1
    rw [qcong_iff_pmul] at h1 ⊢
    -- Compare the two RHS values in ZMod p using T_pow_sub_one_zmod
    have h3Z : ¬ (p : ℤ) ∣ 3 := by
      intro h; have hd : p ∣ 3 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
    have h2Z : ¬ (p : ℤ) ∣ 2 := by
      intro h; have hd : p ∣ 2 := Int.natCast_dvd_natCast.mp h; have := Nat.le_of_dvd (by decide) hd; omega
    have h6Z : ¬ (p : ℤ) ∣ 6 := by
      intro h
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_mul.mp (show (p : ℤ) ∣ 2 * 3 by simpa using h) with h1' | h2'
      · exact h2Z h1'
      · exact h3Z h2'
    have h13 : PMul p 0 (1 / 3 : ℚ) := by simpa using pmul_div_unit_int hp (pmul_nat hp 1) h3Z
    have hB : PMul p 0 ((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) :=
      bernoulli_poly_isPInt hp hp3 h13
    have h16 : PMul p 0 (1 / 6 : ℚ) := by simpa using pmul_div_unit_int hp (pmul_nat hp 1) h6Z
    have hTdiff : PMul p 1 ((T (p ^ (k - 1) - 1) : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) -
        (jacobiSym ((p : ℤ) ^ k) 3 : ℚ)) := by
      have h0 : PMul p 0 ((T (p ^ (k - 1) - 1) : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) -
          (jacobiSym ((p : ℤ) ^ k) 3 : ℚ)) :=
        pmul_sub hp (by simpa using pmul_mul hp (pmul_nat hp _) (pmul_int hp _)) (pmul_int hp _)
      rw [pmul_one_iff_toZMod_eq_zero h0,
        toZMod_sub (by simpa using pmul_mul hp (pmul_nat hp _) (pmul_int hp _)) (pmul_int hp _),
        toZMod_mul (pmul_nat hp _) (pmul_int hp _), toZMod_nat, toZMod_int, toZMod_int,
        T_pow_sub_one_zmod hp3 (k - 1), jacobiSym.pow_left]
      push_cast
      rw [← pow_succ, show k - 1 + 1 = k by omega, sub_self]
    have h2 : PMul p 1
        ((T (p ^ (k - 1) - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
            (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ) -
          1 / 6 * (jacobiSym ((p : ℤ) ^ k) 3 : ℚ) *
            (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) := by
      have hfac : (T (p ^ (k - 1) - 1) : ℚ) / 6 * (jacobiSym (p : ℤ) 3 : ℚ) *
            (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ) -
          1 / 6 * (jacobiSym ((p : ℤ) ^ k) 3 : ℚ) *
            (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ) =
          (1 / 6 : ℚ) * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ) *
            ((T (p ^ (k - 1) - 1) : ℚ) * (jacobiSym (p : ℤ) 3 : ℚ) -
              (jacobiSym ((p : ℤ) ^ k) 3 : ℚ)) := by ring
      rw [hfac]
      simpa [zero_add] using pmul_mul hp (by simpa using pmul_mul hp h16 hB) hTdiff
    have hcomb := pmul_add hp h1 h2
    simpa [sub_add_sub_cancel] using hcomb

