import OMAReductions.R_mo_38356_R1

/-!
# Proof of `OMA.R_mo_38356_R1.H1`: an elliptic curve over `ℚ` of Mordell–Weil rank at least `2`

Credit: @bigdegenenergy

We prove that the elliptic curve `E : y^2 = x^3 + 24 * x^2 + 119 * x` over `ℚ` has
Mordell–Weil rank at least `2`, witnessed by the two `ℤ`-linearly independent rational points
`P₁ = (-68/9, 170/27)` and `P₂ = (7/9, 280/27)`.

Key steps:
1. Define the `3`-adic subgroup `S ⊆ E(ℚ)` consisting of `0` and affine points `(x, y)` with
   `x ≠ 0` and `padicValRat 3 x < 0`. Using elementary `3`-adic valuations and the mod-`3`
   congruence `3^(2k) * x ≡ 1 (mod 3)`, we show that `S` is closed under negation and addition,
   and that every affine point in `S` satisfies `y ≠ 0` (so `S` has no nontrivial `2`-torsion).
2. From `WeierstrassCurve.Affine.addPolynomial_slope` evaluated at `0`, we obtain the `2`-descent
   identity `x₁ * x₂ * x₃ = (y₁ - x₁ * ℓ)^2`. This yields two additive group homomorphisms
   `φ₁, φ₂ : S →+ ZMod 2` recording `sign(x)` and `padicValRat 7 x mod 2`, which map
   `P₁ ↦ (1, 0)` and `P₂ ↦ (0, 1)`.
3. By strong induction on `a.natAbs + b.natAbs`, any `ℤ`-linear relation `a • P₁ + b • P₂ = 0`
   must have `2 ∣ a` and `2 ∣ b` (via `φ₁, φ₂`), and dividing by `2` (via no `2`-torsion in `S`)
   forces `a = b = 0`. Thus `![P₁, P₂]` is `ℤ`-linearly independent, giving
   `(2 : Cardinal) ≤ Module.rank ℤ E.toAffine.Point`.
-/

namespace OMA.P_mo_38356_R1_H1

open WeierstrassCurve

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The elliptic curve `E : y^2 = x^3 + 24 * x^2 + 119 * x` over `ℚ`. -/
def E : WeierstrassCurve ℚ := ⟨0, 24, 0, 119, 0⟩

lemma E_Δ : E.Δ = 22657600 := by
  simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

lemma E_isElliptic : E.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, E_Δ]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

lemma E_equation_iff (x y : ℚ) :
    E.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 24 * x ^ 2 + 119 * x := by
  simp [E, WeierstrassCurve.Affine.equation_iff]

lemma E_negY (x y : ℚ) : E.toAffine.negY x y = -y := by
  simp [E, WeierstrassCurve.Affine.negY]

lemma E_addX (x₁ x₂ ℓ : ℚ) : E.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - 24 - x₁ - x₂ := by
  simp [E, WeierstrassCurve.Affine.addX]

lemma E_slope_of_X_ne {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ≠ x₂) :
    E.toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
  WeierstrassCurve.Affine.slope_of_X_ne hx

lemma E_slope_of_Y_add_ne_zero {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hy : y₁ + y₂ ≠ 0) :
    E.toAffine.slope x₁ x₂ y₁ y₂ =
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 24 * (x₁ + x₂) + 119) / (y₁ + y₂) := by
  rw [E_equation_iff] at h₁ h₂
  by_cases hx : x₁ = x₂
  · subst hx
    have hny : y₁ ≠ E.toAffine.negY x₁ y₂ := by
      rw [E_negY]
      intro h
      exact hy (by linarith)
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
    have hy12 : y₁ = y₂ := by
      have : (y₁ - y₂) * (y₁ + y₂) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy
    subst hy12
    simp [E, WeierstrassCurve.Affine.negY]
    ring
  · rw [E_slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp
    nlinarith

/-- The 2-descent identity `x₁ * x₂ * x₃ = (y₁ - x₁ * ℓ)^2` on `E`. -/
lemma E_mul_addX_eq_sq {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) :
    x₁ * x₂ * E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) =
      (y₁ - x₁ * E.toAffine.slope x₁ x₂ y₁ y₂) ^ 2 := by
  have hpoly := WeierstrassCurve.Affine.addPolynomial_slope h₁ h₂ hxy
  have heval := congrArg (Polynomial.eval 0) hpoly
  rw [WeierstrassCurve.Affine.addPolynomial_eq] at heval
  set ℓ := E.toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := E.toAffine.addX x₁ x₂ ℓ
  simp [E, Cubic.toPoly] at heval
  linarith

/-! ### Elementary `p`-adic valuation helpers -/

/-- `valGe p m q` means `q = 0` or `padicValRat p q ≥ m`. -/
def valGe (p : ℕ) (m : ℤ) (q : ℚ) : Prop :=
  q ≠ 0 → m ≤ padicValRat p q

lemma valGe_zero (p : ℕ) (m : ℤ) : valGe p m 0 := fun h => absurd rfl h

lemma valGe_mono {p : ℕ} {m₁ m₂ : ℤ} {q : ℚ} (hm : m₁ ≤ m₂) (hq : valGe p m₂ q) :
    valGe p m₁ q :=
  fun h => le_trans hm (hq h)

lemma valGe_of_eq {p : ℕ} {m : ℤ} {q : ℚ} (h : padicValRat p q = m) : valGe p m q :=
  fun _ => le_of_eq h.symm

lemma valGe_neg {p : ℕ} {m : ℤ} {q : ℚ} (hq : valGe p m q) : valGe p m (-q) := by
  intro h
  rw [padicValRat.neg]
  exact hq (neg_ne_zero.mp h)

lemma valGe_add {p : ℕ} [Fact p.Prime] {m : ℤ} {q r : ℚ}
    (hq : valGe p m q) (hr : valGe p m r) : valGe p m (q + r) := by
  intro hqr
  by_cases hq0 : q = 0
  · subst hq0; simpa using hr (by simpa using hqr)
  · by_cases hr0 : r = 0
    · subst hr0; simpa using hq (by simpa using hqr)
    · exact le_trans (le_min (hq hq0) (hr hr0)) (padicValRat.min_le_padicValRat_add hqr)

lemma valGe_sub {p : ℕ} [Fact p.Prime] {m : ℤ} {q r : ℚ}
    (hq : valGe p m q) (hr : valGe p m r) : valGe p m (q - r) := by
  rw [sub_eq_add_neg]
  exact valGe_add hq (valGe_neg hr)

lemma valGe_mul {p : ℕ} [Fact p.Prime] {m₁ m₂ : ℤ} {q r : ℚ}
    (hq : valGe p m₁ q) (hr : valGe p m₂ r) : valGe p (m₁ + m₂) (q * r) := by
  intro hqr
  have hq0 : q ≠ 0 := left_ne_zero_of_mul hqr
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hqr
  rw [padicValRat.mul hq0 hr0]
  exact add_le_add (hq hq0) (hr hr0)

lemma valGe_div_of_eq {p : ℕ} [Fact p.Prime] {m₁ m₂ : ℤ} {q r : ℚ}
    (hq : valGe p m₁ q) (hr0 : r ≠ 0) (hr : padicValRat p r = m₂) :
    valGe p (m₁ - m₂) (q / r) := by
  intro hqr
  have hq0 : q ≠ 0 := fun h => hqr (by simp [h])
  rw [padicValRat.div hq0 hr0, hr]
  exact sub_le_sub_right (hq hq0) m₂

/-- Strict ultrametric domination: if `v_p(q) = m` and `v_p(r) ≥ m + 1`, then
`q + r ≠ 0` and `v_p(q + r) = m`. -/
lemma add_ne_zero_and_val_eq_of_lt {p : ℕ} [Fact p.Prime] {m : ℤ} {q r : ℚ}
    (hq0 : q ≠ 0) (hq : padicValRat p q = m) (hr : valGe p (m + 1) r) :
    q + r ≠ 0 ∧ padicValRat p (q + r) = m := by
  by_cases hr0 : r = 0
  · subst hr0; simp [hq0, hq]
  · have hlt : padicValRat p q < padicValRat p r := by
      have := hr hr0
      omega
    have hqr : q + r ≠ 0 := by
      intro h
      have hqeq : q = -r := eq_neg_of_add_eq_zero_left h
      have : padicValRat p q = padicValRat p r := by rw [hqeq, padicValRat.neg]
      omega
    refine ⟨hqr, ?_⟩
    rw [padicValRat.add_eq_min hqr hq0 hr0 (ne_of_lt hlt)]
    omega

lemma padicValRat_three_pow (n : ℕ) : padicValRat 3 ((3 : ℚ) ^ n) = (n : ℤ) := by
  rw [padicValRat.pow]
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by
    exact_mod_cast padicValRat.self (p := 3) (by decide)
  rw [h3, mul_one]

lemma padicValRat_three_two : padicValRat 3 (2 : ℚ) = 0 := by
  have h : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  exact_mod_cast h

lemma padicValRat_three_24 : padicValRat 3 (24 : ℚ) = 1 := by
  have h24 : (24 : ℚ) = 3 * 8 := by norm_num
  rw [h24, padicValRat.mul (by norm_num) (by norm_num)]
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by
    exact_mod_cast padicValRat.self (p := 3) (by decide)
  have h8 : padicValRat 3 (8 : ℚ) = 0 := by
    have : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact_mod_cast this
  omega

lemma padicValRat_three_119 : padicValRat 3 (119 : ℚ) = 0 := by
  have h : padicValNat 3 119 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  exact_mod_cast h

/-- If `r ≠ 0` and `padicValRat 3 r = 0`, then `3 ∣ (r^2 - 1)` in `ℤ_(3)`, i.e. `valGe 3 1 (r^2 - 1)`. -/
lemma valGe_three_one_sq_sub_one {r : ℚ} (hr0 : r ≠ 0) (hr : padicValRat 3 r = 0) :
    valGe 3 1 (r ^ 2 - 1) := by
  intro hne
  have hdef : (0 : ℤ) = (padicValNat 3 r.num.natAbs : ℤ) - (padicValNat 3 r.den : ℤ) := by
    have h := padicValRat_def 3 r
    rw [hr] at h
    exact h
  have hnum0 : r.num ≠ 0 := Rat.num_ne_zero.mpr hr0
  have hden0 : r.den ≠ 0 := r.den_nz
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have hndvd_both : ¬((3 : ℕ) ∣ r.num.natAbs ∧ (3 : ℕ) ∣ r.den) := by
    intro ⟨h1, h2⟩
    have h3 : (3 : ℕ) ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at h3
    exact absurd h3 (by decide)
  have dvd_of_pos : ∀ {n : ℕ}, 0 < padicValNat 3 n → (3 : ℕ) ∣ n := by
    intro n hpos
    by_contra hndvd
    have h0 := padicValNat.eq_zero_of_not_dvd hndvd
    omega
  have hval_num : padicValNat 3 r.num.natAbs = 0 := by
    by_contra hpos
    have hgt : 0 < padicValNat 3 r.num.natAbs := Nat.pos_of_ne_zero hpos
    have hden_gt : 0 < padicValNat 3 r.den := by omega
    exact hndvd_both ⟨dvd_of_pos hgt, dvd_of_pos hden_gt⟩
  have hval_den : padicValNat 3 r.den = 0 := by omega
  have hndvd_num : ¬((3 : ℤ) ∣ r.num) := by
    intro h
    have hnat : (3 : ℕ) ∣ r.num.natAbs := Int.natCast_dvd.mp h
    have hpos : 0 < padicValNat 3 r.num.natAbs :=
      one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hnum0) hnat
    omega
  have hndvd_den : ¬((3 : ℤ) ∣ (r.den : ℤ)) := by
    intro h
    have hnat : (3 : ℕ) ∣ r.den := Int.natCast_dvd_natCast.mp h
    have hpos : 0 < padicValNat 3 r.den := one_le_padicValNat_of_dvd hden0 hnat
    omega
  have hdvd_diff : (3 : ℤ) ∣ r.num ^ 2 - (r.den : ℤ) ^ 2 := by
    have hn3 : r.num % 3 = 1 ∨ r.num % 3 = 2 := by omega
    have hd3 : (r.den : ℤ) % 3 = 1 ∨ (r.den : ℤ) % 3 = 2 := by omega
    have hmod : (r.num ^ 2 - (r.den : ℤ) ^ 2) % 3 = 0 := by
      rcases hn3 with hn | hn <;> rcases hd3 with hd | hd <;>
        simp [sq, Int.sub_emod, Int.mul_emod, hn, hd]
    exact Int.dvd_of_emod_eq_zero hmod
  have hrew : r ^ 2 - 1 = ((r.num ^ 2 - (r.den : ℤ) ^ 2 : ℤ) : ℚ) / ((r.den : ℚ) ^ 2) := by
    have hq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have hdq : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden0
    conv_lhs => rw [hq]
    push_cast
    field_simp
  have hdiff_ne : (r.num ^ 2 - (r.den : ℤ) ^ 2 : ℤ) ≠ 0 := by
    intro h
    apply hne
    rw [hrew, h]
    simp
  rw [hrew, padicValRat.div (Int.cast_ne_zero.mpr hdiff_ne) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hden0))]
  rw [padicValRat.of_int, padicValRat.pow]
  have hden_rat : padicValRat 3 (r.den : ℚ) = 0 := by
    rw [← padicValRat_of_nat]
    exact_mod_cast hval_den
  rw [hden_rat, mul_zero, sub_zero]
  have hnat_dvd : (3 : ℕ) ∣ (r.num ^ 2 - (r.den : ℤ) ^ 2).natAbs := Int.natCast_dvd.mp hdvd_diff
  have hge1 : 1 ≤ padicValNat 3 (r.num ^ 2 - (r.den : ℤ) ^ 2).natAbs :=
    one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hdiff_ne) hnat_dvd
  exact_mod_cast hge1

/-! ### Structure of points in the 3-adic kernel `S` -/

/-- Any affine point `(x, y)` on `E` with `x ≠ 0` and `padicValRat 3 x < 0` has `y ≠ 0`,
`padicValRat 3 x = -2k`, `padicValRat 3 y = -3k` for some `k ≥ 1`, and
`3^(2k) * x ≡ 1 (mod 3)` in `ℤ_(3)`. -/
lemma three_adic_structure {x y : ℚ}
    (heq : E.toAffine.Equation x y) (hx0 : x ≠ 0) (hvx : padicValRat 3 x < 0) :
    y ≠ 0 ∧ ∃ k : ℕ, 1 ≤ k ∧
      padicValRat 3 x = -2 * (k : ℤ) ∧
      padicValRat 3 y = -3 * (k : ℤ) ∧
      valGe 3 1 ((3 : ℚ) ^ (2 * k) * x - 1) := by
  rw [E_equation_iff] at heq
  set vx := padicValRat 3 x
  have hx3_0 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
  have hvx3 : padicValRat 3 (x ^ 3) = 3 * vx := by
    rw [padicValRat.pow]; ring
  have h24 : valGe 3 (3 * vx + 1) (24 * x ^ 2) := by
    intro h
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hx0), padicValRat_three_24, padicValRat.pow]
    omega
  have h119 : valGe 3 (3 * vx + 1) (119 * x) := by
    intro h
    rw [padicValRat.mul (by norm_num) hx0, padicValRat_three_119]
    omega
  have hdom := add_ne_zero_and_val_eq_of_lt hx3_0 hvx3 (valGe_add h24 h119)
  have hrhs_eq : x ^ 3 + (24 * x ^ 2 + 119 * x) = y ^ 2 := by linarith
  rw [hrhs_eq] at hdom
  have hy0 : y ≠ 0 := fun h => hdom.1 (by simp [h])
  have hvy_eq : 2 * padicValRat 3 y = 3 * vx := by
    have := hdom.2
    rw [padicValRat.pow] at this
    push_cast at this
    linarith
  set m : ℤ := vx - padicValRat 3 y
  have hm_pos : 1 ≤ m := by omega
  set k : ℕ := m.toNat
  have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k := by omega
  have hvx_k : padicValRat 3 x = -2 * (k : ℤ) := by omega
  have hvy_k : padicValRat 3 y = -3 * (k : ℤ) := by omega
  refine ⟨hy0, k, hk1, hvx_k, hvy_k, ?_⟩
  set u : ℚ := (3 : ℚ) ^ (2 * k) * x
  set v : ℚ := (3 : ℚ) ^ (3 * k) * y
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hx0
  have hv0 : v ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hy0
  have hvu : padicValRat 3 u = 0 := by
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) hx0, padicValRat_three_pow, hvx_k]
    push_cast; ring
  have hvv : padicValRat 3 v = 0 := by
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) hy0, padicValRat_three_pow, hvy_k]
    push_cast; ring
  have huv_eq : v ^ 2 - u ^ 3 =
      24 * (3 : ℚ) ^ (2 * k) * u ^ 2 + 119 * (3 : ℚ) ^ (4 * k) * u := by
    dsimp [u, v]
    have hpow1 : ((3 : ℚ) ^ (3 * k)) ^ 2 = (3 : ℚ) ^ (6 * k) := by rw [← pow_mul]; congr 1; ring
    have hpow2 : ((3 : ℚ) ^ (2 * k)) ^ 3 = (3 : ℚ) ^ (6 * k) := by rw [← pow_mul]; congr 1; ring
    have hpow3 : (3 : ℚ) ^ (2 * k) * ((3 : ℚ) ^ (2 * k)) ^ 2 = (3 : ℚ) ^ (6 * k) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hpow4 : (3 : ℚ) ^ (4 * k) * (3 : ℚ) ^ (2 * k) = (3 : ℚ) ^ (6 * k) := by
      rw [← pow_add]; congr 1; ring
    calc
      ((3 : ℚ) ^ (3 * k) * y) ^ 2 - ((3 : ℚ) ^ (2 * k) * x) ^ 3
          = (3 : ℚ) ^ (6 * k) * (y ^ 2 - x ^ 3) := by
            rw [mul_pow, mul_pow, hpow1, hpow2]; ring
      _ = (3 : ℚ) ^ (6 * k) * (24 * x ^ 2 + 119 * x) := by rw [show y ^ 2 - x ^ 3 = 24 * x ^ 2 + 119 * x by linarith]
      _ = 24 * (3 : ℚ) ^ (2 * k) * ((3 : ℚ) ^ (2 * k) * x) ^ 2 +
          119 * (3 : ℚ) ^ (4 * k) * ((3 : ℚ) ^ (2 * k) * x) := by
            rw [mul_pow]
            calc
              (3 : ℚ) ^ (6 * k) * (24 * x ^ 2 + 119 * x)
                  = 24 * ((3 : ℚ) ^ (2 * k) * ((3 : ℚ) ^ (2 * k)) ^ 2) * x ^ 2 +
                    119 * ((3 : ℚ) ^ (4 * k) * (3 : ℚ) ^ (2 * k)) * x := by
                      rw [hpow3, hpow4]; ring
              _ = _ := by ring
  have h1 : valGe 3 1 (v ^ 2 - 1) := valGe_three_one_sq_sub_one hv0 hvv
  have h2 : valGe 3 1 (u * (u ^ 2 - 1)) := by
    have h := valGe_mul (valGe_of_eq hvu) (valGe_three_one_sq_sub_one hu0 hvu)
    simpa using h
  have h3 : valGe 3 1 (v ^ 2 - u ^ 3) := by
    rw [huv_eq]
    have ht1 : valGe 3 1 (24 * (3 : ℚ) ^ (2 * k) * u ^ 2) := by
      have ha : valGe 3 (1 + (2 * k : ℕ)) (24 * (3 : ℚ) ^ (2 * k)) :=
        valGe_mul (valGe_of_eq padicValRat_three_24) (valGe_of_eq (padicValRat_three_pow (2 * k)))
      have hb : valGe 3 0 (u ^ 2) := by
        rw [show (0 : ℤ) = 0 + 0 by ring, sq]
        exact valGe_mul (valGe_of_eq hvu) (valGe_of_eq hvu)
      exact valGe_mono (by omega) (valGe_mul ha hb)
    have ht2 : valGe 3 1 (119 * (3 : ℚ) ^ (4 * k) * u) := by
      have ha : valGe 3 (0 + (4 * k : ℕ)) (119 * (3 : ℚ) ^ (4 * k)) :=
        valGe_mul (valGe_of_eq padicValRat_three_119) (valGe_of_eq (padicValRat_three_pow (4 * k)))
      exact valGe_mono (by omega) (valGe_mul ha (valGe_of_eq hvu))
    exact valGe_add ht1 ht2
  have hid : u - 1 = (v ^ 2 - 1) - (v ^ 2 - u ^ 3) - u * (u ^ 2 - 1) := by ring
  rw [hid]
  exact valGe_sub (valGe_sub h1 h3) h2

/-- Closure of `{x ≠ 0 ∧ padicValRat 3 x < 0}` under Weierstrass addition `addX`. -/
lemma three_adic_addX_lt_zero {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hx₁0 : x₁ ≠ 0) (hvx₁ : padicValRat 3 x₁ < 0)
    (hx₂0 : x₂ ≠ 0) (hvx₂ : padicValRat 3 x₂ < 0)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) :
    let x₃ := E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂)
    x₃ ≠ 0 ∧ padicValRat 3 x₃ < 0 := by
  intro x₃
  set ℓ := E.toAffine.slope x₁ x₂ y₁ y₂
  rcases three_adic_structure h₁ hx₁0 hvx₁ with ⟨hy₁0, k₁, hk₁, hvx₁k, hvy₁k, hu₁⟩
  rcases three_adic_structure h₂ hx₂0 hvx₂ with ⟨hy₂0, k₂, hk₂, hvx₂k, hvy₂k, hu₂⟩
  have hprod : x₁ * x₂ * x₃ = (y₁ - x₁ * ℓ) ^ 2 := E_mul_addX_eq_sq h₁ h₂ hxy
  -- Case split on k₁ vs k₂
  rcases lt_trichotomy k₁ k₂ with hlt | heq_k | hgt
  · -- Case 1: k₁ < k₂
    have hx_ne : x₁ ≠ x₂ := by
      intro h; subst h; omega
    have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := E_slope_of_X_ne hx_ne
    have hsub_x : x₁ - x₂ ≠ 0 ∧ padicValRat 3 (x₁ - x₂) = -2 * (k₂ : ℤ) := by
      have h := add_ne_zero_and_val_eq_of_lt (neg_ne_zero.mpr hx₂0)
        (by rw [padicValRat.neg, hvx₂k])
        (valGe_mono (by omega) (valGe_of_eq hvx₁k))
      rw [show -x₂ + x₁ = x₁ - x₂ by ring] at h
      exact h
    have hterm1_val : padicValRat 3 (x₁ * y₂) = -2 * (k₁ : ℤ) - 3 * (k₂ : ℤ) := by
      rw [padicValRat.mul hx₁0 hy₂0, hvx₁k, hvy₂k]; ring
    have hterm2_val : padicValRat 3 (-(x₂ * y₁)) = -2 * (k₂ : ℤ) - 3 * (k₁ : ℤ) := by
      rw [padicValRat.neg, padicValRat.mul hx₂0 hy₁0, hvx₂k, hvy₁k]; ring
    have hnum : x₁ * y₂ - x₂ * y₁ ≠ 0 ∧
        padicValRat 3 (x₁ * y₂ - x₂ * y₁) = -2 * (k₁ : ℤ) - 3 * (k₂ : ℤ) := by
      have h := add_ne_zero_and_val_eq_of_lt (mul_ne_zero hx₁0 hy₂0) hterm1_val
        (valGe_mono (by omega) (valGe_of_eq hterm2_val))
      simpa [sub_eq_add_neg] using h
    have hμ_eq : y₁ - x₁ * ℓ = (x₁ * y₂ - x₂ * y₁) / (x₁ - x₂) := by
      rw [hℓ]
      have : x₁ - x₂ ≠ 0 := hsub_x.1
      field_simp; ring
    have hμ0 : y₁ - x₁ * ℓ ≠ 0 := by
      rw [hμ_eq]; exact div_ne_zero hnum.1 hsub_x.1
    have hvμ : padicValRat 3 (y₁ - x₁ * ℓ) = -2 * (k₁ : ℤ) - (k₂ : ℤ) := by
      rw [hμ_eq, padicValRat.div hnum.1 hsub_x.1, hnum.2, hsub_x.2]; ring
    have hx₃0 : x₃ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hprod
      exact hμ0 (sq_eq_zero_iff.mp hprod.symm)
    have hvprod : padicValRat 3 (x₁ * x₂ * x₃) = 2 * padicValRat 3 (y₁ - x₁ * ℓ) := by
      rw [hprod, padicValRat.pow]
      norm_cast
    rw [padicValRat.mul (mul_ne_zero hx₁0 hx₂0) hx₃0, padicValRat.mul hx₁0 hx₂0,
      hvx₁k, hvx₂k, hvμ] at hvprod
    exact ⟨hx₃0, by omega⟩
  · -- Case 2: k₁ = k₂
    subst heq_k
    set k := k₁
    set d₁ := (3 : ℚ) ^ (2 * k) * x₁ - 1
    set d₂ := (3 : ℚ) ^ (2 * k) * x₂ - 1
    have hpow_ne : (3 : ℚ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    -- (1) valGe 3 (-2k + 1) (x₁ - x₂)
    have hdx : valGe 3 (-2 * (k : ℤ) + 1) (x₁ - x₂) := by
      have hrew : x₁ - x₂ = (d₁ - d₂) / (3 : ℚ) ^ (2 * k) := by
        dsimp [d₁, d₂]; field_simp; ring
      rw [hrew]
      have h := valGe_div_of_eq (valGe_sub hu₁ hu₂) hpow_ne (padicValRat_three_pow (2 * k))
      exact valGe_mono (by push_cast; omega) h
    -- (2) x₁ + x₂ ≠ 0 and padicValRat 3 (x₁ + x₂) = -2k
    have hsum_x : x₁ + x₂ ≠ 0 ∧ padicValRat 3 (x₁ + x₂) = -2 * (k : ℤ) := by
      have hu_sum : (3 : ℚ) ^ (2 * k) * (x₁ + x₂) = 2 + (d₁ + d₂) := by
        dsimp [d₁, d₂]; ring
      have hdom := add_ne_zero_and_val_eq_of_lt (by norm_num : (2 : ℚ) ≠ 0)
        padicValRat_three_two (valGe_add hu₁ hu₂)
      rw [← hu_sum] at hdom
      have hxsum0 : x₁ + x₂ ≠ 0 := right_ne_zero_of_mul hdom.1
      have hv := hdom.2
      rw [padicValRat.mul hpow_ne hxsum0, padicValRat_three_pow] at hv
      exact ⟨hxsum0, by push_cast at hv; omega⟩
    -- (3) valGe 3 (-4k + 1) (x₁^2 + x₁ * x₂ + x₂^2)
    have hquad_x : valGe 3 (-4 * (k : ℤ) + 1) (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) := by
      have hrew : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 =
          (3 + 3 * (d₁ + d₂) + (d₁ * d₁ + d₁ * d₂ + d₂ * d₂)) / (3 : ℚ) ^ (4 * k) := by
        have h4 : (3 : ℚ) ^ (4 * k) = ((3 : ℚ) ^ (2 * k)) ^ 2 := by
          rw [← pow_mul]; congr 1; ring
        rw [h4]
        dsimp [d₁, d₂]
        field_simp; ring
      have h3v : valGe 3 1 (3 : ℚ) := by
        apply valGe_of_eq
        exact_mod_cast padicValRat.self (p := 3) (by decide)
      have hnum_v : valGe 3 1 (3 + 3 * (d₁ + d₂) + (d₁ * d₁ + d₁ * d₂ + d₂ * d₂)) := by
        refine valGe_add (valGe_add h3v ?_) ?_
        · exact valGe_mono (by omega) (valGe_mul h3v (valGe_add hu₁ hu₂))
        · refine valGe_add (valGe_add ?_ ?_) ?_
          · exact valGe_mono (by omega) (valGe_mul hu₁ hu₁)
          · exact valGe_mono (by omega) (valGe_mul hu₁ hu₂)
          · exact valGe_mono (by omega) (valGe_mul hu₂ hu₂)
      rw [hrew]
      have h := valGe_div_of_eq hnum_v (pow_ne_zero _ (by norm_num)) (padicValRat_three_pow (4 * k))
      exact valGe_mono (by push_cast; omega) h
    -- Split on whether y₁ - y₂ has valuation ≥ -3k + 1
    by_cases hdy : valGe 3 (-3 * (k : ℤ) + 1) (y₁ - y₂)
    · -- Subcase 2a: v₃(y₁ - y₂) ≥ -3k + 1, so v₃(y₁ + y₂) = -3k
      have h2y₁ : 2 * y₁ ≠ 0 := mul_ne_zero (by norm_num) hy₁0
      have hv2y₁ : padicValRat 3 (2 * y₁) = -3 * (k : ℤ) := by
        rw [padicValRat.mul (by norm_num) hy₁0, padicValRat_three_two, hvy₁k]; ring
      have hy_sum := add_ne_zero_and_val_eq_of_lt h2y₁ hv2y₁ (valGe_neg hdy)
      have hy_sum_eq : 2 * y₁ + -(y₁ - y₂) = y₁ + y₂ := by ring
      rw [hy_sum_eq] at hy_sum
      have hℓ_eq : ℓ = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 24 * (x₁ + x₂) + 119) / (y₁ + y₂) :=
        E_slope_of_Y_add_ne_zero h₁ h₂ hy_sum.1
      have hnum_v : valGe 3 (-4 * (k : ℤ) + 1)
          (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 24 * (x₁ + x₂) + 119) := by
        refine valGe_add (valGe_add hquad_x ?_) ?_
        · have hv24x : valGe 3 (1 + (-2 * (k : ℤ))) (24 * (x₁ + x₂)) :=
            valGe_mul (valGe_of_eq padicValRat_three_24) (valGe_of_eq hsum_x.2)
          exact valGe_mono (by omega) hv24x
        · exact valGe_mono (by omega) (valGe_of_eq padicValRat_three_119)
      have hℓ_v : valGe 3 (-(k : ℤ) + 1) ℓ := by
        rw [hℓ_eq]
        have h := valGe_div_of_eq hnum_v hy_sum.1 hy_sum.2
        exact valGe_mono (by omega) h
      have hℓ2_v : valGe 3 (-2 * (k : ℤ) + 1) (ℓ ^ 2 - 24) := by
        refine valGe_sub ?_ (valGe_mono (by omega) (valGe_of_eq padicValRat_three_24))
        rw [sq]
        exact valGe_mono (by omega) (valGe_mul hℓ_v hℓ_v)
      have hdom := add_ne_zero_and_val_eq_of_lt (neg_ne_zero.mpr hsum_x.1)
        (by rw [padicValRat.neg]; exact hsum_x.2) hℓ2_v
      have hx₃_eq : -(x₁ + x₂) + (ℓ ^ 2 - 24) = x₃ := by
        simp only [x₃, ℓ, E_addX]; ring
      rw [hx₃_eq] at hdom
      exact ⟨hdom.1, by omega⟩
    · -- Subcase 2b: y₁ - y₂ ≠ 0 and v₃(y₁ - y₂) ≤ -3k
      unfold valGe at hdy
      push Not at hdy
      rcases hdy with ⟨hdy0, hdy_lt⟩
      have hx_ne : x₁ ≠ x₂ := by
        intro hx_eq
        apply hxy
        refine ⟨hx_eq, ?_⟩
        rw [E_negY]
        rw [E_equation_iff] at h₁ h₂
        subst hx_eq
        have : (y₁ - y₂) * (y₁ + y₂) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hdy0
        · linarith
      have hℓ_eq : ℓ = (y₁ - y₂) / (x₁ - x₂) := E_slope_of_X_ne hx_ne
      have hdx0 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne
      have hℓ0 : ℓ ≠ 0 := by rw [hℓ_eq]; exact div_ne_zero hdy0 hdx0
      have hvℓ : padicValRat 3 ℓ ≤ -(k : ℤ) - 1 := by
        rw [hℓ_eq, padicValRat.div hdy0 hdx0]
        have := hdx hdx0
        omega
      have hvℓ2 : padicValRat 3 (ℓ ^ 2) ≤ -2 * (k : ℤ) - 2 := by
        rw [padicValRat.pow]; omega
      have hrest : valGe 3 (padicValRat 3 (ℓ ^ 2) + 1) (-24 - x₁ - x₂) := by
        have hbase : valGe 3 (-2 * (k : ℤ)) (-24 - x₁ - x₂) := by
          refine valGe_sub (valGe_sub ?_ (valGe_of_eq hvx₁k)) (valGe_of_eq hvx₂k)
          exact valGe_mono (by omega) (valGe_neg (valGe_of_eq padicValRat_three_24))
        exact valGe_mono (by omega) hbase
      have hdom := add_ne_zero_and_val_eq_of_lt (pow_ne_zero 2 hℓ0) rfl hrest
      have hx₃_eq : ℓ ^ 2 + (-24 - x₁ - x₂) = x₃ := by
        simp only [x₃, ℓ, E_addX]; ring
      rw [hx₃_eq] at hdom
      exact ⟨hdom.1, by omega⟩
  · -- Case 3: k₁ > k₂
    have hx_ne : x₁ ≠ x₂ := by
      intro h; subst h; omega
    have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := E_slope_of_X_ne hx_ne
    have hsub_x : x₁ - x₂ ≠ 0 ∧ padicValRat 3 (x₁ - x₂) = -2 * (k₁ : ℤ) := by
      have h := add_ne_zero_and_val_eq_of_lt hx₁0 hvx₁k
        (valGe_mono (by omega) (valGe_neg (valGe_of_eq hvx₂k)))
      simpa [sub_eq_add_neg] using h
    have hterm1_val : padicValRat 3 (x₁ * y₂) = -2 * (k₁ : ℤ) - 3 * (k₂ : ℤ) := by
      rw [padicValRat.mul hx₁0 hy₂0, hvx₁k, hvy₂k]; ring
    have hterm2_val : padicValRat 3 (-(x₂ * y₁)) = -2 * (k₂ : ℤ) - 3 * (k₁ : ℤ) := by
      rw [padicValRat.neg, padicValRat.mul hx₂0 hy₁0, hvx₂k, hvy₁k]; ring
    have hnum : x₁ * y₂ - x₂ * y₁ ≠ 0 ∧
        padicValRat 3 (x₁ * y₂ - x₂ * y₁) = -2 * (k₂ : ℤ) - 3 * (k₁ : ℤ) := by
      have h := add_ne_zero_and_val_eq_of_lt (neg_ne_zero.mpr (mul_ne_zero hx₂0 hy₁0))
        hterm2_val (valGe_mono (by omega) (valGe_of_eq hterm1_val))
      simpa [sub_eq_add_neg, add_comm] using h
    have hμ_eq : y₁ - x₁ * ℓ = (x₁ * y₂ - x₂ * y₁) / (x₁ - x₂) := by
      rw [hℓ]
      have : x₁ - x₂ ≠ 0 := hsub_x.1
      field_simp; ring
    have hμ0 : y₁ - x₁ * ℓ ≠ 0 := by
      rw [hμ_eq]; exact div_ne_zero hnum.1 hsub_x.1
    have hvμ : padicValRat 3 (y₁ - x₁ * ℓ) = -2 * (k₂ : ℤ) - (k₁ : ℤ) := by
      rw [hμ_eq, padicValRat.div hnum.1 hsub_x.1, hnum.2, hsub_x.2]; ring
    have hx₃0 : x₃ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hprod
      exact hμ0 (sq_eq_zero_iff.mp hprod.symm)
    have hvprod : padicValRat 3 (x₁ * x₂ * x₃) = 2 * padicValRat 3 (y₁ - x₁ * ℓ) := by
      rw [hprod, padicValRat.pow]
      norm_cast
    rw [padicValRat.mul (mul_ne_zero hx₁0 hx₂0) hx₃0, padicValRat.mul hx₁0 hx₂0,
      hvx₁k, hvx₂k, hvμ] at hvprod
    exact ⟨hx₃0, by omega⟩

/-! ### The 3-adic subgroup `S` and absence of 2-torsion -/

/-- Membership predicate for the `3`-adic filtration subgroup `S ⊆ E(ℚ)`. -/
def inS : E.toAffine.Point → Prop
  | .zero => True
  | .some x _ _ => x ≠ 0 ∧ padicValRat 3 x < 0

@[simp] lemma inS_zero : inS 0 := trivial

@[simp] lemma inS_some {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    inS (WeierstrassCurve.Affine.Point.some x y h) ↔ x ≠ 0 ∧ padicValRat 3 x < 0 := Iff.rfl

/-- The `3`-adic subgroup `S = E₁(ℚ₃) ∩ E(ℚ)` of `E(ℚ)`. -/
def S : AddSubgroup E.toAffine.Point where
  carrier := { P | inS P }
  zero_mem' := trivial
  neg_mem' := by
    rintro (_ | ⟨x, y, h⟩) hP
    · change inS (-(0 : E.toAffine.Point))
      rw [neg_zero]
      trivial
    · change inS (-WeierstrassCurve.Affine.Point.some x y h)
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact hP
  add_mem' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) hP hQ
    · change inS ((0 : E.toAffine.Point) + 0); rw [add_zero]; trivial
    · change inS ((0 : E.toAffine.Point) + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      rw [zero_add]; exact hQ
    · change inS (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + (0 : E.toAffine.Point))
      rw [add_zero]; exact hP
    · change inS (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        trivial
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        exact three_adic_addX_lt_zero h₁.1 h₂.1 hP.1 hP.2 hQ.1 hQ.2 hxy

/-- `S` has no nontrivial `2`-torsion. -/
lemma S_no_two_torsion (Q : S) (hQ : (2 : ℤ) • Q = 0) : Q = 0 := by
  ext
  rcases Q with ⟨(_ | ⟨x, y, h⟩), hmem⟩
  · rfl
  · exfalso
    have h2 : WeierstrassCurve.Affine.Point.some x y h +
        WeierstrassCurve.Affine.Point.some x y h = 0 := by
      have hval := congrArg Subtype.val hQ
      simpa [two_zsmul] using hval
    have hneg : WeierstrassCurve.Affine.Point.some x y h =
        -WeierstrassCurve.Affine.Point.some x y h := eq_neg_of_add_eq_zero_left h2
    rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
    have hy_eq : y = E.toAffine.negY x y := by
      injection hneg
    rw [E_negY] at hy_eq
    have hy0 : y = 0 := by linarith
    have hy_ne : y ≠ 0 := (three_adic_structure h.1 hmem.1 hmem.2).1
    exact hy_ne hy0

/-! ### The two `2`-descent homomorphisms `φ₁, φ₂ : S →+ ZMod 2` -/

lemma zmod2_self_add (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

noncomputable def signOf : E.toAffine.Point → ZMod 2
  | .zero => 0
  | .some x _ _ => if x < 0 then 1 else 0

@[simp] lemma signOf_zero : signOf 0 = 0 := rfl

@[simp] lemma signOf_some {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    signOf (WeierstrassCurve.Affine.Point.some x y h) = if x < 0 then 1 else 0 := rfl

noncomputable def val7Of : E.toAffine.Point → ZMod 2
  | .zero => 0
  | .some x _ _ => (padicValRat 7 x : ZMod 2)

@[simp] lemma val7Of_zero : val7Of 0 = 0 := rfl

@[simp] lemma val7Of_some {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    val7Of (WeierstrassCurve.Affine.Point.some x y h) = (padicValRat 7 x : ZMod 2) := rfl

/-- Sign homomorphism `φ₁ : S →+ ZMod 2`, sending `(x, y)` to `1` if `x < 0` and `0` otherwise. -/
noncomputable def φ₁ : S →+ ZMod 2 where
  toFun P := signOf P.1
  map_zero' := rfl
  map_add' := by
    rintro ⟨(_ | ⟨x₁, y₁, h₁⟩), hP⟩ ⟨(_ | ⟨x₂, y₂, h₂⟩), hQ⟩
    · change signOf ((0 : E.toAffine.Point) + 0) = signOf 0 + signOf 0
      simp
    · change signOf ((0 : E.toAffine.Point) + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
        signOf 0 + signOf (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      simp
    · change signOf (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + (0 : E.toAffine.Point)) =
        signOf (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + signOf 0
      simp
    · change signOf (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
        signOf (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        signOf (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2, signOf_zero,
          signOf_some, signOf_some, hxy.1]
        exact (zmod2_self_add _).symm
      · rw [WeierstrassCurve.Affine.Point.add_some hxy, signOf_some, signOf_some, signOf_some]
        set x₃ := E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂)
        have hx₃0 : x₃ ≠ 0 :=
          (three_adic_addX_lt_zero h₁.1 h₂.1 hP.1 hP.2 hQ.1 hQ.2 hxy).1
        have hprod : x₁ * x₂ * x₃ = (y₁ - x₁ * E.toAffine.slope x₁ x₂ y₁ y₂) ^ 2 :=
          E_mul_addX_eq_sq h₁.1 h₂.1 hxy
        have hpos : 0 < x₁ * x₂ * x₃ := by
          have hne : x₁ * x₂ * x₃ ≠ 0 := mul_ne_zero (mul_ne_zero hP.1 hQ.1) hx₃0
          rw [hprod] at hne ⊢
          exact sq_pos_of_ne_zero (fun h => hne (by simp [h]))
        rcases lt_or_gt_of_ne hP.1 with hx1 | hx1 <;>
        rcases lt_or_gt_of_ne hQ.1 with hx2 | hx2 <;>
        rcases lt_or_gt_of_ne hx₃0 with hx3 | hx3
        · exfalso; nlinarith [mul_pos_of_neg_of_neg hx1 hx2]
        · simp [hx1, hx2, not_lt.mpr (le_of_lt hx3)]; decide
        · simp [hx1, not_lt.mpr (le_of_lt hx2), hx3]
        · exfalso; nlinarith [mul_neg_of_neg_of_pos hx1 hx2]
        · simp [not_lt.mpr (le_of_lt hx1), hx2, hx3]
        · exfalso; nlinarith [mul_neg_of_pos_of_neg hx1 hx2]
        · exfalso; nlinarith [mul_pos hx1 hx2]
        · simp [not_lt.mpr (le_of_lt hx1), not_lt.mpr (le_of_lt hx2), not_lt.mpr (le_of_lt hx3)]

/-- `7`-adic parity homomorphism `φ₂ : S →+ ZMod 2`, sending `(x, y)` to `padicValRat 7 x mod 2`. -/
noncomputable def φ₂ : S →+ ZMod 2 where
  toFun P := val7Of P.1
  map_zero' := rfl
  map_add' := by
    rintro ⟨(_ | ⟨x₁, y₁, h₁⟩), hP⟩ ⟨(_ | ⟨x₂, y₂, h₂⟩), hQ⟩
    · change val7Of ((0 : E.toAffine.Point) + 0) = val7Of 0 + val7Of 0
      simp
    · change val7Of ((0 : E.toAffine.Point) + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
        val7Of 0 + val7Of (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      simp
    · change val7Of (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + (0 : E.toAffine.Point)) =
        val7Of (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + val7Of 0
      simp
    · change val7Of (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
        val7Of (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
        val7Of (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
      by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2, val7Of_zero,
          val7Of_some, val7Of_some, hxy.1]
        exact (zmod2_self_add _).symm
      · rw [WeierstrassCurve.Affine.Point.add_some hxy, val7Of_some, val7Of_some, val7Of_some]
        set x₃ := E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂)
        have hx₃0 : x₃ ≠ 0 :=
          (three_adic_addX_lt_zero h₁.1 h₂.1 hP.1 hP.2 hQ.1 hQ.2 hxy).1
        have hprod : x₁ * x₂ * x₃ = (y₁ - x₁ * E.toAffine.slope x₁ x₂ y₁ y₂) ^ 2 :=
          E_mul_addX_eq_sq h₁.1 h₂.1 hxy
        have hv : padicValRat 7 x₁ + padicValRat 7 x₂ + padicValRat 7 x₃ =
            2 * padicValRat 7 (y₁ - x₁ * E.toAffine.slope x₁ x₂ y₁ y₂) := by
          have h := congrArg (padicValRat 7) hprod
          rw [padicValRat.mul (mul_ne_zero hP.1 hQ.1) hx₃0, padicValRat.mul hP.1 hQ.1,
            padicValRat.pow] at h
          exact_mod_cast h
        have hcast : ((padicValRat 7 x₁ + padicValRat 7 x₂ + padicValRat 7 x₃ : ℤ) : ZMod 2) = 0 := by
          rw [hv]
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul]
        push_cast at hcast
        have hadd := congrArg (fun z : ZMod 2 => z + (padicValRat 7 x₃ : ZMod 2)) hcast
        rw [add_assoc, zmod2_self_add, add_zero, zero_add] at hadd
        exact hadd.symm

/-! ### The two rational points `P₁ = (-68/9, 170/27)` and `P₂ = (7/9, 280/27)` -/

lemma hP₁_ns : E.toAffine.Nonsingular (-68 / 9) (170 / 27) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inr ?_⟩
  · rw [E_equation_iff]; norm_num
  · simp [E]; norm_num

lemma hP₂_ns : E.toAffine.Nonsingular (7 / 9) (280 / 27) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inr ?_⟩
  · rw [E_equation_iff]; norm_num
  · simp [E]; norm_num

def P₁ : E.toAffine.Point := WeierstrassCurve.Affine.Point.some (-68 / 9) (170 / 27) hP₁_ns
def P₂ : E.toAffine.Point := WeierstrassCurve.Affine.Point.some (7 / 9) (280 / 27) hP₂_ns

lemma padicValRat_three_x1 : padicValRat 3 (-68 / 9 : ℚ) = -2 := by
  rw [neg_div, padicValRat.neg, padicValRat.div (by norm_num) (by norm_num)]
  have h68 : padicValRat 3 (68 : ℚ) = 0 := by
    have : padicValNat 3 68 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact_mod_cast this
  have h9 : padicValRat 3 (9 : ℚ) = 2 := by
    rw [show (9 : ℚ) = (3 : ℚ) ^ 2 by norm_num, padicValRat_three_pow]
    norm_num
  omega

lemma padicValRat_three_x2 : padicValRat 3 (7 / 9 : ℚ) = -2 := by
  rw [padicValRat.div (by norm_num) (by norm_num)]
  have h7 : padicValRat 3 (7 : ℚ) = 0 := by
    have : padicValNat 3 7 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact_mod_cast this
  have h9 : padicValRat 3 (9 : ℚ) = 2 := by
    rw [show (9 : ℚ) = (3 : ℚ) ^ 2 by norm_num, padicValRat_three_pow]
    norm_num
  omega

lemma padicValRat_seven_x1 : padicValRat 7 (-68 / 9 : ℚ) = 0 := by
  rw [neg_div, padicValRat.neg, padicValRat.div (by norm_num) (by norm_num)]
  have h68 : padicValRat 7 (68 : ℚ) = 0 := by
    have : padicValNat 7 68 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact_mod_cast this
  have h9 : padicValRat 7 (9 : ℚ) = 0 := by
    have : padicValNat 7 9 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact_mod_cast this
  omega

lemma padicValRat_seven_x2 : padicValRat 7 (7 / 9 : ℚ) = 1 := by
  rw [padicValRat.div (by norm_num) (by norm_num)]
  have h7 : padicValRat 7 (7 : ℚ) = 1 := by
    exact_mod_cast padicValRat.self (p := 7) (by decide)
  have h9 : padicValRat 7 (9 : ℚ) = 0 := by
    have : padicValNat 7 9 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact_mod_cast this
  omega

lemma P₁_mem_S : P₁ ∈ S := ⟨by norm_num, by rw [padicValRat_three_x1]; norm_num⟩
lemma P₂_mem_S : P₂ ∈ S := ⟨by norm_num, by rw [padicValRat_three_x2]; norm_num⟩

def P₁S : S := ⟨P₁, P₁_mem_S⟩
def P₂S : S := ⟨P₂, P₂_mem_S⟩

lemma φ₁_P₁S : φ₁ P₁S = 1 := by
  change (if (-68 / 9 : ℚ) < 0 then (1 : ZMod 2) else 0) = 1
  rw [if_pos (by norm_num)]

lemma φ₁_P₂S : φ₁ P₂S = 0 := by
  change (if (7 / 9 : ℚ) < 0 then (1 : ZMod 2) else 0) = 0
  rw [if_neg (by norm_num)]

lemma φ₂_P₁S : φ₂ P₁S = 0 := by
  change (padicValRat 7 (-68 / 9 : ℚ) : ZMod 2) = 0
  rw [padicValRat_seven_x1]
  simp

lemma φ₂_P₂S : φ₂ P₂S = 1 := by
  change (padicValRat 7 (7 / 9 : ℚ) : ZMod 2) = 1
  rw [padicValRat_seven_x2]
  simp

/-! ### `ℤ`-linear independence and rank lower bound -/

lemma two_dvd_of_zmod2_eq_zero {a : ℤ} (h : (a : ZMod 2) = 0) : (2 : ℤ) ∣ a := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h

lemma linear_rel_zero :
    ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs = n →
      a • P₁S + b • P₂S = 0 → a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hsum hrel
    by_cases hn : n = 0
    · omega
    · have hφ₁ : (a : ZMod 2) = 0 := by
        have h := congrArg φ₁ hrel
        simp [map_add, map_zsmul, φ₁_P₁S, φ₁_P₂S] at h
        exact h
      have hφ₂ : (b : ZMod 2) = 0 := by
        have h := congrArg φ₂ hrel
        simp [map_add, map_zsmul, φ₂_P₁S, φ₂_P₂S] at h
        exact h
      rcases two_dvd_of_zmod2_eq_zero hφ₁ with ⟨a', rfl⟩
      rcases two_dvd_of_zmod2_eq_zero hφ₂ with ⟨b', rfl⟩
      have h2rel : (2 : ℤ) • (a' • P₁S + b' • P₂S) = 0 := by
        rw [smul_add, ← mul_smul, ← mul_smul]
        exact hrel
      have hrel' : a' • P₁S + b' • P₂S = 0 := S_no_two_torsion _ h2rel
      have hlt : a'.natAbs + b'.natAbs < n := by
        have ha : (2 * a').natAbs = 2 * a'.natAbs := by
          rw [Int.natAbs_mul]; rfl
        have hb : (2 * b').natAbs = 2 * b'.natAbs := by
          rw [Int.natAbs_mul]; rfl
        omega
      rcases ih (a'.natAbs + b'.natAbs) hlt a' b' rfl hrel' with ⟨rfl, rfl⟩
      simp

lemma linearIndependent_P₁_P₂ : LinearIndependent ℤ ![P₁, P₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hrelS : g 0 • P₁S + g 1 • P₂S = 0 := by
    apply Subtype.ext
    simpa [Fin.sum_univ_two, P₁S, P₂S] using hg
  have ⟨h0, h1⟩ := linear_rel_zero ((g 0).natAbs + (g 1).natAbs) (g 0) (g 1) rfl hrelS
  intro i
  fin_cases i
  · exact h0
  · exact h1

lemma rank_ge_two :
    (2 : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E E_isElliptic := by
  have h := linearIndependent_P₁_P₂.cardinal_le_rank
  simpa [OMA.S_mo_38356.mordellWeilRank] using h

end OMA.P_mo_38356_R1_H1

theorem OMA.solution : OMA.R_mo_38356_R1.H1 :=
  ⟨OMA.P_mo_38356_R1_H1.E, OMA.P_mo_38356_R1_H1.E_isElliptic,
    OMA.P_mo_38356_R1_H1.rank_ge_two⟩
