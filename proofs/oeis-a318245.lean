import OMAStatements.S_oeis_a318245

-- Problem: A318245: coefficients of a scaled g.f. solving a second-order ODE
-- Upstream: statements/oeis-a318245.lean (declaration OMA.S_oeis_a318245.main)
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Proof outline. The generating function of `a` is
`w * ∑ u k * z ^ k`, where `w = (1 - 24 X) ^ (-1 / 2)`, `z = X ^ 2 (64 X - 3) / (1 - 24 X) ^ 2`
and `u k = C(4k, 2k) C(2k, k)` (a cubic pullback of a hypergeometric series).
With `θ = X d/dX`, the operator `L` of the recurrence satisfies
`L (w z ^ k) = w R (k ^ 2 z ^ (k - 1) - (64 k ^ 2 + 64 k + 12) z ^ k)`, so the sum telescopes.
All the series have integer coefficients, hence so does the generating function. Modulo `3`,
`u k` vanishes for `k ≥ 1` by Lucas' theorem, and the coefficients of `w` contain `6 ^ n`.
-/

namespace A318245P

open PowerSeries

/-- `θ = X d/dX`. -/
noncomputable def th (g : ℤ⟦X⟧) : ℤ⟦X⟧ := X * PowerSeries.derivative ℤ g

lemma th_mul (f g : ℤ⟦X⟧) : th (f * g) = th f * g + f * th g := by
  simp only [th, Derivation.leibniz, smul_eq_mul]; ring

lemma th_pow (f : ℤ⟦X⟧) (n : ℕ) : th (f ^ (n + 1)) = (n + 1 : ℕ) * f ^ n * th f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, th_mul, ih]; push_cast; ring

lemma th_add (f g : ℤ⟦X⟧) : th (f + g) = th f + th g := by simp only [th, map_add]; ring

lemma th_X : th X = X := by simp [th]

lemma th_C (c : ℤ) : th (c : ℤ⟦X⟧) = 0 := by
  have : PowerSeries.derivative ℤ ((c : ℤ) : ℤ⟦X⟧) = 0 := by
    rw [show ((c : ℤ) : ℤ⟦X⟧) = algebraMap ℤ ℤ⟦X⟧ c from (eq_intCast _ c).symm]
    exact Derivation.map_algebraMap _ c
  simp [th, this]

lemma coeff_th (g : ℤ⟦X⟧) (n : ℕ) : coeff n (th g) = n * coeff n g := by
  cases n with
  | zero => simp [th]
  | succ n => rw [th, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma coeff_zs (c : ℤ) (g : ℤ⟦X⟧) (n : ℕ) : coeff n (c • g) = c * coeff n g := by
  rw [map_zsmul, smul_eq_mul]

/-- `v = 1 / (1 - 24 X)`. -/
noncomputable def v : ℤ⟦X⟧ := mk fun n => (24 : ℤ) ^ n

/-- `w = (1 - 24 X) ^ (-1 / 2)`. -/
noncomputable def w : ℤ⟦X⟧ := mk fun n => (n.centralBinom : ℤ) * 6 ^ n

lemma hv : v * (1 - 24 * X) = 1 := by
  ext n
  cases n with
  | zero => simp [v]
  | succ n =>
    have : v * (1 - 24 * X) = v - X * ((24 : ℤ) • v) := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [this, map_sub, coeff_succ_X_mul, coeff_zs]
    simp [v, coeff_one, pow_succ]
    ring

/-- `1 - 24 X` is cancellable. -/
lemma cancel {f g : ℤ⟦X⟧} (h : (1 - 24 * X) * f = (1 - 24 * X) * g) : f = g := by
  linear_combination v * h - (f - g) * hv

lemma th_v : th v = 24 * X * v ^ 2 := by
  have h := congrArg th hv
  have e : (1 - 24 * X : ℤ⟦X⟧) = ((1 : ℤ) : ℤ⟦X⟧) + ((-24 : ℤ) : ℤ⟦X⟧) * X := by push_cast; ring
  have e1 : th (1 : ℤ⟦X⟧) = 0 := by simpa using th_C 1
  rw [th_mul, e1, e, th_add, th_mul, th_C, th_C, th_X] at h
  push_cast at h
  apply cancel
  linear_combination h - 24 * X * v * hv

lemma th_w : th w = 12 * X * v * w := by
  have h : (1 - 24 * X) * th w = 12 * X * w := by
    ext n
    cases n with
    | zero => simp [th]
    | succ n =>
      have e1 : (1 - 24 * X) * th w = th w - X * ((24 : ℤ) • th w) := by
        rw [zsmul_eq_mul]; push_cast; ring
      have e2 : 12 * X * w = X * ((12 : ℤ) • w) := by rw [zsmul_eq_mul]; push_cast; ring
      rw [e1, e2, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_zs, coeff_zs, coeff_th,
        coeff_th]
      have hc : ((n : ℤ) + 1) * ((n + 1).centralBinom : ℤ) = 2 * (2 * n + 1) * n.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      simp only [w, coeff_mk]
      push_cast
      rw [pow_succ]
      linear_combination 6 * 6 ^ n * hc
  apply cancel
  linear_combination h - 12 * X * w * hv

/-- The argument of the hypergeometric series. -/
noncomputable def z : ℤ⟦X⟧ := X ^ 2 * (64 * X - 3) * v ^ 2

lemma th_poly (f : ℤ⟦X⟧) (c d : ℤ) : th ((c : ℤ⟦X⟧) + (d : ℤ⟦X⟧) * f) = (d : ℤ⟦X⟧) * th f := by
  rw [th_add, th_mul, th_C, th_C]; ring

lemma th_lin (c d : ℤ) : th ((c : ℤ⟦X⟧) + (d : ℤ⟦X⟧) * X) = (d : ℤ⟦X⟧) * X := by
  rw [th_poly, th_X]

lemma th_z : th z = -6 * X ^ 2 * (1 - 16 * X) ^ 2 * v ^ 3 := by
  have e : z = X ^ 2 * (((-3 : ℤ) : ℤ⟦X⟧) + ((64 : ℤ) : ℤ⟦X⟧) * X) * v ^ 2 := by
    rw [z]; push_cast; ring
  rw [e, th_mul, th_mul, th_lin, th_pow X 1, th_pow v 1, th_X, th_v]
  push_cast
  linear_combination ((6 : ℤ⟦X⟧) * X^2 * v^2 + (-192 : ℤ⟦X⟧) * X^3 * v^2) * hv

lemma th_D1 : th (-6 * X ^ 2 * (1 - 16 * X) ^ 2 * v ^ 3) =
    -12 * X ^ 2 * (1 - 16 * X) ^ 2 * v ^ 3 + 192 * X ^ 3 * (1 - 16 * X) * v ^ 3 -
      432 * X ^ 3 * (1 - 16 * X) ^ 2 * v ^ 4 := by
  have e : (-6 * X ^ 2 * (1 - 16 * X) ^ 2 * v ^ 3 : ℤ⟦X⟧) = ((-6 : ℤ) : ℤ⟦X⟧) *
      (X ^ 2 * ((((1 : ℤ) : ℤ⟦X⟧) + ((-16 : ℤ) : ℤ⟦X⟧) * X) ^ 2 * v ^ 3)) := by push_cast; ring
  rw [e, th_mul, th_C, th_mul, th_mul, th_pow X 1, th_pow _ 1, th_pow v 2, th_lin, th_X, th_v]
  push_cast
  ring

lemma th_tw : th (12 * X * v * w) = (12 * X * v + 432 * X ^ 2 * v ^ 2) * w := by
  have e : (12 * X * v * w : ℤ⟦X⟧) = ((12 : ℤ) : ℤ⟦X⟧) * (X * (v * w)) := by push_cast; ring
  rw [e, th_mul, th_C, th_mul, th_mul, th_X, th_v, th_w]
  push_cast
  ring

/-- The differential operator annihilating the generating function. -/
noncomputable def L (g : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  (3 - 112 * X + 1024 * X ^ 2) * th (th g) + (-112 * X + 2048 * X ^ 2) * th g +
    (-36 * X + 960 * X ^ 2) * g

lemma L_add (f g : ℤ⟦X⟧) : L (f + g) = L f + L g := by
  simp only [L, th_add]; ring

lemma L_smul (c : ℤ) (g : ℤ⟦X⟧) : L ((c : ℤ⟦X⟧) * g) = (c : ℤ⟦X⟧) * L g := by
  have h (f : ℤ⟦X⟧) : th ((c : ℤ⟦X⟧) * f) = (c : ℤ⟦X⟧) * th f := by rw [th_mul, th_C]; ring
  simp only [L, h]; ring

lemma th_zero : th 0 = 0 := by simp [th]

lemma L_wg (g : ℤ⟦X⟧) : L (w * g) =
    (3 - 112 * X + 1024 * X ^ 2) * ((12 * X * v + 432 * X ^ 2 * v ^ 2) * w * g +
      2 * (12 * X * v * w) * th g + w * th (th g)) +
    (-112 * X + 2048 * X ^ 2) * (12 * X * v * w * g + w * th g) +
    (-36 * X + 960 * X ^ 2) * (w * g) := by
  simp only [L]
  rw [th_mul w g, th_add, th_mul (th w) g, th_mul w (th g), th_w, th_tw]
  ring

noncomputable def R : ℤ⟦X⟧ := -36 * X ^ 2 * (1 - 16 * X) ^ 2 * v ^ 2

lemma L_zero : L (w * z ^ 0) = w * (-12 * R) := by
  have h1 : th (1 : ℤ⟦X⟧) = 0 := by simpa using th_C 1
  rw [pow_zero, L_wg, h1, th_zero, R]
  linear_combination w * (
    (36 : ℤ⟦X⟧) * X^1 + (-960 : ℤ⟦X⟧) * X^2 + (864 : ℤ⟦X⟧) * X^2 * v^1
    + (-13824 : ℤ⟦X⟧) * X^3 * v^1) * hv

lemma L_one : L (w * z ^ 1) = w * (R * (1 - 140 * z)) := by
  rw [pow_one, L_wg, th_z, th_D1, R, z]
  linear_combination w * (
    (-36 : ℤ⟦X⟧) * X^2 * v^2 + (1044 : ℤ⟦X⟧) * X^3 * v^2 + (-1728 : ℤ⟦X⟧) * X^3 * v^3
    + (-4032 : ℤ⟦X⟧) * X^4 * v^2 + (89568 : ℤ⟦X⟧) * X^4 * v^3 + (-61440 : ℤ⟦X⟧) * X^5 * v^2
    + (-1525248 : ℤ⟦X⟧) * X^5 * v^3 + (8552448 : ℤ⟦X⟧) * X^6 * v^3) * hv

lemma L_step (k : ℕ) : L (w * z ^ (k + 2)) = w * (R * (((k : ℤ⟦X⟧) + 2) ^ 2 * z ^ (k + 1) -
    (64 * ((k : ℤ⟦X⟧) + 2) ^ 2 + 64 * ((k : ℤ⟦X⟧) + 2) + 12) * z ^ (k + 2))) := by
  have h1 : th (z ^ (k + 2)) = ((k : ℤ⟦X⟧) + 2) * z ^ (k + 1) * th z := by
    rw [th_pow z (k + 1)]; push_cast; ring
  have h2 : th (th (z ^ (k + 2))) = ((k : ℤ⟦X⟧) + 2) * (((k : ℤ⟦X⟧) + 1) * z ^ k * th z * th z +
      z ^ (k + 1) * th (th z)) := by
    have e : (k : ℤ⟦X⟧) + 2 = (((k + 2 : ℕ) : ℤ) : ℤ⟦X⟧) := by push_cast; ring
    rw [h1, e, th_mul, th_mul, th_C, th_pow z k]
    push_cast
    ring
  rw [L_wg, h2, h1, th_z, th_D1, pow_succ z (k + 1), pow_succ z k, R]
  have hz : z = X ^ 2 * (64 * X - 3) * v ^ 2 := rfl
  generalize z ^ k = y
  rw [hz]
  linear_combination w * y * (
    (432 : ℤ⟦X⟧) * X^4 * v^4 + (432 : ℤ⟦X⟧) * X^4 * v^4 * (k : ℤ⟦X⟧)^1
    + (108 : ℤ⟦X⟧) * X^4 * v^4 * (k : ℤ⟦X⟧)^2 + (216 : ℤ⟦X⟧) * X^4 * v^5
    + (324 : ℤ⟦X⟧) * X^4 * v^5 * (k : ℤ⟦X⟧)^1 + (108 : ℤ⟦X⟧) * X^4 * v^5 * (k : ℤ⟦X⟧)^2
    + (-22716 : ℤ⟦X⟧) * X^5 * v^4 + (-23040 : ℤ⟦X⟧) * X^5 * v^4 * (k : ℤ⟦X⟧)^1
    + (-5760 : ℤ⟦X⟧) * X^5 * v^4 * (k : ℤ⟦X⟧)^2 + (-6336 : ℤ⟦X⟧) * X^5 * v^5
    + (-19872 : ℤ⟦X⟧) * X^5 * v^5 * (k : ℤ⟦X⟧)^1 + (-8352 : ℤ⟦X⟧) * X^5 * v^5 * (k : ℤ⟦X⟧)^2
    + (383040 : ℤ⟦X⟧) * X^6 * v^4 + (405504 : ℤ⟦X⟧) * X^6 * v^4 * (k : ℤ⟦X⟧)^1
    + (101376 : ℤ⟦X⟧) * X^6 * v^4 * (k : ℤ⟦X⟧)^2 + (-287136 : ℤ⟦X⟧) * X^6 * v^5
    + (331776 : ℤ⟦X⟧) * X^6 * v^5 * (k : ℤ⟦X⟧)^1 + (239616 : ℤ⟦X⟧) * X^6 * v^5 * (k : ℤ⟦X⟧)^2
    + (-1843200 : ℤ⟦X⟧) * X^7 * v^4 + (-2359296 : ℤ⟦X⟧) * X^7 * v^4 * (k : ℤ⟦X⟧)^1
    + (-589824 : ℤ⟦X⟧) * X^7 * v^4 * (k : ℤ⟦X⟧)^2 + (15026688 : ℤ⟦X⟧) * X^7 * v^5
    + (1695744 : ℤ⟦X⟧) * X^7 * v^5 * (k : ℤ⟦X⟧)^1 + (-3022848 : ℤ⟦X⟧) * X^7 * v^5 * (k : ℤ⟦X⟧)^2
    + (-3932160 : ℤ⟦X⟧) * X^8 * v^4 + (-227082240 : ℤ⟦X⟧) * X^8 * v^5
    + (-89653248 : ℤ⟦X⟧) * X^8 * v^5 * (k : ℤ⟦X⟧)^1
    + (14155776 : ℤ⟦X⟧) * X^8 * v^5 * (k : ℤ⟦X⟧)^2 + (1151336448 : ℤ⟦X⟧) * X^9 * v^5
    + (603979776 : ℤ⟦X⟧) * X^9 * v^5 * (k : ℤ⟦X⟧)^1) * hv

/-- The coefficients of the hypergeometric series. -/
def u (k : ℕ) : ℤ := ((2 * k).centralBinom : ℤ) * (k.centralBinom : ℤ)

lemma u_succ (k : ℕ) : ((k : ℤ) + 1) ^ 2 * u (k + 1) = (64 * k ^ 2 + 64 * k + 12) * u k := by
  have h1 : ((k : ℤ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have h2 : (2 * (k : ℤ) + 1) * (2 * k + 1).centralBinom =
      2 * (2 * (2 * k) + 1) * (2 * k).centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * k)
  have h3 : (2 * (k : ℤ) + 1 + 1) * (2 * k + 1 + 1).centralBinom =
      2 * (2 * (2 * k + 1) + 1) * (2 * k + 1).centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * k + 1)
  have e : u (k + 1) = ((2 * k + 1 + 1).centralBinom : ℤ) * ((k + 1).centralBinom : ℤ) := rfl
  rw [e, u]
  linear_combination ((k : ℤ) + 1) * (2 * k + 1 + 1).centralBinom * h1 +
    (2 * k + 1) * k.centralBinom * h3 + 2 * (4 * k + 3) * k.centralBinom * h2

/-- Partial sums of the generating function. -/
noncomputable def F : ℕ → ℤ⟦X⟧
  | 0 => 0
  | N + 1 => F N + (u N : ℤ⟦X⟧) * (w * z ^ N)

lemma L_F (N : ℕ) : L (F (N + 1)) =
    -(((N : ℤ) + 1) ^ 2 * u (N + 1) : ℤ) * (w * (R * z ^ N)) := by
  induction N with
  | zero =>
    have hL : L 0 = 0 := by simp [L, th_zero]
    have hu : u 0 = 1 := by simp [u]
    have hs := u_succ 0
    rw [F, F, L_add, L_smul, hL, L_zero]
    push_cast at hs ⊢
    rw [hu] at hs ⊢
    have hs' : u (0 + 1) = 12 := by linarith
    rw [hs']
    push_cast
    ring
  | succ N ih =>
    rw [F, L_add, ih, L_smul, u_succ (N + 1)]
    cases N with
    | zero =>
      have hs := u_succ 0
      rw [show u 0 = 1 by simp [u]] at hs
      rw [L_one]
      push_cast
      ring
    | succ N =>
      rw [L_step N]
      push_cast
      ring

lemma X_dvd_z (N : ℕ) : (X : ℤ⟦X⟧) ^ (2 * N) ∣ z ^ N := by
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd ⟨(64 * X - 3) * v ^ 2, by rw [z]; ring⟩ N

/-- The integer sequence. -/
noncomputable def c (n : ℕ) : ℤ := coeff n (F (n + 1))

lemma coeff_F (n N : ℕ) (h : n + 1 ≤ N) : coeff n (F N) = c n := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have hd : (X : ℤ⟦X⟧) ^ (2 * N) ∣ (u N : ℤ⟦X⟧) * (w * z ^ N) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (X_dvd_z N) _) _
    rw [F, map_add, ih, (X_pow_dvd_iff.mp hd) n (by omega), add_zero]

lemma coeff_L (g : ℤ⟦X⟧) (n : ℕ) : coeff (n + 2) (L g) =
    3 * ((n : ℤ) + 2) ^ 2 * coeff (n + 2) g -
      (112 * ((n : ℤ) + 1) ^ 2 + 112 * (n + 1) + 36) * coeff (n + 1) g +
      (1024 * (n : ℤ) ^ 2 + 2048 * n + 960) * coeff n g := by
  have e : L g = (3 : ℤ) • th (th g) +
      X * ((-112 : ℤ) • th (th g) + (-112 : ℤ) • th g + (-36 : ℤ) • g) +
      X * (X * ((1024 : ℤ) • th (th g) + (2048 : ℤ) • th g + (960 : ℤ) • g)) := by
    simp only [zsmul_eq_mul, L]; push_cast; ring
  rw [e]
  simp only [map_add, coeff_succ_X_mul, coeff_zs, coeff_th]
  push_cast
  ring

lemma c_rec (n : ℕ) : 3 * ((n : ℤ) + 2) ^ 2 * c (n + 2) =
    (112 * ((n : ℤ) + 1) ^ 2 + 112 * (n + 1) + 36) * c (n + 1) -
      (1024 * (n : ℤ) ^ 2 + 2048 * n + 960) * c n := by
  have h := coeff_L (F (n + 3)) n
  have hd : (X : ℤ⟦X⟧) ^ (2 * (n + 2)) ∣ L (F (n + 2 + 1)) := by
    rw [L_F]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left (X_dvd_z (n + 2)) _) _) _
  have h0 : coeff (n + 2) (L (F (n + 3))) = 0 := (X_pow_dvd_iff.mp hd) (n + 2) (by omega)
  rw [h0, coeff_F _ _ (by omega), coeff_F _ _ (by omega), coeff_F _ _ (by omega)] at h
  linarith

/-- `3` divides `u k` for `k ≥ 1`, by Lucas' theorem. -/
lemma three_dvd_u (k : ℕ) (hk : 0 < k) : (3 : ℤ) ∣ u k := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have lucas (n : ℕ) : n.centralBinom ≡ ((2 * n) % 3).choose (n % 3) *
      ((2 * n) / 3).choose (n / 3) [MOD 3] := Choose.choose_modEq_choose_mod_mul_choose_div_nat
  have hzero (n : ℕ) (h : n % 3 = 2) : 3 ∣ n.centralBinom := by
    have hl := lucas n
    rw [h, show (2 * n) % 3 = 1 by omega] at hl
    simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero] using hl
  have hthree (n : ℕ) : (3 * n).centralBinom ≡ n.centralBinom [MOD 3] := by
    have hl := lucas (3 * n)
    rw [show (2 * (3 * n)) % 3 = 0 by omega, show (3 * n) % 3 = 0 by omega,
      show (2 * (3 * n)) / 3 = 2 * n by omega, show (3 * n) / 3 = n by omega] at hl
    simpa [Nat.centralBinom] using hl
  have main : ∀ m : ℕ, 0 < m → 3 ∣ (2 * m).centralBinom * m.centralBinom := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hr with h | h | h
      · obtain ⟨q, rfl⟩ : ∃ q, m = 3 * q := ⟨m / 3, by omega⟩
        have h1 := ih q (by omega) (by omega)
        have h2 := (hthree (2 * q)).mul (hthree q)
        rw [show 2 * (3 * q) = 3 * (2 * q) by ring]
        exact (Nat.ModEq.dvd_iff h2 (dvd_refl 3)).mpr h1
      · exact Dvd.dvd.mul_right (hzero (2 * m) (by omega)) _
      · exact Dvd.dvd.mul_left (hzero m h) _
  have := main k hk
  rw [u]
  exact_mod_cast this

lemma three_dvd_F (n : ℕ) (hn : 0 < n) : ∀ N : ℕ, (3 : ℤ) ∣ coeff n (F N) := by
  intro N
  induction N with
  | zero => simp [F]
  | succ N ih =>
    have e : (u N : ℤ⟦X⟧) * (w * z ^ N) = u N • (w * z ^ N) := by rw [zsmul_eq_mul]
    rw [F, map_add, e, coeff_zs]
    refine dvd_add ih ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [pow_zero, mul_one, w, coeff_mk, pow_succ]
      exact Dvd.dvd.mul_left ⟨((j + 1).centralBinom : ℤ) * 6 ^ j * 2, by ring⟩ _
    · exact Dvd.dvd.mul_right (three_dvd_u N hN) _

lemma c_zero : c 0 = 1 := by
  have hu : u 0 = 1 := by simp [u]
  simp [c, F, hu, w]

lemma c_one : c 1 = 12 := by
  have hu : u 0 = 1 := by simp [u]
  have hd : (X : ℤ⟦X⟧) ^ (2 * 1) ∣ (u 1 : ℤ⟦X⟧) * (w * z ^ 1) :=
    Dvd.dvd.mul_left (Dvd.dvd.mul_left (X_dvd_z 1) _) _
  have h0 : coeff 1 ((u 1 : ℤ⟦X⟧) * (w * z ^ 1)) = 0 := (X_pow_dvd_iff.mp hd) 1 (by norm_num)
  have e : F (1 + 1) = w + (u 1 : ℤ⟦X⟧) * (w * z ^ 1) := by simp [F, hu]
  rw [c, e, map_add, h0, w, coeff_mk]
  simp [Nat.centralBinom, Nat.choose]

lemma a_eq (n : ℕ) : OMA.S_oeis_a318245.a n = (c n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [OMA.S_oeis_a318245.a, c_zero]
    | 1, _ => simp [OMA.S_oeis_a318245.a, c_one]
    | n + 2, ih =>
      have h : (3 * ((n : ℚ) + 2) ^ 2) * (c (n + 2) : ℚ) =
          (112 * ((n : ℚ) + 1) ^ 2 + 112 * (n + 1) + 36) * c (n + 1) -
            (1024 * (n : ℚ) ^ 2 + 2048 * n + 960) * c n := by exact_mod_cast c_rec n
      have hne : (3 * ((n : ℚ) + 2) ^ 2) ≠ 0 := by positivity
      rw [OMA.S_oeis_a318245.a, ih n (by omega), ih (n + 1) (by omega), div_eq_iff hne]
      linear_combination -h

end A318245P

theorem OMA.solution : type_of% @OMA.S_oeis_a318245.main := by
  intro n hn
  obtain ⟨m, hm⟩ := A318245P.three_dvd_F n hn (n + 1)
  refine ⟨m, ?_⟩
  have h : A318245P.c n = 3 * m := hm
  rw [A318245P.a_eq, h]
  push_cast
  ring
