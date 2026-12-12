import OMAReductions.R_Transcendental_transcendental_gamma_one_div_six_R3

/-!
Kronecker's First Limit Formula at Zero for the Hexagonal Epstein Zeta Function

Proves `OMA.R_Transcendental_transcendental_gamma_one_div_six_R3.H2`: for
`Z s = 6 * riemannZeta s * exp (-s * log 3) * (hurwitzZeta (1/3) s - hurwitzZeta (2/3) s)`,
`Z 0 = -1` and `HasDerivAt Z ((-2 * log (2 * π) - 4 * log ‖eta ρ‖ : ℝ) : ℂ) 0`.

Method:
1. Factor `Z s` for real `s > 1` as the hexagonal Epstein zeta series
   `∑' (m, n) ≠ (0, 0), (m^2 + m * n + n^2) ^ (-s)` using the Eisenstein integers `ℤ[ω]`
   (`ω^2 = ω - 1`, norm `a^2 + a*b + b^2`) and `r(N) = 6 * ∑_{d ∣ N} χ_{-3}(d)`.
2. For each `n ≥ 1`, compare the inner sum `f_s(n/2, n*√3/2) = ∑' m : ℤ, ((m + n/2)^2 + (n*√3/2)^2)^(-s)`
   against the integral `I_s(n*√3/2) = (n*√3/2)^(1 - 2s) * √π * Γ(s - 1/2) / Γ(s)` (computed via
   Gaussian Fubini). Second-order Euler-Maclaurin bounds `|D_n(s)| ≤ C * n^(-3)` uniformly for
   `s ∈ [1, 2]`, so `∑' n, D_{n+1}(s) → ∑' n, D_{n+1}(1)` as `s → 1⁺`.
3. Evaluate `D_n(1)` via Herglotz's doubling proof of
   `∑' m : ℤ, 1 / ((m + x)^2 + y^2) = (π / y) * sinh(2πy) / (cosh(2πy) - cos(2πx))`,
   summing the geometric series to get `∑' n, D_{n+1}(1) = -(4π / √3) * ∑' k, log (1 - q^(k+1))`
   with `q = -exp (-π * √3)`, which ties directly to `‖eta ρ‖` via `discriminant_eq_q_prod`.
4. Combine `completedRiemannZeta_one_sub` and `HurwitzZeta.completedHurwitzZetaOdd_one_sub` to get
   `(√3 / (2π))^(1-s) * Γ(1-s) * Z(1-s) = (√3 / (2π))^s * Γ(s) * Z(s)`, and substitute the
   Riemann zeta functional equation at `-2t` vs `1 + 2t` to cancel the pole and all Gamma
   constants identically:
   `Z (-t) = 2 * ζ(-2t) - t * A^(1+2t) * (Γ(1+t)/Γ(1-t)) * (2 * ζ(2+2t) + 2 * ∑' n, D_{n+1}(1+t))`.
5. Take `t → 0⁺` together with `deriv riemannZeta 0 = -(log (2 * π) / 2)` (proved directly from
   `log ∘ Gamma` convexity and `completedRiemannZeta_one_sub`) to obtain `Z 0 = -1` and
   `deriv Z 0 = -2 * log (2 * π) - 4 * log ‖eta ρ‖`.
-/

namespace OMA.KroneckerH2

open Real Complex Filter Topology MeasureTheory HurwitzZeta ModularForm UpperHalfPlane Finset
open scoped BigOperators ModularForm

-- Section 1: Eisenstein integers and the representation count r(N) = 6 * sum_{d|N} chi_3(d).

private structure ZOmega where
  re : ℤ
  im : ℤ
  deriving DecidableEq

private lemma ZOmega.ext_iff {z w : ZOmega} : z = w ↔ z.re = w.re ∧ z.im = w.im := by
  cases z; cases w; simp

private lemma ZOmega.ext {z w : ZOmega} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w :=
  ZOmega.ext_iff.mpr ⟨h1, h2⟩

private instance : Zero ZOmega := ⟨⟨0, 0⟩⟩
private instance : One ZOmega := ⟨⟨1, 0⟩⟩
private instance : Add ZOmega := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
private instance : Neg ZOmega := ⟨fun z => ⟨-z.re, -z.im⟩⟩
private instance : Sub ZOmega := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
private instance : Mul ZOmega := ⟨fun z w =>
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re + z.im * w.im⟩⟩

private instance : CommRing ZOmega where
  add := (· + ·)
  add_assoc a b c := ZOmega.ext (by change a.re + b.re + c.re = a.re + (b.re + c.re); ring)
    (by change a.im + b.im + c.im = a.im + (b.im + c.im); ring)
  zero := 0
  zero_add a := ZOmega.ext (by change 0 + a.re = a.re; ring) (by change 0 + a.im = a.im; ring)
  add_zero a := ZOmega.ext (by change a.re + 0 = a.re; ring) (by change a.im + 0 = a.im; ring)
  nsmul := nsmulRec
  add_comm a b := ZOmega.ext (by change a.re + b.re = b.re + a.re; ring)
    (by change a.im + b.im = b.im + a.im; ring)
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := ZOmega.ext (by change a.re - b.re = a.re + -b.re; ring)
    (by change a.im - b.im = a.im + -b.im; ring)
  zsmul := zsmulRec
  neg_add_cancel a := ZOmega.ext (by change -a.re + a.re = 0; ring) (by change -a.im + a.im = 0; ring)
  mul := (· * ·)
  left_distrib a b c := ZOmega.ext
    (by change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) + a.im * (b.im + c.im) =
      (a.re * b.im + a.im * b.re + a.im * b.im) + (a.re * c.im + a.im * c.re + a.im * c.im); ring)
  right_distrib a b c := ZOmega.ext
    (by change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
      (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re + (a.im + b.im) * c.im =
      (a.re * c.im + a.im * c.re + a.im * c.im) + (b.re * c.im + b.im * c.re + b.im * c.im); ring)
  zero_mul a := ZOmega.ext (by change 0 * a.re - 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re + 0 * a.im = 0; ring)
  mul_zero a := ZOmega.ext (by change a.re * 0 - a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 + a.im * 0 = 0; ring)
  mul_assoc a b c := ZOmega.ext
    (by change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re + b.im * c.im); ring)
    (by change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re + a.im * b.im) * c.re +
      (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
      a.re * (b.re * c.im + b.im * c.re + b.im * c.im) + a.im * (b.re * c.re - b.im * c.im) +
      a.im * (b.re * c.im + b.im * c.re + b.im * c.im); ring)
  one := 1
  one_mul a := ZOmega.ext (by change 1 * a.re - 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re + 0 * a.im = a.im; ring)
  mul_one a := ZOmega.ext (by change a.re * 1 - a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 + a.im * 0 = a.im; ring)
  mul_comm a b := ZOmega.ext
    (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re + a.im * b.im = b.re * a.im + b.im * a.re + b.im * a.im; ring)

private def zConj (z : ZOmega) : ZOmega := ⟨z.re + z.im, -z.im⟩

private def zNorm (z : ZOmega) : ℤ := z.re * z.re + z.re * z.im + z.im * z.im

private def zNormNat (z : ZOmega) : ℕ := (zNorm z).toNat

private def zInt (k : ℤ) : ZOmega := ⟨k, 0⟩

private lemma zNorm_nonneg (z : ZOmega) : 0 ≤ zNorm z := by
  unfold zNorm
  nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

private lemma zNormNat_cast (z : ZOmega) : (zNormNat z : ℤ) = zNorm z :=
  Int.toNat_of_nonneg (zNorm_nonneg z)

private lemma zNorm_eq_zero {z : ZOmega} : zNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold zNorm at h
    have h4 : (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 = 0 := by linarith
    have him : z.im = 0 := by nlinarith
    have hre : z.re = 0 := by nlinarith
    exact ZOmega.ext hre him
  · rintro rfl; rfl

private lemma zNormNat_eq_zero {z : ZOmega} : zNormNat z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h0 : zNorm z = 0 := by
      have hc := zNormNat_cast z
      omega
    exact zNorm_eq_zero.mp h0
  · rintro rfl; rfl

private lemma zNorm_mul (z w : ZOmega) : zNorm (z * w) = zNorm z * zNorm w := by
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
    (z.re * w.re - z.im * w.im) * (z.re * w.im + z.im * w.re + z.im * w.im) +
    (z.re * w.im + z.im * w.re + z.im * w.im) * (z.re * w.im + z.im * w.re + z.im * w.im) =
    (z.re * z.re + z.re * z.im + z.im * z.im) * (w.re * w.re + w.re * w.im + w.im * w.im)
  ring

private lemma zNormNat_mul (z w : ZOmega) : zNormNat (z * w) = zNormNat z * zNormNat w := by
  have h : (zNormNat (z * w) : ℤ) = (zNormNat z : ℤ) * (zNormNat w : ℤ) := by
    rw [zNormNat_cast, zNormNat_cast, zNormNat_cast, zNorm_mul]
  exact_mod_cast h

private lemma zNorm_conj (z : ZOmega) : zNorm (zConj z) = zNorm z := by
  unfold zConj zNorm; ring

private lemma zNormNat_conj (z : ZOmega) : zNormNat (zConj z) = zNormNat z := by
  unfold zNormNat; rw [zNorm_conj]

private lemma zMul_conj (z : ZOmega) : z * zConj z = zInt (zNorm z) := by
  apply ZOmega.ext
  · change z.re * (z.re + z.im) - z.im * (-z.im) = z.re * z.re + z.re * z.im + z.im * z.im; ring
  · change z.re * (-z.im) + z.im * (z.re + z.im) + z.im * (-z.im) = 0; ring

private lemma zInt_mul (k : ℤ) (z : ZOmega) : zInt k * z = ⟨k * z.re, k * z.im⟩ := by
  apply ZOmega.ext
  · change k * z.re - 0 * z.im = k * z.re; ring
  · change k * z.im + 0 * z.re + 0 * z.im = k * z.im; ring

private lemma zInt_norm (k : ℤ) : zNorm (zInt k) = k * k := by
  unfold zInt zNorm; ring

private lemma zOmega_noZeroDivisors {z w : ZOmega} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  have hn : zNorm z * zNorm w = 0 := by rw [← zNorm_mul, h]; rfl
  rcases mul_eq_zero.mp hn with hz | hw
  · exact Or.inl (zNorm_eq_zero.mp hz)
  · exact Or.inr (zNorm_eq_zero.mp hw)

private lemma zOmega_mul_left_cancel {a b c : ZOmega} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  rcases zOmega_noZeroDivisors h0 with ha0 | hbc
  · exact absurd ha0 ha
  · exact sub_eq_zero.mp hbc

private lemma zDiv_exists (z w : ZOmega) (hw : w ≠ 0) :
    ∃ q r : ZOmega, z = q * w + r ∧ zNormNat r < zNormNat w := by
  let N : ℤ := zNorm w
  have hN_pos : 0 < N := by
    have hnn := zNorm_nonneg w
    have hne : N ≠ 0 := fun h => hw (zNorm_eq_zero.mp h)
    omega
  let p : ZOmega := z * zConj w
  have hrem : ∀ a : ℤ, ∃ q : ℤ, -N ≤ 2 * (a - N * q) ∧ 2 * (a - N * q) ≤ N := by
    intro a
    let q : ℤ := ⌊((a : ℝ) / (N : ℝ) + 1 / 2)⌋
    have hN_real : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr hN_pos
    have h1 := Int.floor_le ((a : ℝ) / (N : ℝ) + 1 / 2)
    have h2 := Int.lt_floor_add_one ((a : ℝ) / (N : ℝ) + 1 / 2)
    have h1' : (q : ℝ) * (N : ℝ) ≤ (a : ℝ) + (N : ℝ) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 hN_real.le
      rw [add_mul, div_mul_cancel₀ _ hN_real.ne'] at hm
      linarith
    have h2' : (a : ℝ) + (N : ℝ) / 2 < ((q : ℝ) + 1) * (N : ℝ) := by
      have hm := mul_lt_mul_of_pos_right h2 hN_real
      rw [add_mul, div_mul_cancel₀ _ hN_real.ne'] at hm
      linarith
    have hlo : -N ≤ 2 * (a - N * q) := by
      by_contra h
      have h' : ((2 * (a - N * q) : ℤ) : ℝ) < ((-N : ℤ) : ℝ) := by exact_mod_cast (lt_of_not_ge h)
      push_cast at h'; linarith
    have hhi : 2 * (a - N * q) ≤ N := by
      by_contra h
      have h' : (N : ℝ) < ((2 * (a - N * q) : ℤ) : ℝ) := by exact_mod_cast (lt_of_not_ge h)
      push_cast at h'; linarith
    exact ⟨q, hlo, hhi⟩
  obtain ⟨q1, hu⟩ := hrem p.re
  obtain ⟨q2, hv⟩ := hrem p.im
  let q : ZOmega := ⟨q1, q2⟩
  let r : ZOmega := z - q * w
  refine ⟨q, r, by ring, ?_⟩
  let u : ℤ := p.re - q1 * N
  let v : ℤ := p.im - q2 * N
  have hu2 : 4 * u ^ 2 ≤ N ^ 2 := by
    dsimp only [u]; nlinarith
  have hv2 : 4 * v ^ 2 ≤ N ^ 2 := by
    dsimp only [v]; nlinarith
  have huv : 4 * (u * v) ≤ N ^ 2 := by
    dsimp only [u, v]; nlinarith
  have hrc : r * zConj w = ⟨u, v⟩ := by
    have h1 : r * zConj w = p - q * (w * zConj w) := by dsimp only [r, p]; ring
    rw [h1, zMul_conj, mul_comm q, zInt_mul]
    apply ZOmega.ext
    · change p.re - N * q1 = p.re - q1 * N; ring
    · change p.im - N * q2 = p.im - q2 * N; ring
  have hnorm_rc : zNorm r * N = u * u + u * v + v * v := by
    have := zNorm_mul r (zConj w)
    rw [zNorm_conj, hrc] at this
    exact this.symm
  have hlt : zNorm r < N := by nlinarith
  have hrcast := zNormNat_cast r
  have hwcast := zNormNat_cast w
  omega

private lemma zGcd_exists (x y : ZOmega) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ d : ZOmega, d ≠ 0 ∧ d ∣ x ∧ d ∣ y ∧ ∃ u v : ZOmega, d = u * x + v * y := by
  let P : ℕ → Prop := fun m => 0 < m ∧ ∃ u v : ZOmega, zNormNat (u * x + v * y) = m
  have hex : ∃ m, P m := by
    rcases hxy with hx | hy
    · refine ⟨zNormNat x, Nat.pos_of_ne_zero (fun h => hx (zNormNat_eq_zero.mp h)), 1, 0, ?_⟩
      simp
    · refine ⟨zNormNat y, Nat.pos_of_ne_zero (fun h => hy (zNormNat_eq_zero.mp h)), 0, 1, ?_⟩
      simp
  classical
  let m0 := Nat.find hex
  have hm0 : P m0 := Nat.find_spec hex
  obtain ⟨hm0_pos, u0, v0, hduv⟩ := hm0
  let d : ZOmega := u0 * x + v0 * y
  have hd_ne : d ≠ 0 := fun h => by
    have : m0 = 0 := by rw [← hduv]; change zNormNat d = 0; rw [h]; rfl
    omega
  have hd_dvd : ∀ w : ZOmega, (∃ u v : ZOmega, w = u * x + v * y) → d ∣ w := by
    rintro w ⟨uw, vw, rfl⟩
    obtain ⟨q, r, hqr, hr_lt⟩ := zDiv_exists (uw * x + vw * y) d hd_ne
    have hr_mem : ∃ u v : ZOmega, r = u * x + v * y := by
      refine ⟨uw - q * u0, vw - q * v0, ?_⟩
      have : r = (uw * x + vw * y) - q * (u0 * x + v0 * y) := by
        dsimp only [d] at hqr; linear_combination -hqr
      rw [this]; ring
    by_cases hr0 : r = 0
    · refine ⟨q, ?_⟩
      rw [hqr, hr0, add_zero, mul_comm]
    · exfalso
      have hr_pos : 0 < zNormNat r := Nat.pos_of_ne_zero (fun h => hr0 (zNormNat_eq_zero.mp h))
      obtain ⟨ur, vr, hur⟩ := hr_mem
      have hP : P (zNormNat r) := ⟨hr_pos, ur, vr, by rw [← hur]⟩
      have hlt' : zNormNat r < m0 := by rwa [← hduv]
      exact Nat.find_min hex hlt' hP
  refine ⟨d, hd_ne, hd_dvd x ⟨1, 0, by ring⟩, hd_dvd y ⟨0, 1, by ring⟩, u0, v0, rfl⟩

private def zUnit (k : Fin 6) : ZOmega :=
  match k.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨0, -1⟩
  | _ => ⟨1, -1⟩

private lemma zUnit_norm (k : Fin 6) : zNorm (zUnit k) = 1 := by
  fin_cases k <;> rfl

private lemma zNorm_eq_one_iff {u : ZOmega} : zNorm u = 1 ↔ ∃ k : Fin 6, u = zUnit k := by
  constructor
  · intro h
    unfold zNorm at h
    have h4 : (2 * u.re + u.im) ^ 2 + 3 * u.im ^ 2 = 4 := by linarith
    have him_lo : -1 ≤ u.im := by nlinarith
    have him_hi : u.im ≤ 1 := by nlinarith
    have hre_lo : -1 ≤ u.re := by nlinarith
    have hre_hi : u.re ≤ 1 := by nlinarith
    interval_cases hre : u.re <;> interval_cases him : u.im
    all_goals try omega
    · exact ⟨⟨3, by decide⟩, ZOmega.ext (by simpa [zUnit] using hre) (by simpa [zUnit] using him)⟩
    · exact ⟨⟨2, by decide⟩, ZOmega.ext (by simpa [zUnit] using hre) (by simpa [zUnit] using him)⟩
    · exact ⟨⟨4, by decide⟩, ZOmega.ext (by simpa [zUnit] using hre) (by simpa [zUnit] using him)⟩
    · exact ⟨⟨1, by decide⟩, ZOmega.ext (by simpa [zUnit] using hre) (by simpa [zUnit] using him)⟩
    · exact ⟨⟨5, by decide⟩, ZOmega.ext (by simpa [zUnit] using hre) (by simpa [zUnit] using him)⟩
    · exact ⟨⟨0, by decide⟩, ZOmega.ext (by simpa [zUnit] using hre) (by simpa [zUnit] using him)⟩
  · rintro ⟨k, rfl⟩
    exact zUnit_norm k

private lemma zUnit_inv (u : ZOmega) (hu : zNorm u = 1) : u * zConj u = 1 := by
  rw [zMul_conj, hu]; rfl

private lemma zPrime_dvd_mul {piZ x y : ZOmega} {p : ℕ} (hp : p.Prime)
    (hpiZ : zNormNat piZ = p) (hdvd : piZ ∣ x * y) : piZ ∣ x ∨ piZ ∣ y := by
  by_cases hx : piZ ∣ x
  · exact Or.inl hx
  · right
    have hpiZ_ne : piZ ≠ 0 := fun h => by
      have : p = 0 := by rw [← hpiZ, h]; rfl
      exact hp.ne_zero this
    obtain ⟨d, hd_ne, hdpiZ, hdx, u, v, hduv⟩ := zGcd_exists piZ x (Or.inl hpiZ_ne)
    obtain ⟨c, hc⟩ := hdpiZ
    have hnorm_eq : zNormNat d * zNormNat c = p := by
      rw [← zNormNat_mul, ← hc, hpiZ]
    have hd_dvd_p : zNormNat d ∣ p := ⟨zNormNat c, hnorm_eq.symm⟩
    rcases (Nat.dvd_prime hp).mp hd_dvd_p with hd1 | hdp
    · have hdn1 : zNorm d = 1 := by have := zNormNat_cast d; omega
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨zConj d * u * y + zConj d * v * w, ?_⟩
      have h1 : zConj d * d = 1 := by rw [mul_comm]; exact zUnit_inv d hdn1
      calc y = 1 * y := (one_mul y).symm
        _ = (zConj d * d) * y := by rw [h1]
        _ = zConj d * (u * piZ + v * x) * y := by rw [hduv]
        _ = piZ * (zConj d * u * y) + zConj d * v * (x * y) := by ring
        _ = piZ * (zConj d * u * y) + zConj d * v * (piZ * w) := by rw [hw]
        _ = piZ * (zConj d * u * y + zConj d * v * w) := by ring
    · exfalso
      have hc1 : zNormNat c = 1 := by nlinarith [hp.pos]
      have hcn1 : zNorm c = 1 := by have := zNormNat_cast c; omega
      obtain ⟨t, ht⟩ := hdx
      apply hx
      refine ⟨zConj c * t, ?_⟩
      calc x = d * t := ht
        _ = d * (c * zConj c) * t := by rw [zUnit_inv c hcn1, mul_one]
        _ = (d * c) * (zConj c * t) := by ring
        _ = piZ * (zConj c * t) := by rw [← hc]

private def IsPrimary (z : ZOmega) : Prop := 0 < z.re ∧ 0 ≤ z.im

private instance : DecidablePred IsPrimary := fun z =>
  inferInstanceAs (Decidable (0 < z.re ∧ 0 ≤ z.im))

private lemma zMul_coords (a b : ZOmega) :
    (a * b).re = a.re * b.re - a.im * b.im ∧ (a * b).im = a.re * b.im + a.im * b.re + a.im * b.im :=
  ⟨rfl, rfl⟩

private lemma existsUnique_unit_primary {z : ZOmega} (hz : z ≠ 0) :
    ∃! k : Fin 6, IsPrimary (zUnit k * z) := by
  have hnz : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    have hre : z.re = 0 := not_ne_iff.mp (fun hr => h (Or.inl hr))
    have him : z.im = 0 := not_ne_iff.mp (fun hi => h (Or.inr hi))
    exact hz (ZOmega.ext hre him)
  have huniq : ∀ k1 k2 : Fin 6, IsPrimary (zUnit k1 * z) → IsPrimary (zUnit k2 * z) → k1 = k2 := by
    intro k1 k2 h1 h2
    rcases h1 with ⟨h1r, h1i⟩
    rcases h2 with ⟨h2r, h2i⟩
    rw [(zMul_coords _ _).1] at h1r h2r
    rw [(zMul_coords _ _).2] at h1i h2i
    fin_cases k1 <;> fin_cases k2
    all_goals try rfl
    all_goals (exfalso; simp only [zUnit] at h1r h1i h2r h2i; omega)
  have hex : ∃ k : Fin 6, IsPrimary (zUnit k * z) := by
    by_cases h1 : 0 < z.re ∧ 0 ≤ z.im
    · exact ⟨⟨0, by decide⟩, by change 0 < 1 * z.re - 0 * z.im ∧ 0 ≤ 1 * z.im + 0 * z.re + 0 * z.im; omega⟩
    by_cases h2 : 0 < -z.im ∧ 0 ≤ z.re + z.im
    · exact ⟨⟨1, by decide⟩, by change 0 < 0 * z.re - 1 * z.im ∧ 0 ≤ 0 * z.im + 1 * z.re + 1 * z.im; omega⟩
    by_cases h3 : 0 < -z.re - z.im ∧ 0 ≤ z.re
    · exact ⟨⟨2, by decide⟩, by change 0 < (-1) * z.re - 1 * z.im ∧ 0 ≤ (-1) * z.im + 1 * z.re + 1 * z.im; omega⟩
    by_cases h4 : 0 < -z.re ∧ 0 ≤ -z.im
    · exact ⟨⟨3, by decide⟩, by change 0 < (-1) * z.re - 0 * z.im ∧ 0 ≤ (-1) * z.im + 0 * z.re + 0 * z.im; omega⟩
    by_cases h5 : 0 < z.im ∧ 0 ≤ -z.re - z.im
    · exact ⟨⟨4, by decide⟩, by change 0 < 0 * z.re - (-1) * z.im ∧ 0 ≤ 0 * z.im + (-1) * z.re + (-1) * z.im; omega⟩
    · refine ⟨⟨5, by decide⟩, ?_⟩
      change 0 < 1 * z.re - (-1) * z.im ∧ 0 ≤ 1 * z.im + (-1) * z.re + (-1) * z.im
      omega
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, hk, fun k' hk' => huniq k' k hk' hk⟩

private noncomputable def zNormalize (z : ZOmega) : ZOmega :=
  if hz : z = 0 then 0 else zUnit (Classical.choose (existsUnique_unit_primary hz)) * z

private lemma zNormalize_spec {z : ZOmega} (hz : z ≠ 0) :
    IsPrimary (zNormalize z) ∧ ∃ k : Fin 6, zNormalize z = zUnit k * z := by
  unfold zNormalize
  rw [dif_neg hz]
  exact ⟨(Classical.choose_spec (existsUnique_unit_primary hz)).1, _, rfl⟩

private lemma zNormalize_normNat {z : ZOmega} (hz : z ≠ 0) : zNormNat (zNormalize z) = zNormNat z := by
  obtain ⟨_, k, hk⟩ := zNormalize_spec hz
  rw [hk, zNormNat_mul]
  have hk1 : zNormNat (zUnit k) = 1 := by
    have := zUnit_norm k; unfold zNormNat; rw [this]; rfl
  rw [hk1, one_mul]

private lemma zNormalize_eq_iff {z w : ZOmega} (hz : z ≠ 0) (hw : w ≠ 0) :
    zNormalize z = zNormalize w ↔ ∃ k : Fin 6, z = zUnit k * w := by
  constructor
  · intro heq
    obtain ⟨_, k1, hk1⟩ := zNormalize_spec hz
    obtain ⟨_, k2, hk2⟩ := zNormalize_spec hw
    have hmul : zUnit k1 * z = zUnit k2 * w := hk1.symm.trans (heq.trans hk2)
    have hinv : zConj (zUnit k1) * zUnit k1 = 1 := by rw [mul_comm]; exact zUnit_inv _ (zUnit_norm k1)
    let u : ZOmega := zConj (zUnit k1) * zUnit k2
    have hu_norm : zNorm u = 1 := by
      dsimp only [u]; rw [zNorm_mul, zNorm_conj, zUnit_norm, zUnit_norm, one_mul]
    obtain ⟨k, hk⟩ := zNorm_eq_one_iff.mp hu_norm
    refine ⟨k, ?_⟩
    calc z = 1 * z := (one_mul z).symm
      _ = zConj (zUnit k1) * (zUnit k1 * z) := by rw [← mul_assoc, hinv]
      _ = zConj (zUnit k1) * (zUnit k2 * w) := by rw [hmul]
      _ = u * w := by dsimp only [u]; ring
      _ = zUnit k * w := by rw [hk]
  · rintro ⟨k, rfl⟩
    obtain ⟨hp1, k1, hk1⟩ := zNormalize_spec hz
    obtain ⟨hp2, k2, hk2⟩ := zNormalize_spec hw
    have hu_norm : zNorm (zUnit k1 * zUnit k) = 1 := by
      rw [zNorm_mul, zUnit_norm, zUnit_norm, one_mul]
    obtain ⟨k3, hk3⟩ := zNorm_eq_one_iff.mp hu_norm
    have hp3 : IsPrimary (zUnit k3 * w) := by
      rw [← hk3, mul_assoc, ← hk1]; exact hp1
    have hkeq : k3 = k2 := by
      have hU := existsUnique_unit_primary hw
      exact hU.unique hp3 (hk2 ▸ hp2)
    rw [hk1, ← mul_assoc, hk3, hkeq, ← hk2]

private lemma zNormalize_of_primary {z : ZOmega} (hp : IsPrimary z) : zNormalize z = z := by
  have hz : z ≠ 0 := fun h => by
    have := hp.1; rw [h] at this; exact lt_irrefl 0 this
  obtain ⟨hp', k, hk⟩ := zNormalize_spec hz
  have h0 : IsPrimary (zUnit ⟨0, by decide⟩ * z) := by
    rw [show zUnit ⟨0, by decide⟩ = 1 from rfl, one_mul]; exact hp
  have hk0 : k = ⟨0, by decide⟩ := (existsUnique_unit_primary hz).unique (hk ▸ hp') h0
  rw [hk, hk0]
  exact one_mul z

private lemma zNorm_bounds {z : ZOmega} {N : ℕ} (h : zNormNat z = N) :
    -(2 * (N : ℤ)) ≤ z.re ∧ z.re ≤ 2 * (N : ℤ) ∧ -(2 * (N : ℤ)) ≤ z.im ∧ z.im ≤ 2 * (N : ℤ) := by
  have hzn : zNorm z = (N : ℤ) := by rw [← zNormNat_cast, h]
  unfold zNorm at hzn
  have h4 : (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 = 4 * (N : ℤ) := by linarith
  have him_sq : z.im ^ 2 ≤ 4 * (N : ℤ) ^ 2 := by nlinarith
  have hre_sq : z.re ^ 2 ≤ 4 * (N : ℤ) ^ 2 := by
    have h4' : (z.re + 2 * z.im) ^ 2 + 3 * z.re ^ 2 = 4 * (N : ℤ) := by linarith
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private def repSet (N : ℕ) : Finset ZOmega :=
  ((Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))) ×ˢ (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)))).image
    (fun p : ℤ × ℤ => ZOmega.mk p.1 p.2) |>.filter (fun z => zNormNat z = N)

private def primarySet (N : ℕ) : Finset ZOmega :=
  (repSet N).filter IsPrimary

private lemma mem_repSet {N : ℕ} {z : ZOmega} : z ∈ repSet N ↔ zNormNat z = N := by
  unfold repSet
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨(z.re, z.im), ?_, by cases z; rfl⟩, h⟩
    have hb := zNorm_bounds h
    exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩

private lemma mem_primarySet {N : ℕ} {z : ZOmega} : z ∈ primarySet N ↔ zNormNat z = N ∧ IsPrimary z := by
  unfold primarySet
  rw [Finset.mem_filter, mem_repSet]

private lemma card_repSet_eq_six_mul_primary {N : ℕ} (hN : 1 ≤ N) :
    (repSet N).card = 6 * (primarySet N).card := by
  let S : Finset (Fin 6 × ZOmega) := Finset.univ ×ˢ primarySet N
  have hbij : (repSet N).card = S.card := by
    symm
    refine Finset.card_bij (fun p _ => zUnit p.1 * p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hnorm, _⟩ := mem_primarySet.mp hp2
      rw [mem_repSet, zNormNat_mul, hnorm]
      have hk1 : zNormNat (zUnit p.1) = 1 := by
        unfold zNormNat; rw [zUnit_norm]; rfl
      rw [hk1, one_mul]
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, hp1'⟩ := Finset.mem_product.mp hp1
      obtain ⟨_, hp2'⟩ := Finset.mem_product.mp hp2
      obtain ⟨hn1, hpr1⟩ := mem_primarySet.mp hp1'
      obtain ⟨hn2, hpr2⟩ := mem_primarySet.mp hp2'
      have hz1 : p1.2 ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hn1; omega
      have hz2 : p2.2 ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hn2; omega
      have hnorm_eq : zNormalize p1.2 = zNormalize p2.2 := by
        rw [zNormalize_eq_iff hz1 hz2]
        have hinv : zConj (zUnit p1.1) * zUnit p1.1 = 1 := by rw [mul_comm]; exact zUnit_inv _ (zUnit_norm _)
        let u : ZOmega := zConj (zUnit p1.1) * zUnit p2.1
        have hu1 : zNorm u = 1 := by
          dsimp only [u]; rw [zNorm_mul, zNorm_conj, zUnit_norm, zUnit_norm, one_mul]
        obtain ⟨k, hk⟩ := zNorm_eq_one_iff.mp hu1
        refine ⟨k, ?_⟩
        calc p1.2 = zConj (zUnit p1.1) * (zUnit p1.1 * p1.2) := by rw [← mul_assoc, hinv, one_mul]
          _ = zConj (zUnit p1.1) * (zUnit p2.1 * p2.2) := by rw [heq]
          _ = u * p2.2 := by dsimp only [u]; ring
          _ = zUnit k * p2.2 := by rw [hk]
      have hp2_eq : p1.2 = p2.2 := by
        rw [zNormalize_of_primary hpr1, zNormalize_of_primary hpr2] at hnorm_eq
        exact hnorm_eq
      rw [hp2_eq] at heq
      have hunit_eq : zUnit p1.1 = zUnit p2.1 := by
        rw [mul_comm (zUnit p1.1), mul_comm (zUnit p2.1)] at heq
        exact zOmega_mul_left_cancel hz2 heq
      have hk_eq : p1.1 = p2.1 := by
        have hfun : ∀ k1 k2 : Fin 6, zUnit k1 = zUnit k2 → k1 = k2 := by
          intro k1 k2 hk
          fin_cases k1 <;> fin_cases k2
          all_goals try rfl
          all_goals (exfalso; simp [zUnit, ZOmega.ext_iff] at hk)
        exact hfun p1.1 p2.1 hunit_eq
      exact Prod.ext hk_eq hp2_eq
    · intro z hz
      have hzn := mem_repSet.mp hz
      have hzne : z ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hzn; omega
      obtain ⟨hpr, k, hk⟩ := zNormalize_spec hzne
      have hu1 : zNorm (zConj (zUnit k)) = 1 := by rw [zNorm_conj, zUnit_norm]
      obtain ⟨k', hk'⟩ := zNorm_eq_one_iff.mp hu1
      refine ⟨(k', zNormalize z), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        mem_primarySet.mpr ⟨(zNormalize_normNat hzne).trans hzn, hpr⟩⟩, ?_⟩
      rw [← hk', hk, ← mul_assoc]
      have hinv : zConj (zUnit k) * zUnit k = 1 := by rw [mul_comm]; exact zUnit_inv _ (zUnit_norm k)
      rw [hinv, one_mul]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private def chi3 (n : ℕ) : ℤ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

private lemma chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  unfold chi3
  have h : (a * b) % 3 = ((a % 3) * (b % 3)) % 3 := Nat.mul_mod a b 3
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  interval_cases ha' : a % 3 <;> interval_cases hb' : b % 3 <;> simp [h]

private lemma primarySet_one : (primarySet 1).card = 1 := by
  have heq : primarySet 1 = {1} := by
    ext z
    rw [mem_primarySet, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hpr⟩
      have hn1 : zNorm z = 1 := by have := zNormNat_cast z; omega
      obtain ⟨k, rfl⟩ := zNorm_eq_one_iff.mp hn1
      fin_cases k
      · rfl
      all_goals (exfalso; simp only [IsPrimary, zUnit] at hpr; omega)
    · rintro rfl
      exact ⟨rfl, by change (0 : ℤ) < 1 ∧ (0 : ℤ) ≤ 0; omega⟩
  rw [heq, Finset.card_singleton]

private lemma primarySet_three_mul {N : ℕ} (hN : 1 ≤ N) :
    (primarySet (3 * N)).card = (primarySet N).card := by
  let piZ : ZOmega := ⟨1, 1⟩
  have hpiZ_norm : zNormNat piZ = 3 := rfl
  have hpiZ_ne : piZ ≠ 0 := by intro h; have := congrArg ZOmega.re h; change (1 : ℤ) = 0 at this; omega
  symm
  refine Finset.card_bij (fun z _ => zNormalize (piZ * z)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hn, hpr⟩ := mem_primarySet.mp hz
    have hzne : z ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hn; omega
    have hne : piZ * z ≠ 0 := fun h => (zOmega_noZeroDivisors h).elim hpiZ_ne hzne
    refine mem_primarySet.mpr ⟨?_, (zNormalize_spec hne).1⟩
    rw [zNormalize_normNat hne, zNormNat_mul, hpiZ_norm, hn]
  · intro z1 hz1 z2 hz2 heq
    obtain ⟨hn1, hpr1⟩ := mem_primarySet.mp hz1
    obtain ⟨hn2, hpr2⟩ := mem_primarySet.mp hz2
    have hz1ne : z1 ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hn1; omega
    have hz2ne : z2 ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hn2; omega
    have hne1 : piZ * z1 ≠ 0 := fun h => (zOmega_noZeroDivisors h).elim hpiZ_ne hz1ne
    have hne2 : piZ * z2 ≠ 0 := fun h => (zOmega_noZeroDivisors h).elim hpiZ_ne hz2ne
    obtain ⟨k, hk⟩ := (zNormalize_eq_iff hne1 hne2).mp heq
    have hk' : piZ * z1 = piZ * (zUnit k * z2) := by rw [hk]; ring
    have hzk : z1 = zUnit k * z2 := zOmega_mul_left_cancel hpiZ_ne hk'
    have hne_norm : zNormalize z1 = zNormalize z2 := (zNormalize_eq_iff hz1ne hz2ne).mpr ⟨k, hzk⟩
    rwa [zNormalize_of_primary hpr1, zNormalize_of_primary hpr2] at hne_norm
  · intro w hw
    obtain ⟨hn, hpr⟩ := mem_primarySet.mp hw
    have h3 : (3 : ℤ) ∣ w.re * w.re + w.re * w.im + w.im * w.im := by
      have := zNormNat_cast w
      unfold zNorm at this
      exact ⟨(N : ℤ), by omega⟩
    have hsub3 : (3 : ℤ) ∣ w.im - w.re := by
      obtain ⟨t, ht⟩ := h3
      have hsq : (w.im - w.re) * (w.im - w.re) = 3 * (t - w.re * w.im) := by linarith
      have hdvd : (3 : ℤ) ∣ (w.im - w.re) * (w.im - w.re) := ⟨t - w.re * w.im, hsq⟩
      have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact (h3p.dvd_or_dvd hdvd).elim id id
    obtain ⟨s, hs⟩ := hsub3
    let q : ZOmega := ⟨w.re + s, s⟩
    have hpiZq : piZ * q = w := by
      apply ZOmega.ext
      · change 1 * (w.re + s) - 1 * s = w.re; ring
      · change 1 * s + 1 * (w.re + s) + 1 * s = w.im; linarith
    have hqn : zNormNat q = N := by
      have : 3 * zNormNat q = 3 * N := by
        calc 3 * zNormNat q = zNormNat piZ * zNormNat q := by rw [hpiZ_norm]
          _ = zNormNat (piZ * q) := (zNormNat_mul _ _).symm
          _ = 3 * N := by rw [hpiZq, hn]
      omega
    have hqne : q ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hqn; omega
    let z := zNormalize q
    refine ⟨z, mem_primarySet.mpr ⟨(zNormalize_normNat hqne).trans hqn, (zNormalize_spec hqne).1⟩, ?_⟩
    obtain ⟨_, k, hk⟩ := zNormalize_spec hqne
    have hzne : z ≠ 0 := fun h => by
      have : zNormNat z = N := (zNormalize_normNat hqne).trans hqn
      rw [h, zNormNat_eq_zero.mpr rfl] at this; omega
    have hne1 : piZ * z ≠ 0 := fun h => (zOmega_noZeroDivisors h).elim hpiZ_ne hzne
    have hwne : w ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hn; omega
    have heq : zNormalize (piZ * z) = zNormalize w := by
      rw [zNormalize_eq_iff hne1 hwne]
      refine ⟨k, ?_⟩
      rw [← hpiZq, show z = zUnit k * q from hk]; ring
    rwa [zNormalize_of_primary hpr] at heq

private lemma inert_prime_dvd_coords {p : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) {z : ZOmega}
    (hdvd : p ∣ zNormNat z) : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  have hzp : (p : ℤ) ∣ z.re * z.re + z.re * z.im + z.im * z.im := by
    obtain ⟨t, ht⟩ := hdvd
    have hc := zNormNat_cast z
    unfold zNorm at hc
    exact ⟨(t : ℤ), by omega⟩
  by_cases hp_two : p = 2
  · subst hp_two
    obtain ⟨t, ht⟩ := hzp
    let q1 : ℤ := z.re / 2
    let q2 : ℤ := z.im / 2
    have hre_mod : z.re % 2 = 0 ∨ z.re % 2 = 1 := Int.emod_two_eq_zero_or_one z.re
    have him_mod : z.im % 2 = 0 ∨ z.im % 2 = 1 := Int.emod_two_eq_zero_or_one z.im
    have hboth : z.re % 2 = 0 ∧ z.im % 2 = 0 := by
      rcases hre_mod with hr | hr <;> rcases him_mod with hi | hi
      · exact ⟨hr, hi⟩
      · exfalso
        have h1 : z.re = 2 * q1 := by dsimp only [q1]; omega
        have h2 : z.im = 2 * q2 + 1 := by dsimp only [q2]; omega
        have hodd : 2 * t = 2 * (2 * q1 * q1 + 2 * q1 * q2 + q1 + 2 * q2 * q2 + 2 * q2) + 1 := by
          rw [h1, h2] at ht; push_cast at ht; linear_combination -ht
        omega
      · exfalso
        have h1 : z.re = 2 * q1 + 1 := by dsimp only [q1]; omega
        have h2 : z.im = 2 * q2 := by dsimp only [q2]; omega
        have hodd : 2 * t = 2 * (2 * q1 * q1 + 2 * q1 + 2 * q1 * q2 + q2 + 2 * q2 * q2) + 1 := by
          rw [h1, h2] at ht; push_cast at ht; linear_combination -ht
        omega
      · exfalso
        have h1 : z.re = 2 * q1 + 1 := by dsimp only [q1]; omega
        have h2 : z.im = 2 * q2 + 1 := by dsimp only [q2]; omega
        have hodd : 2 * t = 2 * (2 * q1 * q1 + 3 * q1 + 2 * q1 * q2 + 2 * q2 * q2 + 3 * q2 + 1) + 1 := by
          rw [h1, h2] at ht; push_cast at ht; linear_combination -ht
        omega
    exact ⟨⟨q1, by dsimp only [q1]; omega⟩, ⟨q2, by dsimp only [q2]; omega⟩⟩
  · have : Fact p.Prime := ⟨hp⟩
    have him_dvd : (p : ℤ) ∣ z.im := by
      by_contra hnb
      have hb0 : (z.im : ZMod p) ≠ 0 := fun h => hnb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      have heq0 : ((z.re : ZMod p) ^ 2 + (z.re : ZMod p) * (z.im : ZMod p) + (z.im : ZMod p) ^ 2) = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re * z.re + z.re * z.im + z.im * z.im) p).mpr hzp
        push_cast at h
        linear_combination h
      let x : ZMod p := (z.re : ZMod p) * (z.im : ZMod p)⁻¹
      have hx2 : x ^ 2 + x + 1 = 0 := by
        have hmul : (x ^ 2 + x + 1) * (z.im : ZMod p) ^ 2 = 0 := by
          have hinv : (z.im : ZMod p)⁻¹ * (z.im : ZMod p) = 1 := inv_mul_cancel₀ hb0
          calc (x ^ 2 + x + 1) * (z.im : ZMod p) ^ 2
              = (z.re : ZMod p) ^ 2 * ((z.im : ZMod p)⁻¹ * (z.im : ZMod p)) ^ 2 +
                (z.re : ZMod p) * ((z.im : ZMod p)⁻¹ * (z.im : ZMod p)) * (z.im : ZMod p) + (z.im : ZMod p) ^ 2 := by
                  dsimp only [x]; ring
            _ = (z.re : ZMod p) ^ 2 + (z.re : ZMod p) * (z.im : ZMod p) + (z.im : ZMod p) ^ 2 := by rw [hinv]; ring
            _ = 0 := heq0
        exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hb0)
      have hx0 : x ≠ 0 := by intro h; rw [h] at hx2; norm_num at hx2
      have hx1 : x ≠ 1 := by
        intro h
        rw [h] at hx2
        have h30 : ((3 : ℕ) : ZMod p) = 0 := by
          push_cast; linear_combination hx2
        have h3dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h30
        have hp3 : p ≤ 3 := Nat.le_of_dvd (by decide) h3dvd
        omega
      let u : (ZMod p)ˣ := Units.mk0 x hx0
      have hu3 : u ^ 3 = 1 := by
        apply Units.ext
        change x ^ 3 = 1
        have : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by ring
        rw [hx2, mul_zero] at this
        exact sub_eq_zero.mp this
      have hu1 : u ≠ 1 := fun h => hx1 (congrArg Units.val h)
      have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
      have hord_ne1 : orderOf u ≠ 1 := fun h => hu1 (orderOf_eq_one_iff.mp h)
      have hord3 : orderOf u = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hord_dvd3).resolve_left hord_ne1
      have h3card : 3 ∣ Fintype.card (ZMod p)ˣ := hord3 ▸ orderOf_dvd_card
      rw [ZMod.card_units p] at h3card
      omega
    have hre_dvd : (p : ℤ) ∣ z.re := by
      obtain ⟨s, hs⟩ := him_dvd
      obtain ⟨t, ht⟩ := hzp
      have hre2 : (p : ℤ) ∣ z.re * z.re := ⟨t - z.re * s - p * s * s, by rw [hs] at ht; linarith⟩
      have hpp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
      exact (hpp.dvd_or_dvd hre2).elim id id
    exact ⟨hre_dvd, him_dvd⟩

private lemma primarySet_inert_pow {p k m : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2)
    (hm : 1 ≤ m) (hndvd : ¬ p ∣ m) :
    (primarySet (p ^ k * m)).card = if k % 2 = 0 then (primarySet m).card else 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k'
    · simp only [pow_zero, one_mul, Nat.zero_mod, ↓reduceIte]
    · change (primarySet (p ^ 1 * m)).card = if 1 % 2 = 0 then (primarySet m).card else 0
      rw [pow_one, if_neg (by decide : ¬ (1 : ℕ) % 2 = 0)]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨hn, _⟩ := mem_primarySet.mp hz
      have hcoords := inert_prime_dvd_coords hp hp2 (hn ▸ dvd_mul_right p m)
      obtain ⟨a, ha⟩ := hcoords.1
      obtain ⟨b, hb⟩ := hcoords.2
      have hp2_dvd : p * p ∣ p * m := by
        have hzn : zNorm z = (p : ℤ) * (p : ℤ) * (a * a + a * b + b * b) := by
          unfold zNorm; rw [ha, hb]; ring
        have hcast := zNormNat_cast z
        rw [hn, hzn] at hcast
        have hnn : 0 ≤ a * a + a * b + b * b := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
        refine ⟨(a * a + a * b + b * b).toNat, ?_⟩
        have hto := Int.toNat_of_nonneg hnn
        zify
        rw [hto]
        push_cast at hcast
        linarith
      exact hndvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hp2_dvd)
    · have hstep : (primarySet (p ^ (k' + 2) * m)).card = (primarySet (p ^ k' * m)).card := by
        symm
        refine Finset.card_bij (fun z _ => zInt (p : ℤ) * z) ?_ ?_ ?_
        · intro z hz
          obtain ⟨hn, hpr⟩ := mem_primarySet.mp hz
          refine mem_primarySet.mpr ⟨?_, ?_⟩
          · rw [zNormNat_mul, hn]
            have hpn : zNormNat (zInt (p : ℤ)) = p * p := by
              unfold zNormNat; rw [zInt_norm]; exact_mod_cast Int.toNat_natCast (p * p)
            rw [hpn]; ring
          · rw [zInt_mul]
            exact ⟨mul_pos (Int.natCast_pos.mpr hp.pos) hpr.1,
              mul_nonneg (Int.natCast_nonneg p) hpr.2⟩
        · intro z1 _ z2 _ heq
          have hpne : zInt (p : ℤ) ≠ 0 := fun h => hp.ne_zero (by
            have hre := congrArg ZOmega.re h; change (p : ℤ) = 0 at hre; exact_mod_cast hre)
          exact zOmega_mul_left_cancel hpne heq
        · intro w hw
          obtain ⟨hn, hpr⟩ := mem_primarySet.mp hw
          have hp_dvd : p ∣ zNormNat w := by
            rw [hn, pow_succ, pow_succ]
            exact ⟨p ^ k' * p * m, by ring⟩
          obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_prime_dvd_coords hp hp2 hp_dvd
          let z : ZOmega := ⟨a, b⟩
          have hwz : zInt (p : ℤ) * z = w := by
            rw [zInt_mul]; exact ZOmega.ext ha.symm hb.symm
          have hzn : zNormNat z = p ^ k' * m := by
            have hpn : zNormNat (zInt (p : ℤ)) = p * p := by
              unfold zNormNat; rw [zInt_norm]; exact_mod_cast Int.toNat_natCast (p * p)
            have h1 : p * p * zNormNat z = p * p * (p ^ k' * m) := by
              calc p * p * zNormNat z = zNormNat (zInt (p : ℤ) * z) := by rw [zNormNat_mul, hpn]
                _ = zNormNat w := by rw [hwz]
                _ = p ^ (k' + 2) * m := hn
                _ = p * p * (p ^ k' * m) := by ring
            exact mul_left_cancel₀ (mul_ne_zero hp.ne_zero hp.ne_zero) h1
          have hzpr : IsPrimary z := by
            have hp0 : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
            exact ⟨by nlinarith [hpr.1], by nlinarith [hpr.2]⟩
          exact ⟨z, mem_primarySet.mpr ⟨hzn, hzpr⟩, hwz⟩
      rw [hstep, ih k' (by omega)]
      have : (k' + 2) % 2 = k' % 2 := by omega
      rw [this]

private lemma split_prime_exists {p : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1) :
    ∃ piZ : ZOmega, zNormNat piZ = p ∧ ¬ piZ ∣ zConj piZ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  let e : ℕ := (p - 1) / 3
  have he3 : 3 * e = p - 1 := by dsimp only [e]; omega
  have he_pos : 0 < e := by have := hp.two_le; dsimp only [e]; omega
  let u : (ZMod p)ˣ := g ^ e
  have hu3 : u ^ 3 = 1 := by
    dsimp only [u]; rw [← pow_mul, mul_comm, he3, ← hord, pow_orderOf_eq_one]
  have hu1 : u ≠ 1 := by
    intro h
    have hdvd : orderOf g ∣ e := orderOf_dvd_of_pow_eq_one h
    have hle : p - 1 ≤ e := hord ▸ Nat.le_of_dvd he_pos hdvd
    omega
  let c0 : ZMod p := (u : ZMod p)
  have hc0_ne1 : c0 ≠ 1 := fun h => hu1 (Units.ext h)
  have hc0_sq : c0 ^ 2 + c0 + 1 = 0 := by
    have h3 : c0 ^ 3 - 1 = 0 := by
      have : c0 ^ 3 = 1 := by
        dsimp only [c0]
        rw [show (u : ZMod p) ^ 3 = ((u ^ 3 : (ZMod p)ˣ) : ZMod p) from by simp [pow_succ], hu3]
        rfl
      exact sub_eq_zero.mpr this
    have hfac : (c0 - 1) * (c0 ^ 2 + c0 + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hc0_ne1)
  let c : ℤ := (c0.val : ℤ)
  have hpc : (p : ℤ) ∣ c * c + c + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast : (c : ZMod p) = c0 := by dsimp only [c]; exact_mod_cast ZMod.natCast_zmod_val c0
    push_cast
    rw [hcast]
    linear_combination hc0_sq
  let w : ZOmega := ⟨c, 1⟩
  have hp_ne : zInt (p : ℤ) ≠ 0 := fun h => hp.ne_zero (by
    have hre := congrArg ZOmega.re h; change (p : ℤ) = 0 at hre; exact_mod_cast hre)
  obtain ⟨piZ, hpiZ_ne, hpiZp, hpiZw, u0, v0, hpiZuv⟩ := zGcd_exists (zInt (p : ℤ)) w (Or.inl hp_ne)
  have hpiZ_dvd_p2 : zNormNat piZ ∣ p * p := by
    obtain ⟨t, ht⟩ := hpiZp
    have h1 : zNormNat piZ * zNormNat t = p * p := by
      rw [← zNormNat_mul, ← ht]
      unfold zNormNat; rw [zInt_norm]; exact_mod_cast Int.toNat_natCast (p * p)
    exact ⟨zNormNat t, h1.symm⟩
  have hp_dvd_piZ : p ∣ zNormNat piZ := by
    have hcross : ∀ a b : ZOmega, (p : ℤ) ∣ zNorm (a * zInt (p : ℤ) + b * w) := by
      intro a b
      have h1 : (a * zInt (p : ℤ) + b * w) * zConj (a * zInt (p : ℤ) + b * w) =
          zInt (zNorm (a * zInt (p : ℤ) + b * w)) := zMul_conj _
      have hnw : (p : ℤ) ∣ zNorm w := by unfold w zNorm; simpa using hpc
      have hexp : zNorm (a * zInt (p : ℤ) + b * w) =
          (p : ℤ) * (p : ℤ) * zNorm a +
          (p : ℤ) * (2 * a.re * (b.re * c - b.im) + a.re * (b.re + b.im * c + b.im) +
            a.im * (b.re * c - b.im) + 2 * a.im * (b.re + b.im * c + b.im)) +
          zNorm b * zNorm w := by
        change ((a.re * p - a.im * 0) + (b.re * c - b.im * 1)) * ((a.re * p - a.im * 0) + (b.re * c - b.im * 1)) +
          ((a.re * p - a.im * 0) + (b.re * c - b.im * 1)) *
            ((a.re * 0 + a.im * p + a.im * 0) + (b.re * 1 + b.im * c + b.im * 1)) +
          ((a.re * 0 + a.im * p + a.im * 0) + (b.re * 1 + b.im * c + b.im * 1)) *
            ((a.re * 0 + a.im * p + a.im * 0) + (b.re * 1 + b.im * c + b.im * 1)) =
          (p : ℤ) * (p : ℤ) * (a.re * a.re + a.re * a.im + a.im * a.im) +
          (p : ℤ) * (2 * a.re * (b.re * c - b.im) + a.re * (b.re + b.im * c + b.im) +
            a.im * (b.re * c - b.im) + 2 * a.im * (b.re + b.im * c + b.im)) +
          (b.re * b.re + b.re * b.im + b.im * b.im) * (c * c + c * 1 + 1 * 1)
        ring
      rw [hexp]
      refine dvd_add (dvd_add ?_ ?_) (dvd_mul_of_dvd_right hnw _)
      · exact ⟨(p : ℤ) * zNorm a, by ring⟩
      · exact ⟨_, rfl⟩
    have hzd := hpiZuv ▸ hcross u0 v0
    obtain ⟨t, ht⟩ := hzd
    have hcast := zNormNat_cast piZ
    have ht_nn : 0 ≤ t := by nlinarith [zNorm_nonneg piZ, hp.pos]
    refine ⟨t.toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg ht_nn, hcast, ht]
  have hpiZ_ne_p2 : zNormNat piZ ≠ p * p := by
    intro h
    obtain ⟨t, ht⟩ := hpiZp
    have ht1 : zNormNat t = 1 := by
      have h1 : zNormNat piZ * zNormNat t = p * p := by
        rw [← zNormNat_mul, ← ht]
        unfold zNormNat; rw [zInt_norm]; exact_mod_cast Int.toNat_natCast (p * p)
      rw [h] at h1
      have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
      nlinarith
    have htn1 : zNorm t = 1 := by have := zNormNat_cast t; omega
    obtain ⟨q, hq⟩ := hpiZw
    have hp_dvd_w : zInt (p : ℤ) ∣ w := by
      refine ⟨zConj t * q, ?_⟩
      calc w = piZ * q := hq
        _ = piZ * (t * zConj t) * q := by rw [zUnit_inv t htn1, mul_one]
        _ = (piZ * t) * (zConj t * q) := by ring
        _ = zInt (p : ℤ) * (zConj t * q) := by rw [← ht]
    obtain ⟨r, hr⟩ := hp_dvd_w
    rw [zInt_mul] at hr
    have him1 : (p : ℤ) * r.im = 1 := (congrArg ZOmega.im hr).symm
    have hp2_le : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have : r.im = 0 ∨ r.im ≥ 1 ∨ r.im ≤ -1 := by omega
    rcases this with h0 | h1 | hm1 <;> nlinarith
  have hpiZ_norm : zNormNat piZ = p := by
    obtain ⟨k, hk⟩ := hp_dvd_piZ
    have hk_dvd : k ∣ p := by
      obtain ⟨m, hm⟩ := hpiZ_dvd_p2
      refine ⟨m, ?_⟩
      rw [hk] at hm
      have h1 : p * (k * m) = p * p := by linarith
      exact (mul_left_cancel₀ hp.ne_zero h1).symm
    rcases (Nat.dvd_prime hp).mp hk_dvd with rfl | rfl
    · simpa using hk
    · exact absurd hk hpiZ_ne_p2
  refine ⟨piZ, hpiZ_norm, ?_⟩
  intro hdvd
  obtain ⟨u, hu⟩ := hdvd
  have hu1 : zNormNat u = 1 := by
    have h1 : zNormNat piZ * zNormNat u = zNormNat piZ := by
      rw [← zNormNat_mul, ← hu, zNormNat_conj]
    have hpos : 0 < zNormNat piZ := hpiZ_norm ▸ hp.pos
    nlinarith
  have hun1 : zNorm u = 1 := by have := zNormNat_cast u; omega
  obtain ⟨k, rfl⟩ := zNorm_eq_one_iff.mp hun1
  have hpn : zNorm piZ = (p : ℤ) := by rw [← zNormNat_cast, hpiZ_norm]
  unfold zNorm at hpn
  have hsq_imp : ∀ x : ℤ, x * x = (p : ℤ) → False := by
    intro x hx
    have hnat : x.natAbs * x.natAbs = p := by
      have h1 : (x.natAbs : ℤ) * (x.natAbs : ℤ) = (p : ℤ) := by
        rcases Int.natAbs_eq x with h | h <;> nlinarith
      exact_mod_cast h1
    have hd : x.natAbs ∣ p := ⟨x.natAbs, hnat.symm⟩
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1
    · rw [h1] at hnat; omega
    · rw [h1] at hnat; nlinarith [hp.two_le]
  have h3_imp : ∀ x : ℤ, 3 * (x * x) = (p : ℤ) → False := by
    intro x hx
    have : (p : ℤ) % 3 = 0 := by omega
    omega
  fin_cases k
  · have he := ZOmega.ext_iff.mp hu
    simp only [zConj, zUnit] at he
    change piZ.re + piZ.im = piZ.re * 1 - piZ.im * 0 ∧ -piZ.im = piZ.re * 0 + piZ.im * 1 + piZ.im * 0 at he
    have h0 : piZ.im = 0 := by linarith [he.1, he.2]
    rw [h0] at hpn
    exact hsq_imp piZ.re (by linarith)
  · have he := ZOmega.ext_iff.mp hu
    simp only [zConj, zUnit] at he
    change piZ.re + piZ.im = piZ.re * 0 - piZ.im * 1 ∧ -piZ.im = piZ.re * 1 + piZ.im * 0 + piZ.im * 1 at he
    have h0 : piZ.re = -2 * piZ.im := by linarith [he.1, he.2]
    rw [h0] at hpn
    exact h3_imp piZ.im (by linarith)
  · have he := ZOmega.ext_iff.mp hu
    simp only [zConj, zUnit] at he
    change piZ.re + piZ.im = piZ.re * (-1) - piZ.im * 1 ∧ -piZ.im = piZ.re * 1 + piZ.im * (-1) + piZ.im * 1 at he
    have h0 : piZ.re = -piZ.im := by linarith [he.1, he.2]
    rw [h0] at hpn
    exact hsq_imp piZ.im (by linarith)
  · have he := ZOmega.ext_iff.mp hu
    simp only [zConj, zUnit] at he
    change piZ.re + piZ.im = piZ.re * (-1) - piZ.im * 0 ∧ -piZ.im = piZ.re * 0 + piZ.im * (-1) + piZ.im * 0 at he
    have h0 : piZ.im = -2 * piZ.re := by linarith [he.1, he.2]
    rw [h0] at hpn
    exact h3_imp piZ.re (by linarith)
  · have he := ZOmega.ext_iff.mp hu
    simp only [zConj, zUnit] at he
    change piZ.re + piZ.im = piZ.re * 0 - piZ.im * (-1) ∧ -piZ.im = piZ.re * (-1) + piZ.im * 0 + piZ.im * (-1) at he
    have h0 : piZ.re = 0 := by linarith [he.1, he.2]
    rw [h0] at hpn
    exact hsq_imp piZ.im (by linarith)
  · have he := ZOmega.ext_iff.mp hu
    simp only [zConj, zUnit] at he
    change piZ.re + piZ.im = piZ.re * 1 - piZ.im * (-1) ∧ -piZ.im = piZ.re * (-1) + piZ.im * 1 + piZ.im * (-1) at he
    have h0 : piZ.im = piZ.re := by linarith [he.1, he.2]
    rw [h0] at hpn
    exact h3_imp piZ.re (by linarith)

private lemma primarySet_split_pow {p k m : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1)
    (hm : 1 ≤ m) (hndvd : ¬ p ∣ m) :
    (primarySet (p ^ k * m)).card = (k + 1) * (primarySet m).card := by
  obtain ⟨piZ, hpiZ_norm, hpiZ_nc⟩ := split_prime_exists hp hp1
  let piZ' : ZOmega := zConj piZ
  have hpiZ'_norm : zNormNat piZ' = p := by rw [zNormNat_conj, hpiZ_norm]
  have hpiZ_ne : piZ ≠ 0 := fun h => hp.ne_zero (by rw [← hpiZ_norm, h]; rfl)
  have hpiZ'_ne : piZ' ≠ 0 := fun h => hp.ne_zero (by rw [← hpiZ'_norm, h]; rfl)
  have hpiZ'_nc : ¬ piZ' ∣ piZ := by
    intro ⟨u, hu⟩
    apply hpiZ_nc
    have hu1 : zNormNat u = 1 := by
      have h1 : zNormNat piZ' * zNormNat u = zNormNat piZ := by rw [← zNormNat_mul, ← hu]
      rw [hpiZ'_norm, hpiZ_norm] at h1
      nlinarith [hp.pos]
    have hun1 : zNorm u = 1 := by have := zNormNat_cast u; omega
    refine ⟨zConj u, ?_⟩
    calc piZ' = piZ' * (u * zConj u) := by rw [zUnit_inv u hun1, mul_one]
      _ = (piZ' * u) * zConj u := by ring
      _ = piZ * zConj u := by rw [← hu]
  have hprod_p : piZ * piZ' = zInt (p : ℤ) := by
    dsimp only [piZ']
    rw [zMul_conj, ← zNormNat_cast, hpiZ_norm]
  have hdvd_not_m : ∀ {w : ZOmega}, zNormNat w = m → ¬ piZ ∣ w ∧ ¬ piZ' ∣ w := by
    intro w hw
    constructor
    · rintro ⟨q, rfl⟩
      apply hndvd
      rw [← hw, zNormNat_mul, hpiZ_norm]
      exact dvd_mul_right p _
    · rintro ⟨q, rfl⟩
      apply hndvd
      rw [← hw, zNormNat_mul, hpiZ'_norm]
      exact dvd_mul_right p _
  have hdvd_pow_not : ∀ {a b : ZOmega} {q : ℕ}, q.Prime → zNormNat a = q → ¬ a ∣ b → ∀ r : ℕ, ¬ a ∣ b ^ r := by
    intro a b q hq ha hnab r
    induction r with
    | zero =>
      rintro ⟨c, hc⟩
      have h1 : zNormNat a * zNormNat c = 1 := by rw [← zNormNat_mul, ← hc]; rfl
      rw [ha] at h1
      rcases Nat.eq_zero_or_pos (zNormNat c) with h0 | hpos
      · rw [h0, mul_zero] at h1; omega
      · nlinarith [hq.two_le]
    | succ r ih =>
      rw [pow_succ]
      intro hd
      rcases zPrime_dvd_mul hq ha hd with h1 | h2
      · exact ih h1
      · exact hnab h2
  let S : Finset (Fin (k + 1) × ZOmega) := Finset.univ ×ˢ primarySet m
  have hbij : (primarySet (p ^ k * m)).card = S.card := by
    symm
    refine Finset.card_bij (fun x _ => zNormalize (piZ ^ x.1.val * piZ' ^ (k - x.1.val) * x.2)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, hxm⟩ := Finset.mem_product.mp hx
      obtain ⟨hwn, _⟩ := mem_primarySet.mp hxm
      have hne : piZ ^ x.1.val * piZ' ^ (k - x.1.val) * x.2 ≠ 0 := by
        intro h
        have hn0 : zNormNat (piZ ^ x.1.val * piZ' ^ (k - x.1.val) * x.2) = 0 := by rw [h]; rfl
        have hnpow : ∀ (a : ZOmega) (r : ℕ), zNormNat (a ^ r) = (zNormNat a) ^ r := by
          intro a r; induction r with
          | zero => rfl
          | succ r ih => rw [pow_succ, zNormNat_mul, ih, pow_succ]
        rw [zNormNat_mul, zNormNat_mul, hnpow, hnpow, hpiZ_norm, hpiZ'_norm, hwn,
          ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.1.isLt)] at hn0
        have : 0 < p ^ k * m := Nat.mul_pos (pow_pos hp.pos k) hm
        omega
      refine mem_primarySet.mpr ⟨?_, (zNormalize_spec hne).1⟩
      rw [zNormalize_normNat hne, zNormNat_mul, zNormNat_mul]
      have hnpow : ∀ (a : ZOmega) (r : ℕ), zNormNat (a ^ r) = (zNormNat a) ^ r := by
        intro a r; induction r with
        | zero => rfl
        | succ r ih => rw [pow_succ, zNormNat_mul, ih, pow_succ]
      rw [hnpow, hnpow, hpiZ_norm, hpiZ'_norm, hwn, ← pow_add,
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.1.isLt)]
    · intro x1 hx1 x2 hx2 heq
      obtain ⟨_, hx1m⟩ := Finset.mem_product.mp hx1
      obtain ⟨_, hx2m⟩ := Finset.mem_product.mp hx2
      obtain ⟨hw1n, hw1p⟩ := mem_primarySet.mp hx1m
      obtain ⟨hw2n, hw2p⟩ := mem_primarySet.mp hx2m
      have hne_term : ∀ (j : Fin (k + 1)) (w : ZOmega), zNormNat w = m →
          piZ ^ j.val * piZ' ^ (k - j.val) * w ≠ 0 := by
        intro j w hwn h
        have hnpow : ∀ (a : ZOmega) (r : ℕ), zNormNat (a ^ r) = (zNormNat a) ^ r := by
          intro a r; induction r with
          | zero => rfl
          | succ r ih => rw [pow_succ, zNormNat_mul, ih, pow_succ]
        have hn0 : zNormNat (piZ ^ j.val * piZ' ^ (k - j.val) * w) = 0 := by rw [h]; rfl
        rw [zNormNat_mul, zNormNat_mul, hnpow, hnpow, hpiZ_norm, hpiZ'_norm, hwn,
          ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.isLt)] at hn0
        have : 0 < p ^ k * m := Nat.mul_pos (pow_pos hp.pos k) hm
        omega
      obtain ⟨u, hu⟩ := (zNormalize_eq_iff (hne_term x1.1 x1.2 hw1n) (hne_term x2.1 x2.2 hw2n)).mp heq
      have hj_eq : x1.1 = x2.1 := by
        by_contra hne_j
        have hlt_or : x1.1.val < x2.1.val ∨ x2.1.val < x1.1.val :=
          lt_or_gt_of_ne (fun h => hne_j (Fin.ext h))
        have hkill : ∀ (j1 j2 : Fin (k + 1)) (w1 w2 : ZOmega) (uu : ZOmega),
            zNormNat w1 = m → zNormNat w2 = m → j1.val < j2.val →
            piZ ^ j1.val * piZ' ^ (k - j1.val) * w1 = uu * (piZ ^ j2.val * piZ' ^ (k - j2.val) * w2) → False := by
          intro j1 j2 w1 w2 uu h1 h2 hlt hmul
          have hpow1 : piZ ^ j2.val = piZ ^ j1.val * piZ ^ (j2.val - j1.val) := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le]
          have hmul' : piZ ^ j1.val * (piZ' ^ (k - j1.val) * w1) =
              piZ ^ j1.val * (piZ ^ (j2.val - j1.val) * (uu * (piZ' ^ (k - j2.val) * w2))) := by
            rw [← mul_assoc, hmul, hpow1]; ring
          have hpiZpow_ne : piZ ^ j1.val ≠ 0 := by
            intro h0
            have : zNormNat (piZ ^ j1.val) = 0 := by rw [h0]; rfl
            have hnp : ∀ r, zNormNat (piZ ^ r) = p ^ r := by
              intro r; induction r with
              | zero => rfl
              | succ r ih => rw [pow_succ, zNormNat_mul, ih, hpiZ_norm, pow_succ]
            rw [hnp] at this
            exact absurd this (pow_ne_zero _ hp.ne_zero)
          have hcancel := zOmega_mul_left_cancel hpiZpow_ne hmul'
          have hpiZ_dvd : piZ ∣ piZ' ^ (k - j1.val) * w1 := by
            have hpos : 1 ≤ j2.val - j1.val := by omega
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpos
            refine ⟨piZ ^ t * (uu * (piZ' ^ (k - j2.val) * w2)), ?_⟩
            rw [hcancel, ht, pow_add, pow_one]; ring
          rcases zPrime_dvd_mul hp hpiZ_norm hpiZ_dvd with hL | hR
          · exact hdvd_pow_not hp hpiZ_norm hpiZ_nc (k - j1.val) hL
          · exact (hdvd_not_m h1).1 hR
        rcases hlt_or with hlt | hlt
        · exact hkill x1.1 x2.1 x1.2 x2.2 (zUnit u) hw1n hw2n hlt hu
        · have hu_inv : zConj (zUnit u) * zUnit u = 1 := by rw [mul_comm]; exact zUnit_inv _ (zUnit_norm u)
          have hu' : piZ ^ x2.1.val * piZ' ^ (k - x2.1.val) * x2.2 =
              zConj (zUnit u) * (piZ ^ x1.1.val * piZ' ^ (k - x1.1.val) * x1.2) := by
            rw [hu, ← mul_assoc, hu_inv, one_mul]
          exact hkill x2.1 x1.1 x2.2 x1.2 (zConj (zUnit u)) hw2n hw1n hlt hu'
      rw [hj_eq] at hu
      have hfac_ne : piZ ^ x2.1.val * piZ' ^ (k - x2.1.val) ≠ 0 := by
        intro h0
        have : piZ ^ x2.1.val * piZ' ^ (k - x2.1.val) * x2.2 = 0 := by rw [h0, zero_mul]
        exact hne_term x2.1 x2.2 hw2n this
      have hu' : (piZ ^ x2.1.val * piZ' ^ (k - x2.1.val)) * x1.2 =
          (piZ ^ x2.1.val * piZ' ^ (k - x2.1.val)) * (zUnit u * x2.2) := by
        rw [hu]; ring
      have hw_eq : x1.2 = zUnit u * x2.2 := zOmega_mul_left_cancel hfac_ne hu'
      have hx1ne : x1.2 ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hw1n; omega
      have hx2ne : x2.2 ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hw2n; omega
      have hnorm_w : zNormalize x1.2 = zNormalize x2.2 := (zNormalize_eq_iff hx1ne hx2ne).mpr ⟨u, hw_eq⟩
      rw [zNormalize_of_primary hw1p, zNormalize_of_primary hw2p] at hnorm_w
      exact Prod.ext hj_eq hnorm_w
    · intro z hz
      obtain ⟨hzn, hzpr⟩ := mem_primarySet.mp hz
      have hfac : ∀ (r : ℕ) (y : ZOmega), zNormNat y = p ^ r * m →
          ∃ j : ℕ, j ≤ r ∧ ∃ w : ZOmega, zNormNat w = m ∧ y = piZ ^ j * piZ' ^ (r - j) * w := by
        intro r
        induction r with
        | zero =>
          intro y hy
          exact ⟨0, le_rfl, y, by simpa using hy, by simp⟩
        | succ r ih =>
          intro y hy
          have hpy : zInt (p : ℤ) ∣ y * zConj y := by
            rw [zMul_conj, ← zNormNat_cast, hy]
            refine ⟨zInt ((p ^ r * m : ℕ) : ℤ), ?_⟩
            rw [zInt_mul]
            apply ZOmega.ext
            · change ((p ^ (r + 1) * m : ℕ) : ℤ) = (p : ℤ) * ((p ^ r * m : ℕ) : ℤ)
              push_cast; ring
            · change (0 : ℤ) = (p : ℤ) * 0; ring
          have hpiZ_dvd_yy : piZ ∣ y * zConj y := dvd_trans ⟨piZ', hprod_p.symm⟩ hpy
          rcases zPrime_dvd_mul hp hpiZ_norm hpiZ_dvd_yy with ⟨y1, hy1⟩ | ⟨y1, hy1⟩
          · have hy1n : zNormNat y1 = p ^ r * m := by
              have h1 : p * zNormNat y1 = p * (p ^ r * m) := by
                calc p * zNormNat y1 = zNormNat (piZ * y1) := by rw [zNormNat_mul, hpiZ_norm]
                  _ = zNormNat y := by rw [← hy1]
                  _ = p ^ (r + 1) * m := hy
                  _ = p * (p ^ r * m) := by ring
              exact mul_left_cancel₀ hp.ne_zero h1
            obtain ⟨j, hj, w, hwn, hy1eq⟩ := ih y1 hy1n
            refine ⟨j + 1, by omega, w, hwn, ?_⟩
            rw [hy1, hy1eq, show r + 1 - (j + 1) = r - j by omega, pow_succ]
            ring
          · have hpiZ'_dvd_y : piZ' ∣ y := by
              refine ⟨zConj y1, ?_⟩
              have hcc : ∀ a : ZOmega, zConj (zConj a) = a := fun a => by
                apply ZOmega.ext <;> unfold zConj <;> ring
              have hcmul : ∀ a b : ZOmega, zConj (a * b) = zConj a * zConj b := fun a b => by
                apply ZOmega.ext
                · change (a.re * b.re - a.im * b.im) + (a.re * b.im + a.im * b.re + a.im * b.im) =
                    (a.re + a.im) * (b.re + b.im) - (-a.im) * (-b.im); ring
                · change -(a.re * b.im + a.im * b.re + a.im * b.im) =
                    (a.re + a.im) * (-b.im) + (-a.im) * (b.re + b.im) + (-a.im) * (-b.im); ring
              calc y = zConj (zConj y) := (hcc y).symm
                _ = zConj (piZ * y1) := by rw [hy1]
                _ = piZ' * zConj y1 := hcmul piZ y1
            obtain ⟨y2, hy2⟩ := hpiZ'_dvd_y
            have hy2n : zNormNat y2 = p ^ r * m := by
              have h1 : p * zNormNat y2 = p * (p ^ r * m) := by
                calc p * zNormNat y2 = zNormNat (piZ' * y2) := by rw [zNormNat_mul, hpiZ'_norm]
                  _ = zNormNat y := by rw [← hy2]
                  _ = p ^ (r + 1) * m := hy
                  _ = p * (p ^ r * m) := by ring
              exact mul_left_cancel₀ hp.ne_zero h1
            obtain ⟨j, hj, w, hwn, hy2eq⟩ := ih y2 hy2n
            refine ⟨j, by omega, w, hwn, ?_⟩
            rw [hy2, hy2eq, show r + 1 - j = (r - j) + 1 by omega, pow_succ]
            ring
      obtain ⟨j, hj, w, hwn, hzeq⟩ := hfac k z hzn
      have hwne : w ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hwn; omega
      have hzne : z ≠ 0 := fun h => by
        rw [h, zNormNat_eq_zero.mpr rfl] at hzn; have : 0 < p ^ k * m := Nat.mul_pos (pow_pos hp.pos k) hm; omega
      let w0 := zNormalize w
      obtain ⟨hw0p, u, hu⟩ := zNormalize_spec hwne
      have hw0n : zNormNat w0 = m := (zNormalize_normNat hwne).trans hwn
      refine ⟨(⟨j, Nat.lt_succ_of_le hj⟩, w0), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        mem_primarySet.mpr ⟨hw0n, hw0p⟩⟩, ?_⟩
      have hterm_ne : piZ ^ j * piZ' ^ (k - j) * w0 ≠ 0 := by
        intro h0
        have : piZ ^ j * piZ' ^ (k - j) * (zUnit u * w) = 0 := by rwa [← hu]
        have : zUnit u * z = 0 := by rw [hzeq]; linear_combination this
        rcases zOmega_noZeroDivisors this with hu0 | hz0
        · have := zUnit_norm u; rw [hu0] at this; exact absurd this (by decide)
        · exact hzne hz0
      have heq_norm : zNormalize (piZ ^ j * piZ' ^ (k - j) * w0) = zNormalize z := by
        rw [zNormalize_eq_iff hterm_ne hzne]
        refine ⟨u, ?_⟩
        rw [hzeq, show w0 = zUnit u * w from hu]; ring
      rwa [zNormalize_of_primary hzpr] at heq_norm
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma sum_chi3_divisors_mul_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (∑ d ∈ (a * b).divisors, chi3 d) = (∑ d ∈ a.divisors, chi3 d) * (∑ d ∈ b.divisors, chi3 d) := by
  have hbij : ∑ d ∈ (a * b).divisors, chi3 d = ∑ p ∈ a.divisors ×ˢ b.divisors, chi3 (p.1 * p.2) := by
    symm
    refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      rw [Nat.mem_divisors] at hp1 hp2 ⊢
      exact ⟨mul_dvd_mul hp1.1 hp2.1, mul_ne_zero hp1.2 hp2.2⟩
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨hp1a, hp1b⟩ := Finset.mem_product.mp hp1
      obtain ⟨hp2a, hp2b⟩ := Finset.mem_product.mp hp2
      have hd1a := (Nat.mem_divisors.mp hp1a).1
      have hd1b := (Nat.mem_divisors.mp hp1b).1
      have hd2a := (Nat.mem_divisors.mp hp2a).1
      have hd2b := (Nat.mem_divisors.mp hp2b).1
      have hc1 : Nat.Coprime p1.1 p2.2 := hcop.coprime_dvd_left hd1a |>.coprime_dvd_right hd2b
      have hc2 : Nat.Coprime p2.1 p1.2 := hcop.coprime_dvd_left hd2a |>.coprime_dvd_right hd1b
      have h12 : p1.1 ∣ p2.1 := hc1.dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
      have h21 : p2.1 ∣ p1.1 := hc2.dvd_of_dvd_mul_right ⟨p2.2, heq⟩
      have hfst : p1.1 = p2.1 := Nat.dvd_antisymm h12 h21
      have hp1_ne : p1.1 ≠ 0 := fun h => (Nat.mem_divisors.mp hp1a).2 (zero_dvd_iff.mp (h ▸ hd1a))
      have hsnd : p1.2 = p2.2 := by
        dsimp only at heq
        rw [hfst] at heq
        exact mul_left_cancel₀ (hfst ▸ hp1_ne) heq
      exact Prod.ext hfst hsnd
    · intro d hd
      obtain ⟨hdab, hab0⟩ := Nat.mem_divisors.mp hd
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩
      · dsimp only
        have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
        have hdvd1 : Nat.gcd d a * Nat.gcd d b ∣ d :=
          hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
        have hdvd2 : d ∣ Nat.gcd d a * Nat.gcd d b := by
          have hgpos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
          let q : ℕ := d / Nat.gcd d a
          have hq_mul : Nat.gcd d a * q = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
          have ha_mul : Nat.gcd d a * (a / Nat.gcd d a) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)
          have hq_dvd_ab : q ∣ (a / Nat.gcd d a) * b := by
            have h1 : Nat.gcd d a * q ∣ Nat.gcd d a * ((a / Nat.gcd d a) * b) := by
              rw [hq_mul, ← mul_assoc, ha_mul]; exact hdab
            exact (Nat.mul_dvd_mul_iff_left hgpos).mp h1
          have hq_cop : Nat.Coprime q (a / Nat.gcd d a) :=
            Nat.coprime_div_gcd_div_gcd hgpos
          have hq_dvd_b : q ∣ b := hq_cop.dvd_of_dvd_mul_left hq_dvd_ab
          have hq_dvd_d : q ∣ d := ⟨Nat.gcd d a, by linarith⟩
          have hq_dvd_gb : q ∣ Nat.gcd d b := Nat.dvd_gcd hq_dvd_d hq_dvd_b
          calc d = Nat.gcd d a * q := hq_mul.symm
            _ ∣ Nat.gcd d a * Nat.gcd d b := Nat.mul_dvd_mul_left (Nat.gcd d a) hq_dvd_gb
        exact Nat.dvd_antisymm hdvd1 hdvd2
  rw [hbij]
  simp_rw [chi3_mul]
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

private lemma card_primarySet_eq_sum_chi3 : ∀ N : ℕ, 1 ≤ N →
    ((primarySet N).card : ℤ) = ∑ d ∈ N.divisors, chi3 d := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases h1 : N = 1
    · subst h1; simp [primarySet_one, chi3]
    · let p : ℕ := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpN : p ∣ N := Nat.minFac_dvd N
      let k : ℕ := N.factorization p
      have hk_pos : 1 ≤ k := by
        have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
      let m : ℕ := N / p ^ k
      have hN_eq : N = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm1
        · rw [hm0, mul_zero] at hN_eq; omega
        · exact hm1
      have hndvd : ¬ p ∣ m := by
        intro hd
        have hsucc : p ^ (k + 1) ∣ N := by
          obtain ⟨t, ht⟩ := hd
          refine ⟨t, ?_⟩
          rw [hN_eq, ht, pow_succ]; ring
        have hle : k + 1 ≤ N.factorization p :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mp hsucc
        omega
      have hm_lt : m < N := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        rw [hN_eq]; nlinarith
      have hcop : Nat.Coprime (p ^ k) m :=
        (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hdiv_pk : (p ^ k).divisors = (Finset.range (k + 1)).image (fun j => p ^ j) := by
        rw [Nat.divisors_prime_pow hp]
        ext x
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_image]
      have hsum_pk : ∑ d ∈ (p ^ k).divisors, chi3 d = ∑ j ∈ Finset.range (k + 1), chi3 (p ^ j) := by
        rw [hdiv_pk, Finset.sum_image]
        intro a _ b _ hab
        exact Nat.pow_right_injective hp.two_le hab
      have hchi_pow : ∀ j : ℕ, chi3 (p ^ j) = (chi3 p) ^ j := by
        intro j; induction j with
        | zero => simp [chi3]
        | succ j ihj => rw [pow_succ, chi3_mul, ihj, pow_succ]
      have hsum_split : ∑ d ∈ N.divisors, chi3 d =
          (∑ j ∈ Finset.range (k + 1), (chi3 p) ^ j) * ∑ d ∈ m.divisors, chi3 d := by
        rw [hN_eq, sum_chi3_divisors_mul_coprime hcop, hsum_pk]
        simp_rw [hchi_pow]
      have hih := ih m hm_lt hm_pos
      have hmod3 : p % 3 < 3 := Nat.mod_lt p (by decide)
      interval_cases hpm : p % 3
      · have hp3 : p = 3 := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hpm)).resolve_left (by decide) |>.symm
        have hcard3 : ∀ r : ℕ, (primarySet (3 ^ r * m)).card = (primarySet m).card := by
          intro r; induction r with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ', mul_assoc, primarySet_three_mul (Nat.mul_pos (pow_pos (by decide) r) hm_pos), ihr]
        have hsum3 : ∑ j ∈ Finset.range (k + 1), (chi3 3) ^ j = 1 := by
          rw [show k + 1 = 1 + k by omega, Finset.sum_range_add]
          have h0 : ∑ x ∈ Finset.range 1, (chi3 3) ^ x = 1 := by simp [chi3]
          have hrest : ∑ x ∈ Finset.range k, (chi3 3) ^ (1 + x) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [show chi3 3 = 0 by decide, zero_pow (by omega)]
          rw [h0, hrest, add_zero]
        rw [hsum_split, hp3, hsum3, one_mul, ← hih, hN_eq, hp3, hcard3 k]
      · have hchi1 : chi3 p = 1 := by unfold chi3; simp [hpm]
        have hsum1 : ∑ j ∈ Finset.range (k + 1), (chi3 p) ^ j = ((k + 1 : ℕ) : ℤ) := by
          simp [hchi1]
        rw [hsum_split, hsum1, ← hih, hN_eq, primarySet_split_pow hp hpm hm_pos hndvd]
        push_cast; ring
      · have hchi2 : chi3 p = -1 := by unfold chi3; simp [hpm]
        have hsum2 : ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j = if r % 2 = 0 then 1 else 0 := by
          intro r; induction r with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr]
            by_cases hr : r % 2 = 0
            · have h1 : (r + 1) % 2 = 1 := by omega
              have hpow : (-1 : ℤ) ^ (r + 1) = -1 := by
                obtain ⟨q, hq⟩ : ∃ q, r = 2 * q := ⟨r / 2, by omega⟩
                rw [hq, pow_succ, pow_mul]; norm_num
              simp [hr, h1, hpow]
            · have h1 : (r + 1) % 2 = 0 := by omega
              have hpow : (-1 : ℤ) ^ (r + 1) = 1 := by
                obtain ⟨q, hq⟩ : ∃ q, r + 1 = 2 * q := ⟨(r + 1) / 2, by omega⟩
                rw [hq, pow_mul]; norm_num
              simp [hr, h1, hpow]
        rw [hsum_split, hchi2, hsum2 k, ← hih, hN_eq, primarySet_inert_pow hp hpm hm_pos hndvd]
        split_ifs <;> simp

private lemma card_repSet_eq_six_sum_chi3 {N : ℕ} (hN : 1 ≤ N) :
    ((repSet N).card : ℤ) = 6 * ∑ d ∈ N.divisors, chi3 d := by
  rw [card_repSet_eq_six_mul_primary hN]
  push_cast
  rw [card_primarySet_eq_sum_chi3 N hN]

-- Section 2: Herglotz doubling proof of the real Poisson summation identity at s = 1.

private lemma le_of_deriv_le_on_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (h0 : f a = 0) {M : ℝ} (hg : ∀ x ∈ Set.Icc a b, g x ≤ M) :
    ∀ x ∈ Set.Icc a b, f x ≤ M * (x - a) := by
  intro x hx
  have hmono : MonotoneOn (fun t => M * (t - a) - f t) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · refine ContinuousOn.sub (by fun_prop) ?_
      intro t ht; exact (hf t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have h1 : HasDerivAt (fun u => M * (u - a)) M t := by
        simpa using ((hasDerivAt_id' t).sub_const a).const_mul M
      exact (h1.sub (hf t ht')).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have h1 : HasDerivAt (fun u => M * (u - a)) M t := by
        simpa using ((hasDerivAt_id' t).sub_const a).const_mul M
      have hd : HasDerivAt (fun u => M * (u - a) - f u) (M - g t) t := h1.sub (hf t ht')
      rw [hd.deriv]
      linarith [hg t ht']
  have hle := hmono ⟨le_rfl, hab⟩ hx hx.1
  simp only [sub_self, mul_zero, h0] at hle
  linarith

private lemma sinh_ge_self {v : ℝ} (hv : 0 ≤ v) : v ≤ Real.sinh v := by
  have hmono : MonotoneOn (fun t => Real.sinh t - t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro t _
    have hd : HasDerivAt (fun u => Real.sinh u - u) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
    rw [hd.deriv]
    linarith [Real.one_le_cosh t]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
  simp only [Real.sinh_zero, sub_zero] at h
  linarith

private lemma sinh_sub_self_le {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 2 * π) :
    Real.sinh v - v ≤ Real.cosh (2 * π) * v ^ 3 := by
  have hcosh_le : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), Real.cosh t ≤ Real.cosh (2 * π) := by
    intro t ht
    have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro u hu
      rw [(Real.hasDerivAt_cosh u).deriv]
      have hu0 : 0 ≤ u := interior_subset hu
      exact Real.sinh_nonneg_iff.mpr hu0
    exact hmono (Set.mem_Ici.mpr ht.1) (Set.mem_Ici.mpr (by positivity)) ht.2
  have hsinh_bd : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), Real.sinh t ≤ Real.cosh (2 * π) * t := by
    intro t ht
    have := le_of_deriv_le_on_Icc (f := Real.sinh) (g := Real.cosh) (by positivity)
      (fun u _ => Real.hasDerivAt_sinh u) Real.sinh_zero hcosh_le t ht
    simpa using this
  have hcosh1_bd : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), Real.cosh t - 1 ≤ Real.cosh (2 * π) * t ^ 2 := by
    intro t ht
    have hmono : MonotoneOn (fun u => Real.cosh (2 * π) * u ^ 2 - (Real.cosh u - 1)) (Set.Icc 0 (2 * π)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 * π)) (by fun_prop) (by fun_prop) ?_
      intro u hu
      have hu' := interior_subset hu
      have hd1 : HasDerivAt (fun x => Real.cosh (2 * π) * x ^ 2) (Real.cosh (2 * π) * (2 * u)) u := by
        simpa using ((hasDerivAt_pow 2 u).const_mul (Real.cosh (2 * π)))
      have hd2 : HasDerivAt (fun x => Real.cosh x - 1) (Real.sinh u) u :=
        (Real.hasDerivAt_cosh u).sub_const 1
      have hd : HasDerivAt (fun x => Real.cosh (2 * π) * x ^ 2 - (Real.cosh x - 1))
          (Real.cosh (2 * π) * (2 * u) - Real.sinh u) u := hd1.sub hd2
      rw [hd.deriv]
      have hsu := hsinh_bd u hu'
      have hcu : 0 ≤ Real.cosh (2 * π) * u := mul_nonneg (Real.cosh_pos _).le hu'.1
      linarith
    have h := hmono ⟨le_rfl, by positivity⟩ ht ht.1
    simp only [sq, mul_zero, Real.cosh_zero, sub_self] at h
    linarith
  have hmono : MonotoneOn (fun u => Real.cosh (2 * π) * u ^ 3 - (Real.sinh u - u)) (Set.Icc 0 (2 * π)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 * π)) (by fun_prop) (by fun_prop) ?_
    intro u hu
    have hu' := interior_subset hu
    have hd1 : HasDerivAt (fun x => Real.cosh (2 * π) * x ^ 3) (Real.cosh (2 * π) * (3 * u ^ 2)) u := by
      simpa using ((hasDerivAt_pow 3 u).const_mul (Real.cosh (2 * π)))
    have hd2 : HasDerivAt (fun x => Real.sinh x - x) (Real.cosh u - 1) u :=
      (Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)
    have hd : HasDerivAt (fun x => Real.cosh (2 * π) * x ^ 3 - (Real.sinh x - x))
        (Real.cosh (2 * π) * (3 * u ^ 2) - (Real.cosh u - 1)) u := hd1.sub hd2
    rw [hd.deriv]
    have hc1 := hcosh1_bd u hu'
    have hnn : 0 ≤ Real.cosh (2 * π) * u ^ 2 := mul_nonneg (Real.cosh_pos _).le (sq_nonneg u)
    linarith
  have h := hmono ⟨le_rfl, by positivity⟩ ⟨hv0, hv⟩ hv0
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, Real.sinh_zero, sub_zero] at h
  linarith

private lemma abs_sin_sub_self_le {u : ℝ} (_hu : |u| ≤ π / 2) :
    |Real.sin u - u| ≤ |u| ^ 3 := by
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 := by
    intro t ht
    have h1 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x := fun x hx => Real.sin_le hx
    have hcos : ∀ x : ℝ, 0 ≤ x → 1 - Real.cos x ≤ x ^ 2 := by
      intro x hx
      have hmono : MonotoneOn (fun w => w ^ 2 - (1 - Real.cos w)) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
        intro w hw
        have hw0 : 0 ≤ w := interior_subset hw
        have hd1 : HasDerivAt (fun r => r ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
        have hd2 : HasDerivAt (fun r => 1 - Real.cos r) (Real.sin w) w := by
          have h : HasDerivAt (fun r => 1 - Real.cos r) (0 - -Real.sin w) w :=
            (hasDerivAt_const w (1 : ℝ)).sub (Real.hasDerivAt_cos w)
          rwa [zero_sub, neg_neg] at h
        have hd : HasDerivAt (fun r => r ^ 2 - (1 - Real.cos r)) (2 * w - Real.sin w) w := hd1.sub hd2
        rw [hd.deriv]
        linarith [h1 w hw0]
      have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      simp only [sq, mul_zero, Real.cos_zero, sub_self] at h
      linarith
    have hmono : MonotoneOn (fun w => w ^ 3 - (w - Real.sin w)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro w hw
      have hw0 : 0 ≤ w := interior_subset hw
      have hd1 : HasDerivAt (fun r => r ^ 3) (3 * w ^ 2) w := by simpa using hasDerivAt_pow 3 w
      have hd2 : HasDerivAt (fun r => r - Real.sin r) (1 - Real.cos w) w :=
        (hasDerivAt_id' w).sub (Real.hasDerivAt_sin w)
      have hd : HasDerivAt (fun r => r ^ 3 - (r - Real.sin r)) (3 * w ^ 2 - (1 - Real.cos w)) w := hd1.sub hd2
      rw [hd.deriv]
      nlinarith [hcos w hw0, sq_nonneg w]
    have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [zero_pow (by decide : 3 ≠ 0), Real.sin_zero, sub_zero] at h
    exact ⟨by linarith [h1 t ht], by linarith⟩
  by_cases h0 : 0 ≤ u
  · rw [abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (hpos u h0).1]
    exact (hpos u h0).2
  · have hneg : 0 ≤ -u := by linarith
    rw [abs_of_neg (lt_of_not_ge h0)]
    have heq : Real.sin u - u = (-u) - Real.sin (-u) := by rw [Real.sin_neg]; ring
    rw [heq, abs_of_nonneg (hpos (-u) hneg).1]
    exact (hpos (-u) hneg).2

private lemma hasSum_sum_elim {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (Sum.elim f g) (a + b) := by
  classical
  let proj : Finset (α ⊕ β) → Finset α × Finset β := fun s =>
    (s.preimage Sum.inl Sum.inl_injective.injOn, s.preimage Sum.inr Sum.inr_injective.injOn)
  have hproj_tend : Tendsto proj atTop (atTop ×ˢ atTop) := by
    refine Filter.Tendsto.prodMk ?_ ?_
    · refine Filter.tendsto_atTop_atTop.mpr fun t => ⟨t.image Sum.inl, fun s hs x hx => ?_⟩
      exact Finset.mem_preimage.mpr (hs (Finset.mem_image_of_mem _ hx))
    · refine Filter.tendsto_atTop_atTop.mpr fun t => ⟨t.image Sum.inr, fun s hs y hy => ?_⟩
      exact Finset.mem_preimage.mpr (hs (Finset.mem_image_of_mem _ hy))
  have hprod : Tendsto (fun p : Finset α × Finset β => (∑ x ∈ p.1, f x) + (∑ y ∈ p.2, g y))
      (atTop ×ˢ atTop) (𝓝 (a + b)) :=
    (hf.comp tendsto_fst).add (hg.comp tendsto_snd)
  refine (hprod.comp hproj_tend).congr fun s => ?_
  dsimp only [Function.comp_apply]
  let sL : Finset (α ⊕ β) := (proj s).1.image Sum.inl
  let sR : Finset (α ⊕ β) := (proj s).2.image Sum.inr
  have hs_eq : s = sL ∪ sR := by
    ext p
    rcases p with x | y <;> simp [sL, sR, proj]
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [sL, sR, Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨x, _, rfl⟩
    rcases hp2 with ⟨y, _, hy⟩
    exact Sum.inl_ne_inr hy.symm
  calc ∑ x ∈ (proj s).1, f x + ∑ y ∈ (proj s).2, g y
      = ∑ p ∈ sL, Sum.elim f g p + ∑ p ∈ sR, Sum.elim f g p := by
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
        rfl
    _ = ∑ p ∈ sL ∪ sR, Sum.elim f g p := (Finset.sum_union hdisj).symm
    _ = ∑ p ∈ s, Sum.elim f g p := by rw [hs_eq]

private lemma summable_sum_elim {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) : Summable (Sum.elim f g) :=
  (hasSum_sum_elim hf.hasSum hg.hasSum).summable

private lemma tsum_sum_elim {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) :
    ∑' p : α ⊕ β, Sum.elim f g p = (∑' x : α, f x) + (∑' y : β, g y) :=
  (hasSum_sum_elim hf.hasSum hg.hasSum).tsum_eq

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' m : ℤ, f m = f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  let e : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ :=
    { toFun := Sum.elim (fun _ => (0 : ℤ)) (Sum.elim (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) (fun n : ℕ => -((n + 1 : ℕ) : ℤ)))
      invFun := fun m => if m = 0 then Sum.inl () else if 0 < m then Sum.inr (Sum.inl (m.toNat - 1)) else Sum.inr (Sum.inr ((-m).toNat - 1))
      left_inv := by
        rintro (⟨⟩ | n | n)
        · simp
        · dsimp only [Sum.elim]
          split_ifs with h1 h2
          · omega
          · congr 2 <;> (rw [Int.toNat_natCast]; omega)
          · omega
        · dsimp only [Sum.elim]
          split_ifs with h1 h2
          · omega
          · omega
          · congr 2 <;> (rw [neg_neg, Int.toNat_natCast]; omega)
      right_inv := by
        intro m
        by_cases h0 : m = 0
        · simp [h0]
        · by_cases hpos : 0 < m
          · simp only [h0, ↓reduceIte, hpos, Sum.elim_inr, Sum.elim_inl]
            omega
          · simp only [h0, ↓reduceIte, hpos, Sum.elim_inr]
            omega }
  have hf1 : HasSum (fun _ : Unit => f 0) (f 0) :=
    tendsto_atTop_of_eventually_const (i₀ := (Finset.univ : Finset Unit)) fun s hs => by
      have hsu : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u => hs (Finset.mem_univ u)
      rw [hsu, Finset.univ_unique, Finset.sum_singleton]
  have hf2 : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hf3 : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hf).2
  have htot := hasSum_sum_elim hf1 (hasSum_sum_elim hf2.hasSum hf3.hasSum)
  rw [← Equiv.tsum_eq e]
  have heq : (fun p : Unit ⊕ (ℕ ⊕ ℕ) => f (e p)) =
      Sum.elim (fun _ : Unit => f 0)
        (Sum.elim (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)))) := by
    funext p; rcases p with ⟨⟩ | n | n <;> rfl
  rw [heq, htot.tsum_eq]
  ring

private noncomputable def poissonSum (x y : ℝ) : ℝ :=
  ∑' m : ℤ, 1 / ((m + x) ^ 2 + y ^ 2)

private noncomputable def poissonClosed (x y : ℝ) : ℝ :=
  (π / y) * Real.sinh (2 * π * y) / (Real.cosh (2 * π * y) - Real.cos (2 * π * x))

private lemma summable_poisson_term (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℤ => 1 / ((m + x) ^ 2 + y ^ 2)) := by
  let M : ℕ := Nat.ceil |x| + 1
  have hnat : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Summable (fun n : ℕ => 1 / (((sgn * (n : ℝ)) + x) ^ 2 + y ^ 2)) := by
    intro sgn hsgn
    have htail : Summable (fun k : ℕ => 1 / (((sgn * ((k + M : ℕ) : ℝ)) + x) ^ 2 + y ^ 2)) := by
      have hsq : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
        have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
        refine ((summable_nat_add_iff 1).mpr h).congr fun k => ?_
        push_cast; rw [Real.rpow_neg (by positivity)]
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsq
      have hM : |x| ≤ (M : ℝ) - 1 := by
        dsimp only [M]; push_cast; linarith [Nat.le_ceil |x|]
      have hge : (k : ℝ) + 1 ≤ |sgn * ((k + M : ℕ) : ℝ) + x| := by
        have h1 : ((k + M : ℕ) : ℝ) - |x| ≤ |sgn * ((k + M : ℕ) : ℝ) + x| := by
          rcases hsgn with rfl | rfl
          · have := (abs_le.mp (le_rfl : |x| ≤ |x|)).1
            rw [one_mul]
            have hnn : 0 ≤ ((k + M : ℕ) : ℝ) + x := by push_cast; linarith
            rw [abs_of_nonneg hnn]; linarith
          · have := (abs_le.mp (le_rfl : |x| ≤ |x|)).2
            have hnp : ((k + M : ℕ) : ℝ) - x ≥ 0 := by push_cast; linarith
            have heq : (-1) * ((k + M : ℕ) : ℝ) + x = -(((k + M : ℕ) : ℝ) - x) := by ring
            rw [heq, abs_neg, abs_of_nonneg hnp]; linarith
        push_cast at h1 ⊢; linarith
      have hden : ((k : ℝ) + 1) ^ 2 ≤ (sgn * ((k + M : ℕ) : ℝ) + x) ^ 2 + y ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hge 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg y]
      rw [Real.rpow_neg (by positivity), show ((k : ℝ) + 1) ^ (2 : ℝ) = ((k : ℝ) + 1) ^ 2 by norm_cast,
        one_div]
      exact inv_anti₀ (by positivity) hden
    exact (summable_nat_add_iff M).mp htail
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (hnat 1 (Or.inl rfl)).congr fun n => by simp
  · exact (hnat (-1) (Or.inr rfl)).congr fun n => by simp

private def equivEvenOdd : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun k => 2 * k) (fun k => 2 * k + 1)
  invFun := fun m => if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr ((m - 1) / 2)
  left_inv := by
    rintro (k | k)
    · simp
    · have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp [hmod]
  right_inv := by
    intro m
    by_cases hm : m % 2 = 0
    · simp [hm]; omega
    · simp [hm]; omega

private lemma poissonSum_doubling (x : ℝ) {y : ℝ} (hy : 0 < y) :
    poissonSum x y = (1 / 4) * (poissonSum (x / 2) (y / 2) + poissonSum ((x + 1) / 2) (y / 2)) := by
  have hs := summable_poisson_term x hy
  have hsplit : ∑' m : ℤ, 1 / ((m + x) ^ 2 + y ^ 2) =
      (∑' k : ℤ, 1 / (((2 * k : ℤ) + x) ^ 2 + y ^ 2)) +
      (∑' k : ℤ, 1 / (((2 * k + 1 : ℤ) + x) ^ 2 + y ^ 2)) := by
    rw [← Equiv.tsum_eq equivEvenOdd]
    have hs1 : Summable (fun k : ℤ => 1 / (((2 * k : ℤ) + x) ^ 2 + y ^ 2)) :=
      hs.comp_injective (show Function.Injective (fun k : ℤ => 2 * k) from fun _ _ h => by dsimp only at h; omega)
    have hs2 : Summable (fun k : ℤ => 1 / (((2 * k + 1 : ℤ) + x) ^ 2 + y ^ 2)) :=
      hs.comp_injective (show Function.Injective (fun k : ℤ => 2 * k + 1) from fun _ _ h => by dsimp only at h; omega)
    have heq_f : (fun p : ℤ ⊕ ℤ => 1 / (((equivEvenOdd p : ℤ) + x) ^ 2 + y ^ 2)) =
        Sum.elim (fun k : ℤ => 1 / (((2 * k : ℤ) + x) ^ 2 + y ^ 2))
          (fun k : ℤ => 1 / (((2 * k + 1 : ℤ) + x) ^ 2 + y ^ 2)) := by
      funext p; rcases p with k | k <;> rfl
    rw [heq_f, tsum_sum_elim hs1 hs2]
  have heven : ∑' k : ℤ, 1 / (((2 * k : ℤ) + x) ^ 2 + y ^ 2) = (1 / 4) * poissonSum (x / 2) (y / 2) := by
    unfold poissonSum
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    push_cast
    have hne : ((k : ℝ) + x / 2) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
    have h4 : (2 * (k : ℝ) + x) ^ 2 + y ^ 2 = 4 * (((k : ℝ) + x / 2) ^ 2 + (y / 2) ^ 2) := by ring
    rw [h4]; field_simp [hne]
  have hodd : ∑' k : ℤ, 1 / (((2 * k + 1 : ℤ) + x) ^ 2 + y ^ 2) = (1 / 4) * poissonSum ((x + 1) / 2) (y / 2) := by
    unfold poissonSum
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    push_cast
    have hne : ((k : ℝ) + (x + 1) / 2) ^ 2 + (y / 2) ^ 2 ≠ 0 := by positivity
    have h4 : (2 * (k : ℝ) + 1 + x) ^ 2 + y ^ 2 = 4 * (((k : ℝ) + (x + 1) / 2) ^ 2 + (y / 2) ^ 2) := by ring
    rw [h4]; field_simp [hne]
  conv_lhs => unfold poissonSum
  rw [hsplit, heven, hodd]
  ring

private lemma cosh_sub_cos_pos (x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < Real.cosh (2 * π * y) - Real.cos (2 * π * x) := by
  have hc : 1 < Real.cosh (2 * π * y) := by
    have h1 : 0 < 2 * π * y := by positivity
    have h2 : 1 < Real.exp (2 * π * y) := Real.one_lt_exp_iff.mpr h1
    rw [Real.cosh_eq]
    have h3 : Real.exp (-(2 * π * y)) = (Real.exp (2 * π * y))⁻¹ := Real.exp_neg _
    rw [h3]
    have h4 : 0 < (Real.exp (2 * π * y) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have h5 : 0 < Real.exp (2 * π * y) := Real.exp_pos _
    have h6 : 2 < Real.exp (2 * π * y) + (Real.exp (2 * π * y))⁻¹ := by
      have hmul : 2 * Real.exp (2 * π * y) < (Real.exp (2 * π * y) + (Real.exp (2 * π * y))⁻¹) * Real.exp (2 * π * y) := by
        rw [add_mul, inv_mul_cancel₀ h5.ne']; nlinarith
      exact lt_of_mul_lt_mul_right hmul h5.le
    linarith
  linarith [Real.cos_le_one (2 * π * x)]

private lemma poissonClosed_doubling (x : ℝ) {y : ℝ} (hy : 0 < y) :
    poissonClosed x y = (1 / 4) * (poissonClosed (x / 2) (y / 2) + poissonClosed ((x + 1) / 2) (y / 2)) := by
  unfold poissonClosed
  let a : ℝ := π * y
  let b : ℝ := π * x
  have ha : 2 * π * (y / 2) = a := by dsimp only [a]; ring
  have h2a : 2 * π * y = 2 * a := by dsimp only [a]; ring
  have hb : 2 * π * (x / 2) = b := by dsimp only [b]; ring
  have h2b : 2 * π * x = 2 * b := by dsimp only [b]; ring
  have hb1 : 2 * π * ((x + 1) / 2) = b + π := by dsimp only [b]; ring
  rw [ha, h2a, hb, h2b, hb1, Real.cos_add_pi]
  have hd1 : Real.cosh a - Real.cos b ≠ 0 := by
    have := (cosh_sub_cos_pos (x / 2) (half_pos hy)).ne'
    rwa [ha, hb] at this
  have hd2 : Real.cosh a - (-Real.cos b) ≠ 0 := by
    have := (cosh_sub_cos_pos ((x + 1) / 2) (half_pos hy)).ne'
    rwa [ha, hb1, Real.cos_add_pi] at this
  have hd3 : Real.cosh (2 * a) - Real.cos (2 * b) ≠ 0 := by
    have := (cosh_sub_cos_pos x hy).ne'
    rwa [h2a, h2b] at this
  have hsinh2 : Real.sinh (2 * a) = 2 * Real.sinh a * Real.cosh a := Real.sinh_two_mul a
  have hcosh2 : Real.cosh (2 * a) = 2 * Real.cosh a ^ 2 - 1 := by
    rw [Real.cosh_two_mul, Real.cosh_sq']
    ring
  have hcos2 : Real.cos (2 * b) = 2 * Real.cos b ^ 2 - 1 := Real.cos_two_mul b
  rw [hcosh2, hcos2] at hd3
  rw [hsinh2, hcosh2, hcos2]
  field_simp [hy.ne', hd1, hd2, hd3]
  ring

private lemma poissonSum_add_one (x : ℝ) {y : ℝ} (_hy : 0 < y) :
    poissonSum (x + 1) y = poissonSum x y := by
  unfold poissonSum
  let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
  symm
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun m => ?_
  change 1 / ((((m + 1 : ℤ) : ℝ) + x) ^ 2 + y ^ 2) = 1 / (((m : ℝ) + (x + 1)) ^ 2 + y ^ 2)
  congr 2; push_cast; ring

private lemma poissonClosed_add_one (x : ℝ) {y : ℝ} (_hy : 0 < y) :
    poissonClosed (x + 1) y = poissonClosed x y := by
  unfold poissonClosed
  rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, Real.cos_add_two_pi]

private lemma poissonSum_sub_sing_bounded {x0 y : ℝ} (hx0 : |x0| ≤ 1 / 2) (hy0 : 0 < y) :
    |poissonSum x0 y - 1 / (x0 ^ 2 + y ^ 2)| ≤ 8 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
  have hs := summable_poisson_term x0 hy0
  have hsplit : poissonSum x0 y = 1 / (x0 ^ 2 + y ^ 2) +
      (∑' n : ℕ, 1 / (((n + 1 : ℕ) + x0) ^ 2 + y ^ 2)) +
      (∑' n : ℕ, 1 / (((-(n + 1 : ℕ) : ℤ) + x0) ^ 2 + y ^ 2)) := by
    unfold poissonSum
    rw [tsum_int_split hs]
    simp only [Int.cast_zero, zero_add, Int.cast_natCast]
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
    push_cast; rw [Real.rpow_neg (by positivity)]
  have hpos_bd : ∀ n : ℕ, 1 / (((n + 1 : ℕ) + x0) ^ 2 + y ^ 2) ≤ 4 * ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
    intro n
    have h1 : ((n : ℝ) + 1) / 2 ≤ ((n + 1 : ℕ) : ℝ) + x0 := by
      push_cast; linarith [(abs_le.mp hx0).1]
    have hden : (((n : ℝ) + 1) / 2) ^ 2 ≤ (((n + 1 : ℕ) : ℝ) + x0) ^ 2 + y ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ((n : ℝ) + 1) / 2) h1 2
      linarith [sq_nonneg y]
    rw [Real.rpow_neg (by positivity), show ((n : ℝ) + 1) ^ (2 : ℝ) = ((n : ℝ) + 1) ^ 2 by norm_cast,
      one_div, show 4 * (((n : ℝ) + 1) ^ 2)⁻¹ = ((((n : ℝ) + 1) / 2) ^ 2)⁻¹ by field_simp; ring]
    exact inv_anti₀ (by positivity) hden
  have hneg_bd : ∀ n : ℕ, 1 / (((-(n + 1 : ℕ) : ℤ) + x0) ^ 2 + y ^ 2) ≤ 4 * ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
    intro n
    have h1 : ((n : ℝ) + 1) / 2 ≤ -(((-(n + 1 : ℕ) : ℤ) : ℝ) + x0) := by
      push_cast; linarith [(abs_le.mp hx0).2]
    have hden : (((n : ℝ) + 1) / 2) ^ 2 ≤ (((-(n + 1 : ℕ) : ℤ) : ℝ) + x0) ^ 2 + y ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ((n : ℝ) + 1) / 2) h1 2
      rw [neg_sq] at hsq
      linarith [sq_nonneg y]
    rw [Real.rpow_neg (by positivity), show ((n : ℝ) + 1) ^ (2 : ℝ) = ((n : ℝ) + 1) ^ 2 by norm_cast,
      one_div, show 4 * (((n : ℝ) + 1) ^ 2)⁻¹ = ((((n : ℝ) + 1) / 2) ^ 2)⁻¹ by field_simp; ring]
    exact inv_anti₀ (by positivity) hden
  have hS1 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) + x0) ^ 2 + y ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpos_bd (hsum2.mul_left 4)
  have hS2 : Summable (fun n : ℕ => 1 / (((-(n + 1 : ℕ) : ℤ) + x0) ^ 2 + y ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hneg_bd (hsum2.mul_left 4)
  have hL1 : ∑' n : ℕ, 1 / (((n + 1 : ℕ) + x0) ^ 2 + y ^ 2) ≤ 4 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
    rw [← tsum_mul_left]; exact hS1.tsum_le_tsum hpos_bd (hsum2.mul_left 4)
  have hL2 : ∑' n : ℕ, 1 / (((-(n + 1 : ℕ) : ℤ) + x0) ^ 2 + y ^ 2) ≤ 4 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
    rw [← tsum_mul_left]; exact hS2.tsum_le_tsum hneg_bd (hsum2.mul_left 4)
  have hnn : 0 ≤ poissonSum x0 y - 1 / (x0 ^ 2 + y ^ 2) := by
    rw [hsplit]
    have h1 : 0 ≤ ∑' n : ℕ, 1 / (((n + 1 : ℕ) + x0) ^ 2 + y ^ 2) :=
      tsum_nonneg fun _ => by positivity
    have h2 : 0 ≤ ∑' n : ℕ, 1 / (((-(n + 1 : ℕ) : ℤ) + x0) ^ 2 + y ^ 2) :=
      tsum_nonneg fun _ => by positivity
    linarith
  rw [abs_of_nonneg hnn, hsplit]
  linarith

private lemma poissonClosed_sub_sing_bounded {x0 y : ℝ} (hx0 : |x0| ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |poissonClosed x0 y - 1 / (x0 ^ 2 + y ^ 2)| ≤
      π ^ 4 * (8 * Real.cosh (2 * π) + 4 * Real.cosh (2 * π) * (Real.cosh (2 * π) * π + 1) + 2) := by
  let K : ℝ := Real.cosh (2 * π)
  have hK_pos : 0 < K := Real.cosh_pos _
  let u : ℝ := π * x0
  let v : ℝ := π * y
  have hv0 : 0 < v := mul_pos Real.pi_pos hy0
  have hv_le : v ≤ π := by dsimp only [v]; nlinarith [Real.pi_pos]
  have hu_le : |u| ≤ π / 2 := by
    dsimp only [u]; rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hden_id : Real.cosh (2 * v) - Real.cos (2 * u) = 2 * (Real.sinh v ^ 2 + Real.sin u ^ 2) := by
    have hc : Real.cosh (2 * v) = 1 + 2 * Real.sinh v ^ 2 := by
      rw [Real.cosh_two_mul, Real.cosh_sq]; ring
    have hcs : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']; ring
    linarith
  have hD_pos : 0 < Real.sinh v ^ 2 + Real.sin u ^ 2 := by
    have := sinh_ge_self hv0.le; nlinarith [sq_nonneg (Real.sin u)]
  have hR_pos : 0 < u ^ 2 + v ^ 2 := by nlinarith
  have hrewrite : poissonClosed x0 y - 1 / (x0 ^ 2 + y ^ 2) =
      π ^ 2 * ((Real.sinh (2 * v) / (2 * v) * (u ^ 2 + v ^ 2) - (Real.sinh v ^ 2 + Real.sin u ^ 2)) /
        ((Real.sinh v ^ 2 + Real.sin u ^ 2) * (u ^ 2 + v ^ 2))) := by
    unfold poissonClosed
    have h1 : 2 * π * y = 2 * v := by dsimp only [v]; ring
    have h2 : 2 * π * x0 = 2 * u := by dsimp only [u]; ring
    have h3 : x0 ^ 2 + y ^ 2 = (u ^ 2 + v ^ 2) / π ^ 2 := by
      dsimp only [u, v]; field_simp [Real.pi_ne_zero]
    rw [h1, h2, hden_id, h3]
    have hy_eq : y = v / π := by dsimp only [v]; field_simp [Real.pi_ne_zero]
    rw [hy_eq]
    field_simp [Real.pi_ne_zero, hv0.ne', hD_pos.ne', hR_pos.ne']
  have hsin_lo : (2 / π) * |u| ≤ |Real.sin u| := by
    by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos, (abs_le.mp hu_le).2]))]
      exact Real.mul_le_sin hu0 (by linarith [(abs_le.mp hu_le).2])
    · have hneg : 0 ≤ -u := by linarith
      have hle : -u ≤ π / 2 := by linarith [(abs_le.mp hu_le).1]
      rw [abs_of_neg (lt_of_not_ge hu0), ← abs_neg (Real.sin u), ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg (by linarith [Real.pi_pos]))]
      exact Real.mul_le_sin hneg hle
  have hD_lo : (4 / π ^ 2) * (u ^ 2 + v ^ 2) ≤ Real.sinh v ^ 2 + Real.sin u ^ 2 := by
    have h1 : (4 / π ^ 2) * u ^ 2 ≤ Real.sin u ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg u)) hsin_lo 2
      rw [mul_pow, sq_abs, sq_abs] at this
      have h4 : (2 / π) ^ 2 = 4 / π ^ 2 := by ring
      rw [h4] at this; exact this
    have h2 : v ^ 2 ≤ Real.sinh v ^ 2 := pow_le_pow_left₀ hv0.le (sinh_ge_self hv0.le) 2
    have hpi2 : 4 / π ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos Real.pi_pos 2)]
      nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg v]
  have h2v_pos : 0 < 2 * v := mul_pos (by norm_num) hv0
  have hterm1 : |Real.sinh (2 * v) / (2 * v) - 1| ≤ 4 * K * v ^ 2 := by
    have hge : 0 ≤ Real.sinh (2 * v) / (2 * v) - 1 := by
      rw [sub_nonneg, le_div_iff₀ h2v_pos]
      linarith [sinh_ge_self h2v_pos.le]
    rw [abs_of_nonneg hge]
    have hbd := sinh_sub_self_le h2v_pos.le (by linarith)
    rw [div_sub_one h2v_pos.ne', div_le_iff₀ h2v_pos]
    dsimp only [K]; nlinarith
  have hterm2 : |Real.sinh v ^ 2 - v ^ 2| ≤ K * (K * π + 1) * v ^ 4 := by
    have hge : 0 ≤ Real.sinh v - v := by linarith [sinh_ge_self hv0.le]
    have hsub := sinh_sub_self_le hv0.le (by linarith [Real.pi_pos])
    have hnn : 0 ≤ Real.sinh v ^ 2 - v ^ 2 := by nlinarith [sinh_ge_self hv0.le]
    rw [abs_of_nonneg hnn]
    have hfac : Real.sinh v ^ 2 - v ^ 2 = (Real.sinh v - v) * (Real.sinh v + v) := by ring
    rw [hfac]
    have hsinh_lin : Real.sinh v ≤ K * v := by
      have h2pi_nn : (0 : ℝ) ≤ 2 * π := mul_nonneg (by norm_num) Real.pi_pos.le
      have h1 := le_of_deriv_le_on_Icc (f := Real.sinh) (g := Real.cosh) h2pi_nn
        (fun t _ => Real.hasDerivAt_sinh t) Real.sinh_zero (fun t ht => by
          have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
            intro w hw; rw [(Real.hasDerivAt_cosh w).deriv]; exact Real.sinh_nonneg_iff.mpr (interior_subset hw)
          exact hmono (Set.mem_Ici.mpr ht.1) (Set.mem_Ici.mpr h2pi_nn) ht.2)
        v ⟨hv0.le, by linarith [Real.pi_pos]⟩
      simpa [K] using h1
    have hsum_tight : Real.sinh v + v ≤ (K * π + 1) * v := by
      have hpi1 : 1 ≤ π := by linarith [Real.pi_gt_three]
      have hK_le : K * v ≤ K * π * v := by nlinarith
      linarith
    have hbd3 := mul_le_mul hsub hsum_tight (by linarith [sinh_ge_self hv0.le])
      (mul_nonneg (Real.cosh_pos _).le (pow_nonneg hv0.le 3))
    have hrhs : Real.cosh (2 * π) * v ^ 3 * ((K * π + 1) * v) = K * (K * π + 1) * v ^ 4 := by
      dsimp only [K]; ring
    linarith
  have hterm3 : |Real.sin u ^ 2 - u ^ 2| ≤ 2 * u ^ 4 := by
    have h1 := abs_sin_sub_self_le hu_le
    have h2 : |Real.sin u + u| ≤ 2 * |u| := by
      calc |Real.sin u + u| ≤ |Real.sin u| + |u| := abs_add_le _ _
        _ ≤ |u| + |u| := add_le_add (Real.abs_sin_le_abs) le_rfl
        _ = 2 * |u| := by ring
    have hfac : Real.sin u ^ 2 - u ^ 2 = (Real.sin u - u) * (Real.sin u + u) := by ring
    rw [hfac, abs_mul]
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (abs_nonneg u) 3)
    have h4 : |u| ^ 3 * (2 * |u|) = 2 * u ^ 4 := by
      have : |u| ^ 4 = u ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
      linarith
    linarith
  have hKpi_nn : 0 ≤ K * (K * π + 1) :=
    mul_nonneg hK_pos.le (add_nonneg (mul_nonneg hK_pos.le Real.pi_pos.le) zero_le_one)
  have hnum_bd : |Real.sinh (2 * v) / (2 * v) * (u ^ 2 + v ^ 2) - (Real.sinh v ^ 2 + Real.sin u ^ 2)| ≤
      (4 * K + K * (K * π + 1) + 2) * (u ^ 2 + v ^ 2) ^ 2 := by
    have hsplit : Real.sinh (2 * v) / (2 * v) * (u ^ 2 + v ^ 2) - (Real.sinh v ^ 2 + Real.sin u ^ 2) =
        (Real.sinh (2 * v) / (2 * v) - 1) * (u ^ 2 + v ^ 2) - (Real.sinh v ^ 2 - v ^ 2) -
          (Real.sin u ^ 2 - u ^ 2) := by ring
    rw [hsplit]
    have ht1 := abs_sub ((Real.sinh (2 * v) / (2 * v) - 1) * (u ^ 2 + v ^ 2) - (Real.sinh v ^ 2 - v ^ 2))
      (Real.sin u ^ 2 - u ^ 2)
    have ht2 := abs_sub ((Real.sinh (2 * v) / (2 * v) - 1) * (u ^ 2 + v ^ 2)) (Real.sinh v ^ 2 - v ^ 2)
    rw [abs_mul, abs_of_pos hR_pos] at ht2
    have hv2_le : v ^ 2 ≤ u ^ 2 + v ^ 2 := le_add_of_nonneg_left (sq_nonneg u)
    have hu2_le : u ^ 2 ≤ u ^ 2 + v ^ 2 := le_add_of_nonneg_right (sq_nonneg v)
    have h1 : |Real.sinh (2 * v) / (2 * v) - 1| * (u ^ 2 + v ^ 2) ≤ 4 * K * (u ^ 2 + v ^ 2) ^ 2 := by
      calc |Real.sinh (2 * v) / (2 * v) - 1| * (u ^ 2 + v ^ 2)
          ≤ (4 * K * v ^ 2) * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right hterm1 hR_pos.le
        _ = (4 * K * (u ^ 2 + v ^ 2)) * v ^ 2 := by ring
        _ ≤ (4 * K * (u ^ 2 + v ^ 2)) * (u ^ 2 + v ^ 2) :=
            mul_le_mul_of_nonneg_left hv2_le (mul_nonneg (mul_nonneg (by norm_num) hK_pos.le) hR_pos.le)
        _ = 4 * K * (u ^ 2 + v ^ 2) ^ 2 := by ring
    have h2 : |Real.sinh v ^ 2 - v ^ 2| ≤ K * (K * π + 1) * (u ^ 2 + v ^ 2) ^ 2 := by
      have hv4 : v ^ 4 ≤ (u ^ 2 + v ^ 2) ^ 2 := by
        calc v ^ 4 = (v ^ 2) ^ 2 := by ring
          _ ≤ (u ^ 2 + v ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg v) hv2_le 2
      exact hterm2.trans (mul_le_mul_of_nonneg_left hv4 hKpi_nn)
    have h3 : |Real.sin u ^ 2 - u ^ 2| ≤ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
      have hu4 : u ^ 4 ≤ (u ^ 2 + v ^ 2) ^ 2 := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ ≤ (u ^ 2 + v ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg u) hu2_le 2
      exact hterm3.trans (mul_le_mul_of_nonneg_left hu4 (by norm_num))
    linarith
  rw [hrewrite, abs_mul, abs_of_pos (pow_pos Real.pi_pos 2), abs_div,
    abs_of_pos (mul_pos hD_pos hR_pos)]
  have hden_lo : (4 / π ^ 2) * (u ^ 2 + v ^ 2) ^ 2 ≤ (Real.sinh v ^ 2 + Real.sin u ^ 2) * (u ^ 2 + v ^ 2) := by
    have := mul_le_mul_of_nonneg_right hD_lo hR_pos.le
    linarith
  have hM_nn : 0 ≤ (π ^ 2 / 4) * (4 * K + K * (K * π + 1) + 2) :=
    mul_nonneg (div_nonneg (pow_nonneg Real.pi_pos.le 2) (by norm_num)) (by linarith [hK_pos, hKpi_nn])
  have hquot : |Real.sinh (2 * v) / (2 * v) * (u ^ 2 + v ^ 2) - (Real.sinh v ^ 2 + Real.sin u ^ 2)| /
      ((Real.sinh v ^ 2 + Real.sin u ^ 2) * (u ^ 2 + v ^ 2)) ≤
      (π ^ 2 / 4) * (4 * K + K * (K * π + 1) + 2) := by
    rw [div_le_iff₀ (mul_pos hD_pos hR_pos)]
    have hmul := mul_le_mul_of_nonneg_left hden_lo hM_nn
    have hcancel : (π ^ 2 / 4) * (4 * K + K * (K * π + 1) + 2) * ((4 / π ^ 2) * (u ^ 2 + v ^ 2) ^ 2) =
        (4 * K + K * (K * π + 1) + 2) * (u ^ 2 + v ^ 2) ^ 2 := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hcoeff : (π ^ 2 / 4) * (4 * K + K * (K * π + 1) + 2) ≤
      π ^ 2 * (8 * K + 4 * K * (K * π + 1) + 2) := by
    have h1 : (1 / 4 : ℝ) * (4 * K + K * (K * π + 1) + 2) ≤ 8 * K + 4 * K * (K * π + 1) + 2 := by
      linarith [hK_pos, hKpi_nn]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg π)
    linarith
  have hfin := mul_le_mul_of_nonneg_left (hquot.trans hcoeff) (sq_nonneg π)
  calc π ^ 2 * (|Real.sinh (2 * v) / (2 * v) * (u ^ 2 + v ^ 2) - (Real.sinh v ^ 2 + Real.sin u ^ 2)| /
        ((Real.sinh v ^ 2 + Real.sin u ^ 2) * (u ^ 2 + v ^ 2)))
      ≤ π ^ 2 * (π ^ 2 * (8 * K + 4 * K * (K * π + 1) + 2)) := hfin
    _ = π ^ 4 * (8 * K + 4 * K * (K * π + 1) + 2) := by ring

private lemma poissonDiff_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : ℝ), 0 < y → y ≤ 1 → |poissonSum x y - poissonClosed x y| ≤ C := by
  let K : ℝ := Real.cosh (2 * π)
  have hK_pos : 0 < K := Real.cosh_pos _
  let C1 : ℝ := 8 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 : ℝ))
  let C2 : ℝ := π ^ 4 * (8 * K + 4 * K * (K * π + 1) + 2)
  refine ⟨C1 + C2, ?_, fun x y hy0 hy1 => ?_⟩
  · have hC1 : 0 ≤ C1 := mul_nonneg (by norm_num) (tsum_nonneg fun n => by positivity)
    have hKpi_nn : 0 ≤ K * (K * π + 1) :=
      mul_nonneg hK_pos.le (add_nonneg (mul_nonneg hK_pos.le Real.pi_pos.le) zero_le_one)
    have hC2 : 0 ≤ C2 := mul_nonneg (pow_nonneg Real.pi_pos.le 4) (by linarith [hK_pos, hKpi_nn])
    linarith
  have hred : ∃ x0 : ℝ, |x0| ≤ 1 / 2 ∧
      poissonSum x y - poissonClosed x y = poissonSum x0 y - poissonClosed x0 y := by
    let k : ℤ := ⌊x + 1 / 2⌋
    refine ⟨x - (k : ℝ), ?_, ?_⟩
    · have h1 := Int.floor_le (x + 1 / 2)
      have h2 := Int.lt_floor_add_one (x + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    · have hshift : ∀ (z : ℝ) (n : ℤ),
          poissonSum (z + (n : ℝ)) y = poissonSum z y ∧
          poissonClosed (z + (n : ℝ)) y = poissonClosed z y := by
        intro z n
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [Int.cast_add, Int.cast_one, ← add_assoc, poissonSum_add_one _ hy0, poissonClosed_add_one _ hy0]
          exact ih
        | pred n ih =>
          have h1 : z + ((-n - 1 : ℤ) : ℝ) + 1 = z + ((-n : ℤ) : ℝ) := by push_cast; ring
          rw [← poissonSum_add_one _ hy0, ← poissonClosed_add_one _ hy0, h1]
          exact ih
      have h := hshift (x - (k : ℝ)) k
      rw [sub_add_cancel] at h
      rw [h.1, h.2]
  obtain ⟨x0, hx0, heq_x0⟩ := hred
  rw [heq_x0]
  have hS_bd : |poissonSum x0 y - 1 / (x0 ^ 2 + y ^ 2)| ≤ C1 :=
    poissonSum_sub_sing_bounded hx0 hy0
  have hT_bd : |poissonClosed x0 y - 1 / (x0 ^ 2 + y ^ 2)| ≤ C2 :=
    poissonClosed_sub_sing_bounded hx0 hy0 hy1
  have htri : |poissonSum x0 y - poissonClosed x0 y| ≤
      |poissonSum x0 y - 1 / (x0 ^ 2 + y ^ 2)| + |poissonClosed x0 y - 1 / (x0 ^ 2 + y ^ 2)| := by
    have : poissonSum x0 y - poissonClosed x0 y =
        (poissonSum x0 y - 1 / (x0 ^ 2 + y ^ 2)) - (poissonClosed x0 y - 1 / (x0 ^ 2 + y ^ 2)) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

private lemma poissonSum_eq_poissonClosed (x : ℝ) {y : ℝ} (hy : 0 < y) :
    poissonSum x y = poissonClosed x y := by
  obtain ⟨C, hC, hbd⟩ := poissonDiff_bounded
  have hstep : ∀ (k : ℕ) (u v : ℝ), 0 < v → v / (2 : ℝ) ^ k ≤ 1 →
      |poissonSum u v - poissonClosed u v| ≤ C / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro u v hv hv1
      simpa using hbd u v hv (by simpa using hv1)
    | succ k ih =>
      intro u v hv hvk
      have hv2 : 0 < v / 2 := half_pos hv
      have hvk' : (v / 2) / (2 : ℝ) ^ k ≤ 1 := by
        rw [div_div, ← pow_succ']
        exact hvk
      have h1 := ih (u / 2) (v / 2) hv2 hvk'
      have h2 := ih ((u + 1) / 2) (v / 2) hv2 hvk'
      rw [poissonSum_doubling u hv, poissonClosed_doubling u hv]
      have heq : (1 / 4) * (poissonSum (u / 2) (v / 2) + poissonSum ((u + 1) / 2) (v / 2)) -
          (1 / 4) * (poissonClosed (u / 2) (v / 2) + poissonClosed ((u + 1) / 2) (v / 2)) =
          (1 / 4) * ((poissonSum (u / 2) (v / 2) - poissonClosed (u / 2) (v / 2)) +
            (poissonSum ((u + 1) / 2) (v / 2) - poissonClosed ((u + 1) / 2) (v / 2))) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have htri := abs_add_le (poissonSum (u / 2) (v / 2) - poissonClosed (u / 2) (v / 2))
        (poissonSum ((u + 1) / 2) (v / 2) - poissonClosed ((u + 1) / 2) (v / 2))
      rw [pow_succ, ← div_div]
      linarith
  by_contra hne
  have hpos : 0 < |poissonSum x y - poissonClosed x y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let N : ℕ := max (Nat.ceil y) (Nat.ceil (C / |poissonSum x y - poissonClosed x y|)) + 1
  have hpow : (N : ℝ) < (2 : ℝ) ^ N := by
    have : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => norm_num
      | succ n ihn =>
        push_cast; rw [pow_succ]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith
    exact this N
  have hyN : y / (2 : ℝ) ^ N ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
    have h2 : (Nat.ceil y : ℝ) ≤ (N : ℝ) := by
      have hnat : Nat.ceil y ≤ N := le_trans (le_max_left _ _) (Nat.le_succ _)
      exact_mod_cast hnat
    linarith
  have hle := hstep N x y hy hyN
  have hCN : C / (2 : ℝ) ^ N < |poissonSum x y - poissonClosed x y| := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : C / |poissonSum x y - poissonClosed x y| < (2 : ℝ) ^ N := by
      have hc : C / |poissonSum x y - poissonClosed x y| ≤
          (Nat.ceil (C / |poissonSum x y - poissonClosed x y|) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C / |poissonSum x y - poissonClosed x y|) : ℝ) < (N : ℝ) := by
        have hnat : Nat.ceil (C / |poissonSum x y - poissonClosed x y|) < N :=
          Nat.lt_succ_of_le (le_max_right _ _)
        exact_mod_cast hnat
      linarith
    have := (div_lt_iff₀ hpos).mp h1
    linarith
  linarith

private lemma poissonSum_fourier (x : ℝ) {y : ℝ} (hy : 0 < y) :
    poissonSum x y - π / y =
      (2 * π / y) * ∑' k : ℕ, Real.exp (-2 * π * ((k : ℝ) + 1) * y) * Real.cos (2 * π * ((k : ℝ) + 1) * x) := by
  rw [poissonSum_eq_poissonClosed x hy]
  unfold poissonClosed
  let r : ℝ := Real.exp (-2 * π * y)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let w : ℂ := (r : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I)
  have hw_norm : ‖w‖ < 1 := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr_lt1
  have hgeom : HasSum (fun k : ℕ => w ^ (k + 1)) (w * (1 - w)⁻¹) := by
    have h := (hasSum_geometric_of_norm_lt_one hw_norm).mul_left w
    refine h.congr_fun fun k => ?_
    rw [pow_succ']
  have hre_sum : HasSum (fun k : ℕ => (w ^ (k + 1)).re) ((w * (1 - w)⁻¹).re) :=
    Complex.reCLM.hasSum hgeom
  have hterm : ∀ k : ℕ, (w ^ (k + 1)).re =
      Real.exp (-2 * π * ((k : ℝ) + 1) * y) * Real.cos (2 * π * ((k : ℝ) + 1) * x) := by
    intro k
    dsimp only [w]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have hrk : r ^ (k + 1) = Real.exp (-2 * π * ((k : ℝ) + 1) * y) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hang : ((k + 1 : ℕ) : ℂ) * ((2 * π * x : ℝ) * Complex.I) =
        ((2 * π * ((k : ℝ) + 1) * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrk, hang, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
      Complex.mul_re, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have htsum_re : ∑' k : ℕ, Real.exp (-2 * π * ((k : ℝ) + 1) * y) * Real.cos (2 * π * ((k : ℝ) + 1) * x) =
      (w * (1 - w)⁻¹).re := by
    rw [← hre_sum.tsum_eq]
    exact tsum_congr fun k => (hterm k).symm
  rw [htsum_re]
  have hre_val : (w * (1 - w)⁻¹).re =
      (r * Real.cos (2 * π * x) - r ^ 2) / (1 - 2 * r * Real.cos (2 * π * x) + r ^ 2) := by
    have hw_re : w.re = r * Real.cos (2 * π * x) := by
      dsimp only [w]
      rw [Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re, Complex.mul_re, ← Complex.ofReal_sin,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hw_im : w.im = r * Real.sin (2 * π * x) := by
      dsimp only [w]
      rw [Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, ← Complex.ofReal_cos, Complex.ofReal_im, Complex.mul_im, ← Complex.ofReal_sin,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hnormsq : Complex.normSq (1 - w) = 1 - 2 * r * Real.cos (2 * π * x) + r ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, hw_re, hw_im]
      have hsc := Real.sin_sq_add_cos_sq (2 * π * x)
      nlinarith
    rw [Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hw_re, hw_im, hnormsq]
    have hsc := Real.sin_sq_add_cos_sq (2 * π * x)
    rw [div_eq_mul_inv]
    congr 1
    nlinarith
  rw [hre_val]
  have hneg2 : -2 * π * y = -(2 * π * y) := by ring
  have hsinh : Real.sinh (2 * π * y) = (r⁻¹ - r) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]; dsimp only [r]; rw [hneg2, Real.exp_neg, inv_inv]
  have hcosh : Real.cosh (2 * π * y) = (r⁻¹ + r) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]; dsimp only [r]; rw [hneg2, Real.exp_neg, inv_inv]
  have hden1 : Real.cosh (2 * π * y) - Real.cos (2 * π * x) ≠ 0 := (cosh_sub_cos_pos x hy).ne'
  have hden2 : 1 - 2 * r * Real.cos (2 * π * x) + r ^ 2 ≠ 0 := by
    have : 2 * r * (Real.cosh (2 * π * y) - Real.cos (2 * π * x)) =
        1 - 2 * r * Real.cos (2 * π * x) + r ^ 2 := by
      rw [hcosh]; field_simp [hr_pos.ne']; ring
    rw [← this]
    exact mul_ne_zero (by positivity) hden1
  rw [hcosh] at hden1
  rw [hsinh, hcosh]
  have hstep1 : ((r⁻¹ - r) / 2) / ((r⁻¹ + r) / 2 - Real.cos (2 * π * x)) =
      (1 - r ^ 2) / (1 - 2 * r * Real.cos (2 * π * x) + r ^ 2) := by
    rw [div_eq_div_iff hden1 hden2]
    field_simp [hr_pos.ne']
    ring
  have hstep2 : (1 - r ^ 2) / (1 - 2 * r * Real.cos (2 * π * x) + r ^ 2) - 1 =
      2 * ((r * Real.cos (2 * π * x) - r ^ 2) / (1 - 2 * r * Real.cos (2 * π * x) + r ^ 2)) := by
    rw [div_sub_one hden2, ← mul_div_assoc]
    congr 1; ring
  calc (π / y) * ((r⁻¹ - r) / 2) / ((r⁻¹ + r) / 2 - Real.cos (2 * π * x)) - π / y
      = (π / y) * (((r⁻¹ - r) / 2) / ((r⁻¹ + r) / 2 - Real.cos (2 * π * x)) - 1) := by ring
    _ = (π / y) * (2 * ((r * Real.cos (2 * π * x) - r ^ 2) / (1 - 2 * r * Real.cos (2 * π * x) + r ^ 2))) := by
        rw [hstep1, hstep2]
    _ = (2 * π / y) * ((r * Real.cos (2 * π * x) - r ^ 2) / (1 - 2 * r * Real.cos (2 * π * x) + r ^ 2)) := by ring

-- Section 3: Gaussian Fubini for I_s(y), 2nd-order Euler-Maclaurin, and dominated convergence.

private lemma integral_rpow_sq_add_one {s : ℝ} (hs : 1 ≤ s) :
    ∫ t : ℝ, (t ^ 2 + 1) ^ (-s) = Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s := by
  have hs0 : 0 < s := by linarith
  have hs_half : 0 < s - 1 / 2 := by linarith
  have hInt_t : Integrable (fun t : ℝ => (t ^ 2 + 1) ^ (-s)) volume := by
    refine integrable_inv_one_add_sq.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      exact Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity))
    · filter_upwards with t
      have hge1 : 1 ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg t]
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : (t ^ 2 + 1) ^ (-s) ≤ (t ^ 2 + 1) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      rw [Real.rpow_neg_one] at hle
      conv_rhs at hle => rw [add_comm]
      exact hle
  have hGamma_scale : ∀ c : ℝ, 0 < c →
      ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * v) * v ^ (s - 1)) =
        ENNReal.ofReal (c ^ (-s) * Real.Gamma s) := by
    intro c hc
    let f : ℝ → ℝ := Set.indicator (Set.Ioi 0) (fun w => Real.exp (-w) * w ^ (s - 1))
    have hf_int : Integrable f volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent hs0)
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left (g := f) c
    have hfc_eq : ∀ v : ℝ, f (c * v) =
        c ^ (s - 1) * Set.indicator (Set.Ioi 0) (fun u => Real.exp (-c * u) * u ^ (s - 1)) v := by
      intro v
      by_cases hv : 0 < v
      · have hcv : 0 < c * v := mul_pos hc hv
        simp only [f, Set.indicator_of_mem (Set.mem_Ioi.mpr hcv), Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        rw [Real.mul_rpow hc.le hv.le]
        have : -(c * v) = -c * v := by ring
        rw [this]; ring
      · have hncv : ¬ (0 < c * v) := fun h => hv ((mul_pos_iff_of_pos_left hc).mp h)
        simp only [f, Set.indicator_of_notMem (show c * v ∉ Set.Ioi 0 from hncv),
          Set.indicator_of_notMem (show v ∉ Set.Ioi 0 from hv), mul_zero]
    have hfc_int : Integrable (fun v => f (c * v)) volume :=
      hf_int.comp_mul_left' hc.ne'
    have hsc_int : IntegrableOn (fun u => Real.exp (-c * u) * u ^ (s - 1)) (Set.Ioi 0) volume := by
      have h1 : Integrable (fun v => (c ^ (s - 1))⁻¹ * f (c * v)) volume := hfc_int.const_mul _
      have h2 : (fun v => (c ^ (s - 1))⁻¹ * f (c * v)) =
          Set.indicator (Set.Ioi 0) (fun u => Real.exp (-c * u) * u ^ (s - 1)) := by
        funext v; rw [hfc_eq v, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hc _).ne']
      rw [h2, integrable_indicator_iff measurableSet_Ioi] at h1
      exact h1
    have hint_val : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u) * u ^ (s - 1) = c ^ (-s) * Real.Gamma s := by
      have h1 : ∫ v : ℝ, f (c * v) = c ^ (s - 1) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u) * u ^ (s - 1) := by
        simp_rw [hfc_eq]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioi]
      have h2 : ∫ w : ℝ, f w = Real.Gamma s := by
        rw [MeasureTheory.integral_indicator measurableSet_Ioi, ← Real.Gamma_eq_integral hs0]
      rw [h1, h2, smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] at hcomp
      have hpow : c ^ (-s) = (c ^ (s - 1))⁻¹ * c⁻¹ := by
        rw [← Real.rpow_neg hc.le, ← Real.rpow_neg_one, ← Real.rpow_add hc]
        congr 1; ring
      have hcs : c ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
      have hmul := congrArg (fun z => (c ^ (s - 1))⁻¹ * z) hcomp
      rw [inv_mul_cancel_left₀ hcs] at hmul
      rw [hmul, hpow]; ring
    rw [← hint_val, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hsc_int]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt (Set.mem_Ioi.mp hu)) _)
  have hLHS : ∫⁻ t : ℝ, ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t ^ 2 + 1) * v) * v ^ (s - 1)) =
      ENNReal.ofReal ((∫ t : ℝ, (t ^ 2 + 1) ^ (-s)) * Real.Gamma s) := by
    have heq : ∀ t : ℝ, ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t ^ 2 + 1) * v) * v ^ (s - 1)) =
        ENNReal.ofReal ((t ^ 2 + 1) ^ (-s) * Real.Gamma s) :=
      fun t => hGamma_scale (t ^ 2 + 1) (by positivity)
    simp_rw [heq]
    rw [← MeasureTheory.integral_mul_const,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hInt_t.mul_const _)]
    filter_upwards with t
    exact mul_nonneg (by positivity) (Real.Gamma_pos_of_pos hs0).le
  have hRHS : ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(t ^ 2 + 1) * v) * v ^ (s - 1)) =
      ENNReal.ofReal (Real.sqrt π * Real.Gamma (s - 1 / 2)) := by
    have hinner_v : ∀ v ∈ Set.Ioi (0 : ℝ),
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(t ^ 2 + 1) * v) * v ^ (s - 1)) =
          ENNReal.ofReal (Real.sqrt π * (Real.exp (-v) * v ^ (s - 1 / 2 - 1))) := by
      intro v hv
      have hv0 : 0 < v := Set.mem_Ioi.mp hv
      have hsplit : ∀ t : ℝ, Real.exp (-(t ^ 2 + 1) * v) * v ^ (s - 1) =
          (Real.exp (-v) * v ^ (s - 1)) * Real.exp (-v * t ^ 2) := by
        intro t
        have : -(t ^ 2 + 1) * v = -v + (-v * t ^ 2) := by ring
        rw [this, Real.exp_add]; ring
      simp_rw [hsplit]
      have hg_int : Integrable (fun t : ℝ => (Real.exp (-v) * v ^ (s - 1)) * Real.exp (-v * t ^ 2)) volume :=
        (integrable_exp_neg_mul_sq hv0).const_mul _
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_of_all _ fun t => mul_nonneg (by positivity) (Real.exp_pos _).le)]
      congr 1
      rw [MeasureTheory.integral_const_mul, integral_gaussian v, Real.sqrt_div Real.pi_pos.le]
      have hsqrt_v : (Real.sqrt v)⁻¹ = v ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hv0.le]
      rw [div_eq_mul_inv, hsqrt_v]
      have hpow : v ^ (s - 1) * v ^ (-(1 / 2 : ℝ)) = v ^ (s - 1 / 2 - 1) := by
        rw [← Real.rpow_add hv0]; congr 1; ring
      calc Real.exp (-v) * v ^ (s - 1) * (Real.sqrt π * v ^ (-(1 / 2 : ℝ)))
          = Real.sqrt π * (Real.exp (-v) * (v ^ (s - 1) * v ^ (-(1 / 2 : ℝ)))) := by ring
        _ = Real.sqrt π * (Real.exp (-v) * v ^ (s - 1 / 2 - 1)) := by rw [hpow]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner_v]
    have hInt_half : IntegrableOn (fun v : ℝ => Real.sqrt π * (Real.exp (-v) * v ^ (s - 1 / 2 - 1)))
        (Set.Ioi 0) volume :=
      (Real.GammaIntegral_convergent hs_half).const_mul _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_half
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg (le_of_lt (Set.mem_Ioi.mp hv)) _)))]
    rw [MeasureTheory.integral_const_mul, ← Real.Gamma_eq_integral hs_half]
  have hmeas : AEMeasurable
      (Function.uncurry fun t v : ℝ => ENNReal.ofReal (Real.exp (-(t ^ 2 + 1) * v) * v ^ (s - 1)))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine Measurable.aemeasurable ?_
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (by fun_prop)).mul
        (measurable_snd.pow_const (s - 1)))
  have hswap := MeasureTheory.lintegral_lintegral_swap hmeas
  rw [hLHS, hRHS] at hswap
  have heq_real : (∫ t : ℝ, (t ^ 2 + 1) ^ (-s)) * Real.Gamma s = Real.sqrt π * Real.Gamma (s - 1 / 2) := by
    have hnn1 : 0 ≤ (∫ t : ℝ, (t ^ 2 + 1) ^ (-s)) * Real.Gamma s :=
      mul_nonneg (MeasureTheory.integral_nonneg fun t => by positivity) (Real.Gamma_pos_of_pos hs0).le
    have hnn2 : 0 ≤ Real.sqrt π * Real.Gamma (s - 1 / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_pos_of_pos hs_half).le
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hswap
  exact (eq_div_iff (Real.Gamma_pos_of_pos hs0).ne').mpr heq_real

private lemma integral_rpow_sq_add_sq (x : ℝ) {y s : ℝ} (hy : 0 < y) (hs : 1 ≤ s) :
    ∫ t : ℝ, ((t + x) ^ 2 + y ^ 2) ^ (-s) =
      y ^ (1 - 2 * s) * Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s := by
  rw [MeasureTheory.integral_add_right_eq_self (fun t : ℝ => (t ^ 2 + y ^ 2) ^ (-s)) x]
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left (g := fun t : ℝ => (t ^ 2 + y ^ 2) ^ (-s)) y
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hy)] at hcomp
  have hscale : ∀ u : ℝ, ((y * u) ^ 2 + y ^ 2) ^ (-s) = y ^ (-2 * s) * (u ^ 2 + 1) ^ (-s) := by
    intro u
    rw [show (y * u) ^ 2 + y ^ 2 = y ^ 2 * (u ^ 2 + 1) by ring,
      Real.mul_rpow (sq_nonneg y) (by positivity),
      show (y ^ 2) ^ (-s) = y ^ (-2 * s) by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]; congr 1; push_cast; ring]
  simp_rw [hscale] at hcomp
  rw [MeasureTheory.integral_const_mul, integral_rpow_sq_add_one hs] at hcomp
  have hmul := congrArg (fun z => y * z) hcomp
  rw [mul_inv_cancel_left₀ hy.ne'] at hmul
  rw [← hmul]
  have hpow : y * y ^ (-2 * s) = y ^ (1 - 2 * s) := by
    calc y * y ^ (-2 * s) = y ^ (1 : ℝ) * y ^ (-2 * s) := by rw [Real.rpow_one]
      _ = y ^ (1 - 2 * s) := by rw [← Real.rpow_add hy]; congr 1; ring
  calc y * (y ^ (-2 * s) * (Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s))
      = (y * y ^ (-2 * s)) * (Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s) := by ring
    _ = y ^ (1 - 2 * s) * Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s := by rw [hpow]; ring

private lemma summable_int_rpow_sq_add_sq (x : ℝ) {y s : ℝ} (hy : 0 < y) (hs : 1 ≤ s) :
    Summable (fun m : ℤ => ((m + x) ^ 2 + y ^ 2) ^ (-s)) := by
  have h1 := summable_poisson_term x hy
  have hscale : Summable (fun m : ℤ => (y ^ 2) ^ (1 - s) * (1 / ((m + x) ^ 2 + y ^ 2))) :=
    h1.mul_left _
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hscale
  have hpos : 0 < (m + x) ^ 2 + y ^ 2 := by positivity
  have hge : y ^ 2 ≤ (m + x) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) + x)]
  have hpow : ((m + x) ^ 2 + y ^ 2) ^ (1 - s) ≤ (y ^ 2) ^ (1 - s) := by
    have hle0 : 1 - s ≤ 0 := by linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hge hle0
  have hid : ((m + x) ^ 2 + y ^ 2) ^ (-s) = ((m + x) ^ 2 + y ^ 2) ^ (1 - s) * (1 / ((m + x) ^ 2 + y ^ 2)) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

private lemma euler_maclaurin_sq_add_sq (x : ℝ) {y s : ℝ} (hy : 1 / 2 ≤ y) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    |(∑' m : ℤ, ((m + x) ^ 2 + y ^ 2) ^ (-s)) - ∫ t : ℝ, ((t + x) ^ 2 + y ^ 2) ^ (-s)| ≤
      (5 * π / 2) * y ^ (-2 * s - 1) := by
  have hy0 : 0 < y := by linarith
  let g : ℝ → ℝ := fun t => ((t + x) ^ 2 + y ^ 2) ^ (-s)
  let g1 : ℝ → ℝ := fun t => -2 * s * (t + x) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 1)
  let g2 : ℝ → ℝ := fun t => 2 * s * ((2 * s + 1) * (t + x) ^ 2 - y ^ 2) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g1 t) t := by
    intro t
    have hpos : 0 < (t + x) ^ 2 + y ^ 2 := by positivity
    have hinner : HasDerivAt (fun u : ℝ => (u + x) ^ 2 + y ^ 2) (2 * (t + x)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u + x) 1 t := (hasDerivAt_id' t).add_const x
      have h2 : HasDerivAt (fun u : ℝ => (u + x) ^ 2) (2 * (t + x)) t := by
        have h := (hasDerivAt_pow 2 (t + x)).comp t h1
        rw [show ((2 : ℕ) : ℝ) * (t + x) ^ (2 - 1) * 1 = 2 * (t + x) by norm_num] at h
        exact h
      exact h2.add_const (y ^ 2)
    have hd := hinner.rpow_const (Or.inl hpos.ne') (p := -s)
    convert hd using 1
    dsimp only [g1]; ring
  have hg1_deriv : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := by
    intro t
    have hpos : 0 < (t + x) ^ 2 + y ^ 2 := by positivity
    have hinner : HasDerivAt (fun u : ℝ => (u + x) ^ 2 + y ^ 2) (2 * (t + x)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u + x) 1 t := (hasDerivAt_id' t).add_const x
      have h2 : HasDerivAt (fun u : ℝ => (u + x) ^ 2) (2 * (t + x)) t := by
        have h := (hasDerivAt_pow 2 (t + x)).comp t h1
        rw [show ((2 : ℕ) : ℝ) * (t + x) ^ (2 - 1) * 1 = 2 * (t + x) by norm_num] at h
        exact h
      exact h2.add_const (y ^ 2)
    have hrpow := hinner.rpow_const (Or.inl hpos.ne') (p := -s - 1)
    have hlin : HasDerivAt (fun u : ℝ => -2 * s * (u + x)) (-2 * s) t := by
      have h1 : HasDerivAt (fun u : ℝ => u + x) 1 t := (hasDerivAt_id' t).add_const x
      simpa using h1.const_mul (-2 * s)
    have hprod := hlin.mul hrpow
    have hderiv : -2 * s * ((t + x) ^ 2 + y ^ 2) ^ (-s - 1) +
        -2 * s * (t + x) * (2 * (t + x) * (-s - 1) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 1 - 1)) = g2 t := by
      have hsplit : ((t + x) ^ 2 + y ^ 2) ^ (-s - 1) =
          ((t + x) ^ 2 + y ^ 2) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 2) := by
        rw [show (-s - 1 : ℝ) = 1 + (-s - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
      have hexp : (-s - 1 - 1 : ℝ) = -s - 2 := by ring
      rw [hsplit, hexp]
      dsimp only [g2]; ring
    rw [hderiv] at hprod
    exact hprod
  have hstep_m : ∀ m : ℤ,
      |(g m + g (m + 1)) / 2 - ∫ t in (m : ℝ)..((m : ℝ) + 1), g t| ≤
        (1 / 8) * ∫ t in (m : ℝ)..((m : ℝ) + 1), |g2 t| := by
    intro m
    let P2 : ℝ → ℝ := fun u => (u ^ 2 - u) / 2
    let P1 : ℝ → ℝ := fun u => u - 1 / 2
    have hP2_deriv : ∀ u : ℝ, HasDerivAt P2 (P1 u) u := by
      intro u
      have h1 : HasDerivAt (fun w : ℝ => w ^ 2 - w) (2 * u - 1) u := by
        have h : HasDerivAt (fun w : ℝ => w ^ 2 - w) ((2 : ℕ) * u ^ (2 - 1) - 1) u :=
          (hasDerivAt_pow 2 u).sub (hasDerivAt_id' u)
        convert h using 1; norm_num
      have h2 := h1.div_const 2
      have hv : (2 * u - 1) / 2 = P1 u := by dsimp only [P1]; ring
      rwa [hv] at h2
    have hP1_deriv : ∀ u : ℝ, HasDerivAt P1 1 u := fun u => (hasDerivAt_id' u).sub_const (1 / 2)
    have hgm_deriv : ∀ u : ℝ, HasDerivAt (fun w => g ((m : ℝ) + w)) (g1 ((m : ℝ) + u)) u := by
      intro u
      have h1 : HasDerivAt (fun w : ℝ => (m : ℝ) + w) 1 u := (hasDerivAt_id' u).const_add (m : ℝ)
      have hc : HasDerivAt (fun w => g ((m : ℝ) + w)) (g1 ((m : ℝ) + u) * 1) u :=
        (hg_deriv ((m : ℝ) + u)).comp u h1
      rwa [mul_one] at hc
    have hg1m_deriv : ∀ u : ℝ, HasDerivAt (fun w => g1 ((m : ℝ) + w)) (g2 ((m : ℝ) + u)) u := by
      intro u
      have h1 : HasDerivAt (fun w : ℝ => (m : ℝ) + w) 1 u := (hasDerivAt_id' u).const_add (m : ℝ)
      have hc : HasDerivAt (fun w => g1 ((m : ℝ) + w)) (g2 ((m : ℝ) + u) * 1) u :=
        (hg1_deriv ((m : ℝ) + u)).comp u h1
      rwa [mul_one] at hc
    have hcont_g : Continuous g := Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity))
    have hcont_g1 : Continuous g1 :=
      (by fun_prop : Continuous fun t => -2 * s * (t + x)).mul
        (Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity)))
    have hcont_g2 : Continuous g2 :=
      (by fun_prop : Continuous fun t => 2 * s * ((2 * s + 1) * (t + x) ^ 2 - y ^ 2)).mul
        (Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity)))
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := P2) (v := fun w => g1 ((m : ℝ) + w)) (u' := P1) (v' := fun w => g2 ((m : ℝ) + w))
      (fun u _ => hP2_deriv u) (fun u _ => hg1m_deriv u)
      ((by fun_prop : Continuous P1).intervalIntegrable 0 1)
      ((hcont_g2.comp (continuous_const.add continuous_id)).intervalIntegrable 0 1)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := P1) (v := fun w => g ((m : ℝ) + w)) (u' := fun _ => (1 : ℝ)) (v' := fun w => g1 ((m : ℝ) + w))
      (fun u _ => hP1_deriv u) (fun u _ => hgm_deriv u)
      (continuous_const.intervalIntegrable 0 1)
      ((hcont_g1.comp (continuous_const.add continuous_id)).intervalIntegrable 0 1)
    have hP2_0 : P2 0 = 0 := by dsimp only [P2]; norm_num
    have hP2_1 : P2 1 = 0 := by dsimp only [P2]; norm_num
    have hP1_0 : P1 0 = -(1 / 2 : ℝ) := by dsimp only [P1]; norm_num
    have hP1_1 : P1 1 = 1 / 2 := by dsimp only [P1]; norm_num
    rw [hP2_1, hP2_0, zero_mul, zero_mul, sub_self, zero_sub] at hibp1
    rw [hP1_1, hP1_0] at hibp2
    simp only [one_mul, add_zero] at hibp2
    have hshift_g : ∫ u in (0 : ℝ)..1, g ((m : ℝ) + u) = ∫ t in (m : ℝ)..((m : ℝ) + 1), g t := by
      have h := intervalIntegral.integral_comp_add_left g (m : ℝ) (a := (0 : ℝ)) (b := 1)
      rw [add_zero] at h; exact h
    have hshift_g2 : ∫ u in (0 : ℝ)..1, |g2 ((m : ℝ) + u)| = ∫ t in (m : ℝ)..((m : ℝ) + 1), |g2 t| := by
      have h := intervalIntegral.integral_comp_add_left (fun t => |g2 t|) (m : ℝ) (a := (0 : ℝ)) (b := 1)
      rw [add_zero] at h; exact h
    have hid : (g (m : ℝ) + g ((m : ℝ) + 1)) / 2 - ∫ t in (m : ℝ)..((m : ℝ) + 1), g t =
        -(∫ u in (0 : ℝ)..1, P2 u * g2 ((m : ℝ) + u)) := by
      rw [← hshift_g]
      linarith
    rw [hid, abs_neg]
    have hbd_int : |∫ u in (0 : ℝ)..1, P2 u * g2 ((m : ℝ) + u)| ≤
        ∫ u in (0 : ℝ)..1, (1 / 8 : ℝ) * |g2 ((m : ℝ) + u)| := by
      have h1 : |∫ u in (0 : ℝ)..1, P2 u * g2 ((m : ℝ) + u)| ≤
          ∫ u in (0 : ℝ)..1, |P2 u * g2 ((m : ℝ) + u)| :=
        intervalIntegral.abs_integral_le_integral_abs (a := (0 : ℝ)) (b := 1)
          (μ := MeasureTheory.volume) (f := fun u => P2 u * g2 ((m : ℝ) + u)) (by norm_num)
      refine h1.trans (intervalIntegral.integral_mono_on (by norm_num)
        (((by fun_prop : Continuous P2).mul (hcont_g2.comp (continuous_const.add continuous_id))).abs.intervalIntegrable 0 1)
        ((continuous_const.mul (hcont_g2.comp (continuous_const.add continuous_id)).abs).intervalIntegrable 0 1)
        fun u hu => ?_)
      rw [abs_mul]
      have hP2_bd : |P2 u| ≤ 1 / 8 := by
        dsimp only [P2]
        rw [abs_le]
        constructor <;> nlinarith [hu.1, hu.2, sq_nonneg (u - 1 / 2)]
      exact mul_le_mul_of_nonneg_right hP2_bd (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul, hshift_g2] at hbd_int
    exact hbd_int
  have hg2_bd : ∀ t : ℝ, |g2 t| ≤ 20 * y ^ (-2 * s - 2) * (((t + x) / y) ^ 2 + 1) ^ (-(1 : ℝ)) := by
    intro t
    have hpos : 0 < (t + x) ^ 2 + y ^ 2 := by positivity
    have hnum : |(2 * s + 1) * (t + x) ^ 2 - y ^ 2| ≤ (2 * s + 1) * ((t + x) ^ 2 + y ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t + x), sq_nonneg y]
    have h1 : |g2 t| ≤ 2 * s * (2 * s + 1) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 1) := by
      dsimp only [g2]
      have h2s : 0 < 2 * s := by linarith
      rw [abs_mul, abs_mul, abs_of_pos h2s, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      have hm := mul_le_mul_of_nonneg_left hnum h2s.le
      have hm2 := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hpos.le (-s - 2))
      have hpow : ((t + x) ^ 2 + y ^ 2) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 2) =
          ((t + x) ^ 2 + y ^ 2) ^ (-s - 1) := by
        calc ((t + x) ^ 2 + y ^ 2) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 2)
            = ((t + x) ^ 2 + y ^ 2) ^ (1 : ℝ) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 2) := by rw [Real.rpow_one]
          _ = ((t + x) ^ 2 + y ^ 2) ^ (-s - 1) := by rw [← Real.rpow_add hpos]; congr 1; ring
      calc 2 * s * |(2 * s + 1) * (t + x) ^ 2 - y ^ 2| * ((t + x) ^ 2 + y ^ 2) ^ (-s - 2)
          ≤ 2 * s * ((2 * s + 1) * ((t + x) ^ 2 + y ^ 2)) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 2) := hm2
        _ = 2 * s * (2 * s + 1) * (((t + x) ^ 2 + y ^ 2) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 2)) := by ring
        _ = 2 * s * (2 * s + 1) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 1) := by rw [hpow]
    have h20 : 2 * s * (2 * s + 1) ≤ 20 := by nlinarith
    have hfac : ((t + x) ^ 2 + y ^ 2) ^ (-s - 1) ≤ y ^ (-2 * s - 2) * (((t + x) / y) ^ 2 + 1) ^ (-(1 : ℝ)) := by
      have heq : (t + x) ^ 2 + y ^ 2 = y ^ 2 * (((t + x) / y) ^ 2 + 1) := by
        field_simp [hy0.ne']
      rw [heq, Real.mul_rpow (sq_nonneg y) (by positivity)]
      have hy2 : (y ^ 2) ^ (-s - 1) = y ^ (-2 * s - 2) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]; congr 1; push_cast; ring
      have hge1 : 1 ≤ ((t + x) / y) ^ 2 + 1 := by nlinarith [sq_nonneg ((t + x) / y)]
      have hle : (((t + x) / y) ^ 2 + 1) ^ (-s - 1) ≤ (((t + x) / y) ^ 2 + 1) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      rw [hy2]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    calc |g2 t| ≤ 2 * s * (2 * s + 1) * ((t + x) ^ 2 + y ^ 2) ^ (-s - 1) := h1
      _ ≤ 20 * ((t + x) ^ 2 + y ^ 2) ^ (-s - 1) := mul_le_mul_of_nonneg_right h20 (by positivity)
      _ ≤ 20 * (y ^ (-2 * s - 2) * (((t + x) / y) ^ 2 + 1) ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hfac (by norm_num)
      _ = 20 * y ^ (-2 * s - 2) * (((t + x) / y) ^ 2 + 1) ^ (-(1 : ℝ)) := by ring
  have hInt_maj : Integrable (fun t : ℝ => (((t + x) / y) ^ 2 + 1) ^ (-(1 : ℝ))) volume := by
    have h1 : Integrable (fun t : ℝ => (1 + (y⁻¹ * t) ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hy0.ne')
    have h2 := h1.comp_add_right x
    refine h2.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [Real.rpow_neg_one, show y⁻¹ * (t + x) = (t + x) / y by ring, add_comm]
  have hInt_maj_val : ∫ t : ℝ, (((t + x) / y) ^ 2 + 1) ^ (-(1 : ℝ)) = y * π := by
    have heq : (fun t : ℝ => (((t + x) / y) ^ 2 + 1) ^ (-(1 : ℝ))) =
        fun t => y ^ 2 * ((t + x) ^ 2 + y ^ 2) ^ (-(1 : ℝ)) := by
      funext t
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      have hpos : (t + x) ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hy0.ne', hpos]
    rw [heq, MeasureTheory.integral_const_mul, integral_rpow_sq_add_sq x hy0 le_rfl,
      show (1 - 2 * (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
      mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
    field_simp [hy0.ne']
  have hInt_g2 : Integrable (fun t : ℝ => |g2 t|) volume := by
    refine (hInt_maj.const_mul (20 * y ^ (-2 * s - 2))).mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun t => 2 * s * ((2 * s + 1) * (t + x) ^ 2 - y ^ 2)).mul
        (Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity)))).abs.aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hg2_bd t
  have hInt_g2_le : ∫ t : ℝ, |g2 t| ≤ 20 * π * y ^ (-2 * s - 1) := by
    have hmono := MeasureTheory.integral_mono hInt_g2 (hInt_maj.const_mul (20 * y ^ (-2 * s - 2))) hg2_bd
    rw [MeasureTheory.integral_const_mul, hInt_maj_val] at hmono
    have hpow : y ^ (-2 * s - 2) * y = y ^ (-2 * s - 1) := by
      calc y ^ (-2 * s - 2) * y = y ^ (-2 * s - 2) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = y ^ (-2 * s - 1) := by rw [← Real.rpow_add hy0]; congr 1; ring
    calc ∫ t : ℝ, |g2 t| ≤ 20 * y ^ (-2 * s - 2) * (y * π) := hmono
      _ = 20 * π * (y ^ (-2 * s - 2) * y) := by ring
      _ = 20 * π * y ^ (-2 * s - 1) := by rw [hpow]
  have hInt_g : Integrable g volume := by
    refine (hInt_maj.const_mul (y ^ (-2 * s))).mono' ?_ ?_
    · exact (Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity))).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [g]
      have heq : (t + x) ^ 2 + y ^ 2 = y ^ 2 * (((t + x) / y) ^ 2 + 1) := by field_simp [hy0.ne']
      rw [heq, Real.mul_rpow (sq_nonneg y) (by positivity)]
      have hy2 : (y ^ 2) ^ (-s) = y ^ (-2 * s) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]; congr 1; push_cast; ring
      have hge1 : 1 ≤ ((t + x) / y) ^ 2 + 1 := by nlinarith [sq_nonneg ((t + x) / y)]
      rw [hy2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)) (by positivity)
  have hfin_M : ∀ M : ℕ, 1 ≤ M →
      |(∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g m) + (g (M : ℤ) - g (-(M : ℤ))) / 2 -
        ∫ t in (-(M : ℝ))..(M : ℝ), g t| ≤ (1 / 8) * ∫ t : ℝ, |g2 t| := by
    intro M hM
    have hsum_id : ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), (g m + g (m + 1)) / 2 =
        (∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g m) + (g (M : ℤ) - g (-(M : ℤ))) / 2 := by
      have hshift : ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g (m + 1) =
          (∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g m) + g (M : ℤ) - g (-(M : ℤ)) := by
        have h1 : Finset.Ico (-(M : ℤ) + 1) ((M : ℤ) + 1) =
            (Finset.Ico (-(M : ℤ)) (M : ℤ)).image (fun m : ℤ => m + 1) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_image]
          constructor
          · intro hk; exact ⟨k - 1, ⟨by omega, by omega⟩, by ring⟩
          · rintro ⟨m, hm, rfl⟩; exact ⟨by omega, by omega⟩
        have h2 : ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g (m + 1) =
            ∑ k ∈ Finset.Ico (-(M : ℤ) + 1) ((M : ℤ) + 1), g k := by
          rw [h1, Finset.sum_image (fun _ _ _ _ h => by omega)]
          refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
        rw [h2]
        have hsplit1 : Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1) =
            insert (M : ℤ) (Finset.Ico (-(M : ℤ)) (M : ℤ)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hsplit2 : Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1) =
            insert (-(M : ℤ)) (Finset.Ico (-(M : ℤ) + 1) ((M : ℤ) + 1)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hs1 : ∑ k ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1), g k =
            g (M : ℤ) + ∑ k ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g k := by
          rw [hsplit1, Finset.sum_insert (by simp)]
        have hs2 : ∑ k ∈ Finset.Ico (-(M : ℤ)) ((M : ℤ) + 1), g k =
            g (-(M : ℤ)) + ∑ k ∈ Finset.Ico (-(M : ℤ) + 1) ((M : ℤ) + 1), g k := by
          rw [hsplit2, Finset.sum_insert (by simp)]
          push_cast; rfl
        linarith
      have hhalf : ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), (g m + g (m + 1)) / 2 =
          ((∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g m) +
            ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g (m + 1)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
      rw [hhalf, hshift]
      ring
    have hadj : ∀ (f : ℝ → ℝ), Continuous f →
        ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), ∫ t in (m : ℝ)..((m : ℝ) + 1), f t =
          ∫ t in (-(M : ℝ))..(M : ℝ), f t := by
      intro f hf
      have hrange : Finset.Ico (-(M : ℤ)) (M : ℤ) =
          (Finset.range (2 * M)).image (fun j : ℕ => (j : ℤ) - (M : ℤ)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hk
          refine ⟨(k + (M : ℤ)).toNat, ?_, ?_⟩ <;> omega
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hrange, Finset.sum_image (fun _ _ _ _ h => by omega)]
      have hcast : ∀ j : ℕ, ∫ t in (((j : ℤ) - (M : ℤ) : ℤ) : ℝ)..((((j : ℤ) - (M : ℤ) : ℤ) : ℝ) + 1), f t =
          ∫ t in ((j : ℝ) - (M : ℝ))..(((j + 1 : ℕ) : ℝ) - (M : ℝ)), f t := by
        intro j; congr 1 <;> push_cast <;> ring
      simp_rw [hcast]
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hf.intervalIntegrable _ _)]
      congr 1 <;> push_cast <;> ring
    have hcont_g : Continuous g := Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity))
    have hcont_g2 : Continuous (fun t => |g2 t|) :=
      ((by fun_prop : Continuous fun t => 2 * s * ((2 * s + 1) * (t + x) ^ 2 - y ^ 2)).mul
        (Continuous.rpow_const (by fun_prop) (fun t => Or.inl (by positivity)))).abs
    rw [← hsum_id, ← hadj g hcont_g, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), ((g m + g (m + 1)) / 2 - ∫ t in (m : ℝ)..((m : ℝ) + 1), g t)|
        ≤ ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), |(g m + g (m + 1)) / 2 - ∫ t in (m : ℝ)..((m : ℝ) + 1), g t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), (1 / 8) * ∫ t in (m : ℝ)..((m : ℝ) + 1), |g2 t| :=
          Finset.sum_le_sum fun m _ => hstep_m m
      _ = (1 / 8) * ∫ t in (-(M : ℝ))..(M : ℝ), |g2 t| := by
          rw [← Finset.mul_sum, hadj (fun t => |g2 t|) hcont_g2]
      _ ≤ (1 / 8) * ∫ t : ℝ, |g2 t| := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [intervalIntegral.integral_of_le (by linarith : -(M : ℝ) ≤ (M : ℝ))]
          exact MeasureTheory.setIntegral_le_integral hInt_g2 (ae_of_all _ fun t => abs_nonneg _)
  have htend_sum : Tendsto (fun M : ℕ => ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g m)
      atTop (𝓝 (∑' m : ℤ, g m)) := by
    have hs_int : Summable (fun m : ℤ => g m) := summable_int_rpow_sq_add_sq x hy0 hs1
    have hs_pos : Summable (fun n : ℕ => g (n : ℤ)) :=
      (summable_int_iff_summable_nat_and_neg.mp hs_int).1
    have hs_neg : Summable (fun n : ℕ => g (-(n : ℤ) - 1)) := by
      have h := (summable_int_iff_summable_nat_and_neg.mp hs_int).2
      have hsh := (summable_nat_add_iff 1).mpr h
      refine hsh.congr fun n => ?_
      congr 1; push_cast; ring
    have hsplit_M : ∀ M : ℕ, ∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g m =
        (∑ n ∈ Finset.range M, g (n : ℤ)) + ∑ n ∈ Finset.range M, g (-(n : ℤ) - 1) := by
      intro M
      have h1 : Finset.Ico (-(M : ℤ)) (M : ℤ) =
          Finset.Ico (0 : ℤ) (M : ℤ) ∪ Finset.Ico (-(M : ℤ)) 0 := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico (0 : ℤ) (M : ℤ)) (Finset.Ico (-(M : ℤ)) 0) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Ico] at hk1 hk2; omega
      rw [h1, Finset.sum_union hdisj]
      congr 1
      · have heq : Finset.Ico (0 : ℤ) (M : ℤ) = (Finset.range M).image (fun n : ℕ => (n : ℤ)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hk; exact ⟨k.toNat, by omega, by omega⟩
          · rintro ⟨n, hn, rfl⟩; omega
        rw [heq, Finset.sum_image (fun _ _ _ _ h => by omega)]
      · have heq : Finset.Ico (-(M : ℤ)) (0 : ℤ) = (Finset.range M).image (fun n : ℕ => -(n : ℤ) - 1) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hk; exact ⟨(-k - 1).toNat, by omega, by omega⟩
          · rintro ⟨n, hn, rfl⟩; omega
        rw [heq, Finset.sum_image (fun _ _ _ _ h => by omega)]
        refine Finset.sum_congr rfl fun n _ => by push_cast; rfl
    have hsplit_tot : ∑' m : ℤ, g m = (∑' n : ℕ, g (n : ℤ)) + ∑' n : ℕ, g (-(n : ℤ) - 1) := by
      rw [tsum_int_split hs_int]
      have h0 : ∑' n : ℕ, g (n : ℤ) = g 0 + ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) := by
        have := hs_pos.sum_add_tsum_nat_add 1
        simp only [Finset.sum_range_one, Nat.cast_zero, Int.cast_zero] at this
        simpa [add_comm] using this.symm
      have hneg_eq : ∑' n : ℕ, g (-(n : ℤ) - 1) = ∑' n : ℕ, g ((-(n + 1 : ℕ) : ℤ)) := by
        refine tsum_congr fun n => ?_; congr 1; push_cast; ring
      rw [h0, hneg_eq]; ring
    simp_rw [hsplit_M]
    rw [hsplit_tot]
    exact (hs_pos.hasSum.tendsto_sum_nat).add (hs_neg.hasSum.tendsto_sum_nat)
  have htend_bdry : Tendsto (fun M : ℕ => (g (M : ℤ) - g (-(M : ℤ))) / 2) atTop (𝓝 0) := by
    have hs_int : Summable (fun m : ℤ => g m) := summable_int_rpow_sq_add_sq x hy0 hs1
    have h1 := (summable_int_iff_summable_nat_and_neg.mp hs_int).1.tendsto_atTop_zero
    have h2 := (summable_int_iff_summable_nat_and_neg.mp hs_int).2.tendsto_atTop_zero
    have hsub := (h1.sub h2).div_const 2
    simpa using hsub
  have htend_int : Tendsto (fun M : ℕ => ∫ t in (-(M : ℝ))..(M : ℝ), g t) atTop (𝓝 (∫ t : ℝ, g t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hInt_g
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have htend_all : Tendsto (fun M : ℕ =>
      |(∑ m ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), g m) + (g (M : ℤ) - g (-(M : ℤ))) / 2 -
        ∫ t in (-(M : ℝ))..(M : ℝ), g t|)
      atTop (𝓝 |(∑' m : ℤ, g m) - ∫ t : ℝ, g t|) := by
    have h := ((htend_sum.add htend_bdry).sub htend_int).abs
    simpa using h
  have hle_lim : |(∑' m : ℤ, g m) - ∫ t : ℝ, g t| ≤ (1 / 8) * ∫ t : ℝ, |g2 t| :=
    le_of_tendsto htend_all (eventually_atTop.mpr ⟨1, hfin_M⟩)
  linarith

private noncomputable def D_fn (n : ℕ) (s : ℝ) : ℝ :=
  (∑' m : ℤ, (((m : ℝ) + ((n : ℝ) + 1) / 2) ^ 2 + (((n : ℝ) + 1) * Real.sqrt 3 / 2) ^ 2) ^ (-s)) -
    (((n : ℝ) + 1) * Real.sqrt 3 / 2) ^ (1 - 2 * s) * Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s

private lemma norm_D_fn_le (n : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    |D_fn n s| ≤ 80 * π * ((n : ℝ) + 1) ^ (-(3 : ℝ)) := by
  let x : ℝ := ((n : ℝ) + 1) / 2
  let y : ℝ := ((n : ℝ) + 1) * Real.sqrt 3 / 2
  have hsq3 : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hn1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hy_half : 1 / 2 ≤ y := by dsimp only [y]; nlinarith
  have hy0 : 0 < y := by linarith
  have hD_eq : D_fn n s = (∑' m : ℤ, ((m + x) ^ 2 + y ^ 2) ^ (-s)) - ∫ t : ℝ, ((t + x) ^ 2 + y ^ 2) ^ (-s) := by
    unfold D_fn
    rw [integral_rpow_sq_add_sq x hy0 hs1]
  rw [hD_eq]
  have hem := euler_maclaurin_sq_add_sq x hy_half hs1 hs2
  have hy_bd : y ^ (-2 * s - 1) ≤ 32 * ((n : ℝ) + 1) ^ (-(3 : ℝ)) := by
    by_cases hy1 : 1 ≤ y
    · have h1 : y ^ (-2 * s - 1) ≤ y ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
      have h2 : (((n : ℝ) + 1) / 2) ≤ y := by dsimp only [y]; nlinarith
      have h3 : y ^ (-(3 : ℝ)) ≤ (((n : ℝ) + 1) / 2) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
      have h4 : (((n : ℝ) + 1) / 2) ^ (-(3 : ℝ)) = 8 * ((n : ℝ) + 1) ^ (-(3 : ℝ)) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        have h23 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
          rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]; norm_num
        rw [h23]; ring
      have hnn : 0 ≤ ((n : ℝ) + 1) ^ (-(3 : ℝ)) := by positivity
      linarith
    · have hy_lt1 : y < 1 := lt_of_not_ge hy1
      have hn_lt2 : (n : ℝ) + 1 < 2 := by dsimp only [y] at hy_lt1; nlinarith
      have hn0 : n = 0 := by
        have : (n : ℝ) < 1 := by linarith
        exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
      subst hn0
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      have h1 : y ^ (-2 * s - 1) ≤ y ^ (-(5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hy0 hy_lt1.le (by linarith)
      have h2 : y ^ (-(5 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(5 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hy_half (by norm_num)
      have h3 : (1 / 2 : ℝ) ^ (-(5 : ℝ)) = 32 := by
        rw [show (-(5 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
      linarith
  have hpi : 0 < π := Real.pi_pos
  nlinarith

private lemma tendsto_D_fn (n : ℕ) : Tendsto (fun s : ℝ => D_fn n s) (𝓝[>] 1) (𝓝 (D_fn n 1)) := by
  let x : ℝ := ((n : ℝ) + 1) / 2
  let y : ℝ := ((n : ℝ) + 1) * Real.sqrt 3 / 2
  have hy0 : 0 < y := by positivity
  have hsum_tend : Tendsto (fun s : ℝ => ∑' m : ℤ, ((m + x) ^ 2 + y ^ 2) ^ (-s)) (𝓝[>] 1)
      (𝓝 (∑' m : ℤ, ((m + x) ^ 2 + y ^ 2) ^ (-(1 : ℝ)))) := by
    let bound : ℤ → ℝ := fun m => max 1 (y ^ (-4 : ℝ)) * (1 / ((m + x) ^ 2 + y ^ 2))
    have hbound_sum : Summable bound := (summable_poisson_term x hy0).mul_left _
    refine tendsto_tsum_of_dominated_convergence hbound_sum ?_ ?_
    · intro m
      have hpos : 0 < (m + x) ^ 2 + y ^ 2 := by positivity
      exact ((Continuous.rpow continuous_const (by fun_prop : Continuous fun s : ℝ => -s)
        (fun _ => Or.inl hpos.ne')).tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs m
      have hpos : 0 < (m + x) ^ 2 + y ^ 2 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      have hge : y ^ 2 ≤ (m + x) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) + x)]
      have hid : ((m + x) ^ 2 + y ^ 2) ^ (-s) = ((m + x) ^ 2 + y ^ 2) ^ (1 - s) * (1 / ((m + x) ^ 2 + y ^ 2)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring
      rw [hid]
      have h1 : ((m + x) ^ 2 + y ^ 2) ^ (1 - s) ≤ (y ^ 2) ^ (1 - s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith [hs.1])
      have h2 : (y ^ 2) ^ (1 - s) ≤ max 1 (y ^ (-4 : ℝ)) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
        by_cases hy1 : 1 ≤ y
        · have : y ^ (2 * (1 - s)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith [hs.1])
          exact this.trans (le_max_left _ _)
        · have hy_lt : y < 1 := lt_of_not_ge hy1
          have : y ^ (2 * (1 - s)) ≤ y ^ (-4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hy0 hy_lt.le (by linarith [hs.1, hs.2])
          exact this.trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  have hI_tend : Tendsto (fun s : ℝ => y ^ (1 - 2 * s) * Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s)
      (𝓝[>] 1) (𝓝 (y ^ (1 - 2 * (1 : ℝ)) * Real.sqrt π * Real.Gamma ((1 : ℝ) - 1 / 2) / Real.Gamma 1)) := by
    have hc1 : ContinuousAt (fun s : ℝ => y ^ (1 - 2 * s)) 1 :=
      (Continuous.rpow continuous_const (by fun_prop : Continuous fun s : ℝ => 1 - 2 * s)
        (fun _ => Or.inl hy0.ne')).continuousAt
    have hc2 : ContinuousAt (fun s : ℝ => Real.Gamma (s - 1 / 2)) 1 := by
      have hdiff : DifferentiableAt ℝ Real.Gamma ((1 : ℝ) - 1 / 2) :=
        Real.differentiableAt_Gamma fun m => by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ContinuousAt.comp (g := Real.Gamma) (f := fun s : ℝ => s - 1 / 2) hdiff.continuousAt
        (by fun_prop : Continuous fun s : ℝ => s - 1 / 2).continuousAt
    have hc3 : ContinuousAt Real.Gamma 1 := by
      have hdiff : DifferentiableAt ℝ Real.Gamma 1 :=
        Real.differentiableAt_Gamma fun m => by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m]
      exact hdiff.continuousAt
    have hcont : ContinuousAt (fun s : ℝ => y ^ (1 - 2 * s) * Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s) 1 :=
      ((hc1.mul continuousAt_const).mul hc2).div hc3 (by rw [Real.Gamma_one]; norm_num)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hsum_tend.sub hI_tend

private lemma tendsto_tsum_D_fn :
    Tendsto (fun s : ℝ => ∑' n : ℕ, D_fn n s) (𝓝[>] 1) (𝓝 (∑' n : ℕ, D_fn n 1)) := by
  have hsum3 : Summable (fun n : ℕ => 80 * π * ((n : ℝ) + 1) ^ (-(3 : ℝ))) := by
    have h := (Real.summable_nat_rpow_inv (p := 3)).mpr (by norm_num)
    have hsh : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 : ℝ))) :=
      ((summable_nat_add_iff 1).mpr h).congr fun n => by
        push_cast; rw [Real.rpow_neg (by positivity)]
    exact hsh.mul_left (80 * π)
  refine tendsto_tsum_of_dominated_convergence hsum3 tendsto_D_fn ?_
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs n
  rw [Real.norm_eq_abs]
  exact norm_D_fn_le n hs.1.le hs.2.le

-- Section 4: Evaluating sum_{n >= 1} D_fn(n, 1) in terms of log ‖eta ρ‖.

private noncomputable def qHex : ℝ := -Real.exp (-π * Real.sqrt 3)

private lemma D_fn_at_one (n : ℕ) :
    D_fn n 1 = (4 * π / Real.sqrt 3) * ∑' k : ℕ, (qHex ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1) := by
  let x : ℝ := ((n : ℝ) + 1) / 2
  let y : ℝ := ((n : ℝ) + 1) * Real.sqrt 3 / 2
  have hy0 : 0 < y := by positivity
  have hD : D_fn n 1 = poissonSum x y - π / y := by
    unfold D_fn poissonSum
    have hsum_eq : ∑' m : ℤ, (((m : ℝ) + ((n : ℝ) + 1) / 2) ^ 2 + (((n : ℝ) + 1) * Real.sqrt 3 / 2) ^ 2) ^ (-(1 : ℝ)) =
        ∑' m : ℤ, 1 / (((m : ℝ) + x) ^ 2 + y ^ 2) := by
      refine tsum_congr fun m => ?_
      dsimp only [x, y]; rw [Real.rpow_neg_one, one_div]
    rw [hsum_eq]
    congr 1
    dsimp only [y]
    rw [show (1 - 2 * (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
      mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
    ring
  rw [hD, poissonSum_fourier x hy0]
  have hterm : ∀ k : ℕ,
      Real.exp (-2 * π * ((k : ℝ) + 1) * y) * Real.cos (2 * π * ((k : ℝ) + 1) * x) =
        (qHex ^ (k + 1)) ^ (n + 1) := by
    intro k
    have hexp : Real.exp (-2 * π * ((k : ℝ) + 1) * y) =
        (Real.exp (-π * Real.sqrt 3)) ^ ((k + 1) * (n + 1)) := by
      dsimp only [y]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hcos : Real.cos (2 * π * ((k : ℝ) + 1) * x) = (-1 : ℝ) ^ ((k + 1) * (n + 1)) := by
      dsimp only [x]
      have : 2 * π * ((k : ℝ) + 1) * (((n : ℝ) + 1) / 2) = (((k + 1) * (n + 1) : ℕ) : ℝ) * π := by
        push_cast; ring
      rw [this, Real.cos_nat_mul_pi]
    rw [hexp, hcos, ← mul_pow, ← pow_mul]
    unfold qHex
    congr 1; ring
  simp_rw [hterm]
  rw [tsum_div_const]
  have hpref : 2 * π / y = (4 * π / Real.sqrt 3) / ((n : ℝ) + 1) := by
    dsimp only [y]
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hsq3, hn1]
    ring
  rw [hpref]; ring

private lemma tsum_pow_div_swap {q : ℝ} (hq : |q| < 1) :
    ∑' n : ℕ, (∑' k : ℕ, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)) =
      -∑' k : ℕ, Real.log (1 - q ^ (k + 1)) := by
  have hq_nn : 0 ≤ |q| := abs_nonneg q
  have h1q : 0 < 1 - |q| := by linarith
  have hgeom0 : Summable (fun m : ℕ => |q| ^ m) := summable_geometric_of_lt_one hq_nn hq
  have hgeom1 : Summable (fun k : ℕ => |q| ^ (k + 1)) :=
    (hgeom0.mul_left |q|).congr fun k => by rw [pow_succ']
  have hterm_le : ∀ n k : ℕ, |(q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)| ≤ |q| ^ (k + 1) * |q| ^ n := by
    intro n k
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_pow, abs_pow, ← pow_mul]
    have h1 : |q| ^ ((k + 1) * (n + 1)) / ((n : ℝ) + 1) ≤ |q| ^ ((k + 1) * (n + 1)) :=
      div_le_self (pow_nonneg hq_nn _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hexp : (k + 1) + n ≤ (k + 1) * (n + 1) := by nlinarith
    have h2 : |q| ^ ((k + 1) * (n + 1)) ≤ |q| ^ (k + 1) * |q| ^ n := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hq_nn hq.le hexp
    exact h1.trans h2
  have hterm_le' : ∀ n k : ℕ, |(q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)| ≤ |q| ^ (n + 1) * |q| ^ k := by
    intro n k
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_pow, abs_pow, ← pow_mul]
    have h1 : |q| ^ ((k + 1) * (n + 1)) / ((n : ℝ) + 1) ≤ |q| ^ ((k + 1) * (n + 1)) :=
      div_le_self (pow_nonneg hq_nn _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hexp : (n + 1) + k ≤ (k + 1) * (n + 1) := by nlinarith
    have h2 : |q| ^ ((k + 1) * (n + 1)) ≤ |q| ^ (n + 1) * |q| ^ k := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hq_nn hq.le hexp
    exact h1.trans h2
  have hsum_k : ∀ n : ℕ, Summable (fun k : ℕ => (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)) := by
    intro n
    refine Summable.of_norm_bounded (hgeom0.mul_left (|q| ^ (n + 1))) fun k => ?_
    rw [Real.norm_eq_abs]; exact hterm_le' n k
  have hsum_n : Summable (fun n : ℕ => ∑' k : ℕ, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)) := by
    refine Summable.of_norm_bounded (hgeom1.div_const (1 - |q|)) fun n => ?_
    rw [Real.norm_eq_abs]
    have hsum_abs : Summable (fun k : ℕ => |(q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hterm_le' n) (hgeom0.mul_left (|q| ^ (n + 1)))
    have hle1 : |∑' k : ℕ, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)| ≤
        ∑' k : ℕ, |(q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)| := by
      refine le_of_tendsto ((continuous_abs.tendsto _).comp (hsum_k n).hasSum)
        (Filter.Eventually.of_forall fun u => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum_abs.sum_le_tsum u (fun _ _ => abs_nonneg _))
    have hle2 : ∑' k : ℕ, |(q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)| ≤
        ∑' k : ℕ, |q| ^ (n + 1) * |q| ^ k :=
      hsum_abs.tsum_le_tsum (hterm_le' n) (hgeom0.mul_left (|q| ^ (n + 1)))
    have heval : ∑' k : ℕ, |q| ^ (n + 1) * |q| ^ k = |q| ^ (n + 1) / (1 - |q|) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq, div_eq_mul_inv]
    linarith
  have hpart_le : ∀ N k : ℕ, |∑ n ∈ Finset.range N, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)| ≤
      |q| ^ (k + 1) / (1 - |q|) := by
    intro N k
    calc |∑ n ∈ Finset.range N, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)|
        ≤ ∑ n ∈ Finset.range N, |(q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N, |q| ^ (k + 1) * |q| ^ n := Finset.sum_le_sum fun n _ => hterm_le n k
      _ = |q| ^ (k + 1) * ∑ n ∈ Finset.range N, |q| ^ n := by rw [← Finset.mul_sum]
      _ ≤ |q| ^ (k + 1) * ∑' n : ℕ, |q| ^ n :=
          mul_le_mul_of_nonneg_left (hgeom0.sum_le_tsum (Finset.range N) (fun _ _ => pow_nonneg hq_nn _))
            (pow_nonneg hq_nn _)
      _ = |q| ^ (k + 1) / (1 - |q|) := by rw [tsum_geometric_of_lt_one hq_nn hq, div_eq_mul_inv]
  have hswap_fin : ∀ N : ℕ, ∑ n ∈ Finset.range N, (∑' k : ℕ, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)) =
      ∑' k : ℕ, ∑ n ∈ Finset.range N, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hsum_part : Summable (fun k : ℕ => ∑ n ∈ Finset.range N, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1)) :=
        Summable.of_norm_bounded (hgeom1.div_const (1 - |q|)) fun k => by rw [Real.norm_eq_abs]; exact hpart_le N k
      rw [← hsum_part.tsum_add (hsum_k N)]
      exact tsum_congr fun k => (Finset.sum_range_succ _ N).symm
  have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ∑' k : ℕ, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1))
      atTop (𝓝 (∑' n : ℕ, ∑' k : ℕ, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1))) :=
    hsum_n.hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun N : ℕ => ∑' k : ℕ, ∑ n ∈ Finset.range N, (q ^ (k + 1)) ^ (n + 1) / ((n : ℝ) + 1))
      atTop (𝓝 (∑' k : ℕ, -Real.log (1 - q ^ (k + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence (hgeom1.div_const (1 - |q|)) (fun k => ?_) ?_
    · have hqk : |q ^ (k + 1)| < 1 := by rw [abs_pow]; exact pow_lt_one₀ hq_nn hq (Nat.succ_ne_zero k)
      exact (Real.hasSum_pow_div_log_of_abs_lt_one hqk).tendsto_sum_nat
    · refine Filter.Eventually.of_forall fun N k => ?_
      rw [Real.norm_eq_abs]; exact hpart_le N k
  simp_rw [hswap_fin] at hlim1
  rw [tendsto_nhds_unique hlim1 hlim2, tsum_neg]

private lemma tsum_D_fn_at_one :
    ∑' n : ℕ, D_fn n 1 = -(4 * π / Real.sqrt 3) * ∑' k : ℕ, Real.log (1 - qHex ^ (k + 1)) := by
  have hq_lt : |qHex| < 1 := by
    unfold qHex
    rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos, Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  simp_rw [D_fn_at_one]
  rw [tsum_mul_left, tsum_pow_div_swap hq_lt]
  ring

private lemma eta_rho_constant_identity :
    (Real.sqrt 3 / (2 * π)) * (π ^ 2 / 3 + 2 * ∑' n : ℕ, D_fn n 1) = -4 * Real.log ‖eta ρ‖ := by
  let r : ℝ := Real.exp (-π * Real.sqrt 3)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_half : r ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ π * Real.sqrt 3 := by
      have hsq3 : 1 ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.pi_gt_three]
    have h2 : (2 : ℝ) ≤ Real.exp (π * Real.sqrt 3) := by
      linarith [Real.add_one_le_exp (π * Real.sqrt 3)]
    have hneg : -π * Real.sqrt 3 = -(π * Real.sqrt 3) := by ring
    dsimp only [r]
    rw [hneg, Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    linarith
  have hr_lt1 : r < 1 := by linarith
  have hq_abs : |qHex| = r := by unfold qHex; dsimp only [r]; rw [abs_neg, abs_of_pos hr_pos]
  have h1q_pos : ∀ k : ℕ, 0 < 1 - qHex ^ (k + 1) := by
    intro k
    have h : |qHex ^ (k + 1)| ≤ 1 / 2 := by
      rw [abs_pow, hq_abs]
      have hle1 : r ^ (k + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Nat.succ_pos k)
      rw [pow_one] at hle1
      exact hle1.trans hr_half
    linarith [(abs_le.mp h).2]
  have hsum_log : Summable (fun k : ℕ => Real.log (1 - qHex ^ (k + 1))) := by
    have hr_s : Summable (fun k : ℕ => 2 * r ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r |>.congr fun k => by rw [pow_succ']).mul_left 2
    refine Summable.of_norm_bounded hr_s fun k => ?_
    rw [Real.norm_eq_abs]
    have hu_le : |-(qHex ^ (k + 1))| ≤ 1 / 2 := by
      rw [abs_neg, abs_pow, hq_abs]
      have hle1 : r ^ (k + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Nat.succ_pos k)
      rw [pow_one] at hle1
      exact hle1.trans hr_half
    have hpos : 0 < 1 - qHex ^ (k + 1) := h1q_pos k
    have hhi : Real.log (1 - qHex ^ (k + 1)) ≤ -(qHex ^ (k + 1)) := by
      have := Real.log_le_sub_one_of_pos hpos; linarith
    have hlo : -2 * |qHex ^ (k + 1)| ≤ Real.log (1 - qHex ^ (k + 1)) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have h1 : 1 - (1 - qHex ^ (k + 1))⁻¹ = -(qHex ^ (k + 1)) / (1 - qHex ^ (k + 1)) := by
        field_simp [hpos.ne']; ring
      have hhalf : 1 / 2 ≤ 1 - qHex ^ (k + 1) := by
        rw [abs_neg] at hu_le; linarith [(abs_le.mp hu_le).2]
      have hdiv : |-(qHex ^ (k + 1)) / (1 - qHex ^ (k + 1))| ≤ 2 * |qHex ^ (k + 1)| := by
        rw [abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
        nlinarith [abs_nonneg (qHex ^ (k + 1))]
      linarith [(abs_le.mp hdiv).1]
    have hab : |Real.log (1 - qHex ^ (k + 1))| ≤ 2 * |qHex ^ (k + 1)| := by
      rw [abs_le]
      constructor
      · linarith
      · have := (abs_le.mp (le_rfl : |qHex ^ (k + 1)| ≤ |qHex ^ (k + 1)|)).1
        linarith [abs_nonneg (qHex ^ (k + 1))]
    rw [abs_pow, hq_abs] at hab
    exact hab
  have htprod_eq : ∏' k : ℕ, (1 - qHex ^ (k + 1)) ^ 24 =
      Real.exp (24 * ∑' k : ℕ, Real.log (1 - qHex ^ (k + 1))) := by
    have hprod : HasProd (fun k : ℕ => (1 - qHex ^ (k + 1)) ^ 24)
        (Real.exp (24 * ∑' k : ℕ, Real.log (1 - qHex ^ (k + 1)))) := by
      rw [HasProd]
      have hsum24 : HasSum (fun k : ℕ => 24 * Real.log (1 - qHex ^ (k + 1)))
          (24 * ∑' k : ℕ, Real.log (1 - qHex ^ (k + 1))) := by
        rw [← tsum_mul_left]
        exact (hsum_log.mul_left 24).hasSum
      have hexp := (Real.continuous_exp.tendsto _).comp hsum24
      refine hexp.congr fun s => ?_
      dsimp only [Function.comp_apply]
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (h1q_pos k)]
    exact hprod.tprod_eq
  have hdisc_real : discriminant ρ =
      ((qHex * Real.exp (24 * ∑' k : ℕ, Real.log (1 - qHex ^ (k + 1))) : ℝ) : ℂ) := by
    have hexp : 2 * (π : ℂ) * Complex.I * (ρ : ℂ) =
        Complex.ofReal (-π * Real.sqrt 3) - (π : ℂ) * Complex.I := by
      apply Complex.ext <;> norm_num [ρ, Complex.mul_re, Complex.mul_im] <;> ring
    have hq_eq : Function.Periodic.qParam 1 (ρ : ℂ) = (qHex : ℂ) := by
      rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, hexp, Complex.exp_sub,
        ← Complex.ofReal_exp, Complex.exp_pi_mul_I]
      simp [qHex, div_neg]
    let f : ℕ → ℝ := fun k => (1 - qHex ^ (k + 1)) ^ 24
    have hmap : ((∏' k, f k : ℝ) : ℂ) = ∏' k, (f k : ℂ) :=
      Topology.IsClosedEmbedding.map_tprod f (g := Complex.ofRealHom)
        Complex.isUniformEmbedding_ofReal.isClosedEmbedding
    rw [discriminant_eq_q_prod, hq_eq]
    have hbody : (∏' k : ℕ, (1 - (qHex : ℂ) ^ (k + 1)) ^ 24) = ((∏' k, f k : ℝ) : ℂ) := by
      rw [hmap]
      refine tprod_congr fun k => ?_
      dsimp only [f]; push_cast; rfl
    have heta_eq : discriminant ρ = (qHex : ℂ) * ∏' k : ℕ, (1 - (qHex : ℂ) ^ (k + 1)) ^ 24 := by
      rw [discriminant_eq_q_prod, hq_eq]; simp [eta_q, hq_eq]
    rw [← hq_eq, ← discriminant_eq_q_prod, heta_eq, hbody, htprod_eq, Complex.ofReal_mul]
  have hnorm_eq : ‖eta ρ‖ ^ 24 =
      Real.exp (-π * Real.sqrt 3 + 24 * ∑' k : ℕ, Real.log (1 - qHex ^ (k + 1))) := by
    have h1 := congrArg norm hdisc_real
    rw [discriminant, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, hq_abs,
      abs_of_pos (Real.exp_pos _)] at h1
    dsimp only [r] at h1
    rw [← Real.exp_add] at h1
    exact h1
  have hlog_eta : 4 * Real.log ‖eta ρ‖ =
      -(π * Real.sqrt 3 / 6) + 4 * ∑' k : ℕ, Real.log (1 - qHex ^ (k + 1)) := by
    have he_pos : 0 < ‖eta ρ‖ := norm_pos_iff.mpr (eta_ne_zero ρ.2)
    have h24 : 24 * Real.log ‖eta ρ‖ = -π * Real.sqrt 3 + 24 * ∑' k : ℕ, Real.log (1 - qHex ^ (k + 1)) := by
      have h := congrArg Real.log hnorm_eq
      rw [Real.log_pow, Real.log_exp] at h
      push_cast at h
      linarith
    linarith
  rw [tsum_D_fn_at_one, show -4 * Real.log ‖eta ρ‖ = -(4 * Real.log ‖eta ρ‖) by ring, hlog_eta]
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [Real.pi_ne_zero, hsq3]
  nlinarith [hsq3_sq]

-- Section 5: deriv riemannZeta 0, Epstein factorization, functional equation, and limit t -> 0+.

private lemma convexOn_log_Gamma : ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (Real.Gamma x)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv => ?_⟩
  have hx' : 0 < x := Set.mem_Ioi.mp hx
  have hy' : 0 < y := Set.mem_Ioi.mp hy
  rcases eq_or_lt_of_le hu with rfl | hu'
  · rw [zero_add] at huv; subst huv; simp
  rcases eq_or_lt_of_le hv with rfl | hv'
  · rw [add_zero] at huv; subst huv; simp
  have hGamma_le : Real.Gamma (u * x + v * y) ≤ Real.Gamma x ^ u * Real.Gamma y ^ v := by
    have hxy : 0 < u * x + v * y := by nlinarith
    let A : ℝ := Real.Gamma x
    let B : ℝ := Real.Gamma y
    have hA : 0 < A := Real.Gamma_pos_of_pos hx'
    have hB : 0 < B := Real.Gamma_pos_of_pos hy'
    have hAB : 0 < A ^ u * B ^ v := mul_pos (Real.rpow_pos_of_pos hA u) (Real.rpow_pos_of_pos hB v)
    let F : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (x - 1)
    let G : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (y - 1)
    let Hxy : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (u * x + v * y - 1)
    let c1 : ℝ := A ^ u * B ^ v * (u / A)
    let c2 : ℝ := A ^ u * B ^ v * (v / B)
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), Hxy t ≤ c1 * F t + c2 * G t := by
      intro t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hFt : 0 < F t := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)
      have hGt : 0 < G t := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)
      have hFA : 0 < F t / A := div_pos hFt hA
      have hGB : 0 < G t / B := div_pos hGt hB
      have hcomb_pos : 0 < u * (F t / A) + v * (G t / B) := by positivity
      have hlog_ineq := strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.mpr hFA) (Set.mem_Ioi.mpr hGB) hu hv huv
      simp only [smul_eq_mul] at hlog_ineq
      have hexp := Real.exp_le_exp.mpr hlog_ineq
      rw [Real.exp_log hcomb_pos, Real.exp_add,
        mul_comm u, ← Real.rpow_def_of_pos hFA u,
        mul_comm v, ← Real.rpow_def_of_pos hGB v] at hexp
      have hprod_eq : (F t / A) ^ u * (G t / B) ^ v = Hxy t / (A ^ u * B ^ v) := by
        rw [Real.div_rpow hFt.le hA.le, Real.div_rpow hGt.le hB.le, div_mul_div_comm]
        congr 1
        dsimp only [F, G, Hxy]
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos ht0 _).le,
          Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos ht0 _).le,
          ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
        calc (Real.exp (-t) ^ u * t ^ ((x - 1) * u)) * (Real.exp (-t) ^ v * t ^ ((y - 1) * v))
            = (Real.exp (-t) ^ u * Real.exp (-t) ^ v) *
                (t ^ ((x - 1) * u) * t ^ ((y - 1) * v)) := by ring
          _ = Real.exp (-t) * t ^ (u * x + v * y - 1) := by
                rw [← Real.rpow_add (Real.exp_pos _), huv, Real.rpow_one, ← Real.rpow_add ht0]
                congr 2; nlinarith
      rw [hprod_eq, div_le_iff₀ hAB] at hexp
      have hrhs : (u * (F t / A) + v * (G t / B)) * (A ^ u * B ^ v) = c1 * F t + c2 * G t := by
        dsimp only [c1, c2]; ring
      linarith
    have hInt_xy : IntegrableOn Hxy (Set.Ioi 0) volume := Real.GammaIntegral_convergent hxy
    have hInt_x : IntegrableOn F (Set.Ioi 0) volume := Real.GammaIntegral_convergent hx'
    have hInt_y : IntegrableOn G (Set.Ioi 0) volume := Real.GammaIntegral_convergent hy'
    have hInt_rhs : IntegrableOn (fun t => c1 * F t + c2 * G t) (Set.Ioi 0) volume :=
      (hInt_x.const_mul c1).add (hInt_y.const_mul c2)
    have hmono := MeasureTheory.setIntegral_mono_on hInt_xy hInt_rhs measurableSet_Ioi hpt
    have hrhs_int : ∫ t in Set.Ioi (0 : ℝ), (c1 * F t + c2 * G t) = A ^ u * B ^ v := by
      rw [MeasureTheory.integral_add (hInt_x.const_mul c1) (hInt_y.const_mul c2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have hIx : ∫ t in Set.Ioi (0 : ℝ), F t = A := (Real.Gamma_eq_integral hx').symm
      have hIy : ∫ t in Set.Ioi (0 : ℝ), G t = B := (Real.Gamma_eq_integral hy').symm
      rw [hIx, hIy]
      dsimp only [c1, c2]
      have h1 : A ^ u * B ^ v * (u / A) * A = A ^ u * B ^ v * u := by
        rw [mul_assoc, div_mul_cancel₀ u hA.ne']
      have h2 : A ^ u * B ^ v * (v / B) * B = A ^ u * B ^ v * v := by
        rw [mul_assoc, div_mul_cancel₀ v hB.ne']
      rw [h1, h2, ← mul_add, huv, mul_one]
    rw [Real.Gamma_eq_integral hxy]
    change ∫ t in Set.Ioi (0 : ℝ), Hxy t ≤ A ^ u * B ^ v
    linarith
  have hlog := Real.log_le_log (Real.Gamma_pos_of_pos (by nlinarith)) hGamma_le
  rw [Real.log_mul (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hx') _).ne'
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos hy') _).ne',
    Real.log_rpow (Real.Gamma_pos_of_pos hx'), Real.log_rpow (Real.Gamma_pos_of_pos hy')] at hlog
  simpa [smul_eq_mul] using hlog

private noncomputable def gammaSeries : ℝ :=
  ∑' n : ℕ, (1 / ((n : ℝ) + 1) - Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)))

private lemma summable_gammaSeries :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) - Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1))) := by
  have hsq : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
    push_cast; rw [Real.rpow_neg (by positivity)]
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsq
  · have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 2) / ((n : ℝ) + 1) by positivity)
    have heq : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by field_simp [hn1.ne']; ring
    linarith
  · have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hn2 : 0 < (n : ℝ) + 2 := by positivity
    have hinv := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / ((n : ℝ) + 2) by positivity)
    rw [Real.log_div hn1.ne' hn2.ne'] at hinv
    rw [Real.log_div hn2.ne' hn1.ne']
    have h1 : 1 / ((n : ℝ) + 1) - (1 - ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by field_simp [hn1.ne', hn2.ne']; ring
    have h2 : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hn1.le, show ((n : ℝ) + 1) ^ (2 : ℝ) = ((n : ℝ) + 1) ^ 2 by norm_cast, one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    linarith

private lemma deriv_Gamma_one_eq_neg_gammaSeries : deriv Real.Gamma 1 = -gammaSeries := by
  let f : ℝ → ℝ := fun x => Real.log (Real.Gamma x)
  have hf_diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ f x := by
    intro x hx
    have hg : DifferentiableAt ℝ Real.Gamma x :=
      Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hg.log (Real.Gamma_pos_of_pos hx).ne'
  have hf_deriv_one : HasDerivAt f (deriv Real.Gamma 1) 1 := by
    have hg : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1 :=
      (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
    have hl := hg.log (by rw [Real.Gamma_one]; norm_num)
    simpa [f, Real.Gamma_one] using hl
  have hf_shift : ∀ x : ℝ, 0 < x → f (x + 1) = f x + Real.log x := by
    intro x hx
    dsimp only [f]
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]
  have hf_deriv_n : ∀ n : ℕ, HasDerivAt f (deriv Real.Gamma 1 + ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simpa using hf_deriv_one
    | succ n ih =>
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      have hev : (fun x => f (x + 1)) =ᶠ[𝓝 ((n : ℝ) + 1)] (fun x => f x + Real.log x) := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hn1] with x hx
        exact hf_shift x hx
      have hd_rhs : HasDerivAt (fun x => f x + Real.log x)
          ((deriv Real.Gamma 1 + ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) + ((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) :=
        ih.add (Real.hasDerivAt_log hn1.ne')
      have hd_comp := hd_rhs.congr_of_eventuallyEq hev
      have hd_at : HasDerivAt f (deriv f (((n : ℝ) + 1) + 1)) (((n : ℝ) + 1) + 1) :=
        (hf_diff (((n : ℝ) + 1) + 1) (by positivity)).hasDerivAt
      have hd_lhs : HasDerivAt (fun x => f (x + 1)) (deriv f (((n : ℝ) + 1) + 1)) ((n : ℝ) + 1) := by
        have h1 : HasDerivAt (fun x : ℝ => x + 1) 1 ((n : ℝ) + 1) := (hasDerivAt_id' ((n : ℝ) + 1)).add_const 1
        have hc : HasDerivAt (f ∘ fun x : ℝ => x + 1) (deriv f (((n : ℝ) + 1) + 1) * 1) ((n : ℝ) + 1) :=
          HasDerivAt.comp ((n : ℝ) + 1) hd_at h1
        simpa only [Function.comp_def, mul_one] using hc
      have heq_d := hd_lhs.unique hd_comp
      rw [Nat.cast_succ, Finset.sum_range_succ]
      have hval : deriv f (((n : ℝ) + 1) + 1) =
          deriv Real.Gamma 1 + ((∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) + 1 / ((n : ℝ) + 1)) := by
        rw [heq_d, one_div]; ring
      rw [← hval]
      exact hd_at
  have hsand : ∀ n : ℕ, 1 ≤ n →
      Real.log (n : ℝ) - Real.log ((n : ℝ) + 1) ≤
        deriv Real.Gamma 1 + ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))) ∧
      deriv Real.Gamma 1 + ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))) ≤ 0 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdn := hf_deriv_n n
    have hhi : deriv Real.Gamma 1 + ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) := by
      have htend : Tendsto (fun h : ℝ => (f (((n : ℝ) + 1) + h) - f ((n : ℝ) + 1)) / h)
          (𝓝[>] 0) (𝓝 (deriv Real.Gamma 1 + ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1))) := by
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hdn
        have h2 := h1.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h _
        rw [smul_eq_mul, div_eq_inv_mul]
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
      have hc := convexOn_log_Gamma.2
        (Set.mem_Ioi.mpr (show (0 : ℝ) < (n : ℝ) + 1 by positivity))
        (Set.mem_Ioi.mpr (show (0 : ℝ) < (n : ℝ) + 2 by positivity))
        (show 0 ≤ 1 - h by linarith [hh.2]) hh.1.le (by ring)
      simp only [smul_eq_mul] at hc
      have harg : (1 - h) * ((n : ℝ) + 1) + h * ((n : ℝ) + 2) = (n : ℝ) + 1 + h := by ring
      rw [harg] at hc
      rw [div_le_iff₀ hh.1]
      have hsh := hf_shift ((n : ℝ) + 1) (by positivity)
      rw [show ((n : ℝ) + 1) + 1 = (n : ℝ) + 2 by ring] at hsh
      change f ((n : ℝ) + 1 + h) ≤ (1 - h) * f ((n : ℝ) + 1) + h * f ((n : ℝ) + 2) at hc
      rw [hsh] at hc
      change f ((n : ℝ) + 1 + h) - f ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) * h
      linarith
    have hlo : Real.log (n : ℝ) ≤ deriv Real.Gamma 1 + ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) := by
      have htend : Tendsto (fun h : ℝ => (f ((n : ℝ) + 1) - f (((n : ℝ) + 1) - h)) / h)
          (𝓝[>] 0) (𝓝 (deriv Real.Gamma 1 + ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1))) := by
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hdn
        have hcomp : Tendsto (fun h : ℝ => -h) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with h hh
            exact Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (ne_of_gt hh))
        have h2 := h1.comp hcomp
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        dsimp only [Function.comp_apply]
        rw [smul_eq_mul, ← sub_eq_add_neg, div_eq_inv_mul]
        field_simp [(Set.mem_Ioi.mp hh).ne']
        ring
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
      have hc := convexOn_log_Gamma.2
        (Set.mem_Ioi.mpr hn_pos)
        (Set.mem_Ioi.mpr (show (0 : ℝ) < (n : ℝ) + 1 by positivity))
        hh.1.le (show 0 ≤ 1 - h by linarith [hh.2]) (by ring)
      simp only [smul_eq_mul] at hc
      have harg : h * (n : ℝ) + (1 - h) * ((n : ℝ) + 1) = (n : ℝ) + 1 - h := by ring
      rw [harg] at hc
      rw [le_div_iff₀ hh.1]
      have hsh := hf_shift (n : ℝ) hn_pos
      change f ((n : ℝ) + 1 - h) ≤ h * f (n : ℝ) + (1 - h) * f ((n : ℝ) + 1) at hc
      rw [show f (n : ℝ) = f ((n : ℝ) + 1) - Real.log (n : ℝ) by linarith] at hc
      change Real.log (n : ℝ) * h ≤ f ((n : ℝ) + 1) - f ((n : ℝ) + 1 - h)
      linarith
    have htele : ∀ m : ℕ, ∑ k ∈ Finset.range m, Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) = Real.log ((m : ℝ) + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, Real.log_div (by positivity) (by positivity)]
        push_cast; ring
    rw [Finset.sum_sub_distrib, htele n]
    exact ⟨by linarith, by linarith⟩
  have htend_s : Tendsto (fun n : ℕ =>
      deriv Real.Gamma 1 + ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))))
      atTop (𝓝 (deriv Real.Gamma 1 + gammaSeries)) :=
    tendsto_const_nhds.add summable_gammaSeries.hasSum.tendsto_sum_nat
  have htend_lo : Tendsto (fun n : ℕ => Real.log (n : ℝ) - Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => 1 + ((n : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hlog := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1).neg
    rw [Real.log_one, neg_zero] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]
    rw [Real.log_div (by positivity) hn0.ne']; ring
  have hge0 : 0 ≤ deriv Real.Gamma 1 + gammaSeries :=
    le_of_tendsto_of_tendsto htend_lo htend_s (eventually_atTop.mpr ⟨1, fun n hn => (hsand n hn).1⟩)
  have hle0 : deriv Real.Gamma 1 + gammaSeries ≤ 0 :=
    le_of_tendsto htend_s (eventually_atTop.mpr ⟨1, fun n hn => (hsand n hn).2⟩)
  linarith

private lemma tendsto_riemannZeta_sub_inv :
    Tendsto (fun s : ℝ => riemannZeta (s : ℂ) - ((1 / (s - 1) : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 (gammaSeries : ℂ)) := by
  let a : ℕ → ℝ → ℝ := fun n s =>
    ((n : ℝ) + 1) ^ (-s) - (((n : ℝ) + 1) ^ (1 - s) - ((n : ℝ) + 2) ^ (1 - s)) / (s - 1)
  have hreal_eq : ∀ s : ℝ, 1 < s →
      riemannZeta (s : ℂ) - ((1 / (s - 1) : ℝ) : ℂ) = ((∑' n : ℕ, a n s : ℝ) : ℂ) := by
    intro s hs
    have hs1 : (1 : ℝ) < (s : ℂ).re := by simpa using hs
    have hsum_z : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
      have h := (Real.summable_nat_rpow_inv (p := s)).mpr hs
      refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
      push_cast; rw [Real.rpow_neg (by positivity)]
    have hz_eq : riemannZeta (s : ℂ) = ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow hn1.le, Complex.ofReal_neg, Complex.cpow_neg, one_div]
    have htele : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ (1 - s) - ((n : ℝ) + 2) ^ (1 - s)) / (s - 1)) (1 / (s - 1)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N,
            (((n : ℝ) + 1) ^ (1 - s) - ((n : ℝ) + 2) ^ (1 - s)) / (s - 1) =
            (1 - ((N : ℝ) + 1) ^ (1 - s)) / (s - 1) := by
          intro N; induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s)) atTop (𝓝 0) := by
          have h := (tendsto_rpow_neg_atTop (show 0 < s - 1 by linarith)).comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          refine h.congr fun N => ?_
          dsimp only [Function.comp_apply]; congr 1; ring
        have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (s - 1)
        simpa using hlim
      · intro n
        have hpos : 0 < s - 1 := by linarith
        refine div_nonneg ?_ hpos.le
        have hle : ((n : ℝ) + 2) ^ (1 - s) ≤ ((n : ℝ) + 1) ^ (1 - s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        linarith
    rw [hz_eq, ← Complex.ofReal_sub]
    congr 1
    rw [← htele.tsum_eq, ← hsum_z.tsum_sub htele.summable]
  have ha_bd : ∀ (n : ℕ) {s : ℝ}, 1 < s → s ≤ 2 →
      0 ≤ a n s ∧ a n s ≤ 2 * ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
    intro n s hs1 hs2
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hftc : ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), t ^ (-s) =
        (((n : ℝ) + 1) ^ (1 - s) - ((n : ℝ) + 2) ^ (1 - s)) / (s - 1) := by
      have hd : ∀ t ∈ Set.uIcc ((n : ℝ) + 1) ((n : ℝ) + 2),
          HasDerivAt (fun u : ℝ => -(u ^ (1 - s) / (s - 1))) (t ^ (-s)) t := by
        intro t ht
        have ht0 : 0 < t := by
          have h1 : (n : ℝ) + 1 ≤ t := by
            rw [Set.uIcc_of_le (by linarith)] at ht; exact ht.1
          linarith
        have h1 := ((hasDerivAt_id' t).rpow_const (Or.inl ht0.ne') (p := 1 - s)).div_const (s - 1)
        have h2 := h1.neg
        have hderiv : -(1 * (1 - s) * t ^ (1 - s - 1) / (s - 1)) = t ^ (-s) := by
          have hs0 : s - 1 ≠ 0 := by linarith
          rw [show (1 - s - 1 : ℝ) = -s by ring]; field_simp [hs0]; ring
        rw [hderiv] at h2
        exact h2
      have hcont : ContinuousOn (fun t : ℝ => t ^ (-s)) (Set.uIcc ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
        intro t ht
        have ht0 : 0 < t := by
          rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.1]
        exact (ContinuousAt.rpow_const continuousAt_id (Or.inl ht0.ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      ring
    have ha_int : a n s = ((n : ℝ) + 1) ^ (-s) - ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), t ^ (-s) := by
      dsimp only [a]; rw [hftc]
    have hmono_hi : ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), t ^ (-s) ≤ ((n : ℝ) + 1) ^ (-s) := by
      have hcont : ContinuousOn (fun t : ℝ => t ^ (-s)) (Set.uIcc ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
        intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact (ContinuousAt.rpow_const continuousAt_id (Or.inl ht0.ne')).continuousWithinAt
      have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith) hcont.intervalIntegrable
        (continuous_const.intervalIntegrable _ _) fun t ht =>
          Real.rpow_le_rpow_of_nonpos hn1 ht.1 (by linarith)
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h
    have hmono_lo : ((n : ℝ) + 2) ^ (-s) ≤ ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), t ^ (-s) := by
      have hcont : ContinuousOn (fun t : ℝ => t ^ (-s)) (Set.uIcc ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
        intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact (ContinuousAt.rpow_const continuousAt_id (Or.inl ht0.ne')).continuousWithinAt
      have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith) (continuous_const.intervalIntegrable _ _)
        hcont.intervalIntegrable fun t ht =>
          Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h
    have hdiff_le : ((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) ≤ 2 * ((n : ℝ) + 1) ^ (-(2 : ℝ)) := by
      have hftc2 : ((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) =
          ∫ t in ((n : ℝ) + 1)..((n : ℝ) + 2), s * t ^ (-s - 1) := by
        have hd : ∀ t ∈ Set.uIcc ((n : ℝ) + 1) ((n : ℝ) + 2),
            HasDerivAt (fun u : ℝ => -(u ^ (-s))) (s * t ^ (-s - 1)) t := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          have ht0 : 0 < t := by linarith [ht.1]
          have h1 := ((hasDerivAt_id' t).rpow_const (Or.inl ht0.ne') (p := -s)).neg
          have hderiv : -(1 * (-s) * t ^ (-s - 1)) = s * t ^ (-s - 1) := by ring
          rw [hderiv] at h1
          exact h1
        have hcont : ContinuousOn (fun t : ℝ => s * t ^ (-s - 1)) (Set.uIcc ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
          intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
          have ht0 : 0 < t := by linarith [ht.1]
          exact (continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl ht0.ne'))).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]; ring
      rw [hftc2]
      have hcont : ContinuousOn (fun t : ℝ => s * t ^ (-s - 1)) (Set.uIcc ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
        intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact (continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl ht0.ne'))).continuousWithinAt
      have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith) hcont.intervalIntegrable
        (continuous_const.intervalIntegrable _ _) fun t ht => by
          have ht0 : 0 < t := by linarith [ht.1]
          have h1 : t ^ (-s - 1) ≤ ((n : ℝ) + 1) ^ (-s - 1) :=
            Real.rpow_le_rpow_of_nonpos hn1 ht.1 (by linarith)
          have h2 : ((n : ℝ) + 1) ^ (-s - 1) ≤ ((n : ℝ) + 1) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
          exact mul_le_mul hs2 (h1.trans h2) (Real.rpow_nonneg ht0.le _) (by norm_num)
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h
    rw [ha_int]
    exact ⟨by linarith, by linarith⟩
  have ha_tend : ∀ n : ℕ, Tendsto (fun s : ℝ => a n s) (𝓝[>] 1)
      (𝓝 (1 / ((n : ℝ) + 1) - Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)))) := by
    intro n
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hn2 : 0 < (n : ℝ) + 2 := by positivity
    have h1 : Tendsto (fun s : ℝ => ((n : ℝ) + 1) ^ (-s)) (𝓝[>] 1) (𝓝 (1 / ((n : ℝ) + 1))) := by
      have hc := (Continuous.rpow continuous_const (by fun_prop : Continuous fun s : ℝ => -s)
        (fun _ => Or.inl hn1.ne')).tendsto 1
      rw [Real.rpow_neg_one, ← one_div] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => (((n : ℝ) + 1) ^ (1 - s) - ((n : ℝ) + 2) ^ (1 - s)) / (s - 1))
        (𝓝[>] 1) (𝓝 (Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)))) := by
      let φ : ℝ → ℝ := fun s => ((n : ℝ) + 1) ^ (1 - s) - ((n : ℝ) + 2) ^ (1 - s)
      have hφ1 : φ 1 = 0 := by dsimp only [φ]; simp
      have hd1 : HasDerivAt (fun s : ℝ => ((n : ℝ) + 1) ^ (1 - s)) (-Real.log ((n : ℝ) + 1)) 1 := by
        have h := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 1)).const_rpow hn1
        simpa [sub_self, Real.rpow_zero] using h
      have hd2 : HasDerivAt (fun s : ℝ => ((n : ℝ) + 2) ^ (1 - s)) (-Real.log ((n : ℝ) + 2)) 1 := by
        have h := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 1)).const_rpow hn2
        simpa [sub_self, Real.rpow_zero] using h
      have hdφ : HasDerivAt φ (Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1))) 1 := by
        have h := hd1.sub hd2
        have hval : -Real.log ((n : ℝ) + 1) - -Real.log ((n : ℝ) + 2) =
            Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
          rw [Real.log_div hn2.ne' hn1.ne']; ring
        rwa [hval] at h
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hdφ).mono_left
        (nhdsWithin_mono 1 (fun s hs => ne_of_gt hs))
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [slope_def_field, hφ1, sub_zero]
    exact h1.sub h2
  have hsum_maj : Summable (fun n : ℕ => 2 * ((n : ℝ) + 1) ^ (-(2 : ℝ))) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    exact (((summable_nat_add_iff 1).mpr h).congr fun n => by
      push_cast; rw [Real.rpow_neg (by positivity)]).mul_left 2
  have htsum_tend : Tendsto (fun s : ℝ => ∑' n : ℕ, a n s) (𝓝[>] 1) (𝓝 gammaSeries) := by
    refine tendsto_tsum_of_dominated_convergence hsum_maj ha_tend ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs n
    have hb := ha_bd n hs.1 hs.2.le
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have hC := (Complex.continuous_ofReal.tendsto gammaSeries).comp htsum_tend
  refine hC.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hreal_eq s hs).symm

private lemma deriv_Gamma_half_div :
    deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) = deriv Real.Gamma 1 - 2 * Real.log 2 := by
  have hd_half : HasDerivAt Real.Gamma (deriv Real.Gamma (1 / 2)) (1 / 2) :=
    (Real.differentiableAt_Gamma fun m => by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
  have hd_one : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1 :=
    (Real.differentiableAt_Gamma fun m => by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
  have hL : HasDerivAt (fun x : ℝ => Real.Gamma x * Real.Gamma (x + 1 / 2))
      (deriv Real.Gamma (1 / 2) * Real.Gamma 1 + Real.Gamma (1 / 2) * deriv Real.Gamma 1) (1 / 2) := by
    have hd2 : HasDerivAt (fun x : ℝ => Real.Gamma (x + 1 / 2)) (deriv Real.Gamma 1) (1 / 2) := by
      have hd_one' : HasDerivAt Real.Gamma (deriv Real.Gamma 1) ((1 / 2 : ℝ) + 1 / 2) := by
        rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      have h1 : HasDerivAt (fun x : ℝ => x + 1 / 2) 1 (1 / 2 : ℝ) := (hasDerivAt_id' (1 / 2 : ℝ)).add_const (1 / 2)
      have h : HasDerivAt (Real.Gamma ∘ fun x : ℝ => x + 1 / 2) (deriv Real.Gamma 1 * 1) (1 / 2 : ℝ) :=
        HasDerivAt.comp (1 / 2 : ℝ) hd_one' h1
      simpa only [Function.comp_def, mul_one] using h
    have hmul : HasDerivAt (fun x : ℝ => Real.Gamma x * Real.Gamma (x + 1 / 2))
        (deriv Real.Gamma (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 1 / 2) +
          Real.Gamma (1 / 2) * deriv Real.Gamma 1) (1 / 2) := hd_half.mul hd2
    rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hmul
  have hR : HasDerivAt (fun x : ℝ => Real.Gamma (2 * x) * (2 : ℝ) ^ (1 - 2 * x) * Real.sqrt π)
      ((2 * deriv Real.Gamma 1 * (2 : ℝ) ^ (0 : ℝ) + Real.Gamma 1 * ((2 : ℝ) ^ (0 : ℝ) * Real.log 2 * (-2))) *
        Real.sqrt π) (1 / 2) := by
    have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 (1 / 2) := by
      simpa using (hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2
    have hG2 : HasDerivAt (fun x : ℝ => Real.Gamma (2 * x)) (deriv Real.Gamma 1 * 2) (1 / 2) := by
      have hd_one' : HasDerivAt Real.Gamma (deriv Real.Gamma 1) (2 * (1 / 2 : ℝ)) := by
        rwa [show 2 * (1 / 2 : ℝ) = 1 by norm_num]
      exact hd_one'.comp (1 / 2 : ℝ) h2x
    have hpow : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (1 - 2 * x))
        ((2 : ℝ) ^ (0 : ℝ) * Real.log 2 * (-2)) (1 / 2) := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) (1 / 2) := by
        have h : HasDerivAt (fun x : ℝ => 1 - 2 * x) (0 - 2) (1 / 2) :=
          (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub h2x
        rwa [zero_sub] at h
      have h := hsub.const_rpow (show (0 : ℝ) < 2 by norm_num)
      convert h using 1
      rw [show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num]; ring
    have hmul := (hG2.mul hpow).mul_const (Real.sqrt π)
    have hval : (deriv Real.Gamma 1 * 2 * (2 : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) +
        Real.Gamma (2 * (1 / 2 : ℝ)) * ((2 : ℝ) ^ (0 : ℝ) * Real.log 2 * -2)) * Real.sqrt π =
        (2 * deriv Real.Gamma 1 * (2 : ℝ) ^ (0 : ℝ) + Real.Gamma 1 * ((2 : ℝ) ^ (0 : ℝ) * Real.log 2 * -2)) *
          Real.sqrt π := by
      rw [show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, show 2 * (1 / 2 : ℝ) = 1 by norm_num]; ring
    rwa [hval] at hmul
  have hfun_eq : (fun x : ℝ => Real.Gamma x * Real.Gamma (x + 1 / 2)) =
      (fun x : ℝ => Real.Gamma (2 * x) * (2 : ℝ) ^ (1 - 2 * x) * Real.sqrt π) :=
    funext Real.Gamma_mul_Gamma_add_half
  have heq := (hfun_eq ▸ hL).unique hR
  rw [Real.Gamma_one, Real.Gamma_one_half_eq, Real.rpow_zero] at heq
  have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.Gamma_one_half_eq, div_eq_iff hpi]
  linarith

private lemma deriv_riemannZeta_zero_eq :
    deriv riemannZeta 0 = (-(Real.log (2 * π) / 2 : ℝ) : ℂ) := by
  have hfe : ∀ t : ℝ, 0 < t → t < 1 / 2 →
      (((π : ℝ) ^ (t / 2) * Real.Gamma (1 - t / 2) : ℝ) : ℂ) * riemannZeta ((-t : ℝ) : ℂ) =
        ((-(1 / 2 : ℝ) * (π : ℝ) ^ (-(1 + t) / 2) * Real.Gamma ((1 + t) / 2) : ℝ) : ℂ) *
          ((t : ℂ) * riemannZeta ((1 + t : ℝ) : ℂ)) := by
    intro t ht0 ht1
    have h1 := completedRiemannZeta_one_sub ((-t : ℝ) : ℂ)
    have h1sub : (1 : ℂ) - ((-t : ℝ) : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
    rw [h1sub] at h1
    have hne_neg : ((-t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hne_pos : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hG_neg : Complex.Gammaℝ ((-t : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero ?_ ?_
      · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
        exact Complex.exp_ne_zero _
      · exact Complex.Gamma_ne_zero fun m => by
          intro h; have hre := congrArg Complex.re h
          simp only [Complex.div_ofNat_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
          rcases m with _ | m
          · simp at hre; linarith
          · push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hG_pos : Complex.Gammaℝ ((1 + t : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero ?_ ?_
      · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
        exact Complex.exp_ne_zero _
      · exact Complex.Gamma_ne_zero fun m => by
          intro h; have hre := congrArg Complex.re h
          simp only [Complex.div_ofNat_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
          rcases m with _ | m
          · simp at hre; linarith
          · push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hz_neg : completedRiemannZeta ((-t : ℝ) : ℂ) = Complex.Gammaℝ ((-t : ℝ) : ℂ) * riemannZeta ((-t : ℝ) : ℂ) := by
      rw [riemannZeta_def_of_ne_zero hne_neg, mul_div_cancel₀ _ hG_neg]
    have hz_pos : completedRiemannZeta ((1 + t : ℝ) : ℂ) = Complex.Gammaℝ ((1 + t : ℝ) : ℂ) * riemannZeta ((1 + t : ℝ) : ℂ) := by
      rw [riemannZeta_def_of_ne_zero hne_pos, mul_div_cancel₀ _ hG_pos]
    rw [hz_neg, hz_pos] at h1
    have hG_neg_val : Complex.Gammaℝ ((-t : ℝ) : ℂ) =
        (((π : ℝ) ^ (t / 2) * Real.Gamma (1 - t / 2) : ℝ) : ℂ) * (-(2 : ℂ) / (t : ℂ)) := by
      rw [Complex.Gammaℝ_def]
      have hpi : (π : ℂ) ^ (-((-t : ℝ) : ℂ) / 2) = (((π : ℝ) ^ (t / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow Real.pi_pos.le]; congr 1; push_cast; ring
      have hgam : Complex.Gamma (((-t : ℝ) : ℂ) / 2) =
          (Real.Gamma (1 - t / 2) : ℂ) * (-(2 : ℂ) / (t : ℂ)) := by
        have hrec := Complex.Gamma_add_one (s := ((-t : ℝ) : ℂ) / 2) (by
          intro h; have := congrArg Complex.re h; simp at this; linarith)
        have harg : ((-t : ℝ) : ℂ) / 2 + 1 = ((1 - t / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [harg, Complex.Gamma_ofReal] at hrec
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        push_cast at hrec ⊢
        rw [mul_div_assoc', eq_div_iff htC]
        linear_combination 2 * hrec
      rw [hpi, hgam]; push_cast; ring
    have hG_pos_val : Complex.Gammaℝ ((1 + t : ℝ) : ℂ) =
        (((π : ℝ) ^ (-(1 + t) / 2) * Real.Gamma ((1 + t) / 2) : ℝ) : ℂ) := by
      rw [Complex.Gammaℝ_def]
      have hpi : (π : ℂ) ^ (-((1 + t : ℝ) : ℂ) / 2) = (((π : ℝ) ^ (-(1 + t) / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow Real.pi_pos.le]; congr 1; push_cast; ring
      have hgam : Complex.Gamma (((1 + t : ℝ) : ℂ) / 2) = (Real.Gamma ((1 + t) / 2) : ℂ) := by
        rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
      rw [hpi, hgam]; push_cast; ring
    rw [hG_neg_val, hG_pos_val] at h1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hmul := congrArg (fun z => (-(t : ℂ) / 2) * z) h1
    push_cast at hmul ⊢
    field_simp [htC] at hmul ⊢
    linear_combination -hmul
  have hL_tend : Tendsto (fun t : ℝ =>
      ((((π : ℝ) ^ (t / 2) * Real.Gamma (1 - t / 2) : ℝ) : ℂ) * riemannZeta ((-t : ℝ) : ℂ) - (-(1 / 2 : ℂ))) / (t : ℂ))
      (𝓝[>] 0) (𝓝 ((-(Real.log π / 4) + deriv Real.Gamma 1 / 4 : ℝ) - deriv riemannZeta 0)) := by
    let F : ℝ → ℂ := fun t => (((π : ℝ) ^ (t / 2) * Real.Gamma (1 - t / 2) : ℝ) : ℂ) * riemannZeta ((-t : ℝ) : ℂ)
    have hF0 : F 0 = -(1 / 2 : ℂ) := by
      dsimp only [F]; simp [Real.Gamma_one, riemannZeta_zero]; ring
    have hd_pi : HasDerivAt (fun t : ℝ => (π : ℝ) ^ (t / 2)) (Real.log π / 2) 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).div_const 2).const_rpow Real.pi_pos
      convert h using 1
      rw [zero_div, Real.rpow_zero]; ring
    have hd_G : HasDerivAt (fun t : ℝ => Real.Gamma (1 - t / 2)) (-(deriv Real.Gamma 1 / 2)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t / 2) (-(1 / 2 : ℝ)) 0 := by
        have h : HasDerivAt (fun t : ℝ => 1 - t / 2) (0 - 1 / 2) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).div_const 2)
        rwa [zero_sub] at h
      have hG : HasDerivAt Real.Gamma (deriv Real.Gamma 1) (1 - (0 : ℝ) / 2) := by
        rw [zero_div, sub_zero]
        exact (Real.differentiableAt_Gamma fun m => by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
      have hc : HasDerivAt (Real.Gamma ∘ fun t : ℝ => 1 - t / 2) (deriv Real.Gamma 1 * -(1 / 2 : ℝ)) 0 :=
        HasDerivAt.comp (0 : ℝ) hG h1
      have hc' : HasDerivAt (fun t : ℝ => Real.Gamma (1 - t / 2)) (deriv Real.Gamma 1 * -(1 / 2 : ℝ)) 0 := hc
      convert hc' using 1; ring
    have hd_prod : HasDerivAt (fun t : ℝ => (π : ℝ) ^ (t / 2) * Real.Gamma (1 - t / 2))
        (Real.log π / 2 - deriv Real.Gamma 1 / 2) 0 := by
      have h : HasDerivAt (fun t : ℝ => (π : ℝ) ^ (t / 2) * Real.Gamma (1 - t / 2))
          ((Real.log π / 2) * Real.Gamma (1 - (0 : ℝ) / 2) +
            (π : ℝ) ^ ((0 : ℝ) / 2) * (-(deriv Real.Gamma 1 / 2))) 0 :=
        hd_pi.mul hd_G
      convert h using 1
      rw [zero_div, Real.rpow_zero, sub_zero, Real.Gamma_one]; ring
    have hd_prodC : HasDerivAt (fun t : ℝ => (((π : ℝ) ^ (t / 2) * Real.Gamma (1 - t / 2) : ℝ) : ℂ))
        (((Real.log π / 2 - deriv Real.Gamma 1 / 2 : ℝ) : ℂ)) 0 :=
      hd_prod.ofReal_comp
    have hd_z : HasDerivAt (fun t : ℝ => riemannZeta ((-t : ℝ) : ℂ)) (-deriv riemannZeta 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h2 := hasDerivAt_iff_tendsto_slope_zero.mp (differentiableAt_riemannZeta (s := (0 : ℂ)) (by norm_num)).hasDerivAt
      have hcomp : Tendsto (fun t : ℝ => ((-t : ℝ) : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (by fun_prop : Continuous fun t : ℝ => ((-t : ℝ) : ℂ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht)))
      have h3 := (h2.comp hcomp).neg
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      dsimp only [Function.comp_apply, Pi.neg_apply]
      rw [zero_add, zero_add, neg_zero, Complex.ofReal_zero, Complex.real_smul, Complex.ofReal_inv,
        smul_eq_mul, Complex.ofReal_neg, inv_neg, neg_mul, neg_neg]
    have hd_F : HasDerivAt F (((-(Real.log π / 4) + deriv Real.Gamma 1 / 4 : ℝ) : ℂ) - deriv riemannZeta 0) 0 := by
      have h : HasDerivAt F
          (((Real.log π / 2 - deriv Real.Gamma 1 / 2 : ℝ) : ℂ) * riemannZeta ((-0 : ℝ) : ℂ) +
            (((π : ℝ) ^ ((0 : ℝ) / 2) * Real.Gamma (1 - (0 : ℝ) / 2) : ℝ) : ℂ) * (-deriv riemannZeta 0)) 0 :=
        hd_prodC.mul hd_z
      convert h using 1
      simp only [neg_zero, Complex.ofReal_zero, riemannZeta_zero, zero_div, Real.rpow_zero,
        sub_zero, Real.Gamma_one, mul_one, Complex.ofReal_one]
      push_cast; ring
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_F).mono_left
      (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [slope_def_module, sub_zero, hF0, Complex.real_smul, Complex.ofReal_inv]
    dsimp only [F]
    ring
  have hR_tend : Tendsto (fun t : ℝ =>
      (((-(1 / 2 : ℝ) * (π : ℝ) ^ (-(1 + t) / 2) * Real.Gamma ((1 + t) / 2) : ℝ) : ℂ) *
        ((t : ℂ) * riemannZeta ((1 + t : ℝ) : ℂ)) - (-(1 / 2 : ℂ))) / (t : ℂ))
      (𝓝[>] 0) (𝓝 (((Real.log π / 4 + deriv Real.Gamma 1 / 4 + Real.log 2 / 2 : ℝ) : ℂ))) := by
    let G : ℝ → ℝ := fun t => (π : ℝ) ^ (-(1 + t) / 2) * Real.Gamma ((1 + t) / 2)
    have hG0 : G 0 = 1 := by
      dsimp only [G]
      rw [add_zero, Real.Gamma_one_half_eq, show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
    have hd_G : HasDerivAt G (-(Real.log π / 2) + deriv Real.Gamma 1 / 2 - Real.log 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (π : ℝ) ^ (-(1 + t) / 2))
          ((π : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log π * (-(1 / 2 : ℝ))) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => -(1 + t) / 2) (-(1 / 2 : ℝ)) 0 := by
          have h0 : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) 0 :=
            (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id' (0 : ℝ))
          have h1' : HasDerivAt (fun t : ℝ => -(1 + t) / 2) (-(0 + 1) / 2) 0 := (h0.neg).div_const 2
          convert h1' using 1; norm_num
        have h := hlin.const_rpow Real.pi_pos
        convert h using 1
        rw [add_zero, show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring]; ring
      have h2 : HasDerivAt (fun t : ℝ => Real.Gamma ((1 + t) / 2)) (deriv Real.Gamma (1 / 2) * (1 / 2 : ℝ)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2 : ℝ) 0 := by
          have h0 : HasDerivAt (fun t : ℝ => 1 + t) (0 + 1) 0 :=
            (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id' (0 : ℝ))
          have h1' : HasDerivAt (fun t : ℝ => (1 + t) / 2) ((0 + 1) / 2) 0 := h0.div_const 2
          convert h1' using 1; norm_num
        have hG : HasDerivAt Real.Gamma (deriv Real.Gamma (1 / 2)) ((1 + (0 : ℝ)) / 2) := by
          rw [add_zero]
          exact (Real.differentiableAt_Gamma fun m => by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
        exact hG.comp (0 : ℝ) hlin
      have hpi_inv : (π : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.Gamma (1 / 2))⁻¹ := by
        rw [Real.Gamma_one_half_eq, Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
      have hGhalf_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have hmul : HasDerivAt G
          (((π : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log π * (-(1 / 2 : ℝ))) * Real.Gamma ((1 + (0 : ℝ)) / 2) +
            (π : ℝ) ^ (-(1 + (0 : ℝ)) / 2) * (deriv Real.Gamma (1 / 2) * (1 / 2 : ℝ))) 0 :=
        h1.mul h2
      convert hmul using 1
      rw [add_zero, show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, hpi_inv]
      have h1' : (Real.Gamma (1 / 2))⁻¹ * Real.log π * -(1 / 2) * Real.Gamma (1 / 2) = -(Real.log π / 2) := by
        field_simp [hGhalf_ne]
      have h2' : (Real.Gamma (1 / 2))⁻¹ * (deriv Real.Gamma (1 / 2) * (1 / 2)) =
          (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) / 2 := by
        rw [div_eq_inv_mul]; ring
      rw [h1', h2', deriv_Gamma_half_div]
      ring
    have hG_slope : Tendsto (fun t : ℝ => (((G t - 1) / t : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((-(Real.log π / 2) + deriv Real.Gamma 1 / 2 - Real.log 2 : ℝ) : ℂ)) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_G).mono_left
        (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
      have hC := (Complex.continuous_ofReal.tendsto _).comp hsl
      refine hC.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      dsimp only [Function.comp_apply]
      rw [slope_def_field, sub_zero, hG0]
    have hG_cont : Tendsto (fun t : ℝ => (G t : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      have hG0' : Tendsto G (𝓝[>] 0) (𝓝 1) := by
        have h : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
          hd_G.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [hG0] at h
      exact (Complex.continuous_ofReal.tendsto 1).comp hG0'
    have hz_shift : Tendsto (fun t : ℝ => riemannZeta ((1 + t : ℝ) : ℂ) - ((1 / t : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (gammaSeries : ℂ)) := by
      have hcomp : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun t : ℝ => (1 : ℝ) + t) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
            simpa using (by fun_prop : Continuous fun t : ℝ => (1 : ℝ) + t).tendsto (0 : ℝ)
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp ht])
      have h := tendsto_riemannZeta_sub_inv.comp hcomp
      refine h.congr fun t => ?_
      dsimp only [Function.comp_apply]
      rw [show (1 + t) - 1 = t by ring]
    have hcomb := (hG_slope.add (hG_cont.mul hz_shift)).const_mul (-(1 / 2 : ℂ))
    have hlim_val : (-(1 / 2 : ℂ)) *
        (((-(Real.log π / 2) + deriv Real.Gamma 1 / 2 - Real.log 2 : ℝ) : ℂ) + (1 : ℂ) * (gammaSeries : ℂ)) =
        (((Real.log π / 4 + deriv Real.Gamma 1 / 4 + Real.log 2 / 2 : ℝ) : ℂ)) := by
      have hgam : gammaSeries = -deriv Real.Gamma 1 := by linarith [deriv_Gamma_one_eq_neg_gammaSeries]
      rw [hgam]
      push_cast; ring
    rw [hlim_val] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp ht))
    dsimp only [G]
    push_cast
    field_simp [ht0]
    ring
  have hEq_ev : (fun t : ℝ =>
      ((((π : ℝ) ^ (t / 2) * Real.Gamma (1 - t / 2) : ℝ) : ℂ) * riemannZeta ((-t : ℝ) : ℂ) - (-(1 / 2 : ℂ))) / (t : ℂ))
      =ᶠ[𝓝[>] 0]
      (fun t : ℝ =>
        (((-(1 / 2 : ℝ) * (π : ℝ) ^ (-(1 + t) / 2) * Real.Gamma ((1 + t) / 2) : ℝ) : ℂ) *
          ((t : ℂ) * riemannZeta ((1 + t : ℝ) : ℂ)) - (-(1 / 2 : ℂ))) / (t : ℂ)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    rw [hfe t ht.1 ht.2]
  have heq := tendsto_nhds_unique (hL_tend.congr' hEq_ev) hR_tend
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  push_cast at heq ⊢
  linear_combination -heq

private noncomputable def Z_fn (s : ℂ) : ℂ :=
  6 * riemannZeta s * Complex.exp (-s * (Real.log 3 : ℂ)) *
    (hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) s - hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) s)

private lemma tsum_eq_tsum_fibers {β : Type*} {f : β → ℝ} {g : β → ℕ} {S : ℕ → Finset β}
    (hS : ∀ N b, b ∈ S N ↔ g b = N) (habs : Summable (fun b => |f b|)) :
    Summable (fun N : ℕ => ∑ b ∈ S N, f b) ∧ ∑' N : ℕ, (∑ b ∈ S N, f b) = ∑' b : β, f b := by
  classical
  have hf : Summable f := Summable.of_norm habs
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ℕ) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro b hbi hbj
    exact hij (((hS i b).mp hbi).symm.trans ((hS j b).mp hbj))
  let T : ℕ → Finset β := fun M => (Finset.range M).biUnion S
  have hT_tend : Tendsto T atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun u => ?_
    let M0 : ℕ := (u.image g).sup id + 1
    refine ⟨M0, fun M hM b hb => ?_⟩
    refine Finset.mem_biUnion.mpr ⟨g b, Finset.mem_range.mpr ?_, (hS (g b) b).mpr rfl⟩
    have hle : g b ≤ (u.image g).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem g hb)
    dsimp only [M0] at hM; omega
  have hpart_abs : ∀ M : ℕ, ∑ N ∈ Finset.range M, ∑ b ∈ S N, |f b| = ∑ b ∈ T M, |f b| := by
    intro M
    exact (Finset.sum_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)).symm
  have hhas_abs : HasSum (fun N : ℕ => ∑ b ∈ S N, |f b|) (∑' b : β, |f b|) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun N => Finset.sum_nonneg fun b _ => abs_nonneg _)]
    simp_rw [hpart_abs]
    exact habs.hasSum.comp hT_tend
  have hsum_fib : Summable (fun N : ℕ => ∑ b ∈ S N, f b) := by
    refine Summable.of_norm_bounded hhas_abs.summable fun N => ?_
    rw [Real.norm_eq_abs]
    exact Finset.abs_sum_le_sum_abs _ _
  refine ⟨hsum_fib, ?_⟩
  have hpart : ∀ M : ℕ, ∑ N ∈ Finset.range M, ∑ b ∈ S N, f b = ∑ b ∈ T M, f b := by
    intro M
    exact (Finset.sum_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)).symm
  have hlim1 : Tendsto (fun M : ℕ => ∑ N ∈ Finset.range M, ∑ b ∈ S N, f b) atTop (𝓝 (∑' b : β, f b)) := by
    simp_rw [hpart]
    exact hf.hasSum.comp hT_tend
  have hlim2 : Tendsto (fun M : ℕ => ∑ N ∈ Finset.range M, ∑ b ∈ S N, f b) atTop (𝓝 (∑' N : ℕ, ∑ b ∈ S N, f b)) :=
    hsum_fib.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim2 hlim1

private lemma L_chi3_eq_hurwitz {s : ℝ} (hs : 1 < s) :
    Complex.exp (-(s : ℂ) * (Real.log 3 : ℂ)) *
      (hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) (s : ℂ) - hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) (s : ℂ)) =
      ((∑' n : ℕ, (chi3 (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
  have hsC : (1 : ℝ) < (s : ℂ).re := by simpa using hs
  have hsum_z : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
    have h := (Real.summable_nat_rpow_inv (p := s)).mpr hs
    refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
    push_cast; rw [Real.rpow_neg (by positivity)]
  have h1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (show (1 / 3 : ℝ) ∈ _ by constructor <;> norm_num) hsC
  have h2 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (show (2 / 3 : ℝ) ∈ _ by constructor <;> norm_num) hsC
  have h3exp : Complex.exp (-(s : ℂ) * (Real.log 3 : ℂ)) = ((3 : ℝ) ^ (-s) : ℝ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      mul_comm (-s), ← Real.rpow_def_of_pos (by norm_num)]
  have h1' : HasSum (fun k : ℕ => ((((3 * k + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))
      (((3 : ℝ) ^ (-s) : ℝ) * hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) (s : ℂ)) := by
    refine (h1.mul_left (((3 : ℝ) ^ (-s) : ℝ) : ℂ)).congr_fun fun k => ?_
    have hk1 : 0 < (k : ℝ) + 1 / 3 := by positivity
    have hmul : (3 : ℝ) ^ (-s) * ((k : ℝ) + 1 / 3) ^ (-s) = ((3 * k + 1 : ℕ) : ℝ) ^ (-s) := by
      rw [← Real.mul_rpow (by norm_num) hk1.le]; congr 1; push_cast; ring
    rw [← hmul, Complex.ofReal_mul]
    congr 1
    have hcast : ((k : ℂ) + ((1 / 3 : ℝ) : ℂ)) = (((k : ℝ) + 1 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_cpow hk1.le, Complex.ofReal_neg, Complex.cpow_neg,
      one_div ((((k : ℝ) + 1 / 3 : ℝ) : ℂ) ^ (s : ℂ))]
  have h2' : HasSum (fun k : ℕ => ((((3 * k + 2 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))
      (((3 : ℝ) ^ (-s) : ℝ) * hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) (s : ℂ)) := by
    refine (h2.mul_left (((3 : ℝ) ^ (-s) : ℝ) : ℂ)).congr_fun fun k => ?_
    have hk2 : 0 < (k : ℝ) + 2 / 3 := by positivity
    have hmul : (3 : ℝ) ^ (-s) * ((k : ℝ) + 2 / 3) ^ (-s) = ((3 * k + 2 : ℕ) : ℝ) ^ (-s) := by
      rw [← Real.mul_rpow (by norm_num) hk2.le]; congr 1; push_cast; ring
    rw [← hmul, Complex.ofReal_mul]
    congr 1
    have hcast : ((k : ℂ) + ((2 / 3 : ℝ) : ℂ)) = (((k : ℝ) + 2 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_cpow hk2.le, Complex.ofReal_neg, Complex.cpow_neg, one_div]
  have hchi_sum : Summable (fun n : ℕ => (chi3 (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-s)) := by
    refine Summable.of_norm_bounded hsum_z fun n => ?_
    have hpos : 0 < ((n : ℝ) + 1) ^ (-s) := Real.rpow_pos_of_pos (by positivity) (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    have hchi_le : |(chi3 (n + 1) : ℝ)| ≤ 1 := by
      unfold chi3; split_ifs <;> norm_num
    nlinarith
  have hsplit3 : ∑' n : ℕ, (chi3 (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-s) =
      (∑' k : ℕ, ((3 * k + 1 : ℕ) : ℝ) ^ (-s)) - (∑' k : ℕ, ((3 * k + 2 : ℕ) : ℝ) ^ (-s)) := by
    let f : ℕ → ℝ := fun n => (chi3 (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-s)
    have hs1 : Summable (fun k : ℕ => ((3 * k + 1 : ℕ) : ℝ) ^ (-s)) :=
      (hsum_z.comp_injective (show Function.Injective (fun k : ℕ => 3 * k) from fun _ _ h => by dsimp only at h; omega)).congr fun k => by
        dsimp only [Function.comp_apply]; congr 1; push_cast; ring
    have hs2 : Summable (fun k : ℕ => ((3 * k + 2 : ℕ) : ℝ) ^ (-s)) :=
      (hsum_z.comp_injective (show Function.Injective (fun k : ℕ => 3 * k + 1) from fun _ _ h => by dsimp only at h; omega)).congr fun k => by
        dsimp only [Function.comp_apply]; congr 1; push_cast; ring
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (((3 * k + 1 : ℕ) : ℝ) ^ (-s) - ((3 * k + 2 : ℕ) : ℝ) ^ (-s)) =
        ∑ n ∈ Finset.range (3 * N), f n := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show 3 * (N + 1) = 3 * N + 3 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        dsimp only [f]
        have hc0 : chi3 (3 * N + 1) = 1 := by
          unfold chi3; rw [show (3 * N + 1) % 3 = 1 by omega]; norm_num
        have hc1 : chi3 (3 * N + 1 + 1) = -1 := by
          unfold chi3; rw [show (3 * N + 1 + 1) % 3 = 2 by omega]; norm_num
        have hc2 : chi3 (3 * N + 2 + 1) = 0 := by
          unfold chi3; rw [show (3 * N + 2 + 1) % 3 = 0 by omega]; norm_num
        rw [hc0, hc1, hc2]; push_cast; ring
    have hlim1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (((3 * k + 1 : ℕ) : ℝ) ^ (-s) - ((3 * k + 2 : ℕ) : ℝ) ^ (-s)))
        atTop (𝓝 (∑' n : ℕ, f n)) := by
      simp_rw [hpart]
      exact hchi_sum.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩))
    have hlim2 := (hs1.sub hs2).hasSum.tendsto_sum_nat
    rw [tendsto_nhds_unique hlim1 hlim2, hs1.tsum_sub hs2]
  rw [h3exp, mul_sub, ← h1'.tsum_eq, ← h2'.tsum_eq, hsplit3, Complex.ofReal_sub,
    Complex.ofReal_tsum, Complex.ofReal_tsum]

private lemma six_zeta_mul_L_eq_repSet {s : ℝ} (hs : 1 < s) :
    6 * (∑' a : ℕ, ((a : ℝ) + 1) ^ (-s)) *
      (∑' b : ℕ, (chi3 (b + 1) : ℝ) * ((b : ℝ) + 1) ^ (-s)) =
      ∑' N : ℕ, ((repSet (N + 1)).card : ℝ) * ((N : ℝ) + 1) ^ (-s) := by
  have hsum_z : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
    have h := (Real.summable_nat_rpow_inv (p := s)).mpr hs
    refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
    push_cast; rw [Real.rpow_neg (by positivity)]
  have hchi_sum : Summable (fun n : ℕ => (chi3 (n + 1) : ℝ) * ((n : ℝ) + 1) ^ (-s)) := by
    refine Summable.of_norm_bounded hsum_z fun n => ?_
    have hpos : 0 < ((n : ℝ) + 1) ^ (-s) := Real.rpow_pos_of_pos (by positivity) (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    have hchi_le : |(chi3 (n + 1) : ℝ)| ≤ 1 := by unfold chi3; split_ifs <;> norm_num
    nlinarith
  let Fp : ℕ × ℕ → ℝ := fun p => 6 * (((p.1 : ℝ) + 1) ^ (-s) * ((chi3 (p.2 + 1) : ℝ) * ((p.2 : ℝ) + 1) ^ (-s)))
  have hFp_abs : Summable (fun p : ℕ × ℕ => |Fp p|) := by
    have hmaj : Summable (fun p : ℕ × ℕ => 6 * (((p.1 : ℝ) + 1) ^ (-s) * ((p.2 : ℝ) + 1) ^ (-s))) :=
      (hsum_z.mul_of_nonneg hsum_z (fun _ => by positivity) (fun _ => by positivity)).mul_left 6
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_) hmaj
    dsimp only [Fp]
    have hp1 : 0 < ((p.1 : ℝ) + 1) ^ (-s) := Real.rpow_pos_of_pos (by positivity) (-s)
    have hp2 : 0 < ((p.2 : ℝ) + 1) ^ (-s) := Real.rpow_pos_of_pos (by positivity) (-s)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hp1, abs_of_pos hp2]
    have hchi_le : |(chi3 (p.2 + 1) : ℝ)| ≤ 1 := by unfold chi3; split_ifs <;> norm_num
    have hpos : 0 < ((p.1 : ℝ) + 1) ^ (-s) * ((p.2 : ℝ) + 1) ^ (-s) := mul_pos hp1 hp2
    nlinarith
  have hmul_sum : Summable (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ (-s) * ((chi3 (p.2 + 1) : ℝ) * ((p.2 : ℝ) + 1) ^ (-s))) := by
    have h6 : Summable Fp := Summable.of_norm hFp_abs
    refine (h6.mul_left (1 / 6 : ℝ)).congr fun p => ?_
    dsimp only [Fp]; ring
  have hprod_eq := Summable.tsum_mul_tsum hsum_z hchi_sum hmul_sum
  rw [mul_assoc, hprod_eq, ← tsum_mul_left]
  let g : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
  let S : ℕ → Finset (ℕ × ℕ) := fun N => (N + 1).divisors.image (fun d => ((N + 1) / d - 1, d - 1))
  have hS : ∀ N p, p ∈ S N ↔ g p = N := by
    intro N p
    dsimp only [S, g]
    simp only [Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨d, ⟨hd, hne⟩, hp⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h => hne (zero_dvd_iff.mp (h ▸ hd)))
      have hq_pos : 1 ≤ (N + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos N) hd) hd_pos
      have hp1 : p.1 = (N + 1) / d - 1 := (congrArg Prod.fst hp).symm
      have hp2 : p.2 = d - 1 := (congrArg Prod.snd hp).symm
      rw [hp1, hp2, Nat.sub_add_cancel hq_pos, Nat.sub_add_cancel hd_pos, Nat.div_mul_cancel hd]
      omega
    · intro hgp
      have hmul : (p.1 + 1) * (p.2 + 1) = N + 1 := by
        have : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      refine ⟨p.2 + 1, ⟨⟨p.1 + 1, by linarith⟩, Nat.succ_ne_zero N⟩, ?_⟩
      apply Prod.ext
      · have hdiv : (N + 1) / (p.2 + 1) = p.1 + 1 := by
          rw [← hmul, Nat.mul_div_cancel _ (Nat.succ_pos _)]
        omega
      · omega
  have hfib := (tsum_eq_tsum_fibers hS hFp_abs).2
  change ∑' p : ℕ × ℕ, Fp p = _
  rw [← hfib]
  refine tsum_congr fun N => ?_
  have hbij : ∑ p ∈ S N, Fp p = ∑ d ∈ (N + 1).divisors, 6 * (chi3 d : ℝ) * ((N : ℝ) + 1) ^ (-s) := by
    symm
    refine Finset.sum_bij (fun d _ => ((N + 1) / d - 1, d - 1)) ?_ ?_ ?_ ?_
    · intro d hd; exact Finset.mem_image_of_mem _ hd
    · intro d1 hd1 d2 hd2 heq
      have hd1_pos : 1 ≤ d1 := Nat.pos_of_ne_zero fun h => (Nat.mem_divisors.mp hd1).2 (zero_dvd_iff.mp (h ▸ (Nat.mem_divisors.mp hd1).1))
      have hd2_pos : 1 ≤ d2 := Nat.pos_of_ne_zero fun h => (Nat.mem_divisors.mp hd2).2 (zero_dvd_iff.mp (h ▸ (Nat.mem_divisors.mp hd2).1))
      have hsnd := congrArg Prod.snd heq
      dsimp only at hsnd; omega
    · intro p hp
      obtain ⟨d, hd, hdp⟩ := Finset.mem_image.mp hp
      exact ⟨d, hd, hdp⟩
    · intro d hd
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h => Nat.succ_ne_zero N (zero_dvd_iff.mp (h ▸ hdvd))
      have hq_pos : 1 ≤ (N + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos N) hdvd) hd_pos
      dsimp only [Fp]
      rw [Nat.sub_add_cancel hd_pos]
      have hcast1 : (((N + 1) / d - 1 : ℕ) : ℝ) + 1 = (((N + 1) / d : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hq_pos
      have hcast2 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hd_pos
      rw [hcast1, hcast2]
      have hpow : (((N + 1) / d : ℕ) : ℝ) ^ (-s) * (d : ℝ) ^ (-s) = ((N : ℝ) + 1) ^ (-s) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        congr 1; exact_mod_cast Nat.div_mul_cancel hdvd
      calc 6 * (chi3 d : ℝ) * ((N : ℝ) + 1) ^ (-s)
          = 6 * (chi3 d : ℝ) * ((((N + 1) / d : ℕ) : ℝ) ^ (-s) * (d : ℝ) ^ (-s)) := by rw [hpow]
        _ = 6 * ((((N + 1) / d : ℕ) : ℝ) ^ (-s) * ((chi3 d : ℝ) * (d : ℝ) ^ (-s))) := by ring
  rw [hbij, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  have hcard := card_repSet_eq_six_sum_chi3 (Nat.succ_pos N)
  have hR : ((repSet (N + 1)).card : ℝ) = ((6 * ∑ d ∈ (N + 1).divisors, chi3 d : ℤ) : ℝ) := by
    exact_mod_cast hcard
  rw [hR]; push_cast; rfl

private noncomputable def epsteinTerm (s : ℝ) (z : ZOmega) : ℝ :=
  if z = 0 then 0 else ((zNormNat z : ℝ) ^ (-s))

private lemma epsteinTerm_nonneg (s : ℝ) (z : ZOmega) : 0 ≤ epsteinTerm s z := by
  unfold epsteinTerm; split_ifs <;> positivity

private lemma summable_epstein_repSet {s : ℝ} (hs : 1 < s) :
    Summable (fun N : ℕ => ((repSet (N + 1)).card : ℝ) * ((N : ℝ) + 1) ^ (-s)) := by
  have hsum_z : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
    have h := (Real.summable_nat_rpow_inv (p := s)).mpr hs
    refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
    push_cast; rw [Real.rpow_neg (by positivity)]
  have hmaj : Summable (fun N : ℕ => 6 * (((N + 1).divisors.card : ℝ) * ((N : ℝ) + 1) ^ (-s))) := by
    let Gp : ℕ × ℕ → ℝ := fun p => 6 * (((p.1 : ℝ) + 1) ^ (-s) * ((p.2 : ℝ) + 1) ^ (-s))
    have hGp_nn : ∀ p : ℕ × ℕ, 0 ≤ Gp p := fun _ => by dsimp only [Gp]; positivity
    have hGp_abs : Summable (fun p : ℕ × ℕ => |Gp p|) := by
      have h := (hsum_z.mul_of_nonneg hsum_z (fun _ => by positivity) (fun _ => by positivity)).mul_left 6
      exact h.congr fun p => (abs_of_nonneg (hGp_nn p)).symm
    let g : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
    let S : ℕ → Finset (ℕ × ℕ) := fun N => (N + 1).divisors.image (fun d => ((N + 1) / d - 1, d - 1))
    have hS : ∀ N p, p ∈ S N ↔ g p = N := by
      intro N p; dsimp only [S, g]; simp only [Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨d, ⟨hd, hne⟩, hp⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h => hne (zero_dvd_iff.mp (h ▸ hd))
        have hq_pos : 1 ≤ (N + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos N) hd) hd_pos
        rw [(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm,
          Nat.sub_add_cancel hq_pos, Nat.sub_add_cancel hd_pos, Nat.div_mul_cancel hd]; omega
      · intro hgp
        have hmul : (p.1 + 1) * (p.2 + 1) = N + 1 := by
          have : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
        refine ⟨p.2 + 1, ⟨⟨p.1 + 1, by linarith⟩, Nat.succ_ne_zero N⟩, ?_⟩
        apply Prod.ext
        · rw [← hmul, Nat.mul_div_cancel _ (Nat.succ_pos _)]; omega
        · omega
    have hfib := (tsum_eq_tsum_fibers hS hGp_abs).1
    refine hfib.congr fun N => ?_
    have hbij : ∑ p ∈ S N, Gp p = ∑ _d ∈ (N + 1).divisors, 6 * ((N : ℝ) + 1) ^ (-s) := by
      symm
      refine Finset.sum_bij (fun d _ => ((N + 1) / d - 1, d - 1)) ?_ ?_ ?_ ?_
      · intro d hd; exact Finset.mem_image_of_mem _ hd
      · intro d1 hd1 d2 hd2 heq
        have hd1_pos : 1 ≤ d1 := Nat.pos_of_ne_zero fun h => (Nat.mem_divisors.mp hd1).2 (zero_dvd_iff.mp (h ▸ (Nat.mem_divisors.mp hd1).1))
        have hd2_pos : 1 ≤ d2 := Nat.pos_of_ne_zero fun h => (Nat.mem_divisors.mp hd2).2 (zero_dvd_iff.mp (h ▸ (Nat.mem_divisors.mp hd2).1))
        have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
      · intro p hp; obtain ⟨d, hd, hdp⟩ := Finset.mem_image.mp hp; exact ⟨d, hd, hdp⟩
      · intro d hd
        obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h => Nat.succ_ne_zero N (zero_dvd_iff.mp (h ▸ hdvd))
        have hq_pos : 1 ≤ (N + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos N) hdvd) hd_pos
        dsimp only [Gp]
        have hcast1 : (((N + 1) / d - 1 : ℕ) : ℝ) + 1 = (((N + 1) / d : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hq_pos
        have hcast2 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hd_pos
        rw [hcast1, hcast2, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        congr 2; exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [hbij, Finset.sum_const, nsmul_eq_mul]; ring
  refine Summable.of_nonneg_of_le (fun N => by positivity) (fun N => ?_) hmaj
  have hcard : ((repSet (N + 1)).card : ℝ) ≤ 6 * ((N + 1).divisors.card : ℝ) := by
    have hc := card_repSet_eq_six_sum_chi3 (Nat.succ_pos N)
    have hle : ∑ d ∈ (N + 1).divisors, chi3 d ≤ ((N + 1).divisors.card : ℤ) := by
      calc ∑ d ∈ (N + 1).divisors, chi3 d
          ≤ ∑ _d ∈ (N + 1).divisors, (1 : ℤ) := Finset.sum_le_sum fun d _ => by unfold chi3; split_ifs <;> omega
        _ = ((N + 1).divisors.card : ℤ) := by simp
    have hZ : ((repSet (N + 1)).card : ℤ) ≤ 6 * ((N + 1).divisors.card : ℤ) := by linarith
    exact_mod_cast hZ
  have := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ ((N : ℝ) + 1) ^ (-s))
  linarith

private def equivZOmega : ℤ × ℤ ≃ ZOmega where
  toFun := fun p => ⟨p.1, p.2⟩
  invFun := fun z => (z.re, z.im)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private lemma epstein_repSet_eq_tsum_zomega {s : ℝ} (hs : 1 < s) :
    Summable (epsteinTerm s) ∧
      ∑' N : ℕ, ((repSet (N + 1)).card : ℝ) * ((N : ℝ) + 1) ^ (-s) = ∑' z : ZOmega, epsteinTerm s z := by
  have hsum_rep := summable_epstein_repSet hs
  have hrep_sum : ∀ N : ℕ, ∑ z ∈ repSet (N + 1), epsteinTerm s z = ((repSet (N + 1)).card : ℝ) * ((N : ℝ) + 1) ^ (-s) := by
    intro N
    have hconst : ∀ z ∈ repSet (N + 1), epsteinTerm s z = ((N : ℝ) + 1) ^ (-s) := by
      intro z hz
      have hzn := mem_repSet.mp hz
      have hzne : z ≠ 0 := fun h => by rw [h, zNormNat_eq_zero.mpr rfl] at hzn; omega
      unfold epsteinTerm; rw [if_neg hzne, hzn]; push_cast; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hsum_F : Summable (epsteinTerm s) := by
    refine summable_of_sum_le (c := ∑' N : ℕ, ((repSet (N + 1)).card : ℝ) * ((N : ℝ) + 1) ^ (-s))
      (epsteinTerm_nonneg s) fun u => ?_
    let M : ℕ := (u.image zNormNat).sup id
    let U : Finset ZOmega := (Finset.range M).biUnion (fun N => repSet (N + 1))
    have hsub : ∀ z ∈ u, epsteinTerm s z = 0 ∨ z ∈ U := by
      intro z hz
      by_cases hz0 : z = 0
      · left; unfold epsteinTerm; exact if_pos hz0
      · right
        have hpos : 1 ≤ zNormNat z := Nat.pos_of_ne_zero fun h => hz0 (zNormNat_eq_zero.mp h)
        have hle : zNormNat z ≤ M := Finset.le_sup (f := id) (Finset.mem_image_of_mem zNormNat hz)
        refine Finset.mem_biUnion.mpr ⟨zNormNat z - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [mem_repSet, Nat.sub_add_cancel hpos]
    have hle1 : ∑ z ∈ u, epsteinTerm s z ≤ ∑ z ∈ U, epsteinTerm s z := by
      have hfilt : ∑ z ∈ u, epsteinTerm s z = ∑ z ∈ u.filter (fun z => z ∈ U), epsteinTerm s z := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun z hzu hnf => ?_
        rw [Finset.mem_filter] at hnf
        exact (hsub z hzu).resolve_right (fun h => hnf ⟨hzu, h⟩)
      rw [hfilt]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.mp hz).2)
        (fun z _ _ => epsteinTerm_nonneg s z)
    have hdisj : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j → Disjoint (repSet (i + 1)) (repSet (j + 1)) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]; intro z hi hj
      have h1 := mem_repSet.mp hi; have h2 := mem_repSet.mp hj; omega
    have hU_eq : ∑ z ∈ U, epsteinTerm s z = ∑ N ∈ Finset.range M, ((repSet (N + 1)).card : ℝ) * ((N : ℝ) + 1) ^ (-s) := by
      dsimp only [U]
      rw [Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl fun N _ => hrep_sum N
    exact hle1.trans (hU_eq.le.trans (hsum_rep.sum_le_tsum (Finset.range M)
      (fun N _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _))))
  refine ⟨hsum_F, ?_⟩
  have hF_abs : Summable (fun z : ZOmega => |epsteinTerm s z|) :=
    hsum_F.congr fun z => (abs_of_nonneg (epsteinTerm_nonneg s z)).symm
  have hfib := tsum_eq_tsum_fibers (g := zNormNat) (S := repSet) (fun N z => mem_repSet) hF_abs
  rw [← hfib.2]
  have h0 : ∑ z ∈ repSet 0, epsteinTerm s z = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have hz0 : z = 0 := zNormNat_eq_zero.mp (mem_repSet.mp hz)
    unfold epsteinTerm; exact if_pos hz0
  rw [← hfib.1.sum_add_tsum_nat_add 1, Finset.sum_range_one, h0, zero_add]
  exact tsum_congr fun N => (hrep_sum N).symm

private lemma tsum_prod_int_nonneg {f : ℤ × ℤ → ℝ} (hf : Summable f) (hnn : ∀ p, 0 ≤ f p) :
    Summable (fun n : ℤ => ∑' m : ℤ, f (m, n)) ∧
      (∀ n : ℤ, Summable (fun m : ℤ => f (m, n))) ∧
      ∑' p : ℤ × ℤ, f p = ∑' n : ℤ, ∑' m : ℤ, f (m, n) := by
  have hrow_s : ∀ n : ℤ, Summable (fun m : ℤ => f (m, n)) := fun n =>
    hf.comp_injective (show Function.Injective (fun m : ℤ => (m, n)) from fun _ _ h => (Prod.mk.inj h).1)
  have hrow_fin_le : ∀ u : Finset ℤ, ∑ n ∈ u, ∑' m : ℤ, f (m, n) ≤ ∑' p : ℤ × ℤ, f p := by
    intro u
    have htend : Tendsto (fun t : Finset ℤ => ∑ n ∈ u, ∑ m ∈ t, f (m, n)) atTop
        (𝓝 (∑ n ∈ u, ∑' m : ℤ, f (m, n))) :=
      tendsto_finset_sum u fun n _ => (hrow_s n).hasSum
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun t => ?_)
    have hprod : ∑ n ∈ u, ∑ m ∈ t, f (m, n) = ∑ p ∈ t ×ˢ u, f p := by
      rw [Finset.sum_product, Finset.sum_comm]
    rw [hprod]
    exact hf.sum_le_tsum (t ×ˢ u) (fun p _ => hnn p)
  have hrow_sum : Summable (fun n : ℤ => ∑' m : ℤ, f (m, n)) :=
    summable_of_sum_le (fun n => tsum_nonneg fun m => hnn (m, n)) hrow_fin_le
  have hsum_row : ∑' p : ℤ × ℤ, f p = ∑' n : ℤ, ∑' m : ℤ, f (m, n) := by
    refine le_antisymm ?_ ?_
    · refine le_of_tendsto hf.hasSum (Filter.Eventually.of_forall fun u => ?_)
      let sx := u.image Prod.fst
      let sy := u.image Prod.snd
      have hsub : u ⊆ sx ×ˢ sy := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      calc ∑ p ∈ u, f p
          ≤ ∑ p ∈ sx ×ˢ sy, f p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
        _ = ∑ n ∈ sy, ∑ m ∈ sx, f (m, n) := by rw [Finset.sum_product, Finset.sum_comm]
        _ ≤ ∑ n ∈ sy, ∑' m : ℤ, f (m, n) :=
            Finset.sum_le_sum fun n _ => (hrow_s n).sum_le_tsum sx (fun m _ => hnn (m, n))
        _ ≤ ∑' n : ℤ, ∑' m : ℤ, f (m, n) :=
            hrow_sum.sum_le_tsum sy (fun n _ => tsum_nonneg fun m => hnn (m, n))
    · exact le_of_tendsto hrow_sum.hasSum (Filter.Eventually.of_forall hrow_fin_le)
  exact ⟨hrow_sum, hrow_s, hsum_row⟩

private lemma epstein_repSet_eq_tsum_rows {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℤ => ∑' m : ℤ, epsteinTerm s ⟨m, n⟩) ∧
      (∀ n : ℤ, Summable (fun m : ℤ => epsteinTerm s ⟨m, n⟩)) ∧
      ∑' N : ℕ, ((repSet (N + 1)).card : ℝ) * ((N : ℝ) + 1) ^ (-s) =
        ∑' n : ℤ, ∑' m : ℤ, epsteinTerm s ⟨m, n⟩ := by
  obtain ⟨hsum_F, htsum_F_eq⟩ := epstein_repSet_eq_tsum_zomega hs
  have hsum_2 : Summable (fun p : ℤ × ℤ => epsteinTerm s ⟨p.1, p.2⟩) :=
    ((Equiv.summable_iff equivZOmega).mpr hsum_F).congr (fun _ => rfl)
  obtain ⟨hrow_sum, hrow_s, hprod_eq⟩ :=
    tsum_prod_int_nonneg hsum_2 (fun p => epsteinTerm_nonneg s ⟨p.1, p.2⟩)
  have htsum_2 : ∑' z : ZOmega, epsteinTerm s z = ∑' p : ℤ × ℤ, epsteinTerm s ⟨p.1, p.2⟩ :=
    (Equiv.tsum_eq equivZOmega (epsteinTerm s)).symm.trans (tsum_congr fun _ => rfl)
  exact ⟨hrow_sum, hrow_s, htsum_F_eq.trans (htsum_2.trans hprod_eq)⟩

private lemma epstein_repSet_eq_rows {s : ℝ} (hs : 1 < s) :
    ∑' N : ℕ, ((repSet (N + 1)).card : ℝ) * ((N : ℝ) + 1) ^ (-s) =
      2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * s))) +
      2 * (Real.sqrt 3 / 2) ^ (1 - 2 * s) * (Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s) *
        (∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * s)) +
      2 * ∑' n : ℕ, D_fn n s := by
  obtain ⟨hrow_sum, hrow_s, hsum_eq⟩ := epstein_repSet_eq_tsum_rows hs
  have hrow0 : ∑' m : ℤ, epsteinTerm s ⟨m, 0⟩ = 2 * ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * s)) := by
    rw [tsum_int_split (hrow_s 0)]
    have h0 : epsteinTerm s ⟨0, 0⟩ = 0 := if_pos rfl
    have hpos : ∀ m : ℕ, epsteinTerm s ⟨((m + 1 : ℕ) : ℤ), 0⟩ = ((m : ℝ) + 1) ^ (-(2 * s)) := by
      intro m
      have hne : (⟨((m + 1 : ℕ) : ℤ), 0⟩ : ZOmega) ≠ 0 := fun h => by
        have := congrArg ZOmega.re h; change ((m + 1 : ℕ) : ℤ) = 0 at this; omega
      unfold epsteinTerm; rw [if_neg hne]
      have hn : (zNormNat ⟨((m + 1 : ℕ) : ℤ), 0⟩ : ℝ) = ((m : ℝ) + 1) ^ 2 := by
        have h1 : (zNormNat ⟨((m + 1 : ℕ) : ℤ), 0⟩ : ℤ) = ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) := by
          rw [zNormNat_cast]; unfold zNorm; ring
        have h2 : (zNormNat ⟨((m + 1 : ℕ) : ℤ), 0⟩ : ℝ) = (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          exact_mod_cast h1
        rw [h2]; push_cast; ring
      rw [hn, ← Real.rpow_natCast ((m : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have hneg : ∀ m : ℕ, epsteinTerm s ⟨(-((m + 1 : ℕ) : ℤ)), 0⟩ = ((m : ℝ) + 1) ^ (-(2 * s)) := by
      intro m
      have hne : (⟨(-((m + 1 : ℕ) : ℤ)), 0⟩ : ZOmega) ≠ 0 := fun h => by
        have := congrArg ZOmega.re h; change -((m + 1 : ℕ) : ℤ) = 0 at this; omega
      unfold epsteinTerm; rw [if_neg hne]
      have hn : (zNormNat ⟨(-((m + 1 : ℕ) : ℤ)), 0⟩ : ℝ) = ((m : ℝ) + 1) ^ 2 := by
        have h1 : (zNormNat ⟨(-((m + 1 : ℕ) : ℤ)), 0⟩ : ℤ) = ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) := by
          rw [zNormNat_cast]; unfold zNorm; ring
        have h2 : (zNormNat ⟨(-((m + 1 : ℕ) : ℤ)), 0⟩ : ℝ) = (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          exact_mod_cast h1
        rw [h2]; push_cast; ring
      rw [hn, ← Real.rpow_natCast ((m : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [h0, zero_add]
    simp_rw [hpos, hneg]
    ring
  have hrow_pos : ∀ n : ℕ, ∑' m : ℤ, epsteinTerm s ⟨m, ((n + 1 : ℕ) : ℤ)⟩ =
      (((n : ℝ) + 1) * Real.sqrt 3 / 2) ^ (1 - 2 * s) * Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s +
      D_fn n s := by
    intro n
    have hterm : ∀ m : ℤ, epsteinTerm s ⟨m, ((n + 1 : ℕ) : ℤ)⟩ =
        (((m : ℝ) + ((n : ℝ) + 1) / 2) ^ 2 + (((n : ℝ) + 1) * Real.sqrt 3 / 2) ^ 2) ^ (-s) := by
      intro m
      have hne : (⟨m, ((n + 1 : ℕ) : ℤ)⟩ : ZOmega) ≠ 0 := fun h => by
        have := congrArg ZOmega.im h; change ((n + 1 : ℕ) : ℤ) = 0 at this; omega
      unfold epsteinTerm; rw [if_neg hne]
      congr 1
      have h1 : (zNormNat ⟨m, ((n + 1 : ℕ) : ℤ)⟩ : ℝ) =
          (m : ℝ) * (m : ℝ) + (m : ℝ) * ((n : ℝ) + 1) + ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
        have hc := zNormNat_cast ⟨m, ((n + 1 : ℕ) : ℤ)⟩
        unfold zNorm at hc
        have hR : (zNormNat ⟨m, ((n + 1 : ℕ) : ℤ)⟩ : ℝ) =
            ((m * m + m * ((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hc
        rw [hR]; push_cast; ring
      rw [h1]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [hsq3]
    simp_rw [hterm]
    unfold D_fn; ring
  have hrow_neg : ∀ n : ℕ, ∑' m : ℤ, epsteinTerm s ⟨m, -((n + 1 : ℕ) : ℤ)⟩ = ∑' m : ℤ, epsteinTerm s ⟨m, ((n + 1 : ℕ) : ℤ)⟩ := by
    intro n
    let eneg : ℤ ≃ ℤ := Equiv.neg ℤ
    rw [← Equiv.tsum_eq eneg]
    refine tsum_congr fun m => ?_
    dsimp only [eneg]
    rw [Equiv.neg_apply]
    unfold epsteinTerm
    have hne1 : (⟨-m, -((n + 1 : ℕ) : ℤ)⟩ : ZOmega) ≠ 0 := fun h => by
      have := congrArg ZOmega.im h; change -((n + 1 : ℕ) : ℤ) = 0 at this; omega
    have hne2 : (⟨m, ((n + 1 : ℕ) : ℤ)⟩ : ZOmega) ≠ 0 := fun h => by
      have := congrArg ZOmega.im h; change ((n + 1 : ℕ) : ℤ) = 0 at this; omega
    rw [if_neg hne1, if_neg hne2]
    congr 2
    unfold zNormNat zNorm; dsimp only; congr 1; ring
  rw [hsum_eq, tsum_int_split hrow_sum, hrow0]
  simp_rw [hrow_neg, hrow_pos]
  have hsum_I : Summable (fun n : ℕ =>
      (((n : ℝ) + 1) * Real.sqrt 3 / 2) ^ (1 - 2 * s) * Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - 2 * s)) := by
      have h := (Real.summable_nat_rpow_inv (p := 2 * s - 1)).mpr (by linarith)
      refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
      push_cast; rw [show (1 - 2 * s : ℝ) = -(2 * s - 1) by ring, Real.rpow_neg (by positivity)]
    have hc : ∀ n : ℕ, (((n : ℝ) + 1) * Real.sqrt 3 / 2) ^ (1 - 2 * s) * Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s =
        ((Real.sqrt 3 / 2) ^ (1 - 2 * s) * (Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s)) *
          ((n : ℝ) + 1) ^ (1 - 2 * s) := by
      intro n
      rw [mul_div_assoc ((n : ℝ) + 1), Real.mul_rpow (by positivity) (by positivity)]
      ring
    simp_rw [hc]
    exact h1.mul_left _
  have hsum_D : Summable (fun n : ℕ => D_fn n s) := by
    have hs_pos_n : Summable (fun n : ℕ => ∑' m : ℤ, epsteinTerm s ⟨m, ((n + 1 : ℕ) : ℤ)⟩) := by
      have h1 := (summable_int_iff_summable_nat_and_neg.mp hrow_sum).1
      exact (summable_nat_add_iff 1).mpr h1 |>.congr fun n => by push_cast; rfl
    have hdiff := hs_pos_n.sub hsum_I
    refine hdiff.congr fun n => ?_
    rw [hrow_pos n]; ring
  rw [hsum_I.tsum_add hsum_D]
  have hfactor : ∑' n : ℕ,
      (((n : ℝ) + 1) * Real.sqrt 3 / 2) ^ (1 - 2 * s) * Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s =
      (Real.sqrt 3 / 2) ^ (1 - 2 * s) * (Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s) *
        ∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * s) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_div_assoc ((n : ℝ) + 1), Real.mul_rpow (by positivity) (by positivity)]
    ring
  rw [hfactor]
  ring

private lemma Z_fn_epstein_real {s : ℝ} (hs : 1 < s) :
    Z_fn (s : ℂ) =
      ((2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * s))) +
        2 * (Real.sqrt 3 / 2) ^ (1 - 2 * s) * (Real.sqrt π * Real.Gamma (s - 1 / 2) / Real.Gamma s) *
          (∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * s)) +
        2 * ∑' n : ℕ, D_fn n s : ℝ) : ℂ) := by
  have hsC : (1 : ℝ) < (s : ℂ).re := by simpa using hs
  have hz_val : riemannZeta (s : ℂ) = ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsC, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hn1.le, Complex.ofReal_neg, Complex.cpow_neg, one_div]
  unfold Z_fn
  rw [mul_assoc (6 * riemannZeta (s : ℂ)), hz_val, L_chi3_eq_hurwitz hs, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, six_zeta_mul_L_eq_repSet hs, epstein_repSet_eq_rows hs]

private lemma Z_fn_functional_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    Z_fn ((-t : ℝ) : ℂ) =
      2 * riemannZeta ((-(2 * t) : ℝ) : ℂ) -
        ((t * (Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) * (Real.Gamma (1 + t) / Real.Gamma (1 - t)) *
          (2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t)))) + 2 * ∑' n : ℕ, D_fn n (1 + t)) : ℝ) : ℂ) := by
  let a : UnitAddCircle := ((1 / 3 : ℝ) : UnitAddCircle)
  have ha_neg : -a = ((2 / 3 : ℝ) : UnitAddCircle) := by
    dsimp only [a]
    rw [← QuotientAddGroup.mk_neg]
    have h : (-(1 / 3 : ℝ)) + 1 = 2 / 3 := by norm_num
    rw [← h, AddCircle.coe_add_period (1 : ℝ)]
  have hodd_id : ∀ s : ℂ, s ≠ 1 →
      hurwitzZeta a s - hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) s = 2 * hurwitzZetaOdd a s := by
    intro s _
    rw [← ha_neg, HurwitzZeta.hurwitzZetaOdd_eq]
    ring
  have hsin_id : ∀ z : ℂ, 1 < z.re →
      sinZeta a z = ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.exp (-z * (Real.log 3 : ℂ)) *
        (hurwitzZeta a z - hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) z) := by
    intro z hz
    have hsin_s := HurwitzZeta.hasSum_nat_sinZeta (1 / 3 : ℝ) hz
    have h1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
      (show (1 / 3 : ℝ) ∈ _ by constructor <;> norm_num) hz
    have h2 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
      (show (2 / 3 : ℝ) ∈ _ by constructor <;> norm_num) hz
    have h3exp : Complex.exp (-z * (Real.log 3 : ℂ)) = (3 : ℂ) ^ (-z) := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0),
        show Complex.log (3 : ℂ) = (Real.log 3 : ℂ) by
          rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)], mul_comm]
    have hsin_val : ∀ n : ℕ, Real.sin (2 * π * (1 / 3 : ℝ) * (n + 1)) = (Real.sqrt 3 / 2) * (chi3 (n + 1) : ℝ) := by
      intro n
      have hmod : (n + 1) % 3 < 3 := Nat.mod_lt (n + 1) (by decide)
      let q : ℕ := (n + 1) / 3
      let r : ℕ := (n + 1) % 3
      have hdiv : n + 1 = 3 * q + r := (Nat.div_add_mod (n + 1) 3).symm
      have hang : 2 * π * (1 / 3 : ℝ) * ((n : ℝ) + 1) = (r : ℝ) * (2 * π / 3) + (q : ℝ) * (2 * π) := by
        have hcast : ((n : ℝ) + 1) = ((3 * q + r : ℕ) : ℝ) := by exact_mod_cast hdiv
        rw [hcast]; push_cast; ring
      rw [hang, Real.sin_add_nat_mul_two_pi]
      have hr_lt : r < 3 := hmod
      have hchi : (chi3 (n + 1) : ℝ) = ((if r = 0 then (0 : ℤ) else if r = 1 then 1 else -1 : ℤ) : ℝ) := by
        unfold chi3; rfl
      rw [hchi]
      interval_cases r
      · simp
      · rw [show (if (1 : ℕ) = 0 then (0 : ℤ) else if (1 : ℕ) = 1 then 1 else -1) = 1 by decide]
        rw [Nat.cast_one, one_mul, Int.cast_one, mul_one,
          show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      · rw [show (if (2 : ℕ) = 0 then (0 : ℤ) else if (2 : ℕ) = 1 then 1 else -1) = -1 by decide]
        rw [Nat.cast_ofNat, Int.cast_neg, Int.cast_one, mul_neg_one,
          show (2 : ℝ) * (2 * π / 3) = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
    have hsin_eq : sinZeta a z = ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ∑' n : ℕ, (chi3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ z := by
      have hsh := (hasSum_nat_add_iff' 1).mpr hsin_s
      simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, Real.sin_zero, Complex.ofReal_zero,
        zero_div, sub_zero] at hsh
      rw [← hsh.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hs' := hsin_val n
      rw [show (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 by push_cast; ring, hs']
      push_cast; ring
    have hchi_eq : (3 : ℂ) ^ (-z) * (hurwitzZeta a z - hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) z) =
        ∑' n : ℕ, (chi3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ z := by
      have hsum_zC : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ z‖) := by
        have hre : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-z.re)) := by
          have h := (Real.summable_nat_rpow_inv (p := z.re)).mpr hz
          refine ((summable_nat_add_iff 1).mpr h).congr fun n => ?_
          push_cast; rw [Real.rpow_neg (by positivity)]
        refine hre.congr fun n => ?_
        have hn1 : 0 < (n : ℝ) + 1 := by positivity
        rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_eq_rpow_re_of_pos hn1, Real.rpow_neg hn1.le, one_div]
      have hchi_sumC : Summable (fun n : ℕ => (chi3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ z) := by
        refine Summable.of_norm_bounded hsum_zC fun n => ?_
        rw [norm_div, norm_div, norm_one]
        have hchi_le : ‖(chi3 (n + 1) : ℂ)‖ ≤ 1 := by
          unfold chi3; split_ifs <;> simp
        exact div_le_div_of_nonneg_right hchi_le (norm_nonneg _)
      have h1' : HasSum (fun k : ℕ => (1 : ℂ) / ((3 * k + 1 : ℕ) : ℂ) ^ z) ((3 : ℂ) ^ (-z) * hurwitzZeta a z) := by
        refine (h1.mul_left ((3 : ℂ) ^ (-z))).congr_fun fun k => ?_
        have hk1 : 0 < (k : ℝ) + 1 / 3 := by positivity
        have hcast : ((k : ℂ) + ((1 / 3 : ℝ) : ℂ)) = (((k : ℝ) + 1 / 3 : ℝ) : ℂ) := by push_cast; ring
        have hpow : (3 : ℂ) ^ z * (((k : ℝ) + 1 / 3 : ℝ) : ℂ) ^ z = ((3 * k + 1 : ℕ) : ℂ) ^ z := by
          rw [← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg (by norm_num) hk1.le]
          congr 1; push_cast; ring
        have ha : (3 : ℂ) ^ z ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
        have hb : (((k : ℝ) + 1 / 3 : ℝ) : ℂ) ^ z ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk1.ne')]; exact Complex.exp_ne_zero _
        rw [hcast, Complex.cpow_neg, ← hpow]
        field_simp [ha, hb]
      have h2' : HasSum (fun k : ℕ => (1 : ℂ) / ((3 * k + 2 : ℕ) : ℂ) ^ z)
          ((3 : ℂ) ^ (-z) * hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) z) := by
        refine (h2.mul_left ((3 : ℂ) ^ (-z))).congr_fun fun k => ?_
        have hk2 : 0 < (k : ℝ) + 2 / 3 := by positivity
        have hcast : ((k : ℂ) + ((2 / 3 : ℝ) : ℂ)) = (((k : ℝ) + 2 / 3 : ℝ) : ℂ) := by push_cast; ring
        have hpow : (3 : ℂ) ^ z * (((k : ℝ) + 2 / 3 : ℝ) : ℂ) ^ z = ((3 * k + 2 : ℕ) : ℂ) ^ z := by
          rw [← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg (by norm_num) hk2.le]
          congr 1; push_cast; ring
        have ha : (3 : ℂ) ^ z ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
        have hb : (((k : ℝ) + 2 / 3 : ℝ) : ℂ) ^ z ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk2.ne')]; exact Complex.exp_ne_zero _
        rw [hcast, Complex.cpow_neg, ← hpow]
        field_simp [ha, hb]
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℂ) / ((3 * k + 1 : ℕ) : ℂ) ^ z - (1 : ℂ) / ((3 * k + 2 : ℕ) : ℂ) ^ z) =
          ∑ n ∈ Finset.range (3 * N), (chi3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ z := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, show 3 * (N + 1) = 3 * N + 3 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          have hc0 : chi3 (3 * N + 1) = 1 := by
            unfold chi3; rw [show (3 * N + 1) % 3 = 1 by omega]; norm_num
          have hc1 : chi3 (3 * N + 1 + 1) = -1 := by
            unfold chi3; rw [show (3 * N + 1 + 1) % 3 = 2 by omega]; norm_num
          have hc2 : chi3 (3 * N + 2 + 1) = 0 := by
            unfold chi3; rw [show (3 * N + 2 + 1) % 3 = 0 by omega]; norm_num
          rw [hc0, hc1, hc2]; push_cast; ring
      have hlim1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((1 : ℂ) / ((3 * k + 1 : ℕ) : ℂ) ^ z - (1 : ℂ) / ((3 * k + 2 : ℕ) : ℂ) ^ z))
          atTop (𝓝 (∑' n : ℕ, (chi3 (n + 1) : ℂ) / ((n : ℂ) + 1) ^ z)) := by
        simp_rw [hpart]
        exact hchi_sumC.hasSum.tendsto_sum_nat.comp
          (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩))
      have hlim2 := (h1'.sub h2').tendsto_sum_nat
      rw [mul_sub]
      exact (tendsto_nhds_unique hlim1 hlim2).symm
    rw [hsin_eq, h3exp, ← hchi_eq, mul_assoc]
  let s : ℂ := ((1 + t : ℝ) : ℂ)
  have h1sub : (1 : ℂ) - s = ((-t : ℝ) : ℂ) := by dsimp only [s]; push_cast; ring
  have hs_ne1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have h1sub_ne1 : (1 : ℂ) - s ≠ 1 := by
    rw [h1sub]; intro h; have := congrArg Complex.re h; simp at this; linarith
  have hfe_R : completedRiemannZeta (1 - s) = completedRiemannZeta s := completedRiemannZeta_one_sub s
  have hfe_H : completedHurwitzZetaOdd a (1 - s) = completedSinZeta a s :=
    HurwitzZeta.completedHurwitzZetaOdd_one_sub a s
  have hG_ne : ∀ z : ℂ, (∀ m : ℕ, z ≠ -(2 * m : ℂ)) → Complex.Gammaℝ z ≠ 0 := by
    intro z hz
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero fun m h => hz m (by linear_combination 2 * h))
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have hG_s : Complex.Gammaℝ s ≠ 0 := hG_ne s fun m h => by
    have := congrArg Complex.re h; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_1s : Complex.Gammaℝ (1 - s) ≠ 0 := hG_ne (1 - s) fun m h => by
    rw [h1sub] at h; have hre := congrArg Complex.re h; simp at hre
    rcases m with _ | m
    · simp at hre; linarith
    · push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_s1 : Complex.Gammaℝ (s + 1) ≠ 0 := hG_ne (s + 1) fun m h => by
    have := congrArg Complex.re h; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_2s : Complex.Gammaℝ (1 - s + 1) ≠ 0 := hG_ne (1 - s + 1) fun m h => by
    rw [h1sub] at h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hprod_G : ∀ z : ℂ, Complex.Gammaℝ z * Complex.Gammaℝ (z + 1) =
      2 * ((2 * π : ℝ) : ℂ) ^ (-z) * Complex.Gamma z := by
    intro z
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
    have hdup := Complex.Gamma_mul_Gamma_add_half (z / 2)
    have harg1 : z / 2 + 1 / 2 = (z + 1) / 2 := by ring
    have harg2 : 2 * (z / 2) = z := by ring
    rw [harg1, harg2] at hdup
    have hpi : (π : ℂ) ^ (-z / 2) * (π : ℂ) ^ (-(z + 1) / 2) * (Real.sqrt π : ℂ) = (π : ℂ) ^ (-z) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      have hsq : (Real.sqrt π : ℂ) = (π : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      rw [hsq, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      congr 1; push_cast; ring
    have h2pi : ((2 * π : ℝ) : ℂ) ^ (-z) = (2 : ℂ) ^ (-z) * (π : ℂ) ^ (-z) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
      push_cast; rfl
    have h2pow : (2 : ℂ) ^ (1 - z) = 2 * (2 : ℂ) ^ (-z) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    calc (π : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) * ((π : ℂ) ^ (-(z + 1) / 2) * Complex.Gamma ((z + 1) / 2))
        = (π : ℂ) ^ (-z / 2) * (π : ℂ) ^ (-(z + 1) / 2) * (Complex.Gamma (z / 2) * Complex.Gamma ((z + 1) / 2)) := by ring
      _ = (π : ℂ) ^ (-z / 2) * (π : ℂ) ^ (-(z + 1) / 2) * (Complex.Gamma z * (2 : ℂ) ^ (1 - z) * (Real.sqrt π : ℂ)) := by rw [hdup]
      _ = ((π : ℂ) ^ (-z / 2) * (π : ℂ) ^ (-(z + 1) / 2) * (Real.sqrt π : ℂ)) * (2 : ℂ) ^ (1 - z) * Complex.Gamma z := by ring
      _ = 2 * ((2 * π : ℝ) : ℂ) ^ (-z) * Complex.Gamma z := by rw [hpi, h2pow, h2pi]; ring
  have hLam_eq : (((Real.sqrt 3 / (2 * π)) ^ (-t) : ℝ) : ℂ) * Complex.Gamma ((-t : ℝ) : ℂ) * Z_fn ((-t : ℝ) : ℂ) =
      (((Real.sqrt 3 / (2 * π)) ^ (1 + t) : ℝ) : ℂ) * Complex.Gamma ((1 + t : ℝ) : ℂ) * Z_fn ((1 + t : ℝ) : ℂ) := by
    have hmul := congrArg₂ (· * ·) hfe_R hfe_H
    have hR1 : completedRiemannZeta (1 - s) = Complex.Gammaℝ (1 - s) * riemannZeta (1 - s) := by
      rw [riemannZeta_def_of_ne_zero (by rw [h1sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)),
        mul_div_cancel₀ _ hG_1s]
    have hR2 : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
      rw [riemannZeta_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)), mul_div_cancel₀ _ hG_s]
    have hH1 : completedHurwitzZetaOdd a (1 - s) = Complex.Gammaℝ (1 - s + 1) * hurwitzZetaOdd a (1 - s) := by
      rw [hurwitzZetaOdd, mul_div_cancel₀ _ hG_2s]
    have hH2 : completedSinZeta a s = Complex.Gammaℝ (s + 1) * sinZeta a s := by
      rw [sinZeta, mul_div_cancel₀ _ hG_s1]
    rw [hR1, hR2, hH1, hH2] at hmul
    have hL_simp : Complex.Gammaℝ (1 - s) * riemannZeta (1 - s) * (Complex.Gammaℝ (1 - s + 1) * hurwitzZetaOdd a (1 - s)) =
        (1 / 6 : ℂ) * ((2 * π : ℝ) : ℂ) ^ (-(1 - s)) * Complex.exp ((1 - s) * (Real.log 3 : ℂ)) *
          Complex.Gamma (1 - s) * Z_fn (1 - s) := by
      have h1 : Complex.Gammaℝ (1 - s) * riemannZeta (1 - s) * (Complex.Gammaℝ (1 - s + 1) * hurwitzZetaOdd a (1 - s)) =
          (Complex.Gammaℝ (1 - s) * Complex.Gammaℝ (1 - s + 1)) * riemannZeta (1 - s) * hurwitzZetaOdd a (1 - s) := by ring
      rw [h1, hprod_G (1 - s)]
      have hodd := hodd_id (1 - s) h1sub_ne1
      have hexp_c : Complex.exp ((1 - s) * (Real.log 3 : ℂ)) * Complex.exp (-(1 - s) * (Real.log 3 : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        convert Complex.exp_zero; ring
      unfold Z_fn
      calc 2 * ((2 * π : ℝ) : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) * riemannZeta (1 - s) * hurwitzZetaOdd a (1 - s)
          = (1 / 6 : ℂ) * ((2 * π : ℝ) : ℂ) ^ (-(1 - s)) *
              (Complex.exp ((1 - s) * (Real.log 3 : ℂ)) * Complex.exp (-(1 - s) * (Real.log 3 : ℂ))) *
              Complex.Gamma (1 - s) * (6 * riemannZeta (1 - s) * (2 * hurwitzZetaOdd a (1 - s))) := by
                rw [hexp_c]; ring
        _ = (1 / 6 : ℂ) * ((2 * π : ℝ) : ℂ) ^ (-(1 - s)) * Complex.exp ((1 - s) * (Real.log 3 : ℂ)) *
              Complex.Gamma (1 - s) * (6 * riemannZeta (1 - s) * Complex.exp (-(1 - s) * (Real.log 3 : ℂ)) *
                (hurwitzZeta a (1 - s) - hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) (1 - s))) := by
                rw [← hodd]; ring
    have hR_simp : Complex.Gammaℝ s * riemannZeta s * (Complex.Gammaℝ (s + 1) * sinZeta a s) =
        ((Real.sqrt 3 / 6 : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * Z_fn s := by
      have h1 : Complex.Gammaℝ s * riemannZeta s * (Complex.Gammaℝ (s + 1) * sinZeta a s) =
          (Complex.Gammaℝ s * Complex.Gammaℝ (s + 1)) * riemannZeta s * sinZeta a s := by ring
      rw [h1, hprod_G s, hsin_id s (by dsimp only [s]; simp; linarith)]
      unfold Z_fn
      push_cast; ring
    rw [hL_simp, hR_simp, h1sub] at hmul
    have hscale := congrArg (fun z => (6 : ℂ) * (((Real.sqrt 3) ^ (t : ℝ) : ℝ) : ℂ) * z) hmul
    have hpowL : (6 : ℂ) * (((Real.sqrt 3) ^ (t : ℝ) : ℝ) : ℂ) *
        ((1 / 6 : ℂ) * ((2 * π : ℝ) : ℂ) ^ (-((-t : ℝ) : ℂ)) * Complex.exp (((-t : ℝ) : ℂ) * (Real.log 3 : ℂ))) =
        (((Real.sqrt 3 / (2 * π)) ^ (-t) : ℝ) : ℂ) := by
      have hpi : ((2 * π : ℝ) : ℂ) ^ (-((-t : ℝ) : ℂ)) = (((2 * π : ℝ) ^ t : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by positivity)]; congr 1; push_cast; ring
      have h3e : Complex.exp (((-t : ℝ) : ℂ) * (Real.log 3 : ℂ)) = (((3 : ℝ) ^ (-t) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm (-t), ← Real.rpow_def_of_pos (by norm_num)]
      rw [hpi, h3e]
      have hreal : (Real.sqrt 3) ^ t * (2 * π) ^ t * (3 : ℝ) ^ (-t) = (Real.sqrt 3 / (2 * π)) ^ (-t) := by
        have hsq3 : (3 : ℝ) ^ (-t) = (Real.sqrt 3) ^ (-2 * t) := by
          have : (3 : ℝ) = (Real.sqrt 3) ^ (2 : ℕ) := (Real.sq_sqrt (by norm_num)).symm
          conv_lhs => rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg 3)]
          congr 1; push_cast; ring
        rw [hsq3, Real.div_rpow (Real.sqrt_nonneg 3) (by positivity),
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π) t, div_inv_eq_mul]
        have hcomb : (Real.sqrt 3) ^ t * (Real.sqrt 3) ^ (-2 * t) = (Real.sqrt 3) ^ (-t) := by
          rw [← Real.rpow_add (Real.sqrt_pos.mpr (by norm_num))]; congr 1; ring
        calc (Real.sqrt 3) ^ t * (2 * π) ^ t * (Real.sqrt 3) ^ (-2 * t)
            = ((Real.sqrt 3) ^ t * (Real.sqrt 3) ^ (-2 * t)) * (2 * π) ^ t := by ring
          _ = (Real.sqrt 3) ^ (-t) * (2 * π) ^ t := by rw [hcomb]
      have hC := congrArg Complex.ofReal hreal
      push_cast at hC ⊢
      linear_combination hC
    have hpowR : (6 : ℂ) * (((Real.sqrt 3) ^ (t : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt 3 / 6 : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) ^ (-s)) =
        (((Real.sqrt 3 / (2 * π)) ^ (1 + t) : ℝ) : ℂ) := by
      have hpi : ((2 * π : ℝ) : ℂ) ^ (-s) = (((2 * π : ℝ) ^ (-(1 + t)) : ℝ) : ℂ) := by
        dsimp only [s]; rw [Complex.ofReal_cpow (by positivity)]; congr 1; push_cast; ring
      rw [hpi]
      have hreal : (Real.sqrt 3) ^ t * Real.sqrt 3 * (2 * π) ^ (-(1 + t)) =
          (Real.sqrt 3 / (2 * π)) ^ (1 + t) := by
        rw [Real.div_rpow (Real.sqrt_nonneg 3) (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity)]
        congr 1
        calc (Real.sqrt 3) ^ t * Real.sqrt 3
            = (Real.sqrt 3) ^ t * (Real.sqrt 3) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.sqrt 3) ^ (1 + t) := by
              rw [← Real.rpow_add (Real.sqrt_pos.mpr (by norm_num))]; congr 1; ring
      have hC := congrArg Complex.ofReal hreal
      push_cast at hC ⊢
      linear_combination hC
    have h1 : (6 : ℂ) * (((Real.sqrt 3) ^ t : ℝ) : ℂ) *
        ((1 / 6 : ℂ) * ((2 * π : ℝ) : ℂ) ^ (-((-t : ℝ) : ℂ)) * Complex.exp (((-t : ℝ) : ℂ) * (Real.log 3 : ℂ)) *
          Complex.Gamma ((-t : ℝ) : ℂ) * Z_fn ((-t : ℝ) : ℂ)) =
        (((Real.sqrt 3 / (2 * π)) ^ (-t) : ℝ) : ℂ) * Complex.Gamma ((-t : ℝ) : ℂ) * Z_fn ((-t : ℝ) : ℂ) := by
      rw [← hpowL]; ring
    have h2 : (6 : ℂ) * (((Real.sqrt 3) ^ t : ℝ) : ℂ) *
        (((Real.sqrt 3 / 6 : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * Z_fn s) =
        (((Real.sqrt 3 / (2 * π)) ^ (1 + t) : ℝ) : ℂ) * Complex.Gamma ((1 + t : ℝ) : ℂ) * Z_fn ((1 + t : ℝ) : ℂ) := by
      rw [← hpowR]; dsimp only [s]; ring
    rw [h1, h2] at hscale
    exact hscale
  have hGamma_neg : Complex.Gamma ((-t : ℝ) : ℂ) = -(Real.Gamma (1 - t) : ℂ) / (t : ℂ) := by
    have hrec := Complex.Gamma_add_one (s := ((-t : ℝ) : ℂ)) (Complex.ofReal_ne_zero.mpr (by linarith))
    have harg : ((-t : ℝ) : ℂ) + 1 = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.Gamma_ofReal] at hrec
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    push_cast at hrec ⊢
    rw [eq_div_iff htC]
    linear_combination hrec
  have hZ_ep := Z_fn_epstein_real (show (1 : ℝ) < 1 + t by linarith)
  have hmid_zeta : (((1 + 2 * t : ℝ) : ℂ) |> riemannZeta) =
      ((∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) := by
    have h12t : (1 : ℝ) < ((1 + 2 * t : ℝ) : ℂ).re := by simp; linarith
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h12t, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hn1.le, show ((1 - 2 * (1 + t) : ℝ) : ℂ) = -((1 + 2 * t : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, one_div]
  have hmid_fe : (t : ℂ) * (Real.Gamma ((1 + t) - 1 / 2) : ℂ) *
      ((∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) =
      -(((π : ℝ) ^ (1 / 2 + 2 * t) * Real.Gamma (1 - t) : ℝ) : ℂ) * riemannZeta ((-(2 * t) : ℝ) : ℂ) := by
    rw [← hmid_zeta]
    have hfe2 := completedRiemannZeta_one_sub ((-(2 * t) : ℝ) : ℂ)
    have h1sub2 : (1 : ℂ) - ((-(2 * t) : ℝ) : ℂ) = ((1 + 2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [h1sub2] at hfe2
    have hG_a : Complex.Gammaℝ ((-(2 * t) : ℝ) : ℂ) ≠ 0 := hG_ne _ fun m h => by
      have hre := congrArg Complex.re h; simp at hre
      rcases m with _ | m
      · simp at hre; linarith
      · push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hG_b : Complex.Gammaℝ ((1 + 2 * t : ℝ) : ℂ) ≠ 0 := hG_ne _ fun m h => by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show completedRiemannZeta ((-(2 * t) : ℝ) : ℂ) =
        Complex.Gammaℝ ((-(2 * t) : ℝ) : ℂ) * riemannZeta ((-(2 * t) : ℝ) : ℂ) by
          rw [riemannZeta_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)), mul_div_cancel₀ _ hG_a],
      show completedRiemannZeta ((1 + 2 * t : ℝ) : ℂ) =
        Complex.Gammaℝ ((1 + 2 * t : ℝ) : ℂ) * riemannZeta ((1 + 2 * t : ℝ) : ℂ) by
          rw [riemannZeta_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)), mul_div_cancel₀ _ hG_b]] at hfe2
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def] at hfe2
    have harg_a : ((-(2 * t) : ℝ) : ℂ) / 2 = ((-t : ℝ) : ℂ) := by push_cast; ring
    have harg_b : ((1 + 2 * t : ℝ) : ℂ) / 2 = (((1 + t) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have hpi_a : (π : ℂ) ^ (-((-(2 * t) : ℝ) : ℂ) / 2) = (((π : ℝ) ^ t : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow Real.pi_pos.le]; congr 1; push_cast; ring
    have hpi_b : (π : ℂ) ^ (-((1 + 2 * t : ℝ) : ℂ) / 2) = (((π : ℝ) ^ (-(1 / 2 + t)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow Real.pi_pos.le]; congr 1; push_cast; ring
    rw [harg_a, harg_b, hpi_a, hpi_b, hGamma_neg, Complex.Gamma_ofReal] at hfe2
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hcancel1 : (π : ℝ) ^ (1 / 2 + t) * (π : ℝ) ^ (-(1 / 2 + t)) = 1 := by
      rw [← Real.rpow_add Real.pi_pos, add_neg_cancel, Real.rpow_zero]
    have hcancel2 : (π : ℝ) ^ (1 / 2 + t) * (π : ℝ) ^ t = (π : ℝ) ^ (1 / 2 + 2 * t) := by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
    have hC1 : (((π : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) * (((π : ℝ) ^ (-(1 / 2 + t)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hcancel1, Complex.ofReal_one]
    have hC2 : (((π : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) * (((π : ℝ) ^ t : ℝ) : ℂ) = (((π : ℝ) ^ (1 / 2 + 2 * t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hcancel2]
    have hmul : (t : ℂ) * (((π : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) *
        ((((π : ℝ) ^ (-(1 / 2 + t)) : ℝ) : ℂ) * (Real.Gamma ((1 + t) - 1 / 2) : ℂ) * riemannZeta ((1 + 2 * t : ℝ) : ℂ)) =
        (t : ℂ) * (((π : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) *
        ((((π : ℝ) ^ t : ℝ) : ℂ) * (-(Real.Gamma (1 - t) : ℂ) / (t : ℂ)) * riemannZeta ((-(2 * t) : ℝ) : ℂ)) :=
      congrArg (fun z => (t : ℂ) * (((π : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) * z) hfe2
    have hL : (t : ℂ) * (((π : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) *
        ((((π : ℝ) ^ (-(1 / 2 + t)) : ℝ) : ℂ) * (Real.Gamma ((1 + t) - 1 / 2) : ℂ) * riemannZeta ((1 + 2 * t : ℝ) : ℂ)) =
        (t : ℂ) * (Real.Gamma ((1 + t) - 1 / 2) : ℂ) * riemannZeta ((1 + 2 * t : ℝ) : ℂ) := by
      linear_combination (t : ℂ) * (Real.Gamma ((1 + t) - 1 / 2) : ℂ) * riemannZeta ((1 + 2 * t : ℝ) : ℂ) * hC1
    have hR : (t : ℂ) * (((π : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) *
        ((((π : ℝ) ^ t : ℝ) : ℂ) * (-(Real.Gamma (1 - t) : ℂ) / (t : ℂ)) * riemannZeta ((-(2 * t) : ℝ) : ℂ)) =
        -(((π : ℝ) ^ (1 / 2 + 2 * t) * Real.Gamma (1 - t) : ℝ) : ℂ) * riemannZeta ((-(2 * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← hC2]
      have ht_cancel : (t : ℂ) * (-(Real.Gamma (1 - t) : ℂ) / (t : ℂ)) = -(Real.Gamma (1 - t) : ℂ) :=
        mul_div_cancel₀ _ htC
      linear_combination (((π : ℝ) ^ (1 / 2 + t) : ℝ) : ℂ) * (((π : ℝ) ^ t : ℝ) : ℂ) * riemannZeta ((-(2 * t) : ℝ) : ℂ) * ht_cancel
    rw [← hL, ← hR]
    exact hmul
  rw [hGamma_neg, Complex.Gamma_ofReal, hZ_ep] at hLam_eq
  have hA_pos : 0 < Real.sqrt 3 / (2 * π) := by positivity
  have hG1m_ne : (Real.Gamma (1 - t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG1p_ne : (Real.Gamma (1 + t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hA_ne : (((Real.sqrt 3 / (2 * π)) ^ (-t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hA_ratio : (Real.sqrt 3 / (2 * π)) ^ (1 + t) / (Real.sqrt 3 / (2 * π)) ^ (-t) =
      (Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) := by
    rw [← Real.rpow_sub hA_pos]; congr 1; ring
  have hunit_pow : (Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) * (Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) *
      Real.sqrt π * (π : ℝ) ^ (1 / 2 + 2 * t) = 1 := by
    have h1 : (Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) = (2 / Real.sqrt 3) ^ (1 + 2 * t) := by
      rw [show (1 - 2 * (1 + t) : ℝ) = -(1 + 2 * t) by ring, Real.rpow_neg (by positivity),
        Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity),
        inv_div]
    have h2 : Real.sqrt π * (π : ℝ) ^ (1 / 2 + 2 * t) = (π : ℝ) ^ (1 + 2 * t) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
    rw [h1, mul_assoc ((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) * (2 / Real.sqrt 3) ^ (1 + 2 * t)), h2,
      ← Real.mul_rpow hA_pos.le (by positivity), ← Real.mul_rpow (by positivity) Real.pi_pos.le]
    have hbase : Real.sqrt 3 / (2 * π) * (2 / Real.sqrt 3) * π = 1 := by
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq3, Real.pi_ne_zero]
    rw [hbase, Real.one_rpow]
  have hZ_solve : Z_fn ((-t : ℝ) : ℂ) =
      -(((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) * ((Real.Gamma (1 + t) : ℂ) / (Real.Gamma (1 - t) : ℂ)) *
        ((t : ℂ) * ((2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t)))) +
          2 * (Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) * (Real.sqrt π * Real.Gamma ((1 + t) - 1 / 2) / Real.Gamma (1 + t)) *
            (∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * (1 + t))) +
          2 * ∑' n : ℕ, D_fn n (1 + t) : ℝ) : ℂ)) := by
    have hA_C : (((Real.sqrt 3 / (2 * π)) ^ (1 + t) : ℝ) : ℂ) / (((Real.sqrt 3 / (2 * π)) ^ (-t) : ℝ) : ℂ) =
        (((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, hA_ratio]
    have hmul := congrArg (fun z => -((t : ℂ) / ((((Real.sqrt 3 / (2 * π)) ^ (-t) : ℝ) : ℂ) * (Real.Gamma (1 - t) : ℂ))) * z) hLam_eq
    have hL : -((t : ℂ) / ((((Real.sqrt 3 / (2 * π)) ^ (-t) : ℝ) : ℂ) * (Real.Gamma (1 - t) : ℂ))) *
        ((((Real.sqrt 3 / (2 * π)) ^ (-t) : ℝ) : ℂ) * (-(Real.Gamma (1 - t) : ℂ) / (t : ℂ)) * Z_fn ((-t : ℝ) : ℂ)) =
        Z_fn ((-t : ℝ) : ℂ) := by
      field_simp [htC, hA_ne, hG1m_ne]
    rw [hL] at hmul
    rw [hmul, ← hA_C]
    field_simp [hA_ne, hG1m_ne]
  rw [hZ_solve]
  have hunit_C : (((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) *
      (((Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) * (Real.sqrt π : ℂ) *
      (((π : ℝ) ^ (1 / 2 + 2 * t) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hunit_pow, Complex.ofReal_one]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hmid_term : -(((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) *
      ((Real.Gamma (1 + t) : ℂ) / (Real.Gamma (1 - t) : ℂ)) *
      ((t : ℂ) * (2 * (((Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) *
        ((Real.sqrt π : ℂ) * (Real.Gamma (1 + t - 1 / 2) : ℂ) / (Real.Gamma (1 + t) : ℂ)) *
        ((∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ))) =
      2 * riemannZeta ((-(2 * t) : ℝ) : ℂ) := by
    have h1 : -(((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) *
        ((Real.Gamma (1 + t) : ℂ) / (Real.Gamma (1 - t) : ℂ)) *
        ((t : ℂ) * (2 * (((Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) *
          ((Real.sqrt π : ℂ) * (Real.Gamma (1 + t - 1 / 2) : ℂ) / (Real.Gamma (1 + t) : ℂ)) *
          ((∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ))) =
        -2 * ((((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) *
          (((Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) * (Real.sqrt π : ℂ)) / (Real.Gamma (1 - t) : ℂ) *
          ((t : ℂ) * (Real.Gamma (1 + t - 1 / 2) : ℂ) *
            ((∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ)) := by
      field_simp [hG1p_ne, hG1m_ne]
    rw [h1, hmid_fe]
    simp only [Complex.ofReal_mul]
    have h2 : -2 * ((((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) *
        (((Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) * (Real.sqrt π : ℂ)) / (Real.Gamma (1 - t) : ℂ) *
        (-((((π : ℝ) ^ (1 / 2 + 2 * t) : ℝ) : ℂ) * (Real.Gamma (1 - t) : ℂ)) * riemannZeta ((-(2 * t) : ℝ) : ℂ)) =
        2 * ((((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) *
          (((Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) * (Real.sqrt π : ℂ) *
          (((π : ℝ) ^ (1 / 2 + 2 * t) : ℝ) : ℂ)) * riemannZeta ((-(2 * t) : ℝ) : ℂ) := by
      field_simp [hG1m_ne]
    rw [h2, hunit_C, mul_one]
  have hgoal_split :
      -(((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) * ((Real.Gamma (1 + t) : ℂ) / (Real.Gamma (1 - t) : ℂ)) *
        ((t : ℂ) * (2 * ((∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t))) : ℝ) : ℂ) +
          2 * (((Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) *
            ((Real.sqrt π : ℂ) * (Real.Gamma (1 + t - 1 / 2) : ℂ) / (Real.Gamma (1 + t) : ℂ)) *
            ((∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) +
          2 * ((∑' n : ℕ, D_fn n (1 + t) : ℝ) : ℂ))) =
      (-(((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) * ((Real.Gamma (1 + t) : ℂ) / (Real.Gamma (1 - t) : ℂ)) *
        ((t : ℂ) * (2 * (((Real.sqrt 3 / 2) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ) *
          ((Real.sqrt π : ℂ) * (Real.Gamma (1 + t - 1 / 2) : ℂ) / (Real.Gamma (1 + t) : ℂ)) *
          ((∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * (1 + t)) : ℝ) : ℂ)))) -
      (t : ℂ) * (((Real.sqrt 3 / (2 * π)) ^ (1 + 2 * t) : ℝ) : ℂ) *
        ((Real.Gamma (1 + t) : ℂ) / (Real.Gamma (1 - t) : ℂ)) *
        (2 * ((∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t))) : ℝ) : ℂ) + 2 * ((∑' n : ℕ, D_fn n (1 + t) : ℝ) : ℂ)) := by
    ring
  rw [hgoal_split, hmid_term]

end OMA.KroneckerH2

theorem OMA.solution : OMA.R_Transcendental_transcendental_gamma_one_div_six_R3.H2 := by
  change OMA.KroneckerH2.Z_fn 0 = -1 ∧ HasDerivAt OMA.KroneckerH2.Z_fn
    ((-2 * Real.log (2 * Real.pi) - 4 * Real.log ‖ModularForm.eta UpperHalfPlane.ρ‖ : ℝ) : ℂ) 0
  have hZ_diff : DifferentiableAt ℂ OMA.KroneckerH2.Z_fn 0 := by
    unfold OMA.KroneckerH2.Z_fn
    have h1 : DifferentiableAt ℂ riemannZeta 0 := differentiableAt_riemannZeta (by norm_num)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (-s * (Real.log 3 : ℂ))) 0 :=
      ((differentiableAt_id.neg).mul_const _).cexp
    have h3 : DifferentiableAt ℂ (fun s : ℂ =>
        HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) s) 0 :=
      (HurwitzZeta.differentiableAt_hurwitzZeta _ (by norm_num)).sub
        (HurwitzZeta.differentiableAt_hurwitzZeta _ (by norm_num))
    exact ((h1.const_mul 6).mul h2).mul h3
  have hcoeff_tend : Filter.Tendsto (fun t : ℝ =>
      ((Real.sqrt 3 / (2 * Real.pi)) ^ (1 + 2 * t) * (Real.Gamma (1 + t) / Real.Gamma (1 - t)) *
        (2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t)))) + 2 * ∑' n : ℕ, OMA.KroneckerH2.D_fn n (1 + t))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Real.sqrt 3 / (2 * Real.pi)) * (Real.pi ^ 2 / 3 + 2 * ∑' n : ℕ, OMA.KroneckerH2.D_fn n 1))) := by
    have h1 : Filter.Tendsto (fun t : ℝ => (Real.sqrt 3 / (2 * Real.pi)) ^ (1 + 2 * t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3 / (2 * Real.pi))) := by
      have hc := (Continuous.rpow continuous_const (by fun_prop : Continuous fun t : ℝ => 1 + 2 * t)
        (fun _ => Or.inl (show Real.sqrt 3 / (2 * Real.pi) ≠ 0 by positivity))).tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun t : ℝ => Real.Gamma (1 + t) / Real.Gamma (1 - t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hG1 : DifferentiableAt ℝ Real.Gamma 1 :=
        Real.differentiableAt_Gamma fun m => by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hG1a : ContinuousAt Real.Gamma ((1 : ℝ) + 0) := by rw [add_zero]; exact hG1.continuousAt
      have hG1b : ContinuousAt Real.Gamma ((1 : ℝ) - 0) := by rw [sub_zero]; exact hG1.continuousAt
      have ha : ContinuousAt (fun t : ℝ => Real.Gamma (1 + t)) 0 :=
        hG1a.comp (by fun_prop : Continuous fun t : ℝ => (1 : ℝ) + t).continuousAt
      have hb : ContinuousAt (fun t : ℝ => Real.Gamma (1 - t)) 0 :=
        hG1b.comp (by fun_prop : Continuous fun t : ℝ => (1 : ℝ) - t).continuousAt
      have hc : ContinuousAt (fun t : ℝ => Real.Gamma (1 + t) / Real.Gamma (1 - t)) 0 :=
        ha.div hb (by simp [Real.Gamma_one])
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [Real.Gamma_one] using ht
    have h3 : Filter.Tendsto (fun t : ℝ => ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) := by
      have hz2 : ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 : ℝ)) = Real.pi ^ 2 / 6 := by
        have hC := riemannZeta_two
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)] at hC
        have hR : ((∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 : ℝ)) : ℝ) : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by
          rw [← hC, Complex.ofReal_tsum]
          refine tsum_congr fun m => ?_
          have hm1 : 0 < (m : ℝ) + 1 := by positivity
          rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_cpow hm1.le, Complex.ofReal_neg, Complex.ofReal_ofNat,
            Complex.cpow_neg, Complex.cpow_two, one_div]
        exact Complex.ofReal_injective (by
          rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]; exact hR)
      rw [← hz2]
      have hmaj : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-(2 : ℝ))) := by
        have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
        exact ((summable_nat_add_iff 1).mpr h).congr fun m => by push_cast; rw [Real.rpow_neg (by positivity)]
      refine tendsto_tsum_of_dominated_convergence hmaj (fun m => ?_) ?_
      · have hc := (Continuous.rpow continuous_const (by fun_prop : Continuous fun t : ℝ => -(2 * (1 + t)))
          (fun _ => Or.inl (show (m : ℝ) + 1 ≠ 0 by positivity))).tendsto 0
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht m
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (by linarith [Set.mem_Ioi.mp ht])
    have h4 : Filter.Tendsto (fun t : ℝ => ∑' n : ℕ, OMA.KroneckerH2.D_fn n (1 + t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' n : ℕ, OMA.KroneckerH2.D_fn n 1)) := by
      have hcomp : Filter.Tendsto (fun t : ℝ => 1 + t) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Ioi 1)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Filter.Tendsto (fun t : ℝ => (1 : ℝ) + t) (nhds (0 : ℝ)) (nhds (1 : ℝ)) := by
            simpa using (by fun_prop : Continuous fun t : ℝ => (1 : ℝ) + t).tendsto (0 : ℝ)
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp ht])
      exact OMA.KroneckerH2.tendsto_tsum_D_fn.comp hcomp
    have hall := (h1.mul h2).mul ((h3.const_mul 2).add (h4.const_mul 2))
    simpa [mul_one, show 2 * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 3 by ring] using hall
  have hZ0 : OMA.KroneckerH2.Z_fn 0 = -1 := by
    have hL : Filter.Tendsto (fun t : ℝ => OMA.KroneckerH2.Z_fn ((-t : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (OMA.KroneckerH2.Z_fn 0)) := by
      have hZc : ContinuousAt OMA.KroneckerH2.Z_fn (((-(0 : ℝ) : ℝ) : ℂ)) := by
        rw [neg_zero, Complex.ofReal_zero]; exact hZ_diff.continuousAt
      have hc : ContinuousAt (fun t : ℝ => ((-t : ℝ) : ℂ)) 0 := by fun_prop
      have h : ContinuousAt (fun t : ℝ => OMA.KroneckerH2.Z_fn ((-t : ℝ) : ℂ)) 0 :=
        ContinuousAt.comp (g := OMA.KroneckerH2.Z_fn) (f := fun t : ℝ => ((-t : ℝ) : ℂ)) hZc hc
      have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using ht
    have hR : Filter.Tendsto (fun t : ℝ =>
        2 * riemannZeta ((-(2 * t) : ℝ) : ℂ) -
          ((t * ((Real.sqrt 3 / (2 * Real.pi)) ^ (1 + 2 * t) * (Real.Gamma (1 + t) / Real.Gamma (1 - t)) *
            (2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t)))) + 2 * ∑' n : ℕ, OMA.KroneckerH2.D_fn n (1 + t))) : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 : ℂ)) := by
      have hz0 : Filter.Tendsto (fun t : ℝ => 2 * riemannZeta ((-(2 * t) : ℝ) : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 : ℂ)) := by
        have hzd : ContinuousAt riemannZeta (((-(2 * (0 : ℝ)) : ℝ) : ℂ)) := by
          rw [mul_zero, neg_zero, Complex.ofReal_zero]
          exact (differentiableAt_riemannZeta (s := (0 : ℂ)) (by norm_num)).continuousAt
        have hc : ContinuousAt (fun t : ℝ => ((-(2 * t) : ℝ) : ℂ)) 0 := by fun_prop
        have h : ContinuousAt (fun t : ℝ => riemannZeta ((-(2 * t) : ℝ) : ℂ)) 0 :=
          ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => ((-(2 * t) : ℝ) : ℂ)) hzd hc
        have ht := (h.tendsto.const_mul (2 : ℂ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simp only [mul_zero, neg_zero, Complex.ofReal_zero, riemannZeta_zero] at ht
        convert ht using 2
        norm_num
      have hzero : Filter.Tendsto (fun t : ℝ =>
          ((t * ((Real.sqrt 3 / (2 * Real.pi)) ^ (1 + 2 * t) * (Real.Gamma (1 + t) / Real.Gamma (1 - t)) *
            (2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t)))) + 2 * ∑' n : ℕ, OMA.KroneckerH2.D_fn n (1 + t))) : ℝ) : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℂ)) := by
        have ht0 : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          Filter.tendsto_id.mono_left nhdsWithin_le_nhds
        have hprod := (Complex.continuous_ofReal.tendsto 0).comp (by simpa using ht0.mul hcoeff_tend)
        exact hprod
      simpa using hz0.sub hzero
    have hev : (fun t : ℝ => OMA.KroneckerH2.Z_fn ((-t : ℝ) : ℂ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun t : ℝ => 2 * riemannZeta ((-(2 * t) : ℝ) : ℂ) -
          ((t * ((Real.sqrt 3 / (2 * Real.pi)) ^ (1 + 2 * t) * (Real.Gamma (1 + t) / Real.Gamma (1 - t)) *
            (2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t)))) + 2 * ∑' n : ℕ, OMA.KroneckerH2.D_fn n (1 + t))) : ℝ) : ℂ)) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      rw [OMA.KroneckerH2.Z_fn_functional_eq ht.1 ht.2]
      congr 2; ring
    exact tendsto_nhds_unique (hL.congr' hev) hR
  refine ⟨hZ0, ?_⟩
  have hderiv_val : deriv OMA.KroneckerH2.Z_fn 0 =
      ((-2 * Real.log (2 * Real.pi) - 4 * Real.log ‖ModularForm.eta UpperHalfPlane.ρ‖ : ℝ) : ℂ) := by
    have hL : Filter.Tendsto (fun t : ℝ => (OMA.KroneckerH2.Z_fn ((-t : ℝ) : ℂ) - OMA.KroneckerH2.Z_fn 0) / ((-t : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv OMA.KroneckerH2.Z_fn 0)) := by
      have hd := hasDerivAt_iff_tendsto_slope.mp hZ_diff.hasDerivAt
      have hcomp : Filter.Tendsto (fun t : ℝ => ((-t : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (by fun_prop : Continuous fun t : ℝ => ((-t : ℝ) : ℂ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp ht))))
      refine (hd.comp hcomp).congr fun t => ?_
      dsimp only [Function.comp_apply]
      rw [slope_def_field, sub_zero]
    have hR : Filter.Tendsto (fun t : ℝ =>
        4 * ((riemannZeta ((-(2 * t) : ℝ) : ℂ) - riemannZeta 0) / ((-(2 * t) : ℝ) : ℂ)) +
          (((Real.sqrt 3 / (2 * Real.pi)) ^ (1 + 2 * t) * (Real.Gamma (1 + t) / Real.Gamma (1 - t)) *
            (2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t)))) + 2 * ∑' n : ℕ, OMA.KroneckerH2.D_fn n (1 + t)) : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (4 * deriv riemannZeta 0 +
          (((Real.sqrt 3 / (2 * Real.pi)) * (Real.pi ^ 2 / 3 + 2 * ∑' n : ℕ, OMA.KroneckerH2.D_fn n 1) : ℝ) : ℂ))) := by
      have hz_sl : Filter.Tendsto (fun t : ℝ => (riemannZeta ((-(2 * t) : ℝ) : ℂ) - riemannZeta 0) / ((-(2 * t) : ℝ) : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv riemannZeta 0)) := by
        have hd := hasDerivAt_iff_tendsto_slope.mp (differentiableAt_riemannZeta (s := (0 : ℂ)) (by norm_num)).hasDerivAt
        have hcomp : Filter.Tendsto (fun t : ℝ => ((-(2 * t) : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa using (by fun_prop : Continuous fun t : ℝ => ((-(2 * t) : ℝ) : ℂ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp ht]))
        refine (hd.comp hcomp).congr fun t => ?_
        dsimp only [Function.comp_apply]
        rw [slope_def_field, sub_zero]
      exact (hz_sl.const_mul 4).add ((Complex.continuous_ofReal.tendsto _).comp hcoeff_tend)
    have hev : (fun t : ℝ => (OMA.KroneckerH2.Z_fn ((-t : ℝ) : ℂ) - OMA.KroneckerH2.Z_fn 0) / ((-t : ℝ) : ℂ))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun t : ℝ => 4 * ((riemannZeta ((-(2 * t) : ℝ) : ℂ) - riemannZeta 0) / ((-(2 * t) : ℝ) : ℂ)) +
          (((Real.sqrt 3 / (2 * Real.pi)) ^ (1 + 2 * t) * (Real.Gamma (1 + t) / Real.Gamma (1 - t)) *
            (2 * (∑' m : ℕ, ((m : ℝ) + 1) ^ (-(2 * (1 + t)))) + 2 * ∑' n : ℕ, OMA.KroneckerH2.D_fn n (1 + t)) : ℝ) : ℂ)) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      rw [OMA.KroneckerH2.Z_fn_functional_eq ht.1 ht.2, hZ0, riemannZeta_zero]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      push_cast
      field_simp [htC]
      ring
    have heq := tendsto_nhds_unique (hL.congr' hev) hR
    rw [heq, OMA.KroneckerH2.deriv_riemannZeta_zero_eq, OMA.KroneckerH2.eta_rho_constant_identity]
    push_cast; ring
  rw [← hderiv_val]
  exact hZ_diff.hasDerivAt

