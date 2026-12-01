import OMAStatements.S_mo_339353
import Mathlib

namespace OMA.MO339353

open LaurentPolynomial OMA.S_mo_339353

/-- The counterexample matrix. -/
noncomputable def A0 : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![T 1 - 1, -2; 5, T 1 - 3]

lemma baseChange_T (m : ℕ) (k : ℤ) : baseChange m (T k) = T k := by
  unfold baseChange T
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

lemma A0_map (m : ℕ) : A0.map (baseChange m) = !![T 1 - 1, -2; 5, T 1 - 3] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [A0, baseChange_T, map_ofNat]

/-- The left transformation matrix. -/
def Pm {R : Type} [CommRing R] (w ι s y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![s * (w - 1) - 5 * y, 2 * s + y + y * w; -(s * ι), -(y * ι)]

/-- The right transformation matrix. -/
def Qm {R : Type} [CommRing R] (w ι s y u v : R) : Matrix (Fin 2) (Fin 2) R :=
  !![u - y * ((u * s + 5 * u * y - 2 * v * s - v * y + w) * ι), -y;
     v + s * ((u * s + 5 * u * y - 2 * v * s - v * y + w) * ι), s]

/-- The matrix `A0` written in terms of `w = t - 2`. -/
def Am {R : Type} [CommRing R] (w : R) : Matrix (Fin 2) (Fin 2) R :=
  !![w + 1, -2; 5, w - 1]

/-- Generic identities behind the diagonalisation. -/
lemma diag_identities {R : Type} [CommRing R] (w ι s y u v : R)
    (hι : ι * (2 * s ^ 2 + 2 * s * y + 5 * y ^ 2) = 1) (huv : u * s + v * y = 1) :
    (Pm w ι s y).det = 1 ∧ (Qm w ι s y u v).det = 1 ∧
      (Pm w ι s y * Am w * Qm w ι s y u v) 0 1 = 0 ∧
      (Pm w ι s y * Am w * Qm w ι s y u v) 1 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Pm, Matrix.det_fin_two_of]
    linear_combination hι
  · simp only [Qm, Matrix.det_fin_two_of]
    linear_combination huv
  · simp only [Pm, Qm, Am, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    ring
  · simp only [Pm, Qm, Am, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    linear_combination (ι * (u * s + 5 * u * y - 2 * v * s - v * y + w)) * hι - (ι * w) * huv

/-- A prime `p ≡ 5 (mod 12)` is represented by the form `2 s² + 2 s y + 5 y²`. -/
lemma repr_prime (p : ℕ) (hp : p.Prime) (h12 : p % 12 = 5) :
    ∃ s y : ℤ, (p : ℤ) = 2 * s ^ 2 + 2 * s * y + 5 * y ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have key : ∀ x z : ZMod 3, x ^ 2 + z ^ 2 = 2 → x = z ∨ x = -z := by decide
  have hp3 : ((p : ℕ) : ZMod 3) = 2 := by
    have : p = 3 * (p / 3) + 2 := by omega
    rw [this]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3]
    ring
  have hz : ((a : ℤ) : ZMod 3) ^ 2 + ((b : ℤ) : ZMod 3) ^ 2 = 2 := by
    rw [← hp3, ← hab]
    push_cast
    ring
  have hpab : (p : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    rw [← hab]
    push_cast
    ring
  rcases key _ _ hz with h | h
  · have h3 : (3 : ℤ) ∣ (a : ℤ) - b := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub (b : ℤ) (a : ℤ) 3).mp h.symm
      simpa using this
    obtain ⟨y, hy⟩ := h3
    refine ⟨b + y, y, ?_⟩
    have ha : (a : ℤ) = b + 3 * y := by linarith
    rw [hpab, ha]
    ring
  · have h3 : (3 : ℤ) ∣ (a : ℤ) + b := by
      have h' : ((a : ℤ) : ZMod 3) = ((-(b : ℤ) : ℤ) : ZMod 3) := by
        rw [h]
        push_cast
        ring
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub (-(b : ℤ)) (a : ℤ) 3).mp h'.symm
      simpa using this
    obtain ⟨y, hy⟩ := h3
    refine ⟨-b + y, y, ?_⟩
    have ha : (a : ℤ) = -b + 3 * y := by linarith
    rw [hpab, ha]
    ring

lemma coprime_repr (p : ℕ) (hp : p.Prime) (s y : ℤ)
    (h : (p : ℤ) = 2 * s ^ 2 + 2 * s * y + 5 * y ^ 2) : ∃ u v : ℤ, u * s + v * y = 1 := by
  have hg : Int.gcd s y = 1 := by
    obtain ⟨s', hs'⟩ := Int.gcd_dvd_left s y
    obtain ⟨y', hy'⟩ := Int.gcd_dvd_right s y
    have h1 : ((Int.gcd s y : ℤ)) ^ 2 ∣ (p : ℤ) := by
      refine ⟨2 * s' ^ 2 + 2 * s' * y' + 5 * y' ^ 2, ?_⟩
      calc (p : ℤ) = 2 * s ^ 2 + 2 * s * y + 5 * y ^ 2 := h
        _ = 2 * ((Int.gcd s y : ℤ) * s') ^ 2 + 2 * ((Int.gcd s y : ℤ) * s') *
            ((Int.gcd s y : ℤ) * y') + 5 * ((Int.gcd s y : ℤ) * y') ^ 2 := by
          rw [← hs', ← hy']
        _ = _ := by ring
    have h2 : (Int.gcd s y) ^ 2 ∣ p := by exact_mod_cast h1
    have h3 : Int.gcd s y ∣ p := Dvd.dvd.trans (dvd_pow_self _ two_ne_zero) h2
    rcases (Nat.dvd_prime hp).mp h3 with h4 | h4
    · exact h4
    · rw [h4] at h2
      have h5 : p * p ∣ p * 1 := by simpa [pow_two] using h2
      have h6 := Nat.dvd_of_mul_dvd_mul_left hp.pos h5
      exact absurd (Nat.dvd_one.mp h6) hp.one_lt.ne'
  exact Int.isCoprime_iff_gcd_eq_one.mpr hg

lemma exists_GL {R : Type} [CommRing R] (P Q A : Matrix (Fin 2) (Fin 2) R) (hP : P.det = 1)
    (hQ : Q.det = 1) (h01 : (P * A * Q) 0 1 = 0) (h10 : (P * A * Q) 1 0 = 0) :
    ∃ PG QG : GL (Fin 2) R,
      ((PG : Matrix (Fin 2) (Fin 2) R) * A * (QG : Matrix (Fin 2) (Fin 2) R)).IsDiag := by
  refine ⟨Matrix.GeneralLinearGroup.mk'' P (by rw [hP]; exact isUnit_one),
    Matrix.GeneralLinearGroup.mk'' Q (by rw [hQ]; exact isUnit_one), ?_⟩
  show (P * A * Q).IsDiag
  intro i j hij
  have h4 : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
  rcases h4 i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact h10

lemma A0_map_Am (m : ℕ) : A0.map (baseChange m) = Am (T 1 - 2) := by
  have e1 : (T 1 - 1 : (Localization.Away (m : ℤ))[T;T⁻¹]) = T 1 - 2 + 1 := by ring
  have e2 : (T 1 - 3 : (Localization.Away (m : ℤ))[T;T⁻¹]) = T 1 - 2 - 1 := by ring
  rw [A0_map, e1, e2]
  rfl

lemma iota_spec (p : ℕ) (s y : ℤ) (hsy : (p : ℤ) = 2 * s ^ 2 + 2 * s * y + 5 * y ^ 2) :
    (C (IsLocalization.Away.invSelf (p : ℤ)) : (Localization.Away (p : ℤ))[T;T⁻¹]) *
      (2 * (s : (Localization.Away (p : ℤ))[T;T⁻¹]) ^ 2 + 2 * s * y + 5 * y ^ 2) = 1 := by
  have h1 : (2 * (s : (Localization.Away (p : ℤ))[T;T⁻¹]) ^ 2 + 2 * s * y + 5 * y ^ 2) =
      ((p : ℤ) : (Localization.Away (p : ℤ))[T;T⁻¹]) := by
    have := congrArg (Int.cast : ℤ → (Localization.Away (p : ℤ))[T;T⁻¹]) hsy
    rw [this]
    push_cast
    ring
  have h2 : ((p : ℤ) : (Localization.Away (p : ℤ))[T;T⁻¹]) =
      C (algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ)) := by
    rw [eq_intCast (algebraMap ℤ (Localization.Away (p : ℤ))), map_intCast]
  rw [h1, h2, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]

/-- Every prime `p ≡ 5 (mod 12)` lies in `S(A0)`. -/
lemma mem_S_of_prime (p : ℕ) (hp : p.Prime) (h12 : p % 12 = 5) : p ∈ S A0 := by
  obtain ⟨s, y, hsy⟩ := repr_prime p hp h12
  obtain ⟨u, v, huv⟩ := coprime_repr p hp s y hsy
  refine ⟨hp.pos, ?_⟩
  have hι := iota_spec p s y hsy
  have huv' : (u : (Localization.Away (p : ℤ))[T;T⁻¹]) * s + v * y = 1 := by
    have := congrArg (Int.cast : ℤ → (Localization.Away (p : ℤ))[T;T⁻¹]) huv
    rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, this, Int.cast_one]
  obtain ⟨hP, hQ, h01, h10⟩ := diag_identities (R := (Localization.Away (p : ℤ))[T;T⁻¹])
    (T 1 - 2) (C (IsLocalization.Away.invSelf (p : ℤ))) (s : (Localization.Away (p : ℤ))[T;T⁻¹])
    (y : (Localization.Away (p : ℤ))[T;T⁻¹]) (u : (Localization.Away (p : ℤ))[T;T⁻¹])
    (v : (Localization.Away (p : ℤ))[T;T⁻¹]) hι huv'
  rw [A0_map_Am]
  exact exists_GL _ _ _ hP hQ h01 h10

/-! ### `1 ∉ S(A0)` -/

/-- The ring `ℤ[3i]`. -/
abbrev Zw : Type := Zsqrtd (-9)

/-- The element `2 + 3i`, the image of `t`. -/
def t0 : Zw := ⟨2, 1⟩

lemma zw_noZeroDivisors : NoZeroDivisors Zw :=
  ⟨fun {a b} h => by
    have h1 : a.norm * b.norm = 0 := by
      rw [← Zsqrtd.norm_mul, h]
      rfl
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left
      exact (Zsqrtd.norm_eq_zero_iff (by norm_num) a).mp h2
    · right
      exact (Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp h2⟩

/-- The parity character `a + 3bi ↦ a + b mod 2`. -/
noncomputable def chi : Zw →+* ZMod 2 := Zsqrtd.lift ⟨1, by decide⟩

lemma chi_apply (z : Zw) : chi z = (z.re : ZMod 2) + (z.im : ZMod 2) := by
  simp [chi]

lemma norm_mod2 (z : Zw) : ((z.norm : ℤ) : ZMod 2) = chi z := by
  rw [chi_apply, Zsqrtd.norm_def]
  push_cast
  have key : ∀ a b : ZMod 2, a * a - (-9) * b * b = a + b := by decide
  exact key _ _

lemma norm_mod3 (z : Zw) : ((z.norm : ℤ) : ZMod 3) = (z.re : ZMod 3) * (z.re : ZMod 3) := by
  rw [Zsqrtd.norm_def]
  push_cast
  have key : ∀ a b : ZMod 3, a * a - (-9) * b * b = a * a := by decide
  exact key _ _

lemma norm_pow (z : Zw) (k : ℕ) : (z ^ k).norm = z.norm ^ k :=
  map_pow (Zsqrtd.normMonoidHom (d := -9)) z k

lemma core (γ ρ1 ρ2 σ1 σ2 : Zw) (k : ℕ) (h1 : γ * ρ1 = t0 ^ k * (t0 - 1))
    (h2 : γ * ρ2 = t0 ^ k * (-2)) (h3 : ρ1 * σ1 + ρ2 * σ2 = t0 ^ k) : False := by
  have ct : chi t0 = 1 := by
    rw [chi_apply]
    decide
  have c1 : chi γ * chi ρ1 = 0 := by
    have := congrArg chi h1
    rw [map_mul, map_mul, map_pow, map_sub, map_one, ct] at this
    rw [this]
    simp
  have c2 : chi γ * chi ρ2 = 0 := by
    have := congrArg chi h2
    rw [map_mul, map_mul, map_pow, map_neg, map_ofNat, ct] at this
    rw [this]
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20]
    simp
  have c3 : chi ρ1 * chi σ1 + chi ρ2 * chi σ2 = 1 := by
    have := congrArg chi h3
    rw [map_add, map_mul, map_mul, map_pow, ct, one_pow] at this
    exact this
  have cγ : chi γ = 0 := by
    linear_combination (chi γ) * c3 * (-1) + chi σ1 * c1 + chi σ2 * c2
  -- norms
  have nt : t0.norm = 13 := by decide
  have nt1 : (t0 - 1).norm = 10 := by decide
  have n2 : (-2 : Zw).norm = 4 := by decide
  have N1 : γ.norm * ρ1.norm = 13 ^ k * 10 := by
    rw [← Zsqrtd.norm_mul, h1, Zsqrtd.norm_mul, norm_pow, nt, nt1]
  have N2 : γ.norm * ρ2.norm = 13 ^ k * 4 := by
    rw [← Zsqrtd.norm_mul, h2, Zsqrtd.norm_mul, norm_pow, nt, n2]
  have hdvd : γ.norm ∣ 2 * 13 ^ k := ⟨ρ1.norm - 2 * ρ2.norm, by linarith⟩
  have heven : (2 : ℤ) ∣ γ.norm := by
    have : ((γ.norm : ℤ) : ZMod 2) = 0 := by rw [norm_mod2, cγ]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  obtain ⟨n', hn'⟩ := heven
  have hnn : 0 ≤ γ.norm := Zsqrtd.norm_nonneg (by norm_num) γ
  have hn'0 : 0 ≤ n' := by linarith
  have hdvd' : n' ∣ 13 ^ k := by
    rw [hn'] at hdvd
    exact (mul_dvd_mul_iff_left (two_ne_zero)).mp hdvd
  have hnat : n'.natAbs ∣ 13 ^ k := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd'
    simpa [Int.natAbs_pow] using this
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hnat
  have hn'eq : n' = 13 ^ i := by
    have : (n'.natAbs : ℤ) = n' := Int.natAbs_of_nonneg hn'0
    rw [← this, hi]
    push_cast
    rfl
  have h3a : ((γ.norm : ℤ) : ZMod 3) = 2 := by
    rw [hn', hn'eq]
    push_cast
    have h13 : (13 : ZMod 3) = 1 := by decide
    rw [h13, one_pow, mul_one]
  rw [norm_mod3] at h3a
  have key3 : ∀ x : ZMod 3, x * x ≠ 2 := by decide
  exact key3 _ h3a

lemma t0_ne_zero : t0 ≠ 0 := by decide

lemma no_factor (γ r1 r2 σ1 σ2 : Localization.Away t0)
    (h1 : γ * r1 = algebraMap Zw (Localization.Away t0) (t0 - 1))
    (h2 : γ * r2 = algebraMap Zw (Localization.Away t0) (-2))
    (h3 : r1 * σ1 + r2 * σ2 = 1) : False := by
  classical
  have := zw_noZeroDivisors
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (Submonoid.powers t0)
    ({γ, r1, r2, σ1, σ2} : Finset (Localization.Away t0))
  obtain ⟨k, hk⟩ := b.2
  have hk' : (b : Zw) = t0 ^ k := hk.symm
  obtain ⟨γ0, hγ⟩ := hb γ (by simp)
  obtain ⟨ρ1, hρ1⟩ := hb r1 (by simp)
  obtain ⟨ρ2, hρ2⟩ := hb r2 (by simp)
  obtain ⟨s1, hs1⟩ := hb σ1 (by simp)
  obtain ⟨s2, hs2⟩ := hb σ2 (by simp)
  rw [Algebra.smul_def, hk'] at hγ hρ1 hρ2 hs1 hs2
  have inj : Function.Injective (algebraMap Zw (Localization.Away t0)) :=
    IsLocalization.injective (Localization.Away t0) (M := Submonoid.powers t0)
      (powers_le_nonZeroDivisors_of_noZeroDivisors t0_ne_zero)
  refine core γ0 ρ1 ρ2 s1 s2 (k + k) (inj ?_) (inj ?_) (inj ?_)
  · rw [map_mul, hγ, hρ1, map_mul, pow_add, map_mul]
    linear_combination (algebraMap Zw (Localization.Away t0) (t0 ^ k)) ^ 2 * h1
  · rw [map_mul, hγ, hρ2, map_mul, pow_add, map_mul]
    linear_combination (algebraMap Zw (Localization.Away t0) (t0 ^ k)) ^ 2 * h2
  · rw [map_add, map_mul, map_mul, hρ1, hρ2, hs1, hs2, pow_add, map_mul]
    linear_combination (algebraMap Zw (Localization.Away t0) (t0 ^ k)) ^ 2 * h3

lemma rank_one_factor {C : Type} [CommRing C] [IsDomain C]
    (Pi Dm Qi Qm Pm' A : Matrix (Fin 2) (Fin 2) C) (hA : A = Pi * Dm * Qi)
    (hd01 : Dm 0 1 = 0) (hd10 : Dm 1 0 = 0) (hQ : Qi * Qm = 1) (hP : Pi * Pm' = 1)
    (hdet : A.det = 0) :
    ∃ γ r1 r2 σ1 σ2 : C, γ * r1 = A 0 0 ∧ γ * r2 = A 0 1 ∧ r1 * σ1 + r2 * σ2 = 1 := by
  have hPd : Pi.det * Pm'.det = 1 := by rw [← Matrix.det_mul, hP, Matrix.det_one]
  have hQd : Qi.det * Qm.det = 1 := by rw [← Matrix.det_mul, hQ, Matrix.det_one]
  have hDd : Dm.det = 0 := by
    have h0 : Pi.det * Dm.det * Qi.det = 0 := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, ← hA, hdet]
    linear_combination (Pm'.det * Qm.det) * h0 - (Dm.det * Qi.det * Qm.det) * hPd - Dm.det * hQd
  rw [Matrix.det_fin_two, hd01, zero_mul, sub_zero] at hDd
  have e00 : A 0 0 = (Pi 0 0 * Dm 0 0 + Pi 0 1 * Dm 1 0) * Qi 0 0 +
      (Pi 0 0 * Dm 0 1 + Pi 0 1 * Dm 1 1) * Qi 1 0 := by
    rw [hA]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : A 0 1 = (Pi 0 0 * Dm 0 0 + Pi 0 1 * Dm 1 0) * Qi 0 1 +
      (Pi 0 0 * Dm 0 1 + Pi 0 1 * Dm 1 1) * Qi 1 1 := by
    rw [hA]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have q00 : Qi 0 0 * Qm 0 0 + Qi 0 1 * Qm 1 0 = 1 := by
    have := congrFun (congrFun hQ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have q11 : Qi 1 0 * Qm 0 1 + Qi 1 1 * Qm 1 1 = 1 := by
    have := congrFun (congrFun hQ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  rw [hd01, hd10] at e00 e01
  rcases mul_eq_zero.mp hDd with h | h
  · rw [h] at e00 e01
    refine ⟨Pi 0 1 * Dm 1 1, Qi 1 0, Qi 1 1, Qm 0 1, Qm 1 1, ?_, ?_, q11⟩
    · rw [e00]; ring
    · rw [e01]; ring
  · rw [h] at e00 e01
    refine ⟨Pi 0 0 * Dm 0 0, Qi 0 0, Qi 0 1, Qm 0 0, Qm 1 0, ?_, ?_, q00⟩
    · rw [e00]; ring
    · rw [e01]; ring

lemma t0_rel : t0 * t0 - 4 * t0 + 13 = 0 := by decide

lemma one_notMem : (1 : ℕ) ∉ S A0 := by
  rintro ⟨-, P, Q, hD⟩
  have := zw_noZeroDivisors
  have : IsDomain Zw := NoZeroDivisors.to_isDomain _
  have : IsDomain (Localization.Away t0) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors t0_ne_zero)
  let φ1 : Localization.Away ((1 : ℕ) : ℤ) →+* Localization.Away t0 :=
    IsLocalization.Away.lift ((1 : ℕ) : ℤ) (g := Int.castRingHom (Localization.Away t0))
      (by simp)
  let tu : (Localization.Away t0)ˣ :=
    (IsLocalization.map_units (Localization.Away t0)
      (⟨t0, Submonoid.mem_powers t0⟩ : Submonoid.powers t0)).unit
  have htu : (tu : Localization.Away t0) = algebraMap Zw (Localization.Away t0) t0 := rfl
  let ψ : (Localization.Away ((1 : ℕ) : ℤ))[T;T⁻¹] →+* Localization.Away t0 :=
    LaurentPolynomial.eval₂ φ1 tu
  have hψT : ψ (T 1) = algebraMap Zw (Localization.Away t0) t0 := by
    simp only [ψ, LaurentPolynomial.eval₂_T, zpow_one, htu]
  rw [A0_map] at hD
  have hrel : (algebraMap Zw (Localization.Away t0) t0) * (algebraMap Zw (Localization.Away t0) t0)
      - 4 * (algebraMap Zw (Localization.Away t0) t0) + 13 = 0 := by
    have := congrArg (algebraMap Zw (Localization.Away t0)) t0_rel
    simpa [map_sub, map_add, map_mul, map_ofNat] using this
  have hA1 : ψ.mapMatrix (!![T 1 - 1, -2; 5, T 1 - 3] :
      Matrix (Fin 2) (Fin 2) ((Localization.Away ((1 : ℕ) : ℤ))[T;T⁻¹])) =
      !![algebraMap Zw (Localization.Away t0) t0 - 1, -2; 5,
        algebraMap Zw (Localization.Away t0) t0 - 3] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hψT, map_ofNat]
  obtain ⟨γ, r1, r2, σ1, σ2, e1, e2, e3⟩ := rank_one_factor
    (ψ.mapMatrix ((P⁻¹ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _))
    (ψ.mapMatrix ((P : Matrix (Fin 2) (Fin 2) _) * !![T 1 - 1, -2; 5, T 1 - 3] *
      (Q : Matrix (Fin 2) (Fin 2) _)))
    (ψ.mapMatrix ((Q⁻¹ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _))
    (ψ.mapMatrix (Q : Matrix (Fin 2) (Fin 2) _))
    (ψ.mapMatrix (P : Matrix (Fin 2) (Fin 2) _))
    (!![algebraMap Zw (Localization.Away t0) t0 - 1, -2; 5,
        algebraMap Zw (Localization.Away t0) t0 - 3])
    (by
      rw [← hA1, ← map_mul, ← map_mul]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.mul_one])
    (by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hD (by decide : (0 : Fin 2) ≠ 1), map_zero])
    (by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hD (by decide : (1 : Fin 2) ≠ 0), map_zero])
    (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
    (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
    (by
      rw [Matrix.det_fin_two_of]
      linear_combination hrel)
  refine no_factor γ r1 r2 σ1 σ2 ?_ ?_ e3
  · rw [e1]
    simp
  · rw [e2, map_neg, map_ofNat]
    simp

end OMA.MO339353

open OMA.S_mo_339353 OMA.MO339353 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339353.main) := by
  intro h
  have hfin := h 2 A0
  have hu : IsUnit (5 : ZMod 12) := ⟨⟨5, 5, by decide, by decide⟩, rfl⟩
  have hinf := Nat.infinite_setOfPred_prime_and_eq_mod (q := 12) (a := 5) hu
  refine hinf (hfin.subset ?_)
  rintro p ⟨hp, hp5⟩
  have h12 : p % 12 = 5 := by
    have := (ZMod.natCast_eq_natCast_iff' p 5 12).mp (by simpa using hp5)
    simpa using this
  refine ⟨mem_S_of_prime p hp h12, ?_⟩
  rintro ⟨d, hdS, hdp, hne⟩
  rcases (Nat.dvd_prime hp).mp hdp with rfl | rfl
  · exact one_notMem hdS
  · exact hne rfl
