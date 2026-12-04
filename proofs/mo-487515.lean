import OMAStatements.S_mo_487515
import Mathlib

namespace OMA.X_mo_487515
open OMA.S_mo_487515 MvPolynomial

abbrev A := MvPolynomial (Fin 2) ℚ
abbrev K := FractionRing A

noncomputable def Xk : K := algebraMap A K (X 0)
noncomputable def Yk : K := algebraMap A K (X 1)

noncomputable def pD : A := X 0 ^ 2 + X 0 * X 1 - X 0 - X 1 ^ 2 - X 1 - X 1
noncomputable def pN1 : A := (X 0 + X 1) * (X 0 - X 1 - 1)
noncomputable def pN2 : A := X 1 * (X 1 + 1)
noncomputable def pE : A := X 0 ^ 2 - X 0 * X 1 - X 0 - X 0 - X 1 ^ 2 + 1

noncomputable def U : K := algebraMap A K pN1 / algebraMap A K pD
noncomputable def V : K := algebraMap A K pN2 / algebraMap A K pD

lemma iota2 : algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) 2 = 2 :=
  map_ofNat _ 2

lemma nzK (p : A) (pt : Fin 2 → ℚ) (h : eval pt p ≠ 0) : algebraMap A K p ≠ 0 := by
  intro h0
  apply h
  have : p = 0 := IsFractionRing.injective A K (by rw [h0, map_zero])
  rw [this, map_zero]

lemma hDA : algebraMap A K pD ≠ 0 := nzK pD ![0, -1] (by norm_num [pD])

lemma homog (p : A) : ∃ (q : A) (n : ℕ),
    aeval ![U, V] p = algebraMap A K q / algebraMap A K pD ^ n ∧
    ∀ a : Fin 2 → ℚ, eval a pD ≠ 0 → eval a q = eval a pD ^ n *
      eval ![eval a pN1 / eval a pD, eval a pN2 / eval a pD] p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c, 0, ?_, ?_⟩
    · rw [aeval_C, pow_zero, div_one, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply]
    · intro a _; simp
  | add p q hp hq =>
    obtain ⟨q1, n1, h1, e1⟩ := hp
    obtain ⟨q2, n2, h2, e2⟩ := hq
    refine ⟨q1 * pD ^ n2 + q2 * pD ^ n1, n1 + n2, ?_, ?_⟩
    · have := hDA
      rw [map_add, h1, h2]
      simp only [map_add, map_mul, map_pow]
      field_simp
      ring
    · intro a ha
      simp only [eval_add, eval_mul, eval_pow]
      rw [e1 a ha, e2 a ha]
      ring
  | mul_X p i hp =>
    obtain ⟨q1, n1, h1, e1⟩ := hp
    refine ⟨q1 * ![pN1, pN2] i, n1 + 1, ?_, ?_⟩
    · have := hDA
      have hv : ∀ j : Fin 2, (aeval ![U, V] : A →ₐ[ℚ] K) (X j) =
          algebraMap A K (![pN1, pN2] j) / algebraMap A K pD := by
        intro j; fin_cases j <;> simp [U, V]
      rw [map_mul, h1, hv i, map_mul]
      field_simp
      ring
    · intro a ha
      have he : ∀ j : Fin 2, eval ![eval a pN1 / eval a pD, eval a pN2 / eval a pD] (X j) =
          eval a (![pN1, pN2] j) / eval a pD := by
        intro j; fin_cases j <;> simp
      simp only [eval_mul]
      rw [he i, e1 a ha]
      field_simp
      ring

noncomputable def pH : A := pE * (X 0 - 1) * (X 1 + 1) * (X 0 - X 1 - 1)

lemma pt_inv (c : Fin 2 → ℚ) (hc : eval c pH ≠ 0) : ∃ a : Fin 2 → ℚ, eval a pD ≠ 0 ∧
    ![eval a pN1 / eval a pD, eval a pN2 / eval a pD] = c := by
  simp only [pH, pE, eval_mul, eval_sub, eval_add, eval_pow, eval_X, map_one] at hc
  have hc1 := mul_ne_zero_iff.1 hc
  have hc2 := mul_ne_zero_iff.1 hc1.1
  have hc3 := mul_ne_zero_iff.1 hc2.1
  have hE : c 0 ^ 2 - c 0 * c 1 - 2 * c 0 - c 1 ^ 2 + 1 ≠ 0 := by
    convert hc3.1 using 1; ring
  have h1 : c 0 - 1 ≠ 0 := hc3.2
  have h2 : c 1 + 1 ≠ 0 := hc2.2
  have h3 : c 0 - c 1 - 1 ≠ 0 := hc1.2
  set e := c 0 ^ 2 - c 0 * c 1 - 2 * c 0 - c 1 ^ 2 + 1 with he
  let a : Fin 2 → ℚ := ![(c 0 + c 1) * (c 0 - c 1 - 1) / e, -((c 0 - 1) * (c 0 - c 1 - 1)) / e]
  have kD : eval a pD = (c 0 - 1) * (c 1 + 1) * (c 0 - c 1 - 1) / e ^ 2 := by
    simp only [pD, a, eval_mul, eval_sub, eval_add, eval_pow, eval_X, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have kN1 : eval a pN1 = c 0 * ((c 0 - 1) * (c 1 + 1) * (c 0 - c 1 - 1) / e ^ 2) := by
    simp only [pN1, a, eval_mul, eval_sub, eval_add, eval_X, map_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have kN2 : eval a pN2 = c 1 * ((c 0 - 1) * (c 1 + 1) * (c 0 - c 1 - 1) / e ^ 2) := by
    simp only [pN2, a, eval_mul, eval_add, eval_X, map_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have hnz : (c 0 - 1) * (c 1 + 1) * (c 0 - c 1 - 1) / e ^ 2 ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero h1 h2) h3
    · exact pow_ne_zero 2 hE
  refine ⟨a, by rw [kD]; exact hnz, ?_⟩
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [kN1, kD]; exact mul_div_cancel_right₀ _ hnz
  · simp only [Fin.mk_one, Matrix.cons_val_one]
    rw [kN2, kD]; exact mul_div_cancel_right₀ _ hnz

lemma inj : Function.Injective (aeval ![U, V] : A →ₐ[ℚ] K) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨q, n, h1, e1⟩ := homog p
  rw [hp, eq_comm, div_eq_zero_iff] at h1
  have hq : q = 0 := by
    rcases h1 with h | h
    · exact IsFractionRing.injective A K (by rw [h, map_zero])
    · exact absurd h (pow_ne_zero n hDA)
  have hv : ∀ c : Fin 2 → ℚ, eval c (p * pH) = 0 := by
    intro c
    rw [eval_mul]
    by_cases hc : eval c pH = 0
    · rw [hc, mul_zero]
    · obtain ⟨a, ha, hac⟩ := pt_inv c hc
      have := e1 a ha
      rw [hq, map_zero, hac] at this
      have : eval c p = 0 := by
        rcases mul_eq_zero.1 this.symm with h | h
        · exact absurd h (pow_ne_zero n ha)
        · exact h
      rw [this, zero_mul]
  have h0 : p * pH = 0 := MvPolynomial.funext (fun c => by rw [hv c, map_zero])
  rcases mul_eq_zero.1 h0 with h | h
  · exact h
  · exfalso
    have := congrArg (eval ![0, 0]) h
    norm_num [pH, pE] at this

lemma inj' : Function.Injective (aeval ![U, V] : A →ₐ[ℚ] K) := inj

noncomputable def F : K →ₐ[ℚ] K := IsFractionRing.liftAlgHom (K := K) inj

lemma F_alg (p : A) : F (algebraMap A K p) = aeval ![U, V] p := by
  simp [F]

lemma F_X : F Xk = (Xk + Yk) * (Xk - Yk - 1) / (Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) := by
  rw [Xk, F_alg, aeval_X]
  simp [U, pN1, pD, Xk, Yk]

lemma F_Y : F Yk = Yk * (Yk + 1) / (Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) := by
  rw [Yk, F_alg, aeval_X]
  simp [V, pN2, pD, Xk, Yk]

lemma hD : Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk ≠ 0 := by
  have := hDA; simpa [pD, Xk, Yk] using this
lemma hY : Yk ≠ 0 := by
  have := nzK (X 1) ![0, 1] (by simp); simpa [Yk] using this
lemma hX1 : Xk - 1 ≠ 0 := by
  have := nzK (X 0 - 1) ![0, 0] (by simp); simpa [Xk] using this
lemma hXY : Xk + Yk ≠ 0 := by
  have := nzK (X 0 + X 1) ![1, 0] (by simp); simpa [Xk, Yk] using this
lemma hD2 : Xk ^ 2 + Xk * Yk + Yk ^ 2 + Yk ≠ 0 := by
  have := nzK (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 + X 1) ![1, 0] (by simp); simpa [Xk, Yk] using this
lemma hD3 : Xk ^ 2 - Xk * Yk - Xk + Yk ^ 2 + Yk ≠ 0 := by
  have := nzK (X 0 ^ 2 - X 0 * X 1 - X 0 + X 1 ^ 2 + X 1) ![1, -1] (by norm_num)
  simpa [Xk, Yk] using this
lemma hE : Xk ^ 2 - Xk * Yk - Xk - Xk - Yk ^ 2 + 1 ≠ 0 := by
  have := nzK pE ![0, 0] (by norm_num [pE]); simpa [pE, Xk, Yk] using this

lemma step {n d tn td cm Dk : K} (hn : F n = cm * tn / Dk ^ 2) (hd : F d = cm * td / Dk ^ 2)
    (hcm : cm ≠ 0) (htd : td ≠ 0) (hDk : Dk ≠ 0) : F (n / d) = tn / td := by
  rw [map_div₀, hn, hd]
  field_simp

lemma s1x : F ((Xk + Yk) * (Xk - Yk - 1) / (Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk)) =
    Xk * (Xk + Yk) / (Xk ^ 2 + Xk * Yk + Yk ^ 2 + Yk) := by
  have := hD
  refine step (cm := -Yk * (Xk - 1)) (Dk := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) ?_ ?_
    (by have := hY; have := hX1; simp_all) hD2 hD
  · simp only [map_mul, map_add, map_sub, map_one, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring
  · simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring

lemma s1y : F (Yk * (Yk + 1) / (Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk)) =
    -((Xk + Yk) * (Yk + 1)) / (Xk ^ 2 + Xk * Yk + Yk ^ 2 + Yk) := by
  have := hD
  refine step (cm := -Yk * (Xk - 1)) (Dk := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) ?_ ?_
    (by have := hY; have := hX1; simp_all) hD2 hD
  · simp only [map_mul, map_add, map_sub, map_one, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring
  · simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring

lemma s2x : F (Xk * (Xk + Yk) / (Xk ^ 2 + Xk * Yk + Yk ^ 2 + Yk)) =
    Xk * (Xk - Yk - 1) / (Xk ^ 2 - Xk * Yk - Xk + Yk ^ 2 + Yk) := by
  have := hD
  refine step (cm := (Xk - 1) * (Xk + Yk)) (Dk := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) ?_ ?_
    (mul_ne_zero hX1 hXY) hD3 hD
  · simp only [map_mul, map_add, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring
  · simp only [map_mul, map_add, map_pow, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring

lemma s2y : F (-((Xk + Yk) * (Yk + 1)) / (Xk ^ 2 + Xk * Yk + Yk ^ 2 + Yk)) =
    -(Xk * (Xk - 1)) / (Xk ^ 2 - Xk * Yk - Xk + Yk ^ 2 + Yk) := by
  have := hD
  refine step (cm := (Xk - 1) * (Xk + Yk)) (Dk := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) ?_ ?_
    (mul_ne_zero hX1 hXY) hD3 hD
  · simp only [map_neg, map_mul, map_add, map_one, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring
  · simp only [map_mul, map_add, map_pow, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring

lemma s3x : F (Xk * (Xk - Yk - 1) / (Xk ^ 2 - Xk * Yk - Xk + Yk ^ 2 + Yk)) =
    (Xk + Yk) * (Xk - Yk - 1) / (Xk ^ 2 - Xk * Yk - Xk - Xk - Yk ^ 2 + 1) := by
  have := hD
  refine step (cm := -Yk * (Xk + Yk)) (Dk := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) ?_ ?_
    (by have := hY; have := hXY; simp_all) hE hD
  · simp only [map_mul, map_sub, map_one, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring
  · simp only [map_mul, map_add, map_sub, map_pow, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring

lemma s3y : F (-(Xk * (Xk - 1)) / (Xk ^ 2 - Xk * Yk - Xk + Yk ^ 2 + Yk)) =
    -((Xk - 1) * (Xk - Yk - 1)) / (Xk ^ 2 - Xk * Yk - Xk - Xk - Yk ^ 2 + 1) := by
  have := hD
  refine step (cm := -Yk * (Xk + Yk)) (Dk := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) ?_ ?_
    (by have := hY; have := hXY; simp_all) hE hD
  · simp only [map_neg, map_mul, map_sub, map_one, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring
  · simp only [map_mul, map_add, map_sub, map_pow, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring

lemma s4x : F ((Xk + Yk) * (Xk - Yk - 1) / (Xk ^ 2 - Xk * Yk - Xk - Xk - Yk ^ 2 + 1)) = Xk := by
  have := hD
  conv_rhs => rw [← div_one Xk]
  refine step (cm := -Yk * (Xk - 1) * (Xk + Yk)) (Dk := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk)
    ?_ ?_ (by have := hY; have := hX1; have := hXY; simp_all) one_ne_zero hD
  · simp only [map_mul, map_add, map_sub, map_one, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring
  · simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring

lemma s4y : F (-((Xk - 1) * (Xk - Yk - 1)) / (Xk ^ 2 - Xk * Yk - Xk - Xk - Yk ^ 2 + 1)) = Yk := by
  have := hD
  conv_rhs => rw [← div_one Yk]
  refine step (cm := -Yk * (Xk - 1) * (Xk + Yk)) (Dk := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk)
    ?_ ?_ (by have := hY; have := hX1; have := hXY; simp_all) one_ne_zero hD
  · simp only [map_neg, map_mul, map_sub, map_one, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring
  · simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, F_X, F_Y]
    set d := Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk with hd
    field_simp
    try rw [hd]
    ring

lemma F5 (z : K) : F (F (F (F (F z)))) = z := by
  have hcomp : ((F.comp (F.comp (F.comp (F.comp F)))).comp (IsScalarTower.toAlgHom ℚ A K)) =
      IsScalarTower.toAlgHom ℚ A K := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · show F (F (F (F (F Xk)))) = Xk
      rw [F_X, s1x, s2x, s3x, s4x]
    · show F (F (F (F (F Yk)))) = Yk
      rw [F_Y, s1y, s2y, s3y, s4y]
  have hr : (F.comp (F.comp (F.comp (F.comp F)))).toRingHom = RingHom.id K :=
    IsFractionRing.ringHom_ext (A := A) (fun x => by
      have := congrArg (fun φ : A →ₐ[ℚ] K => φ x) hcomp
      simpa using this)
  have := congrArg (fun φ : K →+* K => φ z) hr
  simpa using this

lemma F4X : F (F (F (F Xk))) = (Xk + Yk) * (Xk - Yk - 1) / (Xk ^ 2 - Xk * Yk - Xk - Xk - Yk ^ 2 + 1) := by
  rw [F_X, s1x, s2x, s3x]
lemma F4Y : F (F (F (F Yk))) = -((Xk - 1) * (Xk - Yk - 1)) / (Xk ^ 2 - Xk * Yk - Xk - Xk - Yk ^ 2 + 1) := by
  rw [F_Y, s1y, s2y, s3y]

noncomputable def G : K →ₐ[ℚ] K := F.comp (F.comp (F.comp F))

noncomputable def fE : K ≃ₐ[ℚ] K :=
  AlgEquiv.ofAlgHom F G (AlgHom.ext fun z => by simp [G, F5]) (AlgHom.ext fun z => by simp [G, F5])

lemma fE_apply (z : K) : fE z = F z := rfl
lemma fE_symm_apply (z : K) : fE.symm z = F (F (F (F z))) := rfl

lemma notdvd (p : A) (pt : Fin 2 → ℚ) (hP : eval pt curve11a3 = 0) (hp : eval pt p ≠ 0) :
    ¬ curve11a3 ∣ p := by
  rintro ⟨q, hq⟩
  apply hp
  rw [hq, eval_mul, hP, zero_mul]

lemma P0 : eval ![0, -1] curve11a3 = 0 := by norm_num [curve11a3]
lemma P1 : eval ![0, 0] curve11a3 = 0 := by norm_num [curve11a3]

noncomputable def Phi : A ≃+* Polynomial (MvPolynomial (Fin 1) ℚ) :=
  (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans (finSuccEquiv ℚ 1).toRingEquiv

lemma Phi_P : Phi curve11a3 = Polynomial.X ^ 2 + Polynomial.X -
    Polynomial.C (X 0 ^ 3 - X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) := by
  have h1 : (finSuccEquiv ℚ 1) (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  simp [Phi, curve11a3, finSuccEquiv_X_zero, h1, Equiv.swap_apply_of_ne_of_ne]
  ring

lemma P_prime : Prime curve11a3 := by
  have hirr : Irreducible (Phi curve11a3) := by
    rw [Phi_P]
    have hm : (Polynomial.X ^ 2 + Polynomial.X -
        Polynomial.C (X 0 ^ 3 - X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)).Monic := by monicity!
    have hdeg : (Polynomial.X ^ 2 + Polynomial.X -
        Polynomial.C (X 0 ^ 3 - X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)).natDegree = 2 := by
      compute_degree!
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem (fun r hr => ?_)
    rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hr
    have := congrArg (eval (fun _ => (-1 : ℚ))) hr
    simp only [map_sub, map_add, map_pow, eval_X, map_zero] at this
    nlinarith [sq_nonneg (eval (fun _ => (-1 : ℚ)) r + 1 / 2)]
  have : Irreducible curve11a3 := by
    have := (MulEquiv.irreducible_iff (Phi.toMulEquiv)).1 hirr
    exact this
  exact this.prime

end OMA.X_mo_487515

open OMA.X_mo_487515 OMA.S_mo_487515 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_487515.main := by
  refine ⟨fE, ?_, ?_, ?_, ?_, ?_⟩
  · haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    apply orderOf_eq_prime
    · ext z
      simp only [pow_succ, pow_zero, one_mul, AlgEquiv.mul_apply, fE_apply]
      exact F5 z
    · intro h
      have h1 := congrArg (fun g : K ≃ₐ[ℚ] K => g Xk) h
      simp only [fE_apply, AlgEquiv.one_apply, F_X] at h1
      rw [div_eq_iff hD] at h1
      have h2 : algebraMap A K ((X 0 + X 1) * (X 0 - X 1 - 1) - X 0 * pD) = 0 := by
        simp only [pD, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]
        simp only [Xk, Yk] at h1
        linear_combination h1
      exact nzK _ ![0, 1] (by norm_num [pD]) h2
  · intro i
    fin_cases i
    · refine ⟨pN1, pD, notdvd pD ![0, -1] P0 (by norm_num [pD]), ?_⟩
      show F Xk = _
      rw [F_X]; simp [pN1, pD, Xk, Yk, iota2]
    · refine ⟨pN2, pD, notdvd pD ![0, -1] P0 (by norm_num [pD]), ?_⟩
      show F Yk = _
      rw [F_Y]; simp [pN2, pD, Xk, Yk, iota2]
  · intro i
    fin_cases i
    · refine ⟨(X 0 + X 1) * (X 0 - X 1 - 1), pE, notdvd pE ![0, 0] P1 (by norm_num [pE]), ?_⟩
      show F (F (F (F Xk))) = _
      rw [F4X]; simp [pE, Xk, Yk, iota2]
    · refine ⟨-((X 0 - 1) * (X 0 - X 1 - 1)), pE, notdvd pE ![0, 0] P1 (by norm_num [pE]), ?_⟩
      show F (F (F (F Yk))) = _
      rw [F4Y]
      simp only [pE, Xk, Yk, map_neg, map_mul, map_sub, map_add, map_pow, map_one, iota2]
  · refine ⟨-(X 1 * (X 0 - 1) * (X 0 + X 1)), pD ^ 3, notdvd _ ![0, -1] P0 (by norm_num),
      notdvd _ ![0, -1] P0 (by norm_num [pD]), ?_⟩
    show F (algebraMap A K curve11a3) = _
    rw [F_alg]
    have := hDA
    simp only [curve11a3, U, V, map_add, map_sub, map_pow, map_mul, map_neg, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one]
    field_simp
    simp only [pN1, pN2, pD, map_add, map_sub, map_pow, map_mul, map_one, map_ofNat]
    ring
  · rintro ⟨a, b, hb, h⟩
    have hb0 : algebraMap A K b ≠ 0 := by
      intro h0
      apply hb
      have : b = 0 := IsFractionRing.injective A K (by rw [h0, map_zero])
      rw [this]
      exact dvd_zero _
    change F Yk - Yk = _ at h
    rw [F_Y] at h
    have hD' := hD
    have e1 : Yk * (Yk + 1) / (Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) - Yk =
        (Yk * (Yk + 1) - Yk * (Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk)) /
          (Xk ^ 2 + Xk * Yk - Xk - Yk ^ 2 - Yk - Yk) := by
      rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    rw [e1, div_mul_eq_mul_div, div_eq_div_iff hD hb0] at h
    have h2 : algebraMap A K ((pN2 - X 1 * pD) * b) = algebraMap A K (a * curve11a3 * pD) := by
      simp only [pN2, pD, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]
      simp only [Xk, Yk] at h
      linear_combination h
    have h3 := IsFractionRing.injective A K h2
    have hdvd : curve11a3 ∣ (pN2 - X 1 * pD) * b := ⟨a * pD, by rw [h3]; ring⟩
    rcases P_prime.dvd_or_dvd hdvd with h4 | h4
    · exact notdvd _ ![0, -1] P0 (by norm_num [pN2, pD]) h4
    · exact hb h4
