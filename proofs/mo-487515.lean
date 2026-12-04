import OMAStatements.S_mo_487515
import Mathlib

namespace OMA.P_mo_487515

open MvPolynomial

private abbrev R := MvPolynomial (Fin 2) ℚ
private abbrev K := FractionRing R

private noncomputable def xP : R := X 0
private noncomputable def yP : R := X 1

private noncomputable def iR : R →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ R K

private noncomputable def nx : R := (xP + yP) * (xP - yP - 1)
private noncomputable def ny : R := yP * (yP + 1)
private noncomputable def nz : R := xP ^ 2 + xP * yP - xP - yP ^ 2 - 2 * yP

private noncomputable def nx2 : R := -xP * (xP + yP)
private noncomputable def ny2 : R := (xP + yP) * (yP + 1)
private noncomputable def nz2 : R := -xP ^ 2 - xP * yP - yP ^ 2 - yP

private noncomputable def nx3 : R := xP * (xP - yP - 1)
private noncomputable def ny3 : R := -xP * (xP - 1)
private noncomputable def nz3 : R := xP ^ 2 - xP * yP - xP + yP ^ 2 + yP

private noncomputable def nx4 : R := -((xP + yP) * (xP - yP - 1))
private noncomputable def ny4 : R := (xP - 1) * (xP - yP - 1)
private noncomputable def nz4 : R := -xP ^ 2 + xP * yP + 2 * xP + yP ^ 2 - 1

private lemma iR_eq (p : R) : iR p = algebraMap R K p := rfl

private lemma curve11a3_eval_0_neg1 : eval ![0, (-1 : ℚ)] OMA.S_mo_487515.curve11a3 = 0 := by
  simp [OMA.S_mo_487515.curve11a3]

private lemma curve11a3_eval_0_0 : eval ![0, (0 : ℚ)] OMA.S_mo_487515.curve11a3 = 0 := by
  simp [OMA.S_mo_487515.curve11a3]

private lemma not_dvd_of_eval {P q : R} (v : Fin 2 → ℚ)
    (hP : eval v P = 0) (hq : eval v q ≠ 0) : ¬ P ∣ q := by
  rintro ⟨r, rfl⟩
  apply hq
  rw [map_mul, hP, zero_mul]

private lemma nz_ne_zero : nz ≠ 0 := by
  intro h
  have := congrArg (eval ![0, (-1 : ℚ)]) h
  simp [nz, xP, yP] at this
  norm_num at this

private lemma nz2_ne_zero : nz2 ≠ 0 := by
  intro h
  have := congrArg (eval ![(1 : ℚ), 0]) h
  simp [nz2, xP, yP] at this

private lemma nz3_ne_zero : nz3 ≠ 0 := by
  intro h
  have := congrArg (eval ![(2 : ℚ), 0]) h
  simp [nz3, xP, yP] at this
  norm_num at this

private lemma nz4_ne_zero : nz4 ≠ 0 := by
  intro h
  have := congrArg (eval ![0, (0 : ℚ)]) h
  simp [nz4, xP, yP] at this

private lemma iR_ne_zero {p : R} (hp : p ≠ 0) : iR p ≠ 0 := by
  rw [iR_eq]
  exact (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).2 hp

private noncomputable def u : K := iR nx / iR nz
private noncomputable def v : K := iR ny / iR nz
private noncomputable def u4 : K := iR nx4 / iR nz4
private noncomputable def v4 : K := iR ny4 / iR nz4

private noncomputable def psi : R →ₐ[ℚ] K := aeval ![u, v]
private noncomputable def psi4 : R →ₐ[ℚ] K := aeval ![u4, v4]

private noncomputable def evalRat {S : Type*} [CommRing S] [Algebra ℚ S]
    (a b c : S) (d : ℕ) (p : R) : S :=
  ∑ m ∈ p.support,
    algebraMap ℚ S (p.coeff m) * a ^ (m 0) * b ^ (m 1) * c ^ (d - m 0 - m 1)

private lemma deg_le_totalDegree {p : R} {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) :
    m 0 + m 1 ≤ p.totalDegree := by
  have hle : m.sum (fun _ k => k) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
  have hsum : m.sum (fun _ k => k) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

private lemma evalRat_map {S T : Type*} [CommRing S] [CommRing T] [Algebra ℚ S] [Algebra ℚ T]
    (φ : S →ₐ[ℚ] T) (a b c : S) (d : ℕ) (p : R) :
    φ (evalRat a b c d p) = evalRat (φ a) (φ b) (φ c) d p := by
  simp only [evalRat, map_sum, map_mul, map_pow, AlgHom.commutes]

private lemma evalRat_smul {S : Type*} [CommRing S] [Algebra ℚ S]
    (s a b c : S) (d : ℕ) (p : R) (hd : p.totalDegree ≤ d) :
    evalRat (s * a) (s * b) (s * c) d p = s ^ d * evalRat a b c d p := by
  simp only [evalRat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m 0 + m 1 ≤ d := le_trans (deg_le_totalDegree hm) hd
  rw [mul_pow, mul_pow, mul_pow]
  have hpow : s ^ m 0 * s ^ m 1 * s ^ (d - m 0 - m 1) = s ^ d := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc
    algebraMap ℚ S (p.coeff m) * (s ^ m 0 * a ^ m 0) * (s ^ m 1 * b ^ m 1) *
        (s ^ (d - m 0 - m 1) * c ^ (d - m 0 - m 1))
      = (s ^ m 0 * s ^ m 1 * s ^ (d - m 0 - m 1)) *
        (algebraMap ℚ S (p.coeff m) * a ^ m 0 * b ^ m 1 * c ^ (d - m 0 - m 1)) := by ring
    _ = s ^ d * (algebraMap ℚ S (p.coeff m) * a ^ m 0 * b ^ m 1 * c ^ (d - m 0 - m 1)) := by
        rw [hpow]

private lemma evalRat_one {S : Type*} [CommRing S] [Algebra ℚ S]
    (a b : S) (d : ℕ) (p : R) :
    evalRat a b 1 d p = aeval ![a, b] p := by
  simp only [evalRat, one_pow, mul_one, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma evalRat_div (a b c : K) (hc : c ≠ 0) (d : ℕ) (p : R) (hd : p.totalDegree ≤ d) :
    evalRat a b c d p = c ^ d * aeval ![a / c, b / c] p := by
  rw [← evalRat_one (a / c) (b / c) d p, ← evalRat_smul c (a / c) (b / c) 1 d p hd]
  simp [mul_div_cancel₀ _ hc]

private lemma aeval_iR_id (p : R) : aeval ![iR xP, iR yP] p = iR p := by
  have h : (aeval ![iR xP, iR yP] : R →ₐ[ℚ] K) = iR := by
    ext i
    fin_cases i <;> simp [xP, yP]
  exact congrArg (fun φ => φ p) h

private lemma g1_ne_zero : ((xP - 1) * (yP + 1) * (xP - yP - 1) : R) ≠ 0 := by
  intro h
  have := congrArg (eval ![(2 : ℚ), 0]) h
  simp [xP, yP] at this
  norm_num at this

private lemma g2_ne_zero : (yP * (xP + yP) * (xP - 1) : R) ≠ 0 := by
  intro h
  have := congrArg (eval ![(2 : ℚ), 1]) h
  simp [xP, yP] at this
  norm_num at this

private lemma psi4_nx :
    psi4 nx = (iR ((xP - 1) * (yP + 1) * (xP - yP - 1)) / iR nz4 ^ 2) * iR xP := by
  have hnz4 : iR nz4 ≠ 0 := iR_ne_zero nz4_ne_zero
  simp only [psi4, nx, u4, v4, xP, yP, map_mul, map_add, map_sub, map_one,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz4]
  simp only [nx4, ny4, nz4, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg, map_ofNat]
  ring

private lemma psi4_ny :
    psi4 ny = (iR ((xP - 1) * (yP + 1) * (xP - yP - 1)) / iR nz4 ^ 2) * iR yP := by
  have hnz4 : iR nz4 ≠ 0 := iR_ne_zero nz4_ne_zero
  simp only [psi4, ny, u4, v4, xP, yP, map_mul, map_add, map_sub, map_one,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz4]
  simp only [ny4, nz4, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg, map_ofNat]
  ring

private lemma psi4_nz :
    psi4 nz = (iR ((xP - 1) * (yP + 1) * (xP - yP - 1)) / iR nz4 ^ 2) * 1 := by
  have hnz4 : iR nz4 ≠ 0 := iR_ne_zero nz4_ne_zero
  simp only [psi4, nz, u4, v4, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz4]
  simp only [nx4, ny4, nz4, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg, map_ofNat]
  ring

private lemma psi_nx4 :
    psi nx4 = (iR (yP * (xP + yP) * (xP - 1)) / iR nz ^ 2) * iR xP := by
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  simp only [psi, nx4, u, v, xP, yP, map_mul, map_add, map_sub, map_one, map_neg,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz]
  simp only [nx, ny, nz, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat]
  ring

private lemma psi_ny4 :
    psi ny4 = (iR (yP * (xP + yP) * (xP - 1)) / iR nz ^ 2) * iR yP := by
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  simp only [psi, ny4, u, v, xP, yP, map_mul, map_add, map_sub, map_one,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz]
  simp only [nx, ny, nz, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat]
  ring

private lemma psi_nz4 :
    psi nz4 = (iR (yP * (xP + yP) * (xP - 1)) / iR nz ^ 2) * 1 := by
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  simp only [psi, nz4, u, v, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg,
    map_ofNat, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz]
  simp only [nx, ny, nz, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat]
  ring

private lemma psi_injective : Function.Injective psi := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have hnz4 : iR nz4 ≠ 0 := iR_ne_zero nz4_ne_zero
  have h1 : iR (evalRat nx ny nz p.totalDegree p) = 0 := by
    rw [evalRat_map, evalRat_div _ _ _ hnz _ _ le_rfl]
    change iR nz ^ p.totalDegree * psi p = 0
    rw [hp, mul_zero]
  have h2 : evalRat nx ny nz p.totalDegree p = 0 := by
    exact IsFractionRing.injective R K (by simpa [iR_eq] using h1)
  have h3 : psi4 (evalRat nx ny nz p.totalDegree p) = 0 := by rw [h2, map_zero]
  rw [evalRat_map, psi4_nx, psi4_ny, psi4_nz,
    evalRat_smul _ _ _ _ _ _ le_rfl, evalRat_one, aeval_iR_id] at h3
  have hg : iR ((xP - 1) * (yP + 1) * (xP - yP - 1)) / iR nz4 ^ 2 ≠ 0 :=
    div_ne_zero (iR_ne_zero g1_ne_zero) (pow_ne_zero 2 hnz4)
  have h4 : iR p = 0 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hg)
  exact IsFractionRing.injective R K (by simpa [iR_eq] using h4)

private lemma psi4_injective : Function.Injective psi4 := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have hnz4 : iR nz4 ≠ 0 := iR_ne_zero nz4_ne_zero
  have h1 : iR (evalRat nx4 ny4 nz4 p.totalDegree p) = 0 := by
    rw [evalRat_map, evalRat_div _ _ _ hnz4 _ _ le_rfl]
    change iR nz4 ^ p.totalDegree * psi4 p = 0
    rw [hp, mul_zero]
  have h2 : evalRat nx4 ny4 nz4 p.totalDegree p = 0 := by
    exact IsFractionRing.injective R K (by simpa [iR_eq] using h1)
  have h3 : psi (evalRat nx4 ny4 nz4 p.totalDegree p) = 0 := by rw [h2, map_zero]
  rw [evalRat_map, psi_nx4, psi_ny4, psi_nz4,
    evalRat_smul _ _ _ _ _ _ le_rfl, evalRat_one, aeval_iR_id] at h3
  have hg : iR (yP * (xP + yP) * (xP - 1)) / iR nz ^ 2 ≠ 0 :=
    div_ne_zero (iR_ne_zero g2_ne_zero) (pow_ne_zero 2 hnz)
  have h4 : iR p = 0 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hg)
  exact IsFractionRing.injective R K (by simpa [iR_eq] using h4)

private noncomputable def phiHom : K →ₐ[ℚ] K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors R) (f := psi) fun s =>
    (psi_injective.ne (nonZeroDivisors.ne_zero s.2)).isUnit

private noncomputable def phi4Hom : K →ₐ[ℚ] K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors R) (f := psi4) fun s =>
    (psi4_injective.ne (nonZeroDivisors.ne_zero s.2)).isUnit

private lemma phiHom_iR (p : R) : phiHom (iR p) = psi p := by
  rw [phiHom, IsLocalization.liftAlgHom_apply, iR_eq, IsLocalization.lift_eq]; rfl

private lemma phi4Hom_iR (p : R) : phi4Hom (iR p) = psi4 p := by
  rw [phi4Hom, IsLocalization.liftAlgHom_apply, iR_eq, IsLocalization.lift_eq]; rfl

private lemma phiHom_x : phiHom (iR xP) = u := by
  rw [phiHom_iR]; simp [psi, xP]

private lemma phiHom_y : phiHom (iR yP) = v := by
  rw [phiHom_iR]; simp [psi, yP]

private lemma phi4Hom_x : phi4Hom (iR xP) = u4 := by
  rw [phi4Hom_iR]; simp [psi4, xP]

private lemma phi4Hom_y : phi4Hom (iR yP) = v4 := by
  rw [phi4Hom_iR]; simp [psi4, yP]

private lemma algHom_K_ext {f g : K →ₐ[ℚ] K}
    (hx : f (iR xP) = g (iR xP)) (hy : f (iR yP) = g (iR yP)) : f = g := by
  apply IsLocalization.algHom_ext (nonZeroDivisors R)
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy

private lemma phiHom_comp_phi4Hom : phiHom.comp phi4Hom = AlgHom.id ℚ K := by
  apply algHom_K_ext
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phi4Hom_x, u4, map_div₀, phiHom_iR,
      psi_nx4, psi_nz4, mul_one]
    have hg : iR (yP * (xP + yP) * (xP - 1)) / iR nz ^ 2 ≠ 0 :=
      div_ne_zero (iR_ne_zero g2_ne_zero) (pow_ne_zero 2 (iR_ne_zero nz_ne_zero))
    exact mul_div_cancel_left₀ _ hg
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phi4Hom_y, v4, map_div₀, phiHom_iR,
      psi_ny4, psi_nz4, mul_one]
    have hg : iR (yP * (xP + yP) * (xP - 1)) / iR nz ^ 2 ≠ 0 :=
      div_ne_zero (iR_ne_zero g2_ne_zero) (pow_ne_zero 2 (iR_ne_zero nz_ne_zero))
    exact mul_div_cancel_left₀ _ hg

private lemma phi4Hom_comp_phiHom : phi4Hom.comp phiHom = AlgHom.id ℚ K := by
  apply algHom_K_ext
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phiHom_x, u, map_div₀, phi4Hom_iR,
      psi4_nx, psi4_nz, mul_one]
    have hg : iR ((xP - 1) * (yP + 1) * (xP - yP - 1)) / iR nz4 ^ 2 ≠ 0 :=
      div_ne_zero (iR_ne_zero g1_ne_zero) (pow_ne_zero 2 (iR_ne_zero nz4_ne_zero))
    exact mul_div_cancel_left₀ _ hg
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phiHom_y, v, map_div₀, phi4Hom_iR,
      psi4_ny, psi4_nz, mul_one]
    have hg : iR ((xP - 1) * (yP + 1) * (xP - yP - 1)) / iR nz4 ^ 2 ≠ 0 :=
      div_ne_zero (iR_ne_zero g1_ne_zero) (pow_ne_zero 2 (iR_ne_zero nz4_ne_zero))
    exact mul_div_cancel_left₀ _ hg

private noncomputable def phiEquiv : K ≃ₐ[ℚ] K :=
  AlgEquiv.ofAlgHom phiHom phi4Hom phiHom_comp_phi4Hom phi4Hom_comp_phiHom

private lemma psi_nz_ne_zero : psi nz ≠ 0 := psi_injective.ne nz_ne_zero
private lemma psi_nz2_ne_zero : psi nz2 ≠ 0 := psi_injective.ne nz2_ne_zero
private lemma psi_nz3_ne_zero : psi nz3 ≠ 0 := psi_injective.ne nz3_ne_zero

private lemma psi_nx_eq : psi nx = (u + v) * (u - v - 1) := by
  simp [psi, nx, xP, yP]

private lemma psi_ny_eq : psi ny = v * (v + 1) := by
  simp [psi, ny, yP]

private lemma psi_nz_eq : psi nz = u ^ 2 + u * v - u - v ^ 2 - 2 * v := by
  simp [psi, nz, xP, yP]

private lemma phi2_x : phiHom (phiHom (iR xP)) = iR nx2 / iR nz2 := by
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have hnz2 : iR nz2 ≠ 0 := iR_ne_zero nz2_ne_zero
  have hpnz : psi nz ≠ 0 := psi_nz_ne_zero
  rw [phiHom_x, u, map_div₀, phiHom_iR, phiHom_iR, div_eq_div_iff hpnz hnz2, psi_nx_eq, psi_nz_eq]
  simp only [u, v]
  field_simp [hnz]
  simp only [nx, ny, nz, nx2, nz2, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg,
    map_ofNat]
  ring

private lemma phi2_y : phiHom (phiHom (iR yP)) = iR ny2 / iR nz2 := by
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have hnz2 : iR nz2 ≠ 0 := iR_ne_zero nz2_ne_zero
  have hpnz : psi nz ≠ 0 := psi_nz_ne_zero
  rw [phiHom_y, v, map_div₀, phiHom_iR, phiHom_iR, div_eq_div_iff hpnz hnz2, psi_ny_eq, psi_nz_eq]
  simp only [u, v]
  field_simp [hnz]
  simp only [nx, ny, nz, ny2, nz2, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg,
    map_ofNat]
  ring

private lemma phi3_x : phiHom (phiHom (phiHom (iR xP))) = iR nx3 / iR nz3 := by
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have hnz3 : iR nz3 ≠ 0 := iR_ne_zero nz3_ne_zero
  have hpnz2 : psi nz2 ≠ 0 := psi_nz2_ne_zero
  rw [phi2_x, map_div₀, phiHom_iR, phiHom_iR, div_eq_div_iff hpnz2 hnz3]
  simp only [psi, nx2, nz2, u, v, xP, yP, map_mul, map_add, map_sub, map_pow, map_neg,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz]
  simp only [nx, ny, nz, nx3, nz3, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat]
  ring

private lemma phi3_y : phiHom (phiHom (phiHom (iR yP))) = iR ny3 / iR nz3 := by
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have hnz3 : iR nz3 ≠ 0 := iR_ne_zero nz3_ne_zero
  have hpnz2 : psi nz2 ≠ 0 := psi_nz2_ne_zero
  rw [phi2_y, map_div₀, phiHom_iR, phiHom_iR, div_eq_div_iff hpnz2 hnz3]
  simp only [psi, ny2, nz2, u, v, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz]
  simp only [nx, ny, nz, ny3, nz3, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg,
    map_ofNat]
  ring

private lemma phi4_x_eq : phiHom (phiHom (phiHom (phiHom (iR xP)))) = u4 := by
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have hnz4 : iR nz4 ≠ 0 := iR_ne_zero nz4_ne_zero
  have hpnz3 : psi nz3 ≠ 0 := psi_nz3_ne_zero
  rw [phi3_x, u4, map_div₀, phiHom_iR, phiHom_iR, div_eq_div_iff hpnz3 hnz4]
  simp only [psi, nx3, nz3, u, v, xP, yP, map_mul, map_add, map_sub, map_one, map_pow,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz]
  simp only [nx, ny, nz, nx4, nz4, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg,
    map_ofNat]
  ring

private lemma phi4_y_eq : phiHom (phiHom (phiHom (phiHom (iR yP)))) = v4 := by
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have hnz4 : iR nz4 ≠ 0 := iR_ne_zero nz4_ne_zero
  have hpnz3 : psi nz3 ≠ 0 := psi_nz3_ne_zero
  rw [phi3_y, v4, map_div₀, phiHom_iR, phiHom_iR, div_eq_div_iff hpnz3 hnz4]
  simp only [psi, ny3, nz3, u, v, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hnz]
  simp only [nx, ny, nz, ny4, nz4, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_neg,
    map_ofNat]
  ring

private lemma phiEquiv_pow_five : phiEquiv ^ 5 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  have hpow : ((phiEquiv ^ 5 : K ≃ₐ[ℚ] K) : K →ₐ[ℚ] K) =
      phiHom.comp (phiHom.comp (phiHom.comp (phiHom.comp phiHom))) := by
    ext z
    rfl
  rw [hpow]
  apply algHom_K_ext
  · change phiHom (phiHom (phiHom (phiHom (phiHom (iR xP))))) = iR xP
    rw [phi4_x_eq]
    have := congrArg (fun φ : K →ₐ[ℚ] K => φ (iR xP)) phiHom_comp_phi4Hom
    simpa [AlgHom.comp_apply, phi4Hom_x] using this
  · change phiHom (phiHom (phiHom (phiHom (phiHom (iR yP))))) = iR yP
    rw [phi4_y_eq]
    have := congrArg (fun φ : K →ₐ[ℚ] K => φ (iR yP)) phiHom_comp_phi4Hom
    simpa [AlgHom.comp_apply, phi4Hom_y] using this

private lemma phiEquiv_ne_one : phiEquiv ≠ 1 := by
  intro h
  have hy : phiHom (iR yP) = iR yP := by
    have := congrArg (fun e : K ≃ₐ[ℚ] K => e (iR yP)) h
    simpa [phiEquiv] using this
  rw [phiHom_y, v] at hy
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have heq : iR ny = iR yP * iR nz := (div_eq_iff hnz).1 hy
  rw [← map_mul] at heq
  have hpoly : ny = yP * nz := IsFractionRing.injective R K (by simpa [iR_eq] using heq)
  have heval := congrArg (eval ![0, (-1 : ℚ)]) hpoly
  simp [ny, nz, xP, yP] at heval
  norm_num at heval

private lemma phiEquiv_curve :
    phiEquiv (iR OMA.S_mo_487515.curve11a3) =
      (iR (-(yP * (xP + yP) * (xP - 1))) / iR (nz ^ 3)) * iR OMA.S_mo_487515.curve11a3 := by
  change phiHom (iR OMA.S_mo_487515.curve11a3) = _
  rw [phiHom_iR]
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  simp only [OMA.S_mo_487515.curve11a3, psi, u, v, xP, yP, map_mul, map_add,
    map_sub, map_one, map_pow, map_neg, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hnz]
  simp only [nx, ny, nz, xP, yP, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat]
  ring

private lemma not_dvd_nz : ¬ OMA.S_mo_487515.curve11a3 ∣ nz :=
  not_dvd_of_eval ![0, (-1 : ℚ)] curve11a3_eval_0_neg1 (by simp [nz, xP, yP]; norm_num)

private lemma not_dvd_nz4 : ¬ OMA.S_mo_487515.curve11a3 ∣ nz4 :=
  not_dvd_of_eval ![0, (0 : ℚ)] curve11a3_eval_0_0 (by simp [nz4, xP, yP])

private lemma not_dvd_nz_cubed : ¬ OMA.S_mo_487515.curve11a3 ∣ nz ^ 3 :=
  not_dvd_of_eval ![0, (-1 : ℚ)] curve11a3_eval_0_neg1 (by simp [nz, xP, yP]; norm_num)

private lemma not_dvd_factor : ¬ OMA.S_mo_487515.curve11a3 ∣ -(yP * (xP + yP) * (xP - 1)) :=
  not_dvd_of_eval ![0, (-1 : ℚ)] curve11a3_eval_0_neg1 (by simp [xP, yP])

private noncomputable def polyEquiv1 : R ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv ℚ 1)

private noncomputable def polyEquiv2 : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] Polynomial ℚ :=
  (finSuccEquiv ℚ 0).trans (Polynomial.mapAlgEquiv (isEmptyAlgEquiv ℚ (Fin 0)))

private noncomputable def polyEquiv : R ≃ₐ[ℚ] Polynomial (Polynomial ℚ) :=
  polyEquiv1.trans (Polynomial.mapAlgEquiv polyEquiv2)

private lemma polyEquiv_X0 : polyEquiv (X 0) = Polynomial.C Polynomial.X := by
  have hswap : Equiv.swap (0 : Fin 2) 1 0 = Fin.succ (0 : Fin 1) := by decide
  have h1 : polyEquiv1 (X 0) = Polynomial.C (X (0 : Fin 1)) := by
    rw [polyEquiv1, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, hswap]
    exact finSuccEquiv_X_succ
  have h2 : polyEquiv2 (X (0 : Fin 1)) = Polynomial.X := by
    rw [polyEquiv2, AlgEquiv.trans_apply, finSuccEquiv_X_zero]
    exact Polynomial.map_X _
  rw [polyEquiv, AlgEquiv.trans_apply, h1]
  change Polynomial.map (polyEquiv2 : MvPolynomial (Fin 1) ℚ →+* Polynomial ℚ)
      (Polynomial.C (X (0 : Fin 1))) = Polynomial.C Polynomial.X
  rw [Polynomial.map_C]
  exact congrArg Polynomial.C h2

private lemma polyEquiv_X1 : polyEquiv (X 1) = Polynomial.X := by
  have hswap : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  have h1 : polyEquiv1 (X 1) = Polynomial.X := by
    rw [polyEquiv1, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, hswap]
    exact finSuccEquiv_X_zero
  rw [polyEquiv, AlgEquiv.trans_apply, h1]
  exact Polynomial.map_X _

private lemma curve11a3_prime : Prime OMA.S_mo_487515.curve11a3 := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  rw [← MulEquiv.irreducible_iff polyEquiv.toMulEquiv]
  change Irreducible (polyEquiv OMA.S_mo_487515.curve11a3)
  have he : polyEquiv OMA.S_mo_487515.curve11a3 =
      Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (-Polynomial.X ^ 3 + Polynomial.X ^ 2) := by
    simp only [OMA.S_mo_487515.curve11a3, map_add, map_sub, map_pow, polyEquiv_X0, polyEquiv_X1,
      map_neg]
    ring
  rw [he]
  set Q : Polynomial (Polynomial ℚ) :=
    Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (-Polynomial.X ^ 3 + Polynomial.X ^ 2)
  have hQ_monic : Q.Monic := by
    have hdeg1 : (Polynomial.X + Polynomial.C (-Polynomial.X ^ 3 + Polynomial.X ^ 2) :
        Polynomial (Polynomial ℚ)).degree <
        (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)).degree := by
      have h1 : (Polynomial.X : Polynomial (Polynomial ℚ)).degree ≤ 1 := by
        simp [Polynomial.degree_X]
      have h2 : (Polynomial.C (-Polynomial.X ^ 3 + Polynomial.X ^ 2) :
          Polynomial (Polynomial ℚ)).degree ≤ 0 := Polynomial.degree_C_le
      have h3 : (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)).degree = 2 := by
        simp
      rw [h3]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (lt_of_le_of_lt h1 (by decide)) (lt_of_le_of_lt h2 (by decide)))
    have hEq : Q = Polynomial.X ^ 2 +
        (Polynomial.X + Polynomial.C (-Polynomial.X ^ 3 + Polynomial.X ^ 2)) := by
      simp [Q, add_assoc]
    rw [hEq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
  have hQ_deg : Q.natDegree = 2 := by
    have hdeg1 : (Polynomial.X + Polynomial.C (-Polynomial.X ^ 3 + Polynomial.X ^ 2) :
        Polynomial (Polynomial ℚ)).natDegree <
        (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (Polynomial.X : Polynomial (Polynomial ℚ)).natDegree ≤ 1 := by
        simp [Polynomial.natDegree_X]
      have h2 : (Polynomial.C (-Polynomial.X ^ 3 + Polynomial.X ^ 2) :
          Polynomial (Polynomial ℚ)).natDegree = 0 := Polynomial.natDegree_C _
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
    have hEq : Q = Polynomial.X ^ 2 +
        (Polynomial.X + Polynomial.C (-Polynomial.X ^ 3 + Polynomial.X ^ 2)) := by
      simp [Q, add_assoc]
    rw [hEq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
  have hQ_not_unit : ¬ IsUnit Q := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hQ_not_unit, fun f g hfg => ?_⟩
  have hf0 : f ≠ 0 := by intro h; rw [h, zero_mul] at hfg; exact hQ_monic.ne_zero hfg
  have hg0 : g ≠ 0 := by intro h; rw [h, mul_zero] at hfg; exact hQ_monic.ne_zero hfg
  have hdeg_sum : f.natDegree + g.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hQ_deg]
  have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hfg, hQ_monic.leadingCoeff]
  by_cases hfdeg : f.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hfdeg]
    have hfu : IsUnit f.leadingCoeff := isUnit_iff_exists_inv.2 ⟨g.leadingCoeff, hlc⟩
    rw [Polynomial.leadingCoeff, hfdeg] at hfu
    exact hfu.map Polynomial.C
  · by_cases hgdeg : g.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hgdeg]
      have hgu : IsUnit g.leadingCoeff := isUnit_iff_exists_inv'.2 ⟨f.leadingCoeff, hlc⟩
      rw [Polynomial.leadingCoeff, hgdeg] at hgu
      exact hgu.map Polynomial.C
    · exfalso
      have hf1 : f.natDegree = 1 := by omega
      have hfu : IsUnit f.leadingCoeff := isUnit_iff_exists_inv.2 ⟨g.leadingCoeff, hlc⟩
      obtain ⟨c, hc⟩ := hfu
      let r : Polynomial ℚ := -(↑c⁻¹ * f.coeff 0)
      have hf_eval : f.eval r = 0 := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf1)]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have hlc_eq : f.coeff 1 = (c : Polynomial ℚ) := by
          rw [hc, Polynomial.leadingCoeff, hf1]
        rw [hlc_eq]
        have hcc : (c : Polynomial ℚ) * (↑c⁻¹ : Polynomial ℚ) = 1 := by
          exact_mod_cast Units.mul_inv c
        calc
          (c : Polynomial ℚ) * (-(↑c⁻¹ * f.coeff 0)) + f.coeff 0
              = -(((c : Polynomial ℚ) * ↑c⁻¹) * f.coeff 0) + f.coeff 0 := by ring
          _ = 0 := by rw [hcc]; ring
      have hQ_eval : Q.eval r = 0 := by
        rw [hfg, Polynomial.eval_mul, hf_eval, zero_mul]
      have hr_eq : (2 * r + 1) ^ 2 = 4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1 := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hQ_eval
        linear_combination 4 * hQ_eval
      have hdeg_lhs : ((2 * r + 1) ^ 2).natDegree = 2 * (2 * r + 1).natDegree := by
        rw [Polynomial.natDegree_pow]
      have hdeg_rhs :
          (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 3 := by
        have h3 : (4 * Polynomial.X ^ 3 : Polynomial ℚ).natDegree = 3 := by
          change (Polynomial.C (4 : ℚ) * Polynomial.X ^ 3).natDegree = 3
          exact Polynomial.natDegree_C_mul_X_pow 3 (4 : ℚ) (by norm_num)
        have hlt : (-4 * Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree <
            (4 * Polynomial.X ^ 3 : Polynomial ℚ).natDegree := by
          have h2 : (-4 * Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≤ 2 := by
            exact le_trans (Polynomial.natDegree_mul_le) (by simp)
          have h1 : (1 : Polynomial ℚ).natDegree = 0 := Polynomial.natDegree_one
          rw [h3]
          exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
        have hrew : (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1 : Polynomial ℚ) =
            4 * Polynomial.X ^ 3 + (-4 * Polynomial.X ^ 2 + 1) := by ring
        rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h3]
      have hcontr : 2 * (2 * r + 1).natDegree = 3 := by
        rw [← hdeg_lhs, hr_eq, hdeg_rhs]
      omega

private lemma phiEquiv_nontrivial_on_curve :
    ¬ (∃ a b : R, ¬ OMA.S_mo_487515.curve11a3 ∣ b ∧
      phiEquiv (iR yP) - iR yP =
        (iR a / iR b) * iR OMA.S_mo_487515.curve11a3) := by
  rintro ⟨a, b, hb, heq⟩
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero _)
  have hib : iR b ≠ 0 := iR_ne_zero hb0
  have hnz : iR nz ≠ 0 := iR_ne_zero nz_ne_zero
  have hy : phiEquiv (iR yP) = iR ny / iR nz := phiHom_y
  rw [hy] at heq
  have hmul : iR ((ny - yP * nz) * b) = iR (a * OMA.S_mo_487515.curve11a3 * nz) := by
    simp only [map_mul, map_sub]
    have h1 : iR ny / iR nz - iR yP = (iR ny - iR yP * iR nz) / iR nz := by
      field_simp [hnz]
    rw [h1] at heq
    have h2 := congrArg (fun z => z * (iR nz * iR b)) heq
    field_simp [hnz, hib] at h2
    rw [h2]
    ring
  have hpoly : (ny - yP * nz) * b = a * OMA.S_mo_487515.curve11a3 * nz :=
    IsFractionRing.injective R K (by simpa [iR_eq] using hmul)
  have hdvd : OMA.S_mo_487515.curve11a3 ∣ (ny - yP * nz) * b :=
    ⟨a * nz, by rw [hpoly]; ring⟩
  have hdvd1 : OMA.S_mo_487515.curve11a3 ∣ (ny - yP * nz) :=
    (curve11a3_prime.dvd_or_dvd hdvd).resolve_right hb
  exact not_dvd_of_eval ![0, (-1 : ℚ)] curve11a3_eval_0_neg1 (by simp [ny, nz, xP, yP]; norm_num)
    hdvd1

end OMA.P_mo_487515

theorem OMA.solution : type_of% @OMA.S_mo_487515.main := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨OMA.P_mo_487515.phiEquiv, ?_, ?_, ?_, ?_, ?_⟩
  · exact orderOf_eq_prime OMA.P_mo_487515.phiEquiv_pow_five OMA.P_mo_487515.phiEquiv_ne_one
  · intro i
    fin_cases i
    · exact ⟨OMA.P_mo_487515.nx, OMA.P_mo_487515.nz, OMA.P_mo_487515.not_dvd_nz,
        OMA.P_mo_487515.phiHom_x⟩
    · exact ⟨OMA.P_mo_487515.ny, OMA.P_mo_487515.nz, OMA.P_mo_487515.not_dvd_nz,
        OMA.P_mo_487515.phiHom_y⟩
  · intro i
    fin_cases i
    · exact ⟨OMA.P_mo_487515.nx4, OMA.P_mo_487515.nz4, OMA.P_mo_487515.not_dvd_nz4,
        OMA.P_mo_487515.phi4Hom_x⟩
    · exact ⟨OMA.P_mo_487515.ny4, OMA.P_mo_487515.nz4, OMA.P_mo_487515.not_dvd_nz4,
        OMA.P_mo_487515.phi4Hom_y⟩
  · exact ⟨-(OMA.P_mo_487515.yP * (OMA.P_mo_487515.xP + OMA.P_mo_487515.yP) *
        (OMA.P_mo_487515.xP - 1)),
      OMA.P_mo_487515.nz ^ 3,
      OMA.P_mo_487515.not_dvd_factor,
      OMA.P_mo_487515.not_dvd_nz_cubed,
      OMA.P_mo_487515.phiEquiv_curve⟩
  · exact OMA.P_mo_487515.phiEquiv_nontrivial_on_curve
