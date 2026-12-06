import OMAStatements.S_mo_487515

open OMA.S_mo_487515

private abbrev R := MvPolynomial (Fin 2) ℚ
private abbrev K := FractionRing R

private noncomputable def rx : R := MvPolynomial.X 0
private noncomputable def ry : R := MvPolynomial.X 1
private noncomputable def kx : K := algebraMap R K rx
private noncomputable def ky : K := algebraMap R K ry

private noncomputable def D1 : R := rx ^ 2 + rx * ry - rx - ry ^ 2 - 2 * ry
private noncomputable def Nx1 : R := (rx + ry) * (rx - ry - 1)
private noncomputable def Ny1 : R := ry * (ry + 1)

private noncomputable def Di : R := rx ^ 2 - rx * ry - 2 * rx - ry ^ 2 + 1
private noncomputable def Nxi : R := (rx + ry) * (rx - ry - 1)
private noncomputable def Nyi : R := -(rx - 1) * (rx - ry - 1)

private noncomputable def fx : K := algebraMap R K Nx1 / algebraMap R K D1
private noncomputable def fy : K := algebraMap R K Ny1 / algebraMap R K D1
private noncomputable def gx : K := algebraMap R K Nxi / algebraMap R K Di
private noncomputable def gy : K := algebraMap R K Nyi / algebraMap R K Di

private noncomputable def phi0 : R →ₐ[ℚ] K := MvPolynomial.aeval ![fx, fy]
private noncomputable def psi0 : R →ₐ[ℚ] K := MvPolynomial.aeval ![gx, gy]

private lemma r_ne_zero_of_eval {p : R} (v : Fin 2 → ℚ) (hv : MvPolynomial.eval v p ≠ 0) :
    p ≠ 0 := by
  intro hp
  rw [hp, map_zero] at hv
  exact hv rfl

private lemma k_ne_zero_of_eval {p : R} (v : Fin 2 → ℚ) (hv : MvPolynomial.eval v p ≠ 0) :
    algebraMap R K p ≠ 0 := by
  intro h
  exact r_ne_zero_of_eval v hv (IsFractionRing.injective R K (by simpa using h))

private lemma D1_k_ne : algebraMap R K D1 ≠ 0 :=
  k_ne_zero_of_eval ![0, -1] (by simp [D1, rx, ry]; norm_num)

private lemma Di_k_ne : algebraMap R K Di ≠ 0 :=
  k_ne_zero_of_eval ![0, 0] (by simp [Di, rx, ry])

private lemma not_dvd_of_eval {p q : R} (v : Fin 2 → ℚ)
    (hp : MvPolynomial.eval v p = 0) (hq : MvPolynomial.eval v q ≠ 0) : ¬ p ∣ q := by
  rintro ⟨c, hc⟩
  have := congrArg (MvPolynomial.eval v) hc
  simp [hp] at this
  exact hq this

private lemma phi0_rx : phi0 rx = fx := by simp [phi0, rx]
private lemma phi0_ry : phi0 ry = fy := by simp [phi0, ry]
private lemma psi0_rx : psi0 rx = gx := by simp [psi0, rx]
private lemma psi0_ry : psi0 ry = gy := by simp [psi0, ry]

private lemma psi0_D1_eq :
    psi0 D1 = algebraMap R K ((rx - 1) * (ry + 1) * (rx - ry - 1)) / algebraMap R K Di ^ 2 := by
  have hDi : algebraMap R K Di ≠ 0 := Di_k_ne
  simp only [D1, map_sub, map_add, map_mul, map_pow, map_ofNat]
  rw [psi0_rx, psi0_ry]
  simp only [gx, gy, Nxi, Nyi, Di, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg]
  field_simp [hDi]
  ring

private lemma psi0_D1_ne : psi0 D1 ≠ 0 := by
  rw [psi0_D1_eq]
  apply div_ne_zero
  · exact k_ne_zero_of_eval ![0, 0] (by simp [rx, ry])
  · exact pow_ne_zero 2 Di_k_ne

private lemma phi0_Di_eq :
    phi0 Di = algebraMap R K (-ry * (rx - 1) * (rx + ry)) / algebraMap R K D1 ^ 2 := by
  have hD1 : algebraMap R K D1 ≠ 0 := D1_k_ne
  simp only [Di, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
  rw [phi0_rx, phi0_ry]
  simp only [fx, fy]
  field_simp [hD1]
  simp only [Nx1, Ny1, D1, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg]
  ring

private lemma phi0_Di_ne : phi0 Di ≠ 0 := by
  rw [phi0_Di_eq]
  apply div_ne_zero
  · exact k_ne_zero_of_eval ![0, -1] (by simp [rx, ry])
  · exact pow_ne_zero 2 D1_k_ne

private lemma psi0_Nx1_div : psi0 Nx1 / psi0 D1 = kx := by
  have hDi : algebraMap R K Di ≠ 0 := Di_k_ne
  have hD1 : psi0 D1 ≠ 0 := psi0_D1_ne
  rw [div_eq_iff hD1]
  simp only [Nx1, D1, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
  rw [psi0_rx, psi0_ry]
  simp only [gx, gy]
  field_simp [hDi]
  simp only [Nxi, Nyi, Di, kx, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg]
  ring

private lemma psi0_Ny1_div : psi0 Ny1 / psi0 D1 = ky := by
  have hDi : algebraMap R K Di ≠ 0 := Di_k_ne
  have hD1 : psi0 D1 ≠ 0 := psi0_D1_ne
  rw [div_eq_iff hD1]
  simp only [Ny1, D1, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
  rw [psi0_rx, psi0_ry]
  simp only [gx, gy]
  field_simp [hDi]
  simp only [Nxi, Nyi, Di, ky, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg]
  ring

private lemma phi0_Nxi_div : phi0 Nxi / phi0 Di = kx := by
  have hD1 : algebraMap R K D1 ≠ 0 := D1_k_ne
  have hDi : phi0 Di ≠ 0 := phi0_Di_ne
  rw [div_eq_iff hDi]
  simp only [Nxi, Di, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
  rw [phi0_rx, phi0_ry]
  simp only [fx, fy]
  field_simp [hD1]
  simp only [Nx1, Ny1, D1, kx, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
  ring

private lemma phi0_Nyi_div : phi0 Nyi / phi0 Di = ky := by
  have hD1 : algebraMap R K D1 ≠ 0 := D1_k_ne
  have hDi : phi0 Di ≠ 0 := phi0_Di_ne
  rw [div_eq_iff hDi]
  simp only [Nyi, Di, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg]
  rw [phi0_rx, phi0_ry]
  simp only [fx, fy]
  field_simp [hD1]
  simp only [Nx1, Ny1, D1, ky, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
  ring

private lemma algebraMap_C (q : ℚ) : algebraMap R K (MvPolynomial.C q) = algebraMap ℚ K q := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ R K]

private lemma clear_denom_injective
    (a b d : R) (hd : algebraMap R K d ≠ 0)
    (h1 : R →ₐ[ℚ] K) (h2 : R →ₐ[ℚ] K)
    (hh1x : h1 rx = algebraMap R K a / algebraMap R K d)
    (hh1y : h1 ry = algebraMap R K b / algebraMap R K d)
    (hh2d : h2 d ≠ 0)
    (hh2x : h2 a / h2 d = kx)
    (hh2y : h2 b / h2 d = ky) :
    Function.Injective h1 := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  let n : ℕ := p.totalDegree
  let q : R := ∑ m ∈ p.support,
    MvPolynomial.C (p.coeff m) * a ^ (m 0) * b ^ (m 1) * d ^ (n - (m 0 + m 1))
  have hdeg : ∀ m ∈ p.support, m 0 + m 1 ≤ n := by
    intro m hm
    have hle : m.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
    have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    simpa [n, hsum] using hle
  have hq_k : algebraMap R K q = algebraMap R K d ^ n * h1 p := by
    conv_rhs => rw [p.as_sum]
    simp only [q, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle := hdeg m hm
    have hmon : h1 (MvPolynomial.monomial m (p.coeff m)) =
        algebraMap ℚ K (p.coeff m) * (algebraMap R K a / algebraMap R K d) ^ (m 0) *
          (algebraMap R K b / algebraMap R K d) ^ (m 1) := by
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp only [map_pow]
      change algebraMap ℚ K (p.coeff m) * (h1 rx ^ m 0 * h1 ry ^ m 1) = _
      rw [hh1x, hh1y, mul_assoc]
    rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, algebraMap_C, div_pow, div_pow]
    have hpow : algebraMap R K d ^ n =
        algebraMap R K d ^ (n - (m 0 + m 1)) * (algebraMap R K d ^ (m 0) * algebraMap R K d ^ (m 1)) := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hle]
    have hd0 : algebraMap R K d ^ m 0 ≠ 0 := pow_ne_zero _ hd
    have hd1 : algebraMap R K d ^ m 1 ≠ 0 := pow_ne_zero _ hd
    rw [hpow]
    field_simp [hd0, hd1]
  have hq_zero : q = 0 := by
    apply IsFractionRing.injective R K
    rw [hq_k, hp, mul_zero, map_zero]
  have h2q : h2 q = h2 d ^ n * algebraMap R K p := by
    conv_rhs => rw [p.as_sum]
    simp only [q, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle := hdeg m hm
    have hmon : algebraMap R K (MvPolynomial.monomial m (p.coeff m)) =
        algebraMap ℚ K (p.coeff m) * (h2 a / h2 d) ^ (m 0) * (h2 b / h2 d) ^ (m 1) := by
      rw [MvPolynomial.monomial_eq, map_mul, algebraMap_C, map_finsuppProd,
        Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      simp only [map_pow]
      change algebraMap ℚ K (p.coeff m) * (kx ^ m 0 * ky ^ m 1) = _
      rw [← hh2x, ← hh2y, mul_assoc]
    rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    have hC2 : h2 (MvPolynomial.C (p.coeff m)) = algebraMap ℚ K (p.coeff m) := by
      rw [← MvPolynomial.algebraMap_eq]; exact h2.commutes _
    rw [hC2, div_pow, div_pow]
    have hpow : h2 d ^ n = h2 d ^ (n - (m 0 + m 1)) * (h2 d ^ (m 0) * h2 d ^ (m 1)) := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hle]
    have hd0 : h2 d ^ m 0 ≠ 0 := pow_ne_zero _ hh2d
    have hd1 : h2 d ^ m 1 ≠ 0 := pow_ne_zero _ hh2d
    rw [hpow]
    field_simp [hd0, hd1]
  rw [hq_zero, map_zero] at h2q
  have hmul := eq_zero_or_eq_zero_of_mul_eq_zero h2q.symm
  rcases hmul with hdn | hp0
  · exact absurd hdn (pow_ne_zero _ hh2d)
  · exact IsFractionRing.injective R K (by simpa using hp0)

private lemma phi0_injective : Function.Injective phi0 :=
  clear_denom_injective Nx1 Ny1 D1 D1_k_ne phi0 psi0 phi0_rx phi0_ry psi0_D1_ne psi0_Nx1_div psi0_Ny1_div

private lemma psi0_injective : Function.Injective psi0 :=
  clear_denom_injective Nxi Nyi Di Di_k_ne psi0 phi0 psi0_rx psi0_ry phi0_Di_ne phi0_Nxi_div phi0_Nyi_div

private noncomputable def liftAlg (h : R →ₐ[ℚ] K) (hinj : Function.Injective h) : K →ₐ[ℚ] K :=
  let hg : ∀ y : nonZeroDivisors R, IsUnit (h.toRingHom y) := fun y =>
    IsUnit.mk0 _ (fun hy => nonZeroDivisors.ne_zero y.2 (hinj (by simpa using hy)))
  { toRingHom := IsLocalization.lift hg
    commutes' := fun q => by
      change IsLocalization.lift hg (algebraMap ℚ K q) = algebraMap ℚ K q
      conv_lhs => rw [← algebraMap_C]
      rw [IsLocalization.lift_eq hg, ← MvPolynomial.algebraMap_eq]
      exact h.commutes q }

private lemma liftAlg_algebraMap (h : R →ₐ[ℚ] K) (hinj : Function.Injective h) (p : R) :
    liftAlg h hinj (algebraMap R K p) = h p :=
  IsLocalization.lift_eq _ p

private lemma algHom_ext_K {a b : K →ₐ[ℚ] K}
    (hx : a kx = b kx) (hy : a ky = b ky) : a = b := by
  ext z
  have hring : a.toRingHom = b.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    apply RingHom.ext
    intro p
    have hcomp : a.comp (IsScalarTower.toAlgHom ℚ R K) = b.comp (IsScalarTower.toAlgHom ℚ R K) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · exact hx
      · exact hy
    exact AlgHom.congr_fun hcomp p
  exact RingHom.congr_fun hring z

private noncomputable def phi : K →ₐ[ℚ] K := liftAlg phi0 phi0_injective
private noncomputable def psi : K →ₐ[ℚ] K := liftAlg psi0 psi0_injective

private lemma phi_kx : phi kx = fx := liftAlg_algebraMap phi0 phi0_injective rx |>.trans phi0_rx
private lemma phi_ky : phi ky = fy := liftAlg_algebraMap phi0 phi0_injective ry |>.trans phi0_ry
private lemma phi_rx : phi (algebraMap R K rx) = fx := phi_kx
private lemma phi_ry : phi (algebraMap R K ry) = fy := phi_ky
private lemma psi_kx : psi kx = gx := liftAlg_algebraMap psi0 psi0_injective rx |>.trans psi0_rx
private lemma psi_ky : psi ky = gy := liftAlg_algebraMap psi0 psi0_injective ry |>.trans psi0_ry

private lemma phi_psi : phi.comp psi = AlgHom.id ℚ K := by
  apply algHom_ext_K
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, psi_kx, gx, map_div₀]
    rw [phi, liftAlg_algebraMap, liftAlg_algebraMap]
    exact phi0_Nxi_div
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, psi_ky, gy, map_div₀]
    rw [phi, liftAlg_algebraMap, liftAlg_algebraMap]
    exact phi0_Nyi_div

private lemma psi_phi : psi.comp phi = AlgHom.id ℚ K := by
  apply algHom_ext_K
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phi_kx, fx, map_div₀]
    rw [psi, liftAlg_algebraMap, liftAlg_algebraMap]
    exact psi0_Nx1_div
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, phi_ky, fy, map_div₀]
    rw [psi, liftAlg_algebraMap, liftAlg_algebraMap]
    exact psi0_Ny1_div

private noncomputable def cremona : K ≃ₐ[ℚ] K :=
  AlgEquiv.ofAlgHom phi psi phi_psi psi_phi

private lemma cremona_pow_four_eq_symm : cremona ^ 4 = cremona.symm := by
  have hD1 : algebraMap R K D1 ≠ 0 := D1_k_ne
  have hDi : algebraMap R K Di ≠ 0 := Di_k_ne
  have hD2 : algebraMap R K (rx ^ 2 + rx * ry + ry ^ 2 + ry) ≠ 0 :=
    k_ne_zero_of_eval ![1, 1] (by simp [rx, ry]; norm_num)
  have hD3 : algebraMap R K (rx ^ 2 - rx * ry - rx + ry ^ 2 + ry) ≠ 0 :=
    k_ne_zero_of_eval ![1, 1] (by simp [rx, ry])
  have hphi_ne : ∀ z : K, z ≠ 0 → phi z ≠ 0 := fun z hz => (map_ne_zero phi).mpr hz
  have hf2x : phi (phi kx) = algebraMap R K (rx * (rx + ry)) /
      algebraMap R K (rx ^ 2 + rx * ry + ry ^ 2 + ry) := by
    rw [phi_kx, fx, map_div₀, div_eq_div_iff (hphi_ne _ hD1) hD2]
    simp only [Nx1, D1, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    rw [phi_rx, phi_ry]
    simp only [fx, fy]
    field_simp [hD1]
    simp only [Nx1, Ny1, D1, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hf2y : phi (phi ky) = algebraMap R K (-(rx + ry) * (ry + 1)) /
      algebraMap R K (rx ^ 2 + rx * ry + ry ^ 2 + ry) := by
    rw [phi_ky, fy, map_div₀, div_eq_div_iff (hphi_ne _ hD1) hD2]
    simp only [Ny1, D1, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg]
    rw [phi_rx, phi_ry]
    simp only [fx, fy]
    field_simp [hD1]
    simp only [Nx1, Ny1, D1, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hf3x : phi (phi (phi kx)) = algebraMap R K (rx * (rx - ry - 1)) /
      algebraMap R K (rx ^ 2 - rx * ry - rx + ry ^ 2 + ry) := by
    rw [hf2x, map_div₀, div_eq_div_iff (hphi_ne _ hD2) hD3]
    simp only [map_sub, map_add, map_mul, map_pow, map_one]
    rw [phi_rx, phi_ry]
    simp only [fx, fy]
    field_simp [hD1]
    simp only [Nx1, Ny1, D1, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hf3y : phi (phi (phi ky)) = algebraMap R K (-rx * (rx - 1)) /
      algebraMap R K (rx ^ 2 - rx * ry - rx + ry ^ 2 + ry) := by
    rw [hf2y, map_div₀, div_eq_div_iff (hphi_ne _ hD2) hD3]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_neg]
    rw [phi_rx, phi_ry]
    simp only [fx, fy]
    field_simp [hD1]
    simp only [Nx1, Ny1, D1, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hf4x : phi (phi (phi (phi kx))) = gx := by
    rw [hf3x, gx, map_div₀, div_eq_div_iff (hphi_ne _ hD3) hDi]
    simp only [map_sub, map_add, map_mul, map_pow, map_one]
    rw [phi_rx, phi_ry]
    simp only [fx, fy]
    field_simp [hD1]
    simp only [Nx1, Ny1, D1, Nxi, Di, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hf4y : phi (phi (phi (phi ky))) = gy := by
    rw [hf3y, gy, map_div₀, div_eq_div_iff (hphi_ne _ hD3) hDi]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_neg]
    rw [phi_rx, phi_ry]
    simp only [fx, fy]
    field_simp [hD1]
    simp only [Nx1, Ny1, D1, Nyi, Di, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg]
    ring
  apply AlgEquiv.coe_toAlgHom_injective
  apply algHom_ext_K
  · change phi (phi (phi (phi kx))) = psi kx
    rw [hf4x, psi_kx]
  · change phi (phi (phi (phi ky))) = psi ky
    rw [hf4y, psi_ky]

private lemma orderOf_cremona : orderOf cremona = 5 := by
  have h5 : cremona ^ 5 = 1 := by
    calc cremona ^ 5 = cremona ^ 4 * cremona := pow_succ cremona 4
      _ = cremona.symm * cremona := by rw [cremona_pow_four_eq_symm]
      _ = 1 := by
        ext z
        exact AlgHom.congr_fun psi_phi z
  have hne : cremona ≠ 1 := by
    intro h
    have hy : phi ky = ky := AlgEquiv.congr_fun h ky
    rw [phi_ky] at hy
    have hD1 : algebraMap R K D1 ≠ 0 := D1_k_ne
    have heq : algebraMap R K Ny1 = algebraMap R K (ry * D1) := by
      rw [map_mul]
      exact (div_eq_iff hD1).mp hy
    have hR : Ny1 = ry * D1 := IsFractionRing.injective R K heq
    have hev := congrArg (MvPolynomial.eval ![0, -1]) hR
    simp [Ny1, D1, rx, ry] at hev
    norm_num at hev
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime h5 hne

private lemma prime_curve11a3 : Prime curve11a3 := by
  let sw : R ≃ₐ[ℚ] R := MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
  let e : R ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
    sw.trans (MvPolynomial.finSuccEquiv ℚ 1)
  have hsw0 : sw (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [sw]
  have hsw1 : sw (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [sw]
  have he0 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    simp only [e, AlgEquiv.trans_apply, hsw0]
    exact MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  have he1 : e (MvPolynomial.X 1) = Polynomial.X := by
    simp [e, hsw1, MvPolynomial.finSuccEquiv_X_zero]
  let Q1 : Polynomial (MvPolynomial (Fin 1) ℚ) :=
    Polynomial.X - Polynomial.C (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2)
  let Q : Polynomial (MvPolynomial (Fin 1) ℚ) :=
    Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2)
  have heP : e curve11a3 = Q := by
    simp only [curve11a3, Q, map_add, map_sub, map_pow, he0, he1]
    ring
  have hQprime : Prime Q := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    have hQmonic : Q.Monic := by
      have hdeg1 : Q1.degree < (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) ℚ)).degree := by
        calc Q1.degree
            ≤ max Polynomial.X.degree (Polynomial.C (MvPolynomial.X (0 : Fin 1) ^ 3 - MvPolynomial.X 0 ^ 2)).degree :=
              Polynomial.degree_sub_le _ _
          _ ≤ max 1 0 := max_le_max Polynomial.degree_X_le Polynomial.degree_C_le
          _ < 2 := by decide
          _ = (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) ℚ)).degree := by
              simp
      have hQeq : Q = Polynomial.X ^ 2 + Q1 := by
        simp only [Q, Q1]; ring
      rw [hQeq]
      exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
    have hQdeg : Q.natDegree = 2 := by
      have hdeg1 : Q1.natDegree < (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) ℚ)).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have h1 : Q1.natDegree ≤ 1 := by
          calc Q1.natDegree ≤ max Polynomial.X.natDegree (Polynomial.C (MvPolynomial.X (0 : Fin 1) ^ 3 - MvPolynomial.X 0 ^ 2)).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ max 1 0 := max_le_max Polynomial.natDegree_X_le (le_of_eq (Polynomial.natDegree_C _))
            _ = 1 := by decide
        omega
      have hQeq : Q = Polynomial.X ^ 2 + Q1 := by
        simp only [Q, Q1]; ring
      rw [hQeq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
    refine ⟨?_, ?_⟩
    · intro hunit
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := by
        intro h; rw [h, zero_mul] at hab; exact hQmonic.ne_zero hab
      have hb0 : b ≠ 0 := by
        intro h; rw [h, mul_zero] at hab; exact hQmonic.ne_zero hab
      have hdeg : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hQdeg]
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab]
        exact hQmonic.leadingCoeff
      have hau : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
      have hbu : IsUnit b.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by rw [mul_comm, hlc]⟩
      by_cases ha : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
        rw [Polynomial.leadingCoeff, ha] at hau
        exact Polynomial.isUnit_C.mpr hau
      · by_cases hb : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
          rw [Polynomial.leadingCoeff, hb] at hbu
          exact Polynomial.isUnit_C.mpr hbu
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          obtain ⟨u, hu⟩ := hau
          let r : MvPolynomial (Fin 1) ℚ := -(↑u⁻¹ * a.coeff 0)
          have haroot : a.eval r = 0 := by
            have haeq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
              ext k
              rcases k with _ | _ | k
              · simp
              · simp
              · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show a.natDegree < k + 2 by omega)]
            have hlc1 : a.coeff 1 = (u : MvPolynomial (Fin 1) ℚ) := by
              rw [hu, Polynomial.leadingCoeff, ha1]
            rw [haeq, hlc1]
            simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            rw [mul_neg, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
          have hQroot : Q.eval r = 0 := by
            rw [hab, Polynomial.eval_mul, haroot, zero_mul]
          have hr_eq : r ^ 2 + r = MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 := by
            simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C] at hQroot
            exact sub_eq_zero.mp hQroot
          let toPoly : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ :=
            MvPolynomial.aeval (fun _ => Polynomial.X)
          let h : Polynomial ℚ := toPoly r
          have hh : h ^ 2 + h = Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
            have := congrArg toPoly hr_eq
            simpa only [h, toPoly, map_add, map_sub, map_pow, MvPolynomial.aeval_X] using this
          have hdeg_rhs : (Polynomial.X ^ 3 - Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 3 := by
            have hlt : (-Polynomial.X ^ 2 : Polynomial ℚ).natDegree < (Polynomial.X ^ 3 : Polynomial ℚ).natDegree := by
              simp
            rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
              Polynomial.natDegree_X_pow]
          by_cases hh0 : h = 0
          · rw [hh0] at hh
            simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at hh
            have := congrArg Polynomial.natDegree hh
            rw [Polynomial.natDegree_zero, hdeg_rhs] at this
            omega
          · by_cases hd0 : h.natDegree = 0
            · have hle : (h ^ 2 + h).natDegree ≤ 0 := by
                calc (h ^ 2 + h).natDegree ≤ max (h ^ 2).natDegree h.natDegree := Polynomial.natDegree_add_le _ _
                  _ = max (2 * h.natDegree) h.natDegree := by rw [Polynomial.natDegree_pow]
                  _ = 0 := by rw [hd0]; simp
              rw [hh, hdeg_rhs] at hle
              omega
            · have hlt : h.natDegree < (h ^ 2).natDegree := by
                rw [Polynomial.natDegree_pow]
                omega
              have hdeg_lhs : (h ^ 2 + h).natDegree = 2 * h.natDegree := by
                rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_pow]
              rw [hh, hdeg_rhs] at hdeg_lhs
              omega
  refine ⟨fun h => hQprime.1 (by rw [← heP, h, map_zero]),
    fun h => hQprime.2.1 (by rw [← heP]; exact h.map e.toRingHom), fun a b hab => ?_⟩
  have hQ_dvd : Q ∣ e a * e b := by
    rw [← map_mul, ← heP]
    exact map_dvd e.toRingHom hab
  rcases hQprime.2.2 (e a) (e b) hQ_dvd with ha | hb
  · left
    have := map_dvd e.symm.toRingHom ha
    simpa [← heP] using this
  · right
    have := map_dvd e.symm.toRingHom hb
    simpa [← heP] using this

theorem OMA.solution : type_of% @OMA.S_mo_487515.main := by
  have hP0m1 : MvPolynomial.eval ![0, -1] curve11a3 = 0 := by
    simp [curve11a3]
  have hP00 : MvPolynomial.eval ![0, 0] curve11a3 = 0 := by
    simp [curve11a3]
  refine ⟨cremona, orderOf_cremona, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨Nx1, D1, not_dvd_of_eval ![0, -1] hP0m1 (by simp [D1, rx, ry]; norm_num), ?_⟩
      exact phi_kx
    · refine ⟨Ny1, D1, not_dvd_of_eval ![0, -1] hP0m1 (by simp [D1, rx, ry]; norm_num), ?_⟩
      exact phi_ky
  · intro i
    fin_cases i
    · refine ⟨Nxi, Di, not_dvd_of_eval ![0, 0] hP00 (by simp [Di, rx, ry]), ?_⟩
      exact psi_kx
    · refine ⟨Nyi, Di, not_dvd_of_eval ![0, 0] hP00 (by simp [Di, rx, ry]), ?_⟩
      exact psi_ky
  · refine ⟨-ry * (rx - 1) * (rx + ry), D1 ^ 3,
      not_dvd_of_eval ![0, -1] hP0m1 (by simp [rx, ry]),
      not_dvd_of_eval ![0, -1] hP0m1 (by simp [D1, rx, ry]; norm_num), ?_⟩
    have hD1 : algebraMap R K D1 ≠ 0 := D1_k_ne
    change phi (algebraMap R K curve11a3) = _
    simp only [curve11a3, map_add, map_sub, map_pow, map_mul, map_neg, map_one]
    change phi ky ^ 2 + phi ky - phi kx ^ 3 + phi kx ^ 2 = _
    rw [phi_kx, phi_ky]
    simp only [fx, fy]
    field_simp [hD1]
    simp only [Nx1, Ny1, D1, rx, ry, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  · rintro ⟨a, b, hb, heq⟩
    have hD1 : algebraMap R K D1 ≠ 0 := D1_k_ne
    have hbk : algebraMap R K b ≠ 0 := by
      intro h
      have hb0 : b = 0 := IsFractionRing.injective R K (by simpa using h)
      exact hb (hb0 ▸ dvd_zero _)
    change phi ky - ky = (algebraMap R K a / algebraMap R K b) * algebraMap R K curve11a3 at heq
    rw [phi_ky] at heq
    have hmul : algebraMap R K (b * (Ny1 - ry * D1)) = algebraMap R K (a * D1 * curve11a3) := by
      simp only [map_mul, map_sub]
      have h1 : algebraMap R K Ny1 / algebraMap R K D1 - algebraMap R K ry =
          algebraMap R K a / algebraMap R K b * algebraMap R K curve11a3 := heq
      field_simp [hD1, hbk] at h1
      linear_combination h1
    have hR : b * (Ny1 - ry * D1) = a * D1 * curve11a3 := IsFractionRing.injective R K hmul
    have hdvd : curve11a3 ∣ b * (Ny1 - ry * D1) := ⟨a * D1, by rw [hR]; ring⟩
    rcases prime_curve11a3.dvd_or_dvd hdvd with hdb | hdc
    · exact hb hdb
    · exact not_dvd_of_eval ![0, -1] hP0m1 (by simp [Ny1, D1, rx, ry]; norm_num) hdc
