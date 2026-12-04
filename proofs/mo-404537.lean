import OMAStatements.S_mo_404537

namespace OMA.P_mo_404537

open OMA.S_mo_404537 Matrix
open scoped MatrixGroups

theorem solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- Let P = range (fun c : Fˣ => c ^ n) ≤ Fˣ
  let powN : Fˣ →* Fˣ :=
    { toFun := fun c => c ^ n
      map_one' := one_pow n
      map_mul' := fun a b => mul_pow a b n }
  let P : Subgroup Fˣ := powN.range
  -- Map GL (Fin n) F →* Fˣ ⧸ P via det followed by QuotientGroup.mk' P
  let detQ : GL (Fin n) F →* Fˣ ⧸ P := (QuotientGroup.mk' P).comp GeneralLinearGroup.det
  -- Kernel of detQ contains center of GL (Fin n) F (scalar matrices c • 1 have det c^n ∈ P)
  have hcenter_le : Subgroup.center (GL (Fin n) F) ≤ detQ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk (GeneralLinearGroup.det g) = 1
    rw [QuotientGroup.eq_one_iff]
    rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hg
    obtain ⟨c, hc⟩ := hg
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hdet0 : (g : Matrix (Fin n) (Fin n) F).det = 0 := by
        rw [← hc, hc0, map_zero, det_zero]
      exact (GeneralLinearGroup.det g).ne_zero (by simpa [GeneralLinearGroup.val_det_apply] using hdet0)
    refine ⟨Units.mk0 c hc_ne, ?_⟩
    change (Units.mk0 c hc_ne) ^ n = GeneralLinearGroup.det g
    ext
    have hval : (g : Matrix (Fin n) (Fin n) F) = c • (1 : Matrix (Fin n) (Fin n) F) := by
      rw [← hc]
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
    simp only [GeneralLinearGroup.val_det_apply, hval, det_smul, det_one, mul_one,
      Fintype.card_fin, Units.val_pow_eq_pow_val, Units.val_mk0]
  -- Lift detQ to φ : PGL(Fin n, F) →* Fˣ ⧸ P
  let φ : PGL(Fin n, F) →* Fˣ ⧸ P := QuotientGroup.lift _ detQ hcenter_le
  -- φ is surjective because det : GL → Fˣ is surjective!
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    -- Diagonal matrix diag(u, 1, ..., 1) has det = u
    let d : Fin n → Fˣ := fun i => if i = ⟨0, hn⟩ then u else 1
    let g : GL (Fin n) F :=
      Units.mk (Matrix.diagonal fun i => (d i : F)) (Matrix.diagonal fun i => ((d i)⁻¹ : F))
        (by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases h : i = j
          · subst h; simp
          · simp [h])
        (by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases h : i = j
          · subst h; simp
          · simp [h])
    refine ⟨QuotientGroup.mk g, ?_⟩
    change QuotientGroup.mk (GeneralLinearGroup.det g) = QuotientGroup.mk u
    congr 1
    ext
    simp only [g, GeneralLinearGroup.val_det_apply, det_diagonal, d]
    rw [Finset.prod_eq_single ⟨0, hn⟩]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Kernel of φ equals (ProjectiveSpecialLinearGroup.toPGL).range!
  have hker : φ.ker = (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range := by
    ext x
    obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    change QuotientGroup.mk (GeneralLinearGroup.det g) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨c, hc⟩
      -- c ^ n = det g, so det (c⁻¹ • g) = 1
      let s : SpecialLinearGroup (Fin n) F :=
        ⟨(c⁻¹ : F) • (g : Matrix (Fin n) (Fin n) F), by
          rw [det_smul, Fintype.card_fin]
          have hdet : (g : Matrix (Fin n) (Fin n) F).det = (c : F) ^ n := by
            have h1 : (c ^ n : Fˣ) = GeneralLinearGroup.det g := hc
            have h2 := congrArg Units.val h1
            simpa [GeneralLinearGroup.val_det_apply] using h2.symm
          rw [hdet, ← mul_pow, inv_mul_cancel₀ c.ne_zero, one_pow]⟩
      refine ⟨QuotientGroup.mk s, ?_⟩
      rw [ProjectiveSpecialLinearGroup.toPGL_mk]
      symm
      change QuotientGroup.mk (s := Subgroup.center (GL (Fin n) F)) g =
        QuotientGroup.mk (s := Subgroup.center (GL (Fin n) F)) (SpecialLinearGroup.toGL s)
      rw [QuotientGroup.eq]
      rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
      refine ⟨(c : F)⁻¹, ?_⟩
      ext i j
      simp only [s, SpecialLinearGroup.toGL, Matrix.mul_smul, Matrix.scalar_apply, Units.val_mul,
        Matrix.smul_apply, smul_eq_mul, Units.inv_mul, Units.val_one]
      by_cases hij : i = j <;> simp [hij]
    · rintro ⟨y, hy⟩
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective y
      rw [ProjectiveSpecialLinearGroup.toPGL_mk] at hy
      have hmem : (SpecialLinearGroup.toGL s)⁻¹ * g ∈ Subgroup.center (GL (Fin n) F) :=
        QuotientGroup.eq.mp hy
      rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc_ne : c ≠ 0 := by
        intro hc0
        have hdet0 : (((SpecialLinearGroup.toGL s)⁻¹ * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det = 0 := by
          rw [← hc, hc0, map_zero, det_zero]
        exact (GeneralLinearGroup.det ((SpecialLinearGroup.toGL s)⁻¹ * g)).ne_zero
          (by simpa [GeneralLinearGroup.val_det_apply] using hdet0)
      refine ⟨Units.mk0 c hc_ne, ?_⟩
      change (Units.mk0 c hc_ne) ^ n = GeneralLinearGroup.det g
      ext
      have hdet_eq : (((SpecialLinearGroup.toGL s)⁻¹ * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det = c ^ n := by
        have hsc : Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) F) := by
          ext i j; by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
        rw [← hc, hsc, det_smul, det_one, mul_one, Fintype.card_fin]
      have hs_det : (SpecialLinearGroup.toGL s : Matrix (Fin n) (Fin n) F).det = 1 := s.2
      have hmul_det : (((SpecialLinearGroup.toGL s)⁻¹ * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
          (g : Matrix (Fin n) (Fin n) F).det := by
        rw [Units.val_mul, det_mul]
        have hinv : (((SpecialLinearGroup.toGL s)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det = 1 := by
          have h1 : (((SpecialLinearGroup.toGL s)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det *
              (SpecialLinearGroup.toGL s : Matrix (Fin n) (Fin n) F).det = 1 := by
            rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
          rw [hs_det, mul_one] at h1
          exact h1
        rw [hinv, one_mul]
      simp only [GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val, Units.val_mk0]
      rw [← hmul_det, hdet_eq]
  -- So range.index = φ.ker.index = Nat.card (Fˣ ⧸ P) = P.index!
  rw [← hker]
  have hidx1 : φ.ker.index = Nat.card (Fˣ ⧸ P) := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
  rw [hidx1, ← Subgroup.index_eq_card]
  -- Compute P.index = gcd(n, |Fˣ|) for cyclic group Fˣ!
  have hcard_units : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [← hcard_units]
  -- P = powN.range, so |Fˣ| = |P| * P.index and |Fˣ| = |P| * |powN.ker| => P.index = |powN.ker|
  have hP_idx : P.index = Nat.card powN.ker := by
    have h1 := Subgroup.card_mul_index P
    have h2 : Nat.card powN.ker * Nat.card P = Nat.card Fˣ := by
      have h3 := Subgroup.card_mul_index powN.ker
      have h4 : powN.ker.index = Nat.card P := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange powN).toEquiv
      rw [h4] at h3
      exact h3
    have hP_pos : 0 < Nat.card P := Nat.card_pos
    nlinarith
  rw [hP_idx]
  -- For cyclic group Fˣ of order m = Nat.card Fˣ, |{x : x^n = 1}| = gcd(n, m)!
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = Nat.card Fˣ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
  set m := Nat.card Fˣ
  have hm_pos : 0 < m := Nat.card_pos
  have hker_card : Nat.card powN.ker = n.gcd m := by
    -- Bijection between Fin (n.gcd m) and powN.ker via k ↦ g ^ (k * (m / gcd n m))
    set d := n.gcd m
    set q := m / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hn
    have hdq : d * q = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
    have hbij : Function.Bijective (fun k : Fin d =>
        (⟨g ^ (k.val * q), by
          rw [MonoidHom.mem_ker]
          change (g ^ (k.val * q)) ^ n = 1
          rw [← pow_mul]
          have hdvd : m ∣ k.val * q * n := by
            obtain ⟨r, hr⟩ := Nat.gcd_dvd_left n m
            refine ⟨k.val * r, ?_⟩
            calc k.val * q * n = k.val * q * (d * r) := by rw [hr]
              _ = (d * q) * (k.val * r) := by ring
              _ = m * (k.val * r) := by rw [hdq]
          rw [← hord_g] at hdvd
          exact orderOf_dvd_iff_pow_eq_one.mp hdvd⟩ : powN.ker)) := by
      constructor
      · intro k₁ k₂ h
        have hpow : g ^ (k₁.val * q) = g ^ (k₂.val * q) := congrArg Subtype.val h
        have hlt1 : k₁.val * q < orderOf g := by
          rw [hord_g, ← hdq]
          exact Nat.mul_lt_mul_of_pos_right k₁.isLt (Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_right n m)) hd_pos)
        have hlt2 : k₂.val * q < orderOf g := by
          rw [hord_g, ← hdq]
          exact Nat.mul_lt_mul_of_pos_right k₂.isLt (Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_right n m)) hd_pos)
        have heq_mul : k₁.val * q = k₂.val * q := by
          have hmod : k₁.val * q ≡ k₂.val * q [MOD orderOf g] := pow_inj_mod.mp hpow
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_right n m)) hd_pos
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos heq_mul)
      · rintro ⟨x, hx⟩
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        let r : ℕ := (j % (m : ℤ)).toNat
        have hr_lt : r < m := by
          have h1 : 0 ≤ j % (m : ℤ) := Int.emod_nonneg j (by omega)
          have h2 : j % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos j (by omega)
          omega
        have hr_eq : g ^ (r : ℕ) = g ^ j := by
          rw [← zpow_natCast]
          have hmod : (r : ℤ) = j % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))
          rw [hmod]
          have hdiv : j = (m : ℤ) * (j / (m : ℤ)) + j % (m : ℤ) := (Int.mul_ediv_add_emod j m).symm
          conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, ← hord_g, pow_orderOf_eq_one,
            one_zpow, one_mul]
          rw [← hord_g]
        have hdvd_r : m ∣ r * n := by
          have h1 : g ^ (r * n) = 1 := by
            rw [pow_mul, hr_eq]
            change (g ^ j) ^ n = 1
            exact hx
          rw [← hord_g]
          exact orderOf_dvd_iff_pow_eq_one.mpr h1
        have hq_dvd_r : q ∣ r := by
          have hcop : Nat.Coprime q (n / d) := by
            have hd_pos' : 0 < Nat.gcd m n := by rw [Nat.gcd_comm]; exact hd_pos
            have := Nat.coprime_div_gcd_div_gcd hd_pos'
            simpa only [Nat.gcd_comm m n] using this
          have hq_dvd_rn : q ∣ r * (n / d) := by
            obtain ⟨t, ht⟩ := hdvd_r
            refine ⟨t, ?_⟩
            have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
            have h1 : d * (r * (n / d)) = d * (q * t) := by
              calc d * (r * (n / d)) = r * (d * (n / d)) := by ring
                _ = r * n := by rw [hdn]
                _ = m * t := ht
                _ = (d * q) * t := by rw [hdq]
                _ = d * (q * t) := by ring
            exact Nat.eq_of_mul_eq_mul_left hd_pos h1
          exact (hcop.dvd_of_dvd_mul_right hq_dvd_rn)
        obtain ⟨k, hk⟩ := hq_dvd_r
        have hk_lt : k < d := by
          have : q * k < q * d := by rw [← hk, mul_comm q d, hdq]; exact hr_lt
          exact Nat.lt_of_mul_lt_mul_left this
        refine ⟨⟨k, hk_lt⟩, Subtype.ext ?_⟩
        dsimp only
        rw [mul_comm k q, ← hk, hr_eq]
    have hcard := Nat.card_congr (Equiv.ofBijective _ hbij)
    simpa using hcard.symm
  exact hker_card

end OMA.P_mo_404537

theorem OMA.solution : type_of% @OMA.S_mo_404537.main :=
  OMA.P_mo_404537.solution
