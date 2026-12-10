import OMAStatements.S_mo_418855

open OMA.S_mo_418855 Matrix

abbrev EE (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev TT {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : EE d →L[ℝ] EE d :=
  toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A

def SS (d : ℕ) (L : Set (EE d)) (i : ℕ) : Set ℝ :=
  {r : ℝ | ∃ v : Fin i → EE d, (∀ j, v j ∈ L) ∧ LinearIndependent ℝ v ∧ ∀ j, ‖v j‖ ≤ r}

lemma TT_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : TT (A * B) = TT A * TT B := map_mul _ _ _

lemma TT_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (v : EE d) :
    TT (A * B) v = TT A (TT B v) := by
  rw [TT_mul]; rfl

lemma lattice_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    lattice d (A * B) = TT A '' lattice d B := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨WithLp.toLp 2 (B.mulVec (fun j => (n j : ℝ))), ⟨n, rfl⟩, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    simp [Matrix.mulVec_mulVec]

lemma TT_inj {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (h : B * A = 1) : Function.Injective (TT A) := by
  intro x y hxy
  have h1 : TT B (TT A x) = x := by
    rw [← TT_mul_apply, h]; simp
  have h2 : TT B (TT A y) = y := by
    rw [← TT_mul_apply, h]; simp
  rw [← h1, ← h2, hxy]

lemma one_le_mul_norm {d : ℕ} (hd : 1 ≤ d) (A B : Matrix (Fin d) (Fin d) ℝ) (h : B * A = 1) :
    1 ≤ ‖TT B‖ * ‖TT A‖ := by
  have h1 : TT B * TT A = 1 := by rw [← TT_mul, h]; exact map_one _
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  calc (1 : ℝ) = ‖(1 : EE d →L[ℝ] EE d)‖ := (norm_one).symm
    _ = ‖TT B * TT A‖ := by rw [h1]
    _ ≤ ‖TT B‖ * ‖TT A‖ := norm_mul_le _ _

lemma SS_bdd {d i : ℕ} (hi : 1 ≤ i) (L : Set (EE d)) : BddBelow (SS d L i) := by
  refine ⟨0, ?_⟩
  rintro r ⟨v, _, _, hr⟩
  exact (norm_nonneg _).trans (hr ⟨0, hi⟩)

lemma SS_map {d i : ℕ} (T : EE d →L[ℝ] EE d) (hT : Function.Injective T) (L L' : Set (EE d))
    (hL : ∀ x ∈ L, T x ∈ L') (r : ℝ) (hr : r ∈ SS d L i) : ‖T‖ * r ∈ SS d L' i := by
  obtain ⟨v, hmem, hli, hn⟩ := hr
  refine ⟨fun j => T (v j), fun j => hL _ (hmem j), ?_, fun j => ?_⟩
  · have := hli.map' (T : EE d →ₗ[ℝ] EE d) (LinearMap.ker_eq_bot.mpr hT)
    exact this
  · calc ‖T (v j)‖ ≤ ‖T‖ * ‖v j‖ := T.le_opNorm _
      _ ≤ ‖T‖ * r := mul_le_mul_of_nonneg_left (hn j) (norm_nonneg _)

lemma lam_le {d i : ℕ} (hi : 1 ≤ i) (T : EE d →L[ℝ] EE d) (hT : Function.Injective T)
    (L L' : Set (EE d)) (hL : ∀ x ∈ L, T x ∈ L') (hne : (SS d L i).Nonempty) (hc : 0 < ‖T‖) :
    succMin d L' i ≤ ‖T‖ * succMin d L i := by
  have key : succMin d L' i / ‖T‖ ≤ succMin d L i := by
    apply le_csInf hne
    intro r hr
    rw [div_le_iff₀ hc, mul_comm]
    exact csInf_le (SS_bdd hi L') (SS_map T hT L L' hL r hr)
  rw [div_le_iff₀ hc] at key
  linarith

lemma basis_mem {d : ℕ} (k : Fin d) : (EuclideanSpace.basisFun (Fin d) ℝ) k ∈ lattice d 1 := by
  refine ⟨fun j => if j = k then 1 else 0, ?_⟩
  ext j
  simp [EuclideanSpace.basisFun_apply, Matrix.one_mulVec]

lemma SS_one_mem {d i : ℕ} (hid : i ≤ d) : (1 : ℝ) ∈ SS d (lattice d 1) i := by
  refine ⟨fun j => (EuclideanSpace.basisFun (Fin d) ℝ) (Fin.castLE hid j), fun j => basis_mem _, ?_,
    fun j => ?_⟩
  · exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent.comp _
      (Fin.castLE_injective hid)
  · exact ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _).le

lemma SS_lattice_nonempty {d i : ℕ} (hid : i ≤ d) (A A' : Matrix (Fin d) (Fin d) ℝ) (h : A' * A = 1) :
    (SS d (lattice d A) i).Nonempty := by
  refine ⟨_, SS_map (TT A) (TT_inj A A' h) (lattice d 1) (lattice d A) ?_ 1 (SS_one_mem hid)⟩
  intro x hx
  have := lattice_mul A 1
  rw [mul_one] at this
  rw [this]
  exact ⟨x, hx, rfl⟩

lemma one_le_lam_one {d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) : 1 ≤ succMin d (lattice d 1) i := by
  apply le_csInf ⟨1, SS_one_mem hid⟩
  rintro r ⟨v, hmem, hli, hr⟩
  have hv0 : v ⟨0, hi⟩ ≠ 0 := hli.ne_zero _
  obtain ⟨n, hn⟩ := hmem ⟨0, hi⟩
  have hk : ∃ k, n k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv0
    rw [hn]
    ext j
    simp [hcon]
  obtain ⟨k, hk⟩ := hk
  have h1 : (1 : ℝ) ≤ |(n k : ℝ)| := by
    have : (1 : ℤ) ≤ |n k| := Int.one_le_abs hk
    exact_mod_cast this
  have h2 : ‖v ⟨0, hi⟩ k‖ ≤ ‖v ⟨0, hi⟩‖ := PiLp.norm_apply_le _ k
  have h3 : v ⟨0, hi⟩ k = (n k : ℝ) := by
    rw [hn]; simp
  rw [h3, Real.norm_eq_abs] at h2
  exact h1.trans (h2.trans (hr _))

lemma lam_pos {d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) (A A' : Matrix (Fin d) (Fin d) ℝ)
    (h : A' * A = 1) (h' : A * A' = 1) : 0 < succMin d (lattice d A) i := by
  have hd : 1 ≤ d := hi.trans hid
  have hc : 0 < ‖TT A'‖ := by
    have h1 := one_le_mul_norm hd A' A h'
    rcases (norm_nonneg (TT A')).lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2] at h1; linarith
  have key := lam_le hi (TT A') (TT_inj A' A h') (lattice d A) (lattice d 1) (by
      intro x hx
      have := lattice_mul A' A
      rw [h] at this
      rw [this]
      exact ⟨x, hx, rfl⟩) (SS_lattice_nonempty hid A A' h) hc
  have h1 := one_le_lam_one (d := d) hi hid
  by_contra hneg
  have : succMin d (lattice d A) i ≤ 0 := not_lt.mp hneg
  have : ‖TT A'‖ * succMin d (lattice d A) i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) this
  linarith

lemma lat_of_eq {d : ℕ} {A B : SpecialLinearGroup (Fin d) ℝ} (h : A = B) :
    lattice d (A : Matrix (Fin d) (Fin d) ℝ) = lattice d (B : Matrix (Fin d) (Fin d) ℝ) := by
  rw [h]

lemma coe_mul' {d : ℕ} (A B : SpecialLinearGroup (Fin d) ℝ) :
    ((A * B : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
      = (A : Matrix (Fin d) (Fin d) ℝ) * (B : Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.SpecialLinearGroup.coe_mul A B

lemma compare {d i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d) (g H : SpecialLinearGroup (Fin d) ℝ) :
    |Real.log (succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i)
      - Real.log (succMin d (lattice d (H : Matrix (Fin d) (Fin d) ℝ)) i)| ≤ distortion d (g * H⁻¹) := by
  have hd : 1 ≤ d := hi1.trans hid
  obtain ⟨x, hx⟩ : ∃ x : SpecialLinearGroup (Fin d) ℝ, x = g * H⁻¹ := ⟨_, rfl⟩
  rw [← hx]
  have hgx : g = x * H := by rw [hx]; simp
  have hHx : H = x⁻¹ * g := by rw [hx]; simp
  have m1 : ((x : Matrix (Fin d) (Fin d) ℝ)) * ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [← coe_mul', mul_inv_cancel]; rfl
  have m2 : ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) * ((x : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    rw [← coe_mul', inv_mul_cancel]; rfl
  have n1 : ((H : Matrix (Fin d) (Fin d) ℝ)) * ((H⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [← coe_mul', mul_inv_cancel]; rfl
  have n2 : ((H⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) * ((H : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    rw [← coe_mul', inv_mul_cancel]; rfl
  have k1 : ((g : Matrix (Fin d) (Fin d) ℝ)) * ((g⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [← coe_mul', mul_inv_cancel]; rfl
  have k2 : ((g⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) * ((g : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    rw [← coe_mul', inv_mul_cancel]; rfl
  have e1 : lattice d (g : Matrix (Fin d) (Fin d) ℝ) = TT (x : Matrix (Fin d) (Fin d) ℝ) '' lattice d (H : Matrix (Fin d) (Fin d) ℝ) := by
    exact (lat_of_eq hgx).trans (by rw [coe_mul', lattice_mul])
  have e2 : lattice d (H : Matrix (Fin d) (Fin d) ℝ) = TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) '' lattice d (g : Matrix (Fin d) (Fin d) ℝ) := by
    exact (lat_of_eq hHx).trans (by rw [coe_mul', lattice_mul])
  have pH := lam_pos hi1 hid _ _ n2 n1
  have pg := lam_pos hi1 hid _ _ k2 k1
  have c1 : 0 < ‖TT (x : Matrix (Fin d) (Fin d) ℝ)‖ := by
    have := one_le_mul_norm hd _ _ m2
    have h0 : 0 ≤ ‖TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ := norm_nonneg _
    rcases (norm_nonneg (TT (x : Matrix (Fin d) (Fin d) ℝ))).lt_or_eq with h | h
    · exact h
    · rw [← h] at this; linarith
  have c2 : 0 < ‖TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ := by
    have := one_le_mul_norm hd _ _ m1
    rcases (norm_nonneg (TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))).lt_or_eq with h | h
    · exact h
    · rw [← h] at this; linarith
  have i1 := lam_le hi1 (TT (x : Matrix (Fin d) (Fin d) ℝ)) (TT_inj _ _ m2)
    (lattice d (H : Matrix (Fin d) (Fin d) ℝ)) (lattice d (g : Matrix (Fin d) (Fin d) ℝ))
    (by intro y hy; rw [e1]; exact ⟨y, hy, rfl⟩) (SS_lattice_nonempty hid _ _ n2) c1
  have i2 := lam_le hi1 (TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) (TT_inj _ _ m1)
    (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) (lattice d (H : Matrix (Fin d) (Fin d) ℝ))
    (by intro y hy; rw [e2]; exact ⟨y, hy, rfl⟩) (SS_lattice_nonempty hid _ _ k2) c2
  have l1 : Real.log (succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i)
      ≤ distortion d x + Real.log (succMin d (lattice d (H : Matrix (Fin d) (Fin d) ℝ)) i) := by
    calc Real.log (succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i)
        ≤ Real.log (‖TT (x : Matrix (Fin d) (Fin d) ℝ)‖ * succMin d (lattice d (H : Matrix (Fin d) (Fin d) ℝ)) i) :=
          Real.log_le_log pg i1
      _ = Real.log ‖TT (x : Matrix (Fin d) (Fin d) ℝ)‖ + Real.log (succMin d (lattice d (H : Matrix (Fin d) (Fin d) ℝ)) i) :=
          Real.log_mul c1.ne' pH.ne'
      _ ≤ _ := by
          gcongr
          exact Real.log_le_log c1 (le_max_left _ _)
  have l2 : Real.log (succMin d (lattice d (H : Matrix (Fin d) (Fin d) ℝ)) i)
      ≤ distortion d x + Real.log (succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i) := by
    calc Real.log (succMin d (lattice d (H : Matrix (Fin d) (Fin d) ℝ)) i)
        ≤ Real.log (‖TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ * succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i) :=
          Real.log_le_log pH i2
      _ = Real.log ‖TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ + Real.log (succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i) :=
          Real.log_mul c2.ne' pg.ne'
      _ ≤ _ := by
          gcongr
          exact Real.log_le_log c2 (le_max_right _ _)
  rw [abs_le]
  constructor <;> linarith

lemma lat_sub {d : ℕ} (h : Matrix (Fin d) (Fin d) ℝ) (γ : SpecialLinearGroup (Fin d) ℤ) :
    lattice d (h * ((SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SpecialLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ)) ⊆ lattice d h := by
  rintro x ⟨n, rfl⟩
  refine ⟨fun j => ((γ : Matrix (Fin d) (Fin d) ℤ).mulVec n) j, ?_⟩
  congr 1
  rw [← Matrix.mulVec_mulVec]
  congr 1
  rw [SpecialLinearGroup.map_apply_coe]
  ext j
  have := RingHom.map_mulVec (Int.castRingHom ℝ) (γ : Matrix (Fin d) (Fin d) ℤ) n j
  simpa [Function.comp_def] using this.symm

lemma lat_gamma {d : ℕ} (h : SpecialLinearGroup (Fin d) ℝ) (γ : SpecialLinearGroup (Fin d) ℤ) :
    lattice d ((h * SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SpecialLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ) = lattice d (h : Matrix (Fin d) (Fin d) ℝ) := by
  apply Set.Subset.antisymm
  · rw [coe_mul']; exact lat_sub _ γ
  · have := lat_sub (d := d) ((h * SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SpecialLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ) γ⁻¹
    intro x hx
    have e : (h * SpecialLinearGroup.map (Int.castRingHom ℝ) γ * SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹ : SpecialLinearGroup (Fin d) ℝ) = h := by
      rw [mul_assoc, ← map_mul]; simp
    have e2 : ((h * SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SpecialLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) * ((SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) = (h : Matrix (Fin d) (Fin d) ℝ) := by
      rw [← coe_mul', e]
    rw [e2] at this
    exact this hx

theorem partA : ∀ (d i : ℕ), 1 ≤ i → i ≤ d → ∀ g h : SpecialLinearGroup (Fin d) ℝ,
      |Real.log (succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i)
        - Real.log (succMin d (lattice d (h : Matrix (Fin d) (Fin d) ℝ)) i)| ≤ rho d g h := by
  intro d i hi1 hid g h
  unfold rho
  apply le_ciInf
  intro γ
  have := compare hi1 hid g (h * SpecialLinearGroup.map (Int.castRingHom ℝ) γ)
  rwa [lat_gamma] at this

noncomputable def dgf {d : ℕ} (a : ℝ) : Fin d → ℝ :=
  fun j => if j.val = 0 then a else if j.val = 1 then a⁻¹ else 1

lemma dgf_det {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : a ≠ 0) : (diagonal (dgf (d := d) a)).det = 1 := by
  rw [det_diagonal]
  rw [Finset.prod_eq_mul (s := Finset.univ) (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩
    (by simp [Fin.ext_iff]) (fun c _ hc => ?_) (by simp) (by simp)]
  · simp [dgf, ha]
  · have h0 : c.val ≠ 0 := fun h => hc.1 (Fin.ext h)
    have h1 : c.val ≠ 1 := fun h => hc.2 (Fin.ext h)
    simp [dgf, h0, h1]

noncomputable def Dg {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (ha : a ≠ 0) : SpecialLinearGroup (Fin d) ℝ :=
  ⟨diagonal (dgf a), dgf_det hd ha⟩

lemma Dg_mul {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Dg hd a ha * Dg hd b hb = Dg hd (a * b) (mul_ne_zero ha hb) := by
  apply Subtype.ext
  rw [coe_mul']
  simp only [Dg]
  rw [diagonal_mul_diagonal]
  congr 1
  funext j
  simp only [dgf]
  split_ifs
  · rfl
  · rw [_root_.mul_inv_rev, mul_comm]
  · norm_num

lemma Dg_one {d : ℕ} (hd : 2 ≤ d) : Dg hd 1 one_ne_zero = 1 := by
  apply Subtype.ext
  simp only [Dg]
  have : dgf (d := d) (1 : ℝ) = fun _ => 1 := by
    funext j; simp [dgf]
  rw [this]
  exact diagonal_one

lemma Dg_inv {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (ha : a ≠ 0) :
    (Dg hd a ha)⁻¹ = Dg hd a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  rw [Dg_mul]
  simp only [mul_inv_cancel₀ ha]
  exact Dg_one hd

lemma TT_diag_le {d : ℕ} (f : Fin d → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ j, |f j| ≤ M) :
    ‖TT (diagonal f)‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun v => ?_)
  have hj : ∀ j, (TT (diagonal f) v) j = f j * v j := by
    intro j
    simp [mulVec_diagonal]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ j, ‖(TT (diagonal f) v) j‖ ^ 2)
      ≤ Real.sqrt (∑ j, (M * ‖v j‖) ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro j _
        rw [hj, norm_mul, Real.norm_eq_abs]
        have h0 : 0 ≤ ‖v j‖ := norm_nonneg _
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hf j) h0) 2
    _ = M * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
        have : ∑ j, (M * ‖v j‖) ^ 2 = M ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [this, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

lemma TT_Dg_le {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (ha : a ≠ 0) (M : ℝ) (h1 : 1 ≤ M) (h2 : |a| ≤ M)
    (h3 : |a⁻¹| ≤ M) : ‖TT ((Dg hd a ha : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ ≤ M := by
  apply TT_diag_le _ M (by linarith)
  intro j
  simp only [dgf]
  split_ifs
  · exact h2
  · exact h3
  · simpa using h1

lemma one_le_max {d : ℕ} (hd : 1 ≤ d) (x : SpecialLinearGroup (Fin d) ℝ) :
    1 ≤ max ‖TT (x : Matrix (Fin d) (Fin d) ℝ)‖
      ‖TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ := by
  have m1 : ((x : Matrix (Fin d) (Fin d) ℝ)) * ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [← coe_mul', mul_inv_cancel]; rfl
  have h := one_le_mul_norm hd _ _ m1
  by_contra hcon
  push Not at hcon
  have a1 : ‖TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ < 1 := lt_of_le_of_lt (le_max_right _ _) hcon
  have a2 : ‖TT (x : Matrix (Fin d) (Fin d) ℝ)‖ < 1 := lt_of_le_of_lt (le_max_left _ _) hcon
  have b1 := norm_nonneg (TT ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))
  have b2 := norm_nonneg (TT (x : Matrix (Fin d) (Fin d) ℝ))
  nlinarith

lemma distortion_nonneg {d : ℕ} (hd : 1 ≤ d) (x : SpecialLinearGroup (Fin d) ℝ) : 0 ≤ distortion d x :=
  Real.log_nonneg (one_le_max hd x)

lemma TT_inj_SL {d : ℕ} (x : SpecialLinearGroup (Fin d) ℝ) :
    Function.Injective (TT (x : Matrix (Fin d) (Fin d) ℝ)) := by
  apply TT_inj _ ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
  rw [← coe_mul', inv_mul_cancel]; rfl

lemma mem_lat_of_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∀ x ∈ lattice d 1, TT A x ∈ lattice d A := by
  intro x hx
  have := lattice_mul A 1
  rw [mul_one] at this
  rw [this]
  exact ⟨x, hx, rfl⟩

lemma rho_nonneg {d : ℕ} (hd : 1 ≤ d) (g h : SpecialLinearGroup (Fin d) ℝ) : 0 ≤ rho d g h := by
  unfold rho
  exact Real.iInf_nonneg (fun γ => distortion_nonneg hd _)

lemma rho_le {d : ℕ} (hd : 1 ≤ d) (g h : SpecialLinearGroup (Fin d) ℝ) :
    rho d g h ≤ distortion d (g * h⁻¹) := by
  unfold rho
  have := ciInf_le (f := fun γ : SpecialLinearGroup (Fin d) ℤ =>
    distortion d (g * (h * SpecialLinearGroup.map (Int.castRingHom ℝ) γ)⁻¹))
    ⟨0, by rintro _ ⟨γ, rfl⟩; exact distortion_nonneg hd _⟩ 1
  simpa using this

lemma exists_coord_ne {d : ℕ} (v : Fin d → EE d) (hli : LinearIndependent ℝ v) (k : Fin d) :
    ∃ j, v j k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : Nonempty (Fin d) := ⟨k⟩
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp)
  have hmem : (EuclideanSpace.basisFun (Fin d) ℝ) k ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan]; trivial
  have hker : Submodule.span ℝ (Set.range v) ≤
      LinearMap.ker ((EuclideanSpace.proj k : EE d →L[ℝ] ℝ) : EE d →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using hcon j
  have := hker hmem
  simp [EuclideanSpace.basisFun_apply] at this

theorem partB : ∀ d : ℕ, 2 ≤ d → ∀ C : ℝ, ∃ g h : SpecialLinearGroup (Fin d) ℝ,
      C * rho d g h < |succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) d
        - succMin d (lattice d (h : Matrix (Fin d) (Fin d) ℝ)) d| := by
  intro d hd C
  have hd1 : 1 ≤ d := by omega
  set t : ℝ := |C| + 1 with ht
  have ht1 : 1 ≤ t := by have := abs_nonneg C; linarith
  have ht0 : t ≠ 0 := by linarith
  have h2t : 2 * t ≠ 0 := by linarith
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  refine ⟨Dg hd t ht0, Dg hd (2 * t) h2t, ?_⟩
  have hgx : Dg hd t ht0 = Dg hd (1 / 2) h12 * Dg hd (2 * t) h2t := by
    rw [Dg_mul]
    congr 1
    ring
  -- rho is at most log 2 < 1
  have hrho : rho d (Dg hd t ht0) (Dg hd (2 * t) h2t) ≤ 1 := by
    refine (rho_le hd1 _ _).trans ?_
    have e : Dg hd t ht0 * (Dg hd (2 * t) h2t)⁻¹ = Dg hd (1 / 2) h12 := by
      rw [hgx]; simp
    rw [e]
    unfold distortion
    rw [Dg_inv]
    have b1 : ‖TT ((Dg hd (1 / 2) h12 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 2 :=
      TT_Dg_le hd _ _ 2 (by norm_num) (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
    have b2 : ‖TT ((Dg hd (1 / 2)⁻¹ (inv_ne_zero h12) : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 2 :=
      TT_Dg_le hd _ _ 2 (by norm_num) (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
    have hm : max ‖TT ((Dg hd (1 / 2) h12 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖
        ‖TT ((Dg hd (1 / 2)⁻¹ (inv_ne_zero h12) : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 2 :=
      max_le b1 b2
    have hpos : 0 < max ‖TT ((Dg hd (1 / 2) h12 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖
        ‖TT ((Dg hd (1 / 2)⁻¹ (inv_ne_zero h12) : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ := by
      have := one_le_max hd1 (Dg hd (1 / 2) h12)
      rw [Dg_inv] at this
      linarith
    calc _ ≤ Real.log 2 := Real.log_le_log hpos hm
      _ ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hr0 := rho_nonneg hd1 (Dg hd t ht0) (Dg hd (2 * t) h2t)
  have hCr : C * rho d (Dg hd t ht0) (Dg hd (2 * t) h2t) < t := by
    have h1 : C * rho d (Dg hd t ht0) (Dg hd (2 * t) h2t) ≤ |C| * rho d (Dg hd t ht0) (Dg hd (2 * t) h2t) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hr0
    have h3 : |C| * rho d (Dg hd t ht0) (Dg hd (2 * t) h2t) ≤ |C| * 1 :=
      mul_le_mul_of_nonneg_left hrho (abs_nonneg C)
    have : t = |C| + 1 := ht
    linarith
  have hgl : succMin d (lattice d ((Dg hd t ht0 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) d ≤ t := by
    have hmem := SS_map (TT ((Dg hd t ht0 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))
      (TT_inj_SL _) (lattice d 1) _ (mem_lat_of_one _) 1 (SS_one_mem (le_refl d))
    have h1 := csInf_le (SS_bdd hd1 _) hmem
    have h2' : ‖TT ((Dg hd t ht0 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ ≤ t :=
      TT_Dg_le hd t ht0 t ht1 (by rw [abs_of_pos (by linarith)])
        (by rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact (inv_le_one_of_one_le₀ ht1).trans ht1)
    have h3 : succMin d (lattice d ((Dg hd t ht0 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) d
        ≤ ‖TT ((Dg hd t ht0 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖ * 1 := h1
    linarith
  have hhl : 2 * t ≤ succMin d (lattice d ((Dg hd (2 * t) h2t : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) d := by
    have m2 : ((((Dg hd (2 * t) h2t)⁻¹ : SpecialLinearGroup (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) *
        ((Dg hd (2 * t) h2t : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      rw [← coe_mul', inv_mul_cancel]; rfl
    apply le_csInf (SS_lattice_nonempty (le_refl d) _ _ m2)
    rintro r ⟨v, hmem, hli, hr⟩
    obtain ⟨j, hj⟩ := exists_coord_ne v hli ⟨0, by omega⟩
    obtain ⟨n, hn⟩ := hmem j
    have hc : v j ⟨0, by omega⟩ = 2 * t * (n ⟨0, by omega⟩ : ℝ) := by
      rw [hn]
      simp [Dg, dgf, mulVec_diagonal]
    have hn0 : n ⟨0, by omega⟩ ≠ 0 := by
      intro h0
      apply hj
      rw [hc, h0]; simp
    have h1 : (1 : ℝ) ≤ |(n ⟨0, by omega⟩ : ℝ)| := by
      have : (1 : ℤ) ≤ |n ⟨0, by omega⟩| := Int.one_le_abs hn0
      exact_mod_cast this
    have h2' : ‖v j ⟨0, by omega⟩‖ ≤ ‖v j‖ := PiLp.norm_apply_le _ _
    rw [hc, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * t)] at h2'
    have : 2 * t * 1 ≤ 2 * t * |(n ⟨0, by omega⟩ : ℝ)| :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith [hr j]
  refine lt_of_lt_of_le hCr ?_
  rw [abs_sub_comm]
  exact (by linarith : t ≤ _ - _).trans (le_abs_self _)

theorem OMA.solution : type_of% @OMA.S_mo_418855.main := by
  exact ⟨partA, partB⟩
