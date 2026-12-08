import OMAStatements.S_mo_358467

open OMA.S_mo_358467

def gmat (v : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, v 0, v 2, 0, 0; 0, 0, v 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, v 3, 0; 0, 0, 0, 0, v 4]

def hmat (w : Fin 3 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, w 0, w 2, 0, 0; 0, 0, w 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, Complex.I * w 0, 0;
    0, 0, 0, 0, Complex.I * w 1]

def gLin : (Fin 5 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ where
  toFun := gmat
  map_add' := by
    intro v w
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gmat]
  map_smul' := by
    intro c v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gmat]

def hLin : (Fin 3 → ℂ) →ₗ[ℂ] Matrix (Fin 5) (Fin 5) ℂ where
  toFun := hmat
  map_add' := by
    intro v w
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hmat] <;> ring
  map_smul' := by
    intro c v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hmat] <;> ring

lemma gLin_inj : Function.Injective gLin := by
  intro v w hvw
  have h01 := congrFun (congrFun hvw 0) 1
  have h12 := congrFun (congrFun hvw 1) 2
  have h02 := congrFun (congrFun hvw 0) 2
  have h33 := congrFun (congrFun hvw 3) 3
  have h44 := congrFun (congrFun hvw 4) 4
  simp [gLin, gmat] at h01 h12 h02 h33 h44
  funext i
  fin_cases i <;> simp [h01, h12, h02, h33, h44]

lemma hLin_inj : Function.Injective hLin := by
  intro v w hvw
  have h01 := congrFun (congrFun hvw 0) 1
  have h12 := congrFun (congrFun hvw 1) 2
  have h02 := congrFun (congrFun hvw 0) 2
  simp [hLin, hmat] at h01 h12 h02
  funext i
  fin_cases i <;> simp [h01, h12, h02]

def gAlg : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℝ) := LinearMap.range gLin

def hAlg : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) := LinearMap.range hLin

lemma gAlg_lie : ∀ x ∈ gAlg, ∀ y ∈ gAlg, x * y - y * x ∈ gAlg := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  refine ⟨![0, 0, v 0 * w 1 - w 0 * v 1, 0, 0], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gLin, gmat] <;> ring

lemma hAlg_lie : ∀ x ∈ hAlg, ∀ y ∈ hAlg, x * y - y * x ∈ hAlg := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  refine ⟨![0, 0, v 0 * w 1 - w 0 * v 1], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hLin, hmat] <;> ring

lemma mem_hAlg {x : Matrix (Fin 5) (Fin 5) ℂ} (hx : x ∈ hAlg) : ∃ w, x = hmat w := by
  obtain ⟨w, hw⟩ := hx
  exact ⟨w, hw.symm⟩

lemma hmat_mem (w : Fin 3 → ℂ) : hmat w ∈ hAlg := ⟨w, rfl⟩

lemma gAlg_finrank : Module.finrank ℝ gAlg = 5 := by
  have : Module.finrank ℝ (LinearMap.range gLin) = Module.finrank ℝ (Fin 5 → ℝ) :=
    LinearMap.finrank_range_of_inj gLin_inj
  unfold gAlg
  simpa using this

lemma hAlg_finrank : Module.finrank ℂ hAlg = 3 := by
  have : Module.finrank ℂ (LinearMap.range hLin) = Module.finrank ℂ (Fin 3 → ℂ) :=
    LinearMap.finrank_range_of_inj hLin_inj
  unfold hAlg
  simpa using this

def cx : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) :=
  Submodule.span ℂ ((fun M : Matrix (Fin 5) (Fin 5) ℝ => Matrix.map M (algebraMap ℝ ℂ)) ''
    (gAlg : Set (Matrix (Fin 5) (Fin 5) ℝ)))

lemma map_gmat_mem (v : Fin 5 → ℝ) : Matrix.map (gmat v) (algebraMap ℝ ℂ) ∈ cx :=
  Submodule.subset_span ⟨gmat v, ⟨v, rfl⟩, rfl⟩

lemma hmat_mem_cx (w : Fin 3 → ℂ) : hmat w ∈ cx := by
  have key : hmat w = w 0 • Matrix.map (gmat (Pi.single 0 1)) (algebraMap ℝ ℂ)
      + w 1 • Matrix.map (gmat (Pi.single 1 1)) (algebraMap ℝ ℂ)
      + w 2 • Matrix.map (gmat (Pi.single 2 1)) (algebraMap ℝ ℂ)
      + (Complex.I * w 0) • Matrix.map (gmat (Pi.single 3 1)) (algebraMap ℝ ℂ)
      + (Complex.I * w 1) • Matrix.map (gmat (Pi.single 4 1)) (algebraMap ℝ ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hmat, gmat]
  rw [key]
  exact add_mem (add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (map_gmat_mem _))
    (Submodule.smul_mem _ _ (map_gmat_mem _))) (Submodule.smul_mem _ _ (map_gmat_mem _)))
    (Submodule.smul_mem _ _ (map_gmat_mem _))) (Submodule.smul_mem _ _ (map_gmat_mem _))

lemma cx_decomp (y : Matrix (Fin 5) (Fin 5) ℂ) (hy : y ∈ cx) :
    ∃ a ∈ hAlg, ∃ b ∈ hAlg, y = a + Matrix.map b (starRingEnd ℂ) := by
  unfold cx at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨M, ⟨v, rfl⟩, rfl⟩ := hy
    refine ⟨hmat ![((v 0 : ℂ) - Complex.I * v 3) / 2, ((v 1 : ℂ) - Complex.I * v 4) / 2,
      (v 2 : ℂ) / 2], hmat_mem _, hmat ![((v 0 : ℂ) - Complex.I * v 3) / 2,
      ((v 1 : ℂ) - Complex.I * v 4) / 2, (v 2 : ℂ) / 2], hmat_mem _, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [gLin, gmat, hmat, Matrix.map_apply, map_ofNat] <;> ring
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    refine ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', ?_⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.map_apply, map_add]
    ring
  | smul c x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨c • a, Submodule.smul_mem _ c ha, (starRingEnd ℂ c) • b,
      Submodule.smul_mem _ _ hb, ?_⟩
    ext i j
    simp [Matrix.map_apply, mul_add]

theorem OMA.solution : type_of% @OMA.S_mo_358467.main := by
  refine ⟨5, 2, gAlg, hAlg, gAlg_lie, hAlg_lie, gAlg_finrank, hAlg_finrank, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, rfl⟩ := mem_hAlg hx
    exact hmat_mem_cx w
  · exact cx_decomp
  · intro h' hle hlie hdim
    set T : Matrix (Fin 5) (Fin 5) ℂ := hmat ![0, 0, 1] with hT
    have hTne : T ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 0) 2
      simp [hT, hmat] at this
    have hTc : Matrix.map T (starRingEnd ℂ) = T := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hT, hmat, Matrix.map_apply]
    have hTmem : T ∈ h' := by
      by_contra hTn
      let π : h' →ₗ[ℂ] (Fin 2 → ℂ) :=
        { toFun := fun x => ![(x : Matrix (Fin 5) (Fin 5) ℂ) 0 1, (x : Matrix (Fin 5) (Fin 5) ℂ) 1 2]
          map_add' := by
            intro x y
            ext i
            fin_cases i <;> simp
          map_smul' := by
            intro c x
            ext i
            fin_cases i <;> simp }
      have hinj : Function.Injective π := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨w, hw⟩ := mem_hAlg (hle x.2)
        have h0 : (x : Matrix (Fin 5) (Fin 5) ℂ) 0 1 = 0 := by
          have := congrFun hx 0
          simpa [π] using this
        have h1 : (x : Matrix (Fin 5) (Fin 5) ℂ) 1 2 = 0 := by
          have := congrFun hx 1
          simpa [π] using this
        rw [hw] at h0 h1
        simp [hmat] at h0 h1
        by_cases h2 : w 2 = 0
        · apply Subtype.ext
          rw [hw]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hmat, h0, h1, h2]
        · exfalso
          apply hTn
          have hxT : (x : Matrix (Fin 5) (Fin 5) ℂ) = w 2 • T := by
            rw [hw]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [hT, hmat, h0, h1]
          have : T = (w 2)⁻¹ • (x : Matrix (Fin 5) (Fin 5) ℂ) := by
            rw [hxT, smul_smul, inv_mul_cancel₀ h2, one_smul]
          rw [this]
          exact h'.smul_mem _ x.2
      have hsurj : Function.Surjective π := by
        rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
        · exact hinj
        · simp [hdim]
      obtain ⟨u, hu⟩ := hsurj ![1, 0]
      obtain ⟨v, hv⟩ := hsurj ![0, 1]
      obtain ⟨wu, hwu⟩ := mem_hAlg (hle u.2)
      obtain ⟨wv, hwv⟩ := mem_hAlg (hle v.2)
      have hu0 : wu 0 = 1 := by
        have := congrFun hu 0
        have h' : (u : Matrix (Fin 5) (Fin 5) ℂ) 0 1 = 1 := by simpa [π] using this
        rw [hwu] at h'
        simpa [hmat] using h'
      have hu1 : wu 1 = 0 := by
        have := congrFun hu 1
        have h' : (u : Matrix (Fin 5) (Fin 5) ℂ) 1 2 = 0 := by simpa [π] using this
        rw [hwu] at h'
        simpa [hmat] using h'
      have hv0 : wv 0 = 0 := by
        have := congrFun hv 0
        have h' : (v : Matrix (Fin 5) (Fin 5) ℂ) 0 1 = 0 := by simpa [π] using this
        rw [hwv] at h'
        simpa [hmat] using h'
      have hv1 : wv 1 = 1 := by
        have := congrFun hv 1
        have h' : (v : Matrix (Fin 5) (Fin 5) ℂ) 1 2 = 1 := by simpa [π] using this
        rw [hwv] at h'
        simpa [hmat] using h'
      have hbr : (u : Matrix (Fin 5) (Fin 5) ℂ) * (v : Matrix (Fin 5) (Fin 5) ℂ) - (v : Matrix (Fin 5) (Fin 5) ℂ) * (u : Matrix (Fin 5) (Fin 5) ℂ) = T := by
        rw [hwu, hwv]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hT, hmat, hu0, hu1, hv0, hv1]
      apply hTn
      rw [← hbr]
      exact hlie _ u.2 _ v.2
    exact ⟨T, hTmem, hTne, by rw [hTc]; exact hTmem⟩
