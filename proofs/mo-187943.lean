import OMAStatements.S_mo_187943

namespace OMA.P_mo_187943

open OMA.S_mo_187943

private lemma le_of_forall_pos_lt_add' {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → a < b + ε) : a ≤ b := by
  by_contra hlt
  have hlt' : b < a := lt_of_not_ge hlt
  have hpos : 0 < (a - b) / 2 := div_pos (sub_pos.mpr hlt') (by norm_num)
  have h1 := h ((a - b) / 2) hpos
  have h2 : b + (a - b) / 2 < a := by
    have : a - (b + (a - b) / 2) = (a - b) / 2 := by ring
    exact sub_pos.mp (this.symm ▸ hpos)
  exact not_lt_of_gt h2 h1

private lemma repSet_nonempty (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ α : Homology C (i + 1),
      ({r : ℝ | ∃ z : LinearMap.ker (C.d i),
        Submodule.Quotient.mk z = α ∧ r = C.norm (i + 1) z.1}).Nonempty := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  intro α
  rcases Submodule.Quotient.mk_surjective _ α with ⟨z, rfl⟩
  exact ⟨C.norm (i + 1) z.1, z, rfl, rfl⟩

private lemma repSet_bddBelow (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ α : Homology C (i + 1),
      BddBelow {r : ℝ | ∃ z : LinearMap.ker (C.d i),
        Submodule.Quotient.mk z = α ∧ r = C.norm (i + 1) z.1} := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  intro α
  refine ⟨0, ?_⟩
  rintro _ ⟨z, _, rfl⟩
  exact C.norm_nonneg (i + 1) z.1

private lemma simplicialNorm_nonneg (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ α : Homology C (i + 1), 0 ≤ simplicialNorm C (i + 1) α := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  intro α
  apply le_csInf (repSet_nonempty C i α)
  rintro _ ⟨z, _, rfl⟩
  exact C.norm_nonneg (i + 1) z.1

private lemma simplicialNorm_le_of_rep (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ (α : Homology C (i + 1)) (z : LinearMap.ker (C.d i)),
      Submodule.Quotient.mk z = α → simplicialNorm C (i + 1) α ≤ C.norm (i + 1) z.1 := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  intro α z hz
  exact csInf_le (repSet_bddBelow C i α) ⟨z, hz, rfl⟩

private lemma exists_rep_lt (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ (α : Homology C (i + 1)) (ε : ℝ), 0 < ε →
      ∃ z : LinearMap.ker (C.d i),
        Submodule.Quotient.mk z = α ∧ C.norm (i + 1) z.1 < simplicialNorm C (i + 1) α + ε := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  intro α ε hε
  have hlt : simplicialNorm C (i + 1) α < simplicialNorm C (i + 1) α + ε :=
    lt_add_of_pos_right _ hε
  rcases exists_lt_of_csInf_lt (repSet_nonempty C i α) hlt with ⟨r, ⟨z, hz, rfl⟩, hr⟩
  exact ⟨z, hz, hr⟩

private lemma simplicialNorm_add_le (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ α β : Homology C (i + 1),
      simplicialNorm C (i + 1) (α + β) ≤
        simplicialNorm C (i + 1) α + simplicialNorm C (i + 1) β := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  intro α β
  apply le_of_forall_pos_lt_add'
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases exists_rep_lt C i α (ε / 2) hε2 with ⟨z₁, hz₁, hlt₁⟩
  rcases exists_rep_lt C i β (ε / 2) hε2 with ⟨z₂, hz₂, hlt₂⟩
  have hmk : (Submodule.Quotient.mk (z₁ + z₂) : Homology C (i + 1)) = α + β := by
    rw [Submodule.Quotient.mk_add, hz₁, hz₂]
  calc simplicialNorm C (i + 1) (α + β)
      ≤ C.norm (i + 1) (z₁ + z₂).1 := simplicialNorm_le_of_rep C i (α + β) (z₁ + z₂) hmk
    _ ≤ C.norm (i + 1) z₁.1 + C.norm (i + 1) z₂.1 := C.norm_add_le (i + 1) z₁.1 z₂.1
    _ < (simplicialNorm C (i + 1) α + ε / 2) + (simplicialNorm C (i + 1) β + ε / 2) :=
        add_lt_add hlt₁ hlt₂
    _ = simplicialNorm C (i + 1) α + simplicialNorm C (i + 1) β + ε := by ring

private lemma simplicialNorm_smul_le (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ (r : ℝ) (α : Homology C (i + 1)),
      simplicialNorm C (i + 1) (r • α) ≤ |r| * simplicialNorm C (i + 1) α := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  intro r α
  by_cases hr : r = 0
  · subst hr
    rw [zero_smul, abs_zero, zero_mul]
    have h0 : simplicialNorm C (i + 1) (0 : Homology C (i + 1)) ≤ C.norm (i + 1) 0 :=
      simplicialNorm_le_of_rep C i 0 0 rfl
    rw [C.norm_zero (i + 1)] at h0
    exact h0
  · have habs : 0 < |r| := abs_pos.mpr hr
    rw [← div_le_iff₀' habs]
    apply le_csInf (repSet_nonempty C i α)
    rintro _ ⟨z, hz, rfl⟩
    rw [div_le_iff₀' habs]
    have hmk : (Submodule.Quotient.mk (r • z) : Homology C (i + 1)) = r • α := by
      rw [Submodule.Quotient.mk_smul, hz]
    calc simplicialNorm C (i + 1) (r • α)
        ≤ C.norm (i + 1) (r • z).1 := simplicialNorm_le_of_rep C i (r • α) (r • z) hmk
      _ = |r| * C.norm (i + 1) z.1 := C.norm_smul (i + 1) r z.1

private lemma simplicialNorm_smul (C : SeminormedChainComplex) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ (r : ℝ) (α : Homology C (i + 1)),
      simplicialNorm C (i + 1) (r • α) = |r| * simplicialNorm C (i + 1) α := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  intro r α
  apply le_antisymm (simplicialNorm_smul_le C i r α)
  by_cases hr : r = 0
  · subst hr
    rw [abs_zero, zero_mul]
    exact simplicialNorm_nonneg C i (0 • α)
  · have habs : 0 < |r| := abs_pos.mpr hr
    have hinv := simplicialNorm_smul_le C i r⁻¹ (r • α)
    rw [inv_smul_smul₀ hr, abs_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt habs)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt habs), one_mul] at hmul

/-- Functoriality: norm-1 chain maps do not increase simplicial volume. -/
private lemma simplicialNorm_induced_le {C D : SeminormedChainComplex}
    (f : NormOneChainMap C D) (i : ℕ) (α : Homology C (i + 1)) :
    simplicialNorm D (i + 1) (inducedHomology f (i + 1) α) ≤
      simplicialNorm C (i + 1) α := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  let _ := D.addCommGroup i; let _ := D.module i
  let _ := D.addCommGroup (i + 1); let _ := D.module (i + 1)
  let _ := D.addCommGroup (i + 2); let _ := D.module (i + 2)
  apply le_csInf (repSet_nonempty C i α)
  rintro _ ⟨z, hz, rfl⟩
  let zD : LinearMap.ker (D.d i) :=
    ⟨f.map (i + 1) z.1, by rw [LinearMap.mem_ker, f.comm i z.1, LinearMap.mem_ker.mp z.2, map_zero]⟩
  have hmk : (Submodule.Quotient.mk zD : Homology D (i + 1)) = inducedHomology f (i + 1) α := by
    rw [← hz]; rfl
  calc simplicialNorm D (i + 1) (inducedHomology f (i + 1) α)
      ≤ D.norm (i + 1) zD.1 := simplicialNorm_le_of_rep D i _ zD hmk
    _ ≤ C.norm (i + 1) z.1 := f.norm_le (i + 1) z.1

/-- Self-maps of degree `|d| > 1` force vanishing simplicial volume (e.g., tori `T^n`). -/
private lemma simplicialNorm_zero_of_degree_gt_one (C : SeminormedChainComplex)
    (f : NormOneChainMap C C) (i : ℕ) :
    letI := C.addCommGroup i; letI := C.module i
    letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
    letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
    ∀ (d : ℝ) (α : Homology C (i + 1)),
      1 < |d| → inducedHomology f (i + 1) α = d • α →
      simplicialNorm C (i + 1) α = 0 := by
  let _ := C.addCommGroup i; let _ := C.module i
  let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
  let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
  intro d α hd hf
  have hle : |d| * simplicialNorm C (i + 1) α ≤ simplicialNorm C (i + 1) α := by
    rw [← simplicialNorm_smul C i d α, ← hf]
    exact simplicialNorm_induced_le f i α
  have hnn : 0 ≤ simplicialNorm C (i + 1) α := simplicialNorm_nonneg C i α
  have hsub : (|d| - 1) * simplicialNorm C (i + 1) α ≤ 0 := by
    rw [sub_mul, one_mul]
    exact sub_nonpos.mpr hle
  have hpos : 0 < |d| - 1 := sub_pos.mpr hd
  have hle0 : simplicialNorm C (i + 1) α ≤ 0 := nonpos_of_mul_nonpos_right hsub hpos
  exact le_antisymm hle0 hnn

/-- Gromov Duality Lower Bound: any bounded cocycle `φ` of norm `≤ K` gives
`|φ z| ≤ K * ‖[z]‖₁`. -/
private lemma gromov_duality_lower_bound (C : SeminormedChainComplex) (n : ℕ) (K : ℝ)
    (φ : BoundedCocycle C n K) :
    letI := C.addCommGroup n; letI := C.module n
    letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
    letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
    0 ≤ K → ∀ z : LinearMap.ker (C.d n),
      |φ.val z.1| ≤ K * simplicialNorm C (n + 1) (Submodule.Quotient.mk z) := by
  let _ := C.addCommGroup n; let _ := C.module n
  let _ := C.addCommGroup (n + 1); let _ := C.module (n + 1)
  let _ := C.addCommGroup (n + 2); let _ := C.module (n + 2)
  intro hK z
  have hval_eq : ∀ z' : LinearMap.ker (C.d n),
      (Submodule.Quotient.mk z' : Homology C (n + 1)) = Submodule.Quotient.mk z →
      φ.val z.1 = φ.val z'.1 := by
    intro z' hz'
    rw [Submodule.Quotient.eq] at hz'
    rcases hz' with ⟨b, hb⟩
    have hdiff : C.d (n + 1) b = z'.1 - z.1 := hb
    have h0 : φ.val (z'.1 - z.1) = 0 := by
      rw [← hdiff]
      exact φ.cocycle b
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  rcases eq_or_lt_of_le hK with rfl | hKpos
  · rw [zero_mul]
    have hb := φ.bound z.1
    rw [zero_mul] at hb
    exact hb
  · rw [← div_le_iff₀' hKpos]
    apply le_csInf (repSet_nonempty C n (Submodule.Quotient.mk z))
    rintro _ ⟨z', hz', rfl⟩
    rw [div_le_iff₀' hKpos, hval_eq z' hz']
    exact φ.bound z'.1

private lemma relSet_nonempty (C : SeminormedChainComplex) (n : ℕ)
    (S : letI := C.addCommGroup (n + 1); letI := C.module (n + 1); Submodule ℝ (C.obj (n + 1)))
    (z : C.obj (n + 1)) :
    letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
    letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
    ({r : ℝ | ∃ (b : C.obj (n + 2)) (c : C.obj (n + 1)),
      c ∈ S ∧ r = C.norm (n + 1) (z + C.d (n + 1) b + c)}).Nonempty := by
  let _ := C.addCommGroup (n + 1); let _ := C.module (n + 1)
  let _ := C.addCommGroup (n + 2); let _ := C.module (n + 2)
  exact ⟨C.norm (n + 1) (z + C.d (n + 1) 0 + 0), 0, 0, S.zero_mem, rfl⟩

/-- Part 3: Gluing Additivity Theorem (Thurston `≤` + Gromov-BBFIPP `≥`). -/
private lemma gluing_additivity (C₁ C₂ C : SeminormedChainComplex) (n : ℕ)
    (ι₁ : NormOneChainMap C₁ C) (ι₂ : NormOneChainMap C₂ C)
    (S₁ : letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1);
      Submodule ℝ (C₁.obj (n + 1)))
    (S₂ : letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1);
      Submodule ℝ (C₂.obj (n + 1)))
    (z₁ : C₁.obj (n + 1)) (z₂ : C₂.obj (n + 1)) :
    letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1)
    letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1)
    letI := C.addCommGroup n; letI := C.module n
    letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
    letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
    ∀ (z : LinearMap.ker (C.d n)),
    (∀ (ε : ℝ), 0 < ε →
      ∀ (b₁ : C₁.obj (n + 2)) (c₁ : C₁.obj (n + 1)), c₁ ∈ S₁ →
      ∀ (b₂ : C₂.obj (n + 2)) (c₂ : C₂.obj (n + 1)), c₂ ∈ S₂ →
      ∃ (w : C.obj (n + 1)) (hw : C.d n (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
          ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w) = 0),
        C.norm (n + 1) w < ε ∧
        (Submodule.Quotient.mk
          (⟨ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
            ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w, hw⟩ : LinearMap.ker (C.d n)) :
            Homology C (n + 1)) = Submodule.Quotient.mk z) →
    (∀ (φ₁ : BoundedCocycle C₁ n 1) (φ₂ : BoundedCocycle C₂ n 1),
      (∀ c ∈ S₁, φ₁.val c = 0) → (∀ c ∈ S₂, φ₂.val c = 0) →
      ∃ φ : BoundedCocycle C n 1, φ.val z.1 = φ₁.val z₁ + φ₂.val z₂) →
    (∀ ε : ℝ, 0 < ε →
      (∃ φ₁ : BoundedCocycle C₁ n 1,
        (∀ c ∈ S₁, φ₁.val c = 0) ∧ relSimplicialNorm C₁ n S₁ z₁ - ε < φ₁.val z₁) ∧
      (∃ φ₂ : BoundedCocycle C₂ n 1,
        (∀ c ∈ S₂, φ₂.val c = 0) ∧ relSimplicialNorm C₂ n S₂ z₂ - ε < φ₂.val z₂)) →
    simplicialNorm C (n + 1) (Submodule.Quotient.mk z) =
      relSimplicialNorm C₁ n S₁ z₁ + relSimplicialNorm C₂ n S₂ z₂ := by
  let _ := C₁.addCommGroup (n + 1); let _ := C₁.module (n + 1)
  let _ := C₁.addCommGroup (n + 2); let _ := C₁.module (n + 2)
  let _ := C₂.addCommGroup (n + 1); let _ := C₂.module (n + 1)
  let _ := C₂.addCommGroup (n + 2); let _ := C₂.module (n + 2)
  let _ := C.addCommGroup n; let _ := C.module n
  let _ := C.addCommGroup (n + 1); let _ := C.module (n + 1)
  let _ := C.addCommGroup (n + 2); let _ := C.module (n + 2)
  intro z hsub hglue hdual
  apply le_antisymm
  · apply le_of_forall_pos_lt_add'
    intro ε hε
    have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
    rcases exists_lt_of_csInf_lt (relSet_nonempty C₁ n S₁ z₁)
      (lt_add_of_pos_right _ hε3) with ⟨r₁, ⟨b₁, c₁, hc₁, rfl⟩, hr₁⟩
    rcases exists_lt_of_csInf_lt (relSet_nonempty C₂ n S₂ z₂)
      (lt_add_of_pos_right _ hε3) with ⟨r₂, ⟨b₂, c₂, hc₂, rfl⟩, hr₂⟩
    rcases hsub (ε / 3) hε3 b₁ c₁ hc₁ b₂ c₂ hc₂ with ⟨w, hw, hw_lt, hmk⟩
    let z' : LinearMap.ker (C.d n) :=
      ⟨ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
        ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w, hw⟩
    calc simplicialNorm C (n + 1) (Submodule.Quotient.mk z)
        ≤ C.norm (n + 1) z'.1 := simplicialNorm_le_of_rep C n _ z' hmk
      _ ≤ C.norm (n + 1) (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
            ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂)) + C.norm (n + 1) w :=
          C.norm_add_le (n + 1) _ w
      _ ≤ (C.norm (n + 1) (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁)) +
            C.norm (n + 1) (ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂))) + C.norm (n + 1) w :=
          add_le_add (C.norm_add_le (n + 1) _ _) le_rfl
      _ ≤ (C₁.norm (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
            C₂.norm (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂)) + C.norm (n + 1) w :=
          add_le_add (add_le_add (ι₁.norm_le (n + 1) _) (ι₂.norm_le (n + 1) _)) le_rfl
      _ < ((relSimplicialNorm C₁ n S₁ z₁ + ε / 3) +
            (relSimplicialNorm C₂ n S₂ z₂ + ε / 3)) + ε / 3 :=
          add_lt_add (add_lt_add hr₁ hr₂) hw_lt
      _ = relSimplicialNorm C₁ n S₁ z₁ + relSimplicialNorm C₂ n S₂ z₂ + ε := by ring
  · apply le_of_forall_pos_lt_add'
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    rcases hdual (ε / 2) hε2 with ⟨⟨φ₁, hS₁, hφ₁⟩, ⟨φ₂, hS₂, hφ₂⟩⟩
    rcases hglue φ₁ φ₂ hS₁ hS₂ with ⟨φ, hφeq⟩
    have hbound := gromov_duality_lower_bound C n 1 φ zero_le_one z
    rw [one_mul] at hbound
    have hle : φ.val z.1 ≤ simplicialNorm C (n + 1) (Submodule.Quotient.mk z) :=
      (le_abs_self _).trans hbound
    have hsum : relSimplicialNorm C₁ n S₁ z₁ + relSimplicialNorm C₂ n S₂ z₂ - ε < φ.val z.1 := by
      rw [hφeq]
      have := add_lt_add hφ₁ hφ₂
      have hring : relSimplicialNorm C₁ n S₁ z₁ - ε / 2 + (relSimplicialNorm C₂ n S₂ z₂ - ε / 2) =
          relSimplicialNorm C₁ n S₁ z₁ + relSimplicialNorm C₂ n S₂ z₂ - ε := by ring
      rwa [hring] at this
    exact sub_lt_iff_lt_add.mp (lt_of_lt_of_le hsum hle)

/-- Part 4: Unconditional exact additivity on `ℓ¹`-direct sums. -/
private lemma directSumL1_additivity (C₁ C₂ : SeminormedChainComplex) (n : ℕ) :
    letI := C₁.addCommGroup n; letI := C₁.module n
    letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1)
    letI := C₁.addCommGroup (n + 2); letI := C₁.module (n + 2)
    letI := C₂.addCommGroup n; letI := C₂.module n
    letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1)
    letI := C₂.addCommGroup (n + 2); letI := C₂.module (n + 2)
    ∀ (z₁ : LinearMap.ker (C₁.d n)) (z₂ : LinearMap.ker (C₂.d n)),
      simplicialNorm (directSumL1 C₁ C₂) (n + 1)
        (Submodule.Quotient.mk (⟨(z₁.1, z₂.1), Prod.ext z₁.2 z₂.2⟩ :
          LinearMap.ker ((directSumL1 C₁ C₂).d n))) =
      simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁) +
        simplicialNorm C₂ (n + 1) (Submodule.Quotient.mk z₂) := by
  let _ := C₁.addCommGroup n; let _ := C₁.module n
  let _ := C₁.addCommGroup (n + 1); let _ := C₁.module (n + 1)
  let _ := C₁.addCommGroup (n + 2); let _ := C₁.module (n + 2)
  let _ := C₂.addCommGroup n; let _ := C₂.module n
  let _ := C₂.addCommGroup (n + 1); let _ := C₂.module (n + 1)
  let _ := C₂.addCommGroup (n + 2); let _ := C₂.module (n + 2)
  intro z₁ z₂
  let z12 : LinearMap.ker ((directSumL1 C₁ C₂).d n) :=
    ⟨(z₁.1, z₂.1), Prod.ext z₁.2 z₂.2⟩
  apply le_antisymm
  · apply le_of_forall_pos_lt_add'
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    rcases exists_rep_lt C₁ n (Submodule.Quotient.mk z₁) (ε / 2) hε2 with ⟨w₁, hw₁, hlt₁⟩
    rcases exists_rep_lt C₂ n (Submodule.Quotient.mk z₂) (ε / 2) hε2 with ⟨w₂, hw₂, hlt₂⟩
    rw [Submodule.Quotient.eq] at hw₁ hw₂
    rcases hw₁ with ⟨b₁, hb₁⟩
    rcases hw₂ with ⟨b₂, hb₂⟩
    let w12 : LinearMap.ker ((directSumL1 C₁ C₂).d n) :=
      ⟨(w₁.1, w₂.1), Prod.ext w₁.2 w₂.2⟩
    have hmk : (Submodule.Quotient.mk w12 : Homology (directSumL1 C₁ C₂) (n + 1)) =
        Submodule.Quotient.mk z12 := by
      rw [Submodule.Quotient.eq]
      refine ⟨(b₁, b₂), Prod.ext hb₁ hb₂⟩
    calc simplicialNorm (directSumL1 C₁ C₂) (n + 1) (Submodule.Quotient.mk z12)
        ≤ (directSumL1 C₁ C₂).norm (n + 1) w12.1 :=
          simplicialNorm_le_of_rep (directSumL1 C₁ C₂) n _ w12 hmk
      _ = C₁.norm (n + 1) w₁.1 + C₂.norm (n + 1) w₂.1 := rfl
      _ < (simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁) + ε / 2) +
          (simplicialNorm C₂ (n + 1) (Submodule.Quotient.mk z₂) + ε / 2) :=
          add_lt_add hlt₁ hlt₂
      _ = simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁) +
          simplicialNorm C₂ (n + 1) (Submodule.Quotient.mk z₂) + ε := by ring
  · apply le_csInf (repSet_nonempty (directSumL1 C₁ C₂) n (Submodule.Quotient.mk z12))
    rintro _ ⟨w, hw, rfl⟩
    rw [Submodule.Quotient.eq] at hw
    rcases hw with ⟨⟨b₁, b₂⟩, hb⟩
    let w₁ : LinearMap.ker (C₁.d n) := ⟨w.1.1, congrArg Prod.fst w.2⟩
    let w₂ : LinearMap.ker (C₂.d n) := ⟨w.1.2, congrArg Prod.snd w.2⟩
    have hw₁ : (Submodule.Quotient.mk w₁ : Homology C₁ (n + 1)) = Submodule.Quotient.mk z₁ := by
      rw [Submodule.Quotient.eq]
      exact ⟨b₁, congrArg Prod.fst hb⟩
    have hw₂ : (Submodule.Quotient.mk w₂ : Homology C₂ (n + 1)) = Submodule.Quotient.mk z₂ := by
      rw [Submodule.Quotient.eq]
      exact ⟨b₂, congrArg Prod.snd hb⟩
    exact add_le_add (simplicialNorm_le_of_rep C₁ n _ w₁ hw₁)
      (simplicialNorm_le_of_rep C₂ n _ w₂ hw₂)

/-- Witness 1: Explicit seminormed chain complex with simplicial volume `= 1`. -/
private abbrev unitComplex : SeminormedChainComplex where
  obj _ := ℝ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  norm _ x := |x|
  norm_nonneg _ x := abs_nonneg x
  norm_zero _ := abs_zero
  norm_add_le _ x y := abs_add_le x y
  norm_smul _ r x := abs_mul r x

/-- Witness 2: Explicit seminormed chain complex with a degree-`2` norm-1 self-map and
non-zero homology class of simplicial volume `0`. -/
private abbrev zeroSeminormComplex : SeminormedChainComplex where
  obj _ := ℝ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ := 0
  d_sq _ _ := rfl
  norm _ _ := 0
  norm_nonneg _ _ := le_rfl
  norm_zero _ := rfl
  norm_add_le _ _ _ := by norm_num
  norm_smul _ _ _ := by simp

private def degTwoMap : NormOneChainMap zeroSeminormComplex zeroSeminormComplex where
  map _ := (2 : ℝ) • LinearMap.id
  comm _ _ := by simp [zeroSeminormComplex]
  norm_le _ _ := le_rfl

end OMA.P_mo_187943

open OMA.S_mo_187943 OMA.P_mo_187943 in
theorem OMA.solution : type_of% @OMA.S_mo_187943.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C i
    exact ⟨simplicialNorm_nonneg C i, simplicialNorm_add_le C i, simplicialNorm_smul C i⟩
  · intro C D f i α
    exact simplicialNorm_induced_le f i α
  · intro C f i d α hd hf
    exact simplicialNorm_zero_of_degree_gt_one C f i d α hd hf
  · intro C n K φ hK z
    exact gromov_duality_lower_bound C n K φ hK z
  · intro C₁ C₂ C n ι₁ ι₂ S₁ S₂ z₁ z₂ z hsub hglue hdual
    exact gluing_additivity C₁ C₂ C n ι₁ ι₂ S₁ S₂ z₁ z₂ z hsub hglue hdual
  · intro C₁ C₂ n z₁ z₂
    exact directSumL1_additivity C₁ C₂ n z₁ z₂
  · refine ⟨unitComplex, ⟨1, rfl⟩, ?_⟩
    apply le_antisymm
    · have h := simplicialNorm_le_of_rep unitComplex 0
        (Submodule.Quotient.mk ⟨1, rfl⟩) ⟨1, rfl⟩ rfl
      simpa [unitComplex] using h
    · apply le_csInf (repSet_nonempty unitComplex 0 (Submodule.Quotient.mk ⟨1, rfl⟩))
      rintro _ ⟨z', hz', rfl⟩
      rw [Submodule.Quotient.eq] at hz'
      rcases hz' with ⟨b, hb⟩
      have h1 : z'.1 = 1 := by
        have h0 : (0 : ℝ) = z'.1 - 1 := hb
        exact (sub_eq_zero.mp h0.symm)
      simp [unitComplex, h1]
  · refine ⟨zeroSeminormComplex, degTwoMap, ⟨1, rfl⟩, ?_, ?_, ?_⟩
    · intro h0
      rw [Submodule.Quotient.mk_eq_zero] at h0
      rcases h0 with ⟨b, hb⟩
      exact one_ne_zero (hb.symm : (1 : ℝ) = 0)
    · rfl
    · exact simplicialNorm_zero_of_degree_gt_one zeroSeminormComplex degTwoMap 0 2
        (Submodule.Quotient.mk ⟨1, rfl⟩) (by norm_num) rfl
