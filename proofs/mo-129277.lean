import OMAStatements.S_mo_129277

open OMA.S_mo_129277 Matrix

namespace CGAux

variable {n : ℕ}

structure Good (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : ∀ x y : Fin n → ℝ, (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y)
  nonneg : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)
  eq_zero : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) = 0 → x = 0

lemma good_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : Good A where
  symm := by
    intro x y
    have h : A.IsSymm := by simpa using hA.isHermitian
    have h2 : Aᵀ = A := h
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h2]
  nonneg := by
    intro x
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg x
  eq_zero := by
    intro x hx
    by_contra hne
    have := hA.dotProduct_mulVec_pos hne
    simp at this
    linarith

section
variable (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ)

noncomputable def cX (k : ℕ) : Fin n → ℝ := (cgState A b x0 k).1
noncomputable def cR (k : ℕ) : Fin n → ℝ := (cgState A b x0 k).2.1
noncomputable def cP (k : ℕ) : Fin n → ℝ := (cgState A b x0 k).2.2
noncomputable def cα (k : ℕ) : ℝ :=
  (cR A b x0 k ⬝ᵥ cR A b x0 k) / (cP A b x0 k ⬝ᵥ (A *ᵥ cP A b x0 k))
noncomputable def cβ (k : ℕ) : ℝ :=
  (cR A b x0 (k + 1) ⬝ᵥ cR A b x0 (k + 1)) / (cR A b x0 k ⬝ᵥ cR A b x0 k)

lemma cgState_succ (k : ℕ) : cgState A b x0 (k + 1) = cgStep A (cgState A b x0 k) :=
  Function.iterate_succ_apply' _ _ _

lemma cX_zero : cX A b x0 0 = x0 := rfl
lemma cR_zero : cR A b x0 0 = b - A *ᵥ x0 := rfl
lemma cP_zero : cP A b x0 0 = cR A b x0 0 := rfl

lemma cX_succ (k : ℕ) : cX A b x0 (k + 1) = cX A b x0 k + cα A b x0 k • cP A b x0 k := by
  simp only [cX, cR, cP, cα, cgState_succ]; rfl

lemma cR_succ (k : ℕ) :
    cR A b x0 (k + 1) = cR A b x0 k - cα A b x0 k • (A *ᵥ cP A b x0 k) := by
  simp only [cR, cP, cα, cgState_succ]; rfl

lemma cP_succ (k : ℕ) : cP A b x0 (k + 1) = cR A b x0 (k + 1) + cβ A b x0 k • cP A b x0 k := by
  simp only [cR, cP, cβ, cgState_succ]; rfl

lemma R_zero_P {k : ℕ} (h : cR A b x0 k = 0) : cP A b x0 k = 0 := by
  cases k with
  | zero => rw [cP_zero, h]
  | succ m => rw [cP_succ, h]; simp [cβ, h]

lemma R_zero_succ {k : ℕ} (h : cR A b x0 k = 0) :
    cR A b x0 (k + 1) = 0 ∧ cP A b x0 (k + 1) = 0 := by
  have hp := R_zero_P A b x0 h
  have h1 : cR A b x0 (k + 1) = 0 := by rw [cR_succ, h, hp]; simp
  refine ⟨h1, ?_⟩
  exact R_zero_P A b x0 h1

lemma alpha_zero_P {A : Matrix (Fin n) (Fin n) ℝ} (hg : Good A) {k : ℕ}
    (h : cα A b x0 k = 0) : cP A b x0 k = 0 := by
  unfold cα at h
  rcases div_eq_zero_iff.mp h with h1 | h1
  · exact R_zero_P A b x0 (dotProduct_self_eq_zero.mp h1)
  · exact hg.eq_zero _ h1

lemma AP_expr {k : ℕ} (h : cα A b x0 k ≠ 0) :
    A *ᵥ cP A b x0 k = (cα A b x0 k)⁻¹ • (cR A b x0 k - cR A b x0 (k + 1)) := by
  rw [cR_succ, sub_sub_cancel, smul_smul, inv_mul_cancel₀ h, one_smul]

lemma dot_R_eq_zero (u : Fin n → ℝ) (j : ℕ) (h0 : u ⬝ᵥ cP A b x0 j = 0)
    (h1 : ∀ i, j = i + 1 → u ⬝ᵥ cP A b x0 i = 0) : u ⬝ᵥ cR A b x0 j = 0 := by
  cases j with
  | zero => rw [← cP_zero]; exact h0
  | succ i =>
    have : cR A b x0 (i + 1) = cP A b x0 (i + 1) - cβ A b x0 i • cP A b x0 i := by
      rw [cP_succ]; abel
    rw [this, dotProduct_sub, dotProduct_smul, h0, h1 i rfl]; simp

lemma RP_self {k : ℕ} (h : ∀ j < k, cR A b x0 k ⬝ᵥ cP A b x0 j = 0) :
    cR A b x0 k ⬝ᵥ cP A b x0 k = cR A b x0 k ⬝ᵥ cR A b x0 k := by
  cases k with
  | zero => rw [cP_zero]
  | succ i =>
    rw [cP_succ, dotProduct_add, dotProduct_smul, h i (Nat.lt_succ_self i)]
    simp

lemma orth {A : Matrix (Fin n) (Fin n) ℝ} (hg : Good A) (k : ℕ) :
    (∀ j < k, cR A b x0 k ⬝ᵥ cP A b x0 j = 0) ∧
      (∀ j < k, cP A b x0 k ⬝ᵥ (A *ᵥ cP A b x0 j) = 0) := by
  induction k with
  | zero => exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨ha, hc⟩ := ih
    have ha' : ∀ j < k + 1, cR A b x0 (k + 1) ⬝ᵥ cP A b x0 j = 0 := by
      intro j hj
      rw [cR_succ, sub_dotProduct, smul_dotProduct, hg.symm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
      · rw [ha j hjk, hc j hjk]; simp
      · by_cases hd : cP A b x0 j ⬝ᵥ (A *ᵥ cP A b x0 j) = 0
        · have hp := hg.eq_zero _ hd
          rw [hp]; simp
        · rw [RP_self A b x0 ha]
          unfold cα
          rw [smul_eq_mul, div_mul_cancel₀ _ hd]
          simp
    refine ⟨ha', ?_⟩
    have hrr : ∀ j ≤ k, cR A b x0 (k + 1) ⬝ᵥ cR A b x0 j = 0 := by
      intro j hj
      apply dot_R_eq_zero
      · exact ha' j (Nat.lt_succ_of_le hj)
      · intro i hi
        exact ha' i (by omega)
    intro j hj
    rw [cP_succ, add_dotProduct, smul_dotProduct]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · rw [hc j hjk]
      by_cases hα : cα A b x0 j = 0
      · rw [alpha_zero_P b x0 hg hα]; simp
      · rw [AP_expr A b x0 hα, dotProduct_smul, dotProduct_sub, hrr j (le_of_lt hjk),
          hrr (j + 1) hjk]
        simp
    · by_cases hα : cα A b x0 j = 0
      · rw [alpha_zero_P b x0 hg hα]; simp
      · have hd : cP A b x0 j ⬝ᵥ (A *ᵥ cP A b x0 j) ≠ 0 := by
          intro h0
          apply hα
          unfold cα
          rw [h0, div_zero]
        have hρ : cR A b x0 j ⬝ᵥ cR A b x0 j ≠ 0 := by
          intro h0
          apply hα
          unfold cα
          rw [h0, zero_div]
        have key : cR A b x0 (j + 1) ⬝ᵥ (A *ᵥ cP A b x0 j) =
            -((cα A b x0 j)⁻¹ * (cR A b x0 (j + 1) ⬝ᵥ cR A b x0 (j + 1))) := by
          rw [AP_expr A b x0 hα, dotProduct_smul, dotProduct_sub, hrr j le_rfl, smul_eq_mul]
          ring
        rw [key]
        simp only [cβ, cα]
        generalize cR A b x0 j ⬝ᵥ cR A b x0 j = ρ at hρ ⊢
        generalize cP A b x0 j ⬝ᵥ (A *ᵥ cP A b x0 j) = d at hd ⊢
        generalize cR A b x0 (j + 1) ⬝ᵥ cR A b x0 (j + 1) = ρ'
        field_simp
        linear_combination (d * ρ') * (mul_inv_cancel₀ hρ)

lemma cR_eq (k : ℕ) : cR A b x0 k = b - A *ᵥ cX A b x0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cR_succ, cX_succ, ih, mulVec_add, mulVec_smul]
    abel

lemma krylov_mono (v : Fin n → ℝ) {k m : ℕ} (h : k ≤ m) :
    krylov A v k ≤ krylov A v m :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

lemma krylov_gen_mem (v : Fin n → ℝ) {k j : ℕ} (hj : j < k) :
    (fun w : Fin n → ℝ => A *ᵥ w)^[j] v ∈ krylov A v k :=
  Submodule.subset_span ⟨j, hj, rfl⟩

lemma krylov_mulVec (v : Fin n → ℝ) {k : ℕ} {w : Fin n → ℝ} (hw : w ∈ krylov A v k) :
    A *ᵥ w ∈ krylov A v (k + 1) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have : A *ᵥ (fun w : Fin n → ℝ => A *ᵥ w)^[j] v = (fun w : Fin n → ℝ => A *ᵥ w)^[j + 1] v :=
      (Function.iterate_succ_apply' _ _ _).symm
    rw [this]
    exact krylov_gen_mem A v (Nat.succ_lt_succ hj)
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx

lemma mem_krylov (k : ℕ) :
    cX A b x0 k - x0 ∈ krylov A (b - A *ᵥ x0) k ∧ cR A b x0 k ∈ krylov A (b - A *ᵥ x0) (k + 1) ∧
      cP A b x0 k ∈ krylov A (b - A *ᵥ x0) (k + 1) := by
  have h1 : (b - A *ᵥ x0) ∈ krylov A (b - A *ᵥ x0) 1 := by
    simpa using krylov_gen_mem A (b - A *ᵥ x0) (k := 1) (j := 0) (by norm_num)
  induction k with
  | zero =>
    refine ⟨?_, h1, h1⟩
    rw [cX_zero, sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    obtain ⟨hx, hr, hp⟩ := ih
    have hAP := krylov_mulVec A _ hp
    have hr' : cR A b x0 (k + 1) ∈ krylov A (b - A *ᵥ x0) (k + 1 + 1) := by
      rw [cR_succ]
      exact sub_mem (krylov_mono A _ (Nat.le_succ _) hr) (Submodule.smul_mem _ _ hAP)
    refine ⟨?_, hr', ?_⟩
    · have : cX A b x0 (k + 1) - x0 = (cX A b x0 k - x0) + cα A b x0 k • cP A b x0 k := by
        rw [cX_succ]; abel
      rw [this]
      exact add_mem (krylov_mono A _ (Nat.le_succ _) hx) (Submodule.smul_mem _ _ hp)
    · rw [cP_succ]
      exact add_mem hr' (Submodule.smul_mem _ _ (krylov_mono A _ (Nat.le_succ _) hp))

noncomputable def Tsp (k : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((cP A b x0) '' Set.Iio k)

lemma Tsp_mono {k m : ℕ} (h : k ≤ m) : Tsp A b x0 k ≤ Tsp A b x0 m :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

lemma P_mem_Tsp {i k : ℕ} (h : i < k) : cP A b x0 i ∈ Tsp A b x0 k :=
  Submodule.subset_span ⟨i, h, rfl⟩

lemma R_mem_Tsp (i : ℕ) : cR A b x0 i ∈ Tsp A b x0 (i + 1) := by
  cases i with
  | zero => rw [← cP_zero]; exact P_mem_Tsp A b x0 (Nat.succ_pos 0)
  | succ i =>
    have : cR A b x0 (i + 1) = cP A b x0 (i + 1) - cβ A b x0 i • cP A b x0 i := by
      rw [cP_succ]; abel
    rw [this]
    exact sub_mem (P_mem_Tsp A b x0 (Nat.lt_succ_self _))
      (Submodule.smul_mem _ _ (P_mem_Tsp A b x0 (by omega)))

lemma AP_mem_Tsp {A : Matrix (Fin n) (Fin n) ℝ} (hg : Good A) (i : ℕ) :
    A *ᵥ cP A b x0 i ∈ Tsp A b x0 (i + 2) := by
  by_cases hα : cα A b x0 i = 0
  · rw [alpha_zero_P b x0 hg hα]; simp
  · rw [AP_expr A b x0 hα]
    exact Submodule.smul_mem _ _ (sub_mem (Tsp_mono A b x0 (Nat.le_succ _) (R_mem_Tsp A b x0 i))
      (R_mem_Tsp A b x0 (i + 1)))

lemma Tsp_mulVec {A : Matrix (Fin n) (Fin n) ℝ} (hg : Good A) {k : ℕ} {w : Fin n → ℝ}
    (hw : w ∈ Tsp A b x0 k) : A *ᵥ w ∈ Tsp A b x0 (k + 1) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : i < k := hi
    exact Tsp_mono A b x0 (by omega) (AP_mem_Tsp b x0 hg i)
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx

lemma gen_mem_Tsp {A : Matrix (Fin n) (Fin n) ℝ} (hg : Good A) (j : ℕ) :
    (fun w : Fin n → ℝ => A *ᵥ w)^[j] (b - A *ᵥ x0) ∈ Tsp A b x0 (j + 1) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [← cR_zero A b x0, ← cP_zero]
    exact P_mem_Tsp A b x0 (Nat.succ_pos 0)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact Tsp_mulVec b x0 hg ih

lemma krylov_le_Tsp {A : Matrix (Fin n) (Fin n) ℝ} (hg : Good A) (k : ℕ) :
    krylov A (b - A *ᵥ x0) k ≤ Tsp A b x0 k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  exact Tsp_mono A b x0 (Nat.succ_le_of_lt hj) (gen_mem_Tsp b x0 hg j)

lemma R_orth_Tsp {A : Matrix (Fin n) (Fin n) ℝ} (hg : Good A) (m : ℕ) {v : Fin n → ℝ}
    (hv : v ∈ Tsp A b x0 m) : cR A b x0 m ⬝ᵥ v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact (orth b x0 hg m).1 i hi
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

lemma R_orth_krylov {A : Matrix (Fin n) (Fin n) ℝ} (hg : Good A) (m : ℕ) {v : Fin n → ℝ}
    (hv : v ∈ krylov A (b - A *ᵥ x0) m) : cR A b x0 m ⬝ᵥ v = 0 :=
  R_orth_Tsp b x0 hg m (krylov_le_Tsp b x0 hg m hv)

lemma quad_split {A : Matrix (Fin n) (Fin n) ℝ} (hg : Good A) (e z : Fin n → ℝ)
    (h : (A *ᵥ e) ⬝ᵥ z = 0) :
    (e - z) ⬝ᵥ (A *ᵥ (e - z)) = e ⬝ᵥ (A *ᵥ e) + z ⬝ᵥ (A *ᵥ z) := by
  have h1 : e ⬝ᵥ (A *ᵥ z) = 0 := by rw [← hg.symm]; exact h
  have h2 : z ⬝ᵥ (A *ᵥ e) = 0 := by rw [dotProduct_comm]; exact h
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  linarith

lemma sqnorm_eq (v : Fin n → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

lemma gmres_exists (A : Matrix (Fin n) (Fin n) ℝ) (r0 : Fin n → ℝ) (k : ℕ) :
    ∃ z ∈ krylov A r0 k, ∀ z' ∈ krylov A r0 k,
      (r0 - A *ᵥ z) ⬝ᵥ (r0 - A *ᵥ z) ≤ (r0 - A *ᵥ z') ⬝ᵥ (r0 - A *ᵥ z') := by
  let T : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ A.mulVecLin
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (krylov A r0 k).map T
  have hc : IsComplete (W : Set (EuclideanSpace ℝ (Fin n))) :=
    Submodule.complete_of_finiteDimensional W
  obtain ⟨w, hwW, hw⟩ := Submodule.exists_norm_eq_iInf_of_complete_subspace W hc (WithLp.toLp 2 r0)
  obtain ⟨z, hz, rfl⟩ := hwW
  refine ⟨z, hz, fun z' hz' => ?_⟩
  have hTz : ∀ v : Fin n → ℝ, T v = WithLp.toLp 2 (A *ᵥ v) := fun v => rfl
  have h1 : ‖WithLp.toLp 2 r0 - T z‖ ≤ ‖WithLp.toLp 2 r0 - T z'‖ := by
    rw [hw]
    refine ciInf_le ⟨0, ?_⟩ (⟨T z', ⟨z', hz', rfl⟩⟩ : (W : Set (EuclideanSpace ℝ (Fin n))))
    rintro _ ⟨x, rfl⟩
    exact norm_nonneg _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have e1 : WithLp.toLp 2 r0 - T z = WithLp.toLp 2 (r0 - A *ᵥ z) := by
    rw [hTz]; rfl
  have e2 : WithLp.toLp 2 r0 - T z' = WithLp.toLp 2 (r0 - A *ᵥ z') := by
    rw [hTz]; rfl
  rw [e1, e2, sqnorm_eq, sqnorm_eq] at h2
  exact h2

end

end CGAux

theorem OMA.solution : type_of% @OMA.S_mo_129277.main := by
  intro n A hA b x0 xs hxs k
  have hg := CGAux.good_of_posDef hA
  have hmem := CGAux.mem_krylov A b x0 k
  have hX : (cgState A b x0 k).1 = CGAux.cX A b x0 k := rfl
  have hmin : ∀ y : Fin n → ℝ, y - x0 ∈ krylov A (b - A *ᵥ x0) k →
      (xs - (cgState A b x0 k).1) ⬝ᵥ (A *ᵥ (xs - (cgState A b x0 k).1)) ≤
        (xs - y) ⬝ᵥ (A *ᵥ (xs - y)) := by
    intro y hy
    have hz : y - CGAux.cX A b x0 k ∈ krylov A (b - A *ᵥ x0) k := by
      have := sub_mem hy hmem.1
      rwa [sub_sub_sub_cancel_right] at this
    have hAe : A *ᵥ (xs - CGAux.cX A b x0 k) = CGAux.cR A b x0 k := by
      rw [mulVec_sub, hxs, CGAux.cR_eq]
    have hsplit := CGAux.quad_split hg (xs - CGAux.cX A b x0 k) (y - CGAux.cX A b x0 k)
      (by rw [hAe]; exact CGAux.R_orth_krylov b x0 hg k hz)
    have hxy : xs - y = (xs - CGAux.cX A b x0 k) - (y - CGAux.cX A b x0 k) := by
      rw [sub_sub_sub_cancel_right]
    rw [hX, hxy, hsplit]
    have := hg.nonneg (y - CGAux.cX A b x0 k)
    linarith
  refine ⟨hmem.1, hmin, ?_, ?_⟩
  · obtain ⟨z, hz, hzmin⟩ := CGAux.gmres_exists A (b - A *ᵥ x0) k
    refine ⟨x0 + z, by simpa using hz, fun y hy => ?_⟩
    have hb : ∀ v : Fin n → ℝ, b - A *ᵥ (x0 + v) = (b - A *ᵥ x0) - A *ᵥ v := by
      intro v; rw [mulVec_add]; abel
    have hy' : y - x0 ∈ krylov A (b - A *ᵥ x0) k := hy
    have := hzmin (y - x0) hy'
    rw [hb z]
    have hy2 : b - A *ᵥ y = (b - A *ᵥ x0) - A *ᵥ (y - x0) := by
      rw [mulVec_sub]; abel
    rw [hy2]
    exact this
  · intro g hgK hgmin
    exact ⟨hgmin _ hmem.1, hmin g hgK⟩
