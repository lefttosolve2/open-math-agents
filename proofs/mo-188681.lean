import OMAStatements.S_mo_188681

namespace P_mo_188681

open OMA.S_mo_188681

private lemma pluckerVec_ne_zero {K : Type} [Field K] {r N : ℕ}
    (W : Grassmannian K r N) : pluckerVec W ≠ 0 := by
  intro h0
  have hrep := (Projectivization.mk_rep (pluckerMap K r N W)).symm
  rw [pluckerMap, Projectivization.mk_eq_mk_iff] at hrep
  rcases hrep with ⟨c, hc⟩
  rw [Units.smul_def] at hc
  have h1 : (c : K) • (pluckerMap K r N W).rep = 0 := hc.trans h0
  exact (pluckerMap K r N W).rep_nonzero ((smul_eq_zero.mp h1).resolve_left c.ne_zero)

/-! ### Part 1: Explicit family `Φ : ℙ² → Gr(3, 6)` -/

def u0 (v : Fin 3 → ℂ) : Fin 6 → ℂ := ![-v 1, -v 2, 0, 0, 0, 0]
def u1 (v : Fin 3 → ℂ) : Fin 6 → ℂ := ![v 0, 0, 0, -v 2, 0, 0]
def u2 (v : Fin 3 → ℂ) : Fin 6 → ℂ := ![0, v 0, 0, v 1, 0, 0]
def u3 (v : Fin 3 → ℂ) : Fin 6 → ℂ := ![0, 0, v 0, 0, v 1, v 2]

lemma u0_smul (c : ℂ) (v : Fin 3 → ℂ) : u0 (c • v) = c • u0 v := by
  ext i; fin_cases i <;> simp [u0]

lemma u1_smul (c : ℂ) (v : Fin 3 → ℂ) : u1 (c • v) = c • u1 v := by
  ext i; fin_cases i <;> simp [u1]

lemma u2_smul (c : ℂ) (v : Fin 3 → ℂ) : u2 (c • v) = c • u2 v := by
  ext i; fin_cases i <;> simp [u2]

lemma u3_smul (c : ℂ) (v : Fin 3 → ℂ) : u3 (c • v) = c • u3 v := by
  ext i; fin_cases i <;> simp [u3]

def W_vec (v : Fin 3 → ℂ) : Submodule ℂ (Fin 6 → ℂ) :=
  Submodule.span ℂ {u0 v, u1 v, u2 v, u3 v}

lemma W_vec_smul (c : ℂ) (hc : c ≠ 0) (v : Fin 3 → ℂ) : W_vec (c • v) = W_vec v := by
  apply le_antisymm
  · rw [W_vec, Submodule.span_le]
    rintro x (rfl | rfl | rfl | rfl)
    · rw [u0_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [u1_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [u2_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [u3_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [W_vec, Submodule.span_le]
    rintro x (rfl | rfl | rfl | rfl)
    · have h : u0 v = c⁻¹ • u0 (c • v) := by rw [u0_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have h : u1 v = c⁻¹ • u1 (c • v) := by rw [u1_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have h : u2 v = c⁻¹ • u2 (c • v) := by rw [u2_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have h : u3 v = c⁻¹ • u3 (c • v) := by rw [u3_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma linInd_M0 (v : Fin 3 → ℂ) (h0 : v 0 ≠ 0) :
    LinearIndependent ℂ ![u1 v, u2 v, u3 v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  have e2 := congrFun hc 2
  simp [Fin.sum_univ_three, u1, u2, u3] at e0 e1 e2
  fin_cases i
  · exact e0.resolve_right h0
  · exact e1.resolve_right h0
  · exact e2.resolve_right h0

lemma linInd_M1 (v : Fin 3 → ℂ) (h1 : v 1 ≠ 0) :
    LinearIndependent ℂ ![u0 v, u2 v, u3 v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have e0 := congrFun hc 0
  have e3 := congrFun hc 3
  have e4 := congrFun hc 4
  simp [Fin.sum_univ_three, u0, u2, u3] at e0 e3 e4
  fin_cases i
  · exact e0.resolve_right h1
  · exact e3.resolve_right h1
  · exact e4.resolve_right h1

lemma linInd_M2 (v : Fin 3 → ℂ) (h2 : v 2 ≠ 0) :
    LinearIndependent ℂ ![u0 v, u1 v, u3 v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have e1 := congrFun hc 1
  have e3 := congrFun hc 3
  have e5 := congrFun hc 5
  simp [Fin.sum_univ_three, u0, u1, u3] at e1 e3 e5
  fin_cases i
  · exact e1.resolve_right h2
  · exact e3.resolve_right h2
  · exact e5.resolve_right h2

lemma u_relation (v : Fin 3 → ℂ) : v 0 • u0 v + v 1 • u1 v + v 2 • u2 v = 0 := by
  ext i; fin_cases i <;> simp [u0, u1, u2] <;> ring

lemma W_vec_finrank (v : Fin 3 → ℂ) (hv : v ≠ 0) : Module.finrank ℂ (W_vec v) = 3 := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h]
  rcases hne with h0 | h1 | h2
  · let M : Fin 3 → (Fin 6 → ℂ) := ![u1 v, u2 v, u3 v]
    have hspan : W_vec v = Submodule.span ℂ (Set.range M) := by
      apply le_antisymm
      · rw [W_vec, Submodule.span_le]
        rintro x (rfl | rfl | rfl | rfl)
        · have hu0 : u0 v = - (v 0)⁻¹ • (v 1 • u1 v + v 2 • u2 v) := by
            have hr := u_relation v
            rw [add_assoc] at hr
            have h1' : v 0 • u0 v = -(v 1 • u1 v + v 2 • u2 v) := eq_neg_of_add_eq_zero_left hr
            calc u0 v = (v 0)⁻¹ • (v 0 • u0 v) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
              _ = -(v 0)⁻¹ • (v 1 • u1 v + v 2 • u2 v) := by rw [h1', smul_neg, neg_smul]
          rw [hu0]
          exact Submodule.smul_mem _ _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
      · rw [Submodule.span_le]; rintro x ⟨i, rfl⟩
        fin_cases i <;> dsimp [M] <;> exact Submodule.subset_span (by simp)
    rw [hspan, finrank_span_eq_card (linInd_M0 v h0), Fintype.card_fin]
  · let M : Fin 3 → (Fin 6 → ℂ) := ![u0 v, u2 v, u3 v]
    have hspan : W_vec v = Submodule.span ℂ (Set.range M) := by
      apply le_antisymm
      · rw [W_vec, Submodule.span_le]
        rintro x (rfl | rfl | rfl | rfl)
        · exact Submodule.subset_span ⟨0, rfl⟩
        · have hu1 : u1 v = - (v 1)⁻¹ • (v 0 • u0 v + v 2 • u2 v) := by
            have hr := u_relation v
            have h1' : v 1 • u1 v = -(v 0 • u0 v + v 2 • u2 v) := by
              have : v 0 • u0 v + v 1 • u1 v + v 2 • u2 v = v 1 • u1 v + (v 0 • u0 v + v 2 • u2 v) := by
                abel
              rw [this] at hr
              exact eq_neg_of_add_eq_zero_left hr
            calc u1 v = (v 1)⁻¹ • (v 1 • u1 v) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
              _ = -(v 1)⁻¹ • (v 0 • u0 v + v 2 • u2 v) := by rw [h1', smul_neg, neg_smul]
          rw [hu1]
          exact Submodule.smul_mem _ _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        · exact Submodule.subset_span ⟨1, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
      · rw [Submodule.span_le]; rintro x ⟨i, rfl⟩
        fin_cases i <;> dsimp [M] <;> exact Submodule.subset_span (by simp)
    rw [hspan, finrank_span_eq_card (linInd_M1 v h1), Fintype.card_fin]
  · let M : Fin 3 → (Fin 6 → ℂ) := ![u0 v, u1 v, u3 v]
    have hspan : W_vec v = Submodule.span ℂ (Set.range M) := by
      apply le_antisymm
      · rw [W_vec, Submodule.span_le]
        rintro x (rfl | rfl | rfl | rfl)
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
        · have hu2 : u2 v = - (v 2)⁻¹ • (v 0 • u0 v + v 1 • u1 v) := by
            have hr := u_relation v
            have h2' : v 2 • u2 v = -(v 0 • u0 v + v 1 • u1 v) := eq_neg_of_add_eq_zero_right hr
            calc u2 v = (v 2)⁻¹ • (v 2 • u2 v) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
              _ = -(v 2)⁻¹ • (v 0 • u0 v + v 1 • u1 v) := by rw [h2', smul_neg, neg_smul]
          rw [hu2]
          exact Submodule.smul_mem _ _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        · exact Submodule.subset_span ⟨2, rfl⟩
      · rw [Submodule.span_le]; rintro x ⟨i, rfl⟩
        fin_cases i <;> dsimp [M] <;> exact Submodule.subset_span (by simp)
    rw [hspan, finrank_span_eq_card (linInd_M2 v h2), Fintype.card_fin]

noncomputable def phi (p : Projectivization ℂ (Fin 3 → ℂ)) : Grassmannian ℂ 3 6 :=
  ⟨W_vec p.rep, W_vec_finrank p.rep p.rep_nonzero⟩

lemma phi_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    (phi (Projectivization.mk ℂ v hv)).1 = W_vec v := by
  have hrep := (Projectivization.mk_rep (Projectivization.mk ℂ v hv)).symm
  rw [Projectivization.mk_eq_mk_iff] at hrep
  rcases hrep with ⟨c, hcv⟩
  dsimp [phi]
  rw [← W_vec_smul c c.ne_zero (Projectivization.mk ℂ v hv).rep]
  congr 1

def X_family : Set (Grassmannian ℂ 3 6) := Set.range phi

lemma X_pairwise_intersect (W₁ : Grassmannian ℂ 3 6) (h₁ : W₁ ∈ X_family)
    (W₂ : Grassmannian ℂ 3 6) (h₂ : W₂ ∈ X_family) : W₁.1 ⊓ W₂.1 ≠ ⊥ := by
  rcases h₁ with ⟨p₁, rfl⟩
  rcases h₂ with ⟨p₂, rfl⟩
  by_cases hp : p₁ = p₂
  · subst hp
    rw [inf_idem]
    intro hbot
    have hfr : Module.finrank ℂ (phi p₁).1 = 3 := (phi p₁).2
    rw [hbot, finrank_bot] at hfr
    omega
  · let v₁ := p₁.rep
    let v₂ := p₂.rep
    let z : Fin 6 → ℂ := v₂ 0 • u0 v₁ + v₂ 1 • u1 v₁ + v₂ 2 • u2 v₁
    have hz1 : z ∈ (phi p₁).1 := by
      dsimp [phi, W_vec]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v₁]))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v₁]))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v₁]))
    have hz_anti : z = - (v₁ 0 • u0 v₂ + v₁ 1 • u1 v₂ + v₁ 2 • u2 v₂) := by
      ext i; fin_cases i <;> dsimp [z, u0, u1, u2] <;> simp <;> ring
    have hz2 : z ∈ (phi p₂).1 := by
      rw [hz_anti]
      dsimp [phi, W_vec]
      refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v₂]))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v₂]))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v₂]))
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hp
      rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂]
      rw [Projectivization.mk_eq_mk_iff]
      have c0 : v₁ 0 * v₂ 1 = v₁ 1 * v₂ 0 := by
        have := congrFun hz0 0
        dsimp [z, u0, u1, u2] at this; simp at this; linear_combination this
      have c1 : v₁ 0 * v₂ 2 = v₁ 2 * v₂ 0 := by
        have := congrFun hz0 1
        dsimp [z, u0, u1, u2] at this; simp at this; linear_combination this
      have c3 : v₁ 1 * v₂ 2 = v₁ 2 * v₂ 1 := by
        have := congrFun hz0 3
        dsimp [z, u0, u1, u2] at this; simp at this; linear_combination this
      have hv1 : v₁ ≠ 0 := p₁.rep_nonzero
      have hv2 : v₂ ≠ 0 := p₂.rep_nonzero
      have hne2 : v₂ 0 ≠ 0 ∨ v₂ 1 ≠ 0 ∨ v₂ 2 ≠ 0 := by
        by_contra h; push Not at h; apply hv2; ext i; fin_cases i <;> simp [h]
      rcases hne2 with h0 | h1 | h2
      · have hv10 : v₁ 0 ≠ 0 := by
          intro hzero; apply hv1; ext i; fin_cases i
          · exact hzero
          · exact (mul_eq_zero.mp (by rw [hzero, zero_mul] at c0; exact c0.symm)).resolve_right h0
          · exact (mul_eq_zero.mp (by rw [hzero, zero_mul] at c1; exact c1.symm)).resolve_right h0
        refine ⟨Units.mk0 (v₁ 0 / v₂ 0) (div_ne_zero hv10 h0), ?_⟩
        ext i; fin_cases i
        · change (v₁ 0 / v₂ 0) * v₂ 0 = v₁ 0; exact div_mul_cancel₀ _ h0
        · change (v₁ 0 / v₂ 0) * v₂ 1 = v₁ 1
          calc (v₁ 0 / v₂ 0) * v₂ 1 = (v₁ 0 * v₂ 1) / v₂ 0 := by ring
          _ = (v₁ 1 * v₂ 0) / v₂ 0 := by rw [c0]
          _ = v₁ 1 := mul_div_cancel_right₀ _ h0
        · change (v₁ 0 / v₂ 0) * v₂ 2 = v₁ 2
          calc (v₁ 0 / v₂ 0) * v₂ 2 = (v₁ 0 * v₂ 2) / v₂ 0 := by ring
          _ = (v₁ 2 * v₂ 0) / v₂ 0 := by rw [c1]
          _ = v₁ 2 := mul_div_cancel_right₀ _ h0
      · have hv11 : v₁ 1 ≠ 0 := by
          intro hzero; apply hv1; ext i; fin_cases i
          · exact (mul_eq_zero.mp (by rw [hzero, zero_mul] at c0; exact c0)).resolve_right h1
          · exact hzero
          · exact (mul_eq_zero.mp (by rw [hzero, zero_mul] at c3; exact c3.symm)).resolve_right h1
        refine ⟨Units.mk0 (v₁ 1 / v₂ 1) (div_ne_zero hv11 h1), ?_⟩
        ext i; fin_cases i
        · change (v₁ 1 / v₂ 1) * v₂ 0 = v₁ 0
          calc (v₁ 1 / v₂ 1) * v₂ 0 = (v₁ 1 * v₂ 0) / v₂ 1 := by ring
          _ = (v₁ 0 * v₂ 1) / v₂ 1 := by rw [← c0]
          _ = v₁ 0 := mul_div_cancel_right₀ _ h1
        · change (v₁ 1 / v₂ 1) * v₂ 1 = v₁ 1; exact div_mul_cancel₀ _ h1
        · change (v₁ 1 / v₂ 1) * v₂ 2 = v₁ 2
          calc (v₁ 1 / v₂ 1) * v₂ 2 = (v₁ 1 * v₂ 2) / v₂ 1 := by ring
          _ = (v₁ 2 * v₂ 1) / v₂ 1 := by rw [c3]
          _ = v₁ 2 := mul_div_cancel_right₀ _ h1
      · have hv12 : v₁ 2 ≠ 0 := by
          intro hzero; apply hv1; ext i; fin_cases i
          · exact (mul_eq_zero.mp (by rw [hzero, zero_mul] at c1; exact c1)).resolve_right h2
          · exact (mul_eq_zero.mp (by rw [hzero, zero_mul] at c3; exact c3)).resolve_right h2
          · exact hzero
        refine ⟨Units.mk0 (v₁ 2 / v₂ 2) (div_ne_zero hv12 h2), ?_⟩
        ext i; fin_cases i
        · change (v₁ 2 / v₂ 2) * v₂ 0 = v₁ 0
          calc (v₁ 2 / v₂ 2) * v₂ 0 = (v₁ 2 * v₂ 0) / v₂ 2 := by ring
          _ = (v₁ 0 * v₂ 2) / v₂ 2 := by rw [← c1]
          _ = v₁ 0 := mul_div_cancel_right₀ _ h2
        · change (v₁ 2 / v₂ 2) * v₂ 1 = v₁ 1
          calc (v₁ 2 / v₂ 2) * v₂ 1 = (v₁ 2 * v₂ 1) / v₂ 2 := by ring
          _ = (v₁ 1 * v₂ 2) / v₂ 2 := by rw [← c3]
          _ = v₁ 1 := mul_div_cancel_right₀ _ h2
        · change (v₁ 2 / v₂ 2) * v₂ 2 = v₁ 2; exact div_mul_cancel₀ _ h2
    intro hbot
    have hmem : z ∈ (phi p₁).1 ⊓ (phi p₂).1 := ⟨hz1, hz2⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hz_ne hmem

lemma X_base_point_free : (⨅ W ∈ X_family, W.1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hmem : ∀ v : Fin 3 → ℂ, v ≠ 0 → x ∈ W_vec v := by
    intro v hv
    have hp : (phi (Projectivization.mk ℂ v hv)) ∈ X_family := ⟨_, rfl⟩
    have hle : (⨅ W ∈ X_family, W.1) ≤ (phi (Projectivization.mk ℂ v hv)).1 := iInf₂_le _ hp
    rw [phi_mk v hv] at hle
    exact hle hx
  have hx0 := hmem ![1, 0, 0] (by intro h; simpa using congrFun h 0)
  have hx1 := hmem ![0, 1, 0] (by intro h; simpa using congrFun h 1)
  have hx2 := hmem ![0, 0, 1] (by intro h; simpa using congrFun h 2)
  have c345 : x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 := by
    refine Submodule.span_induction (p := fun y _ => y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0)
      ?_ ⟨rfl, rfl, rfl⟩ ?_ ?_ hx0
    · rintro y (rfl | rfl | rfl | rfl) <;> simp [u0, u1, u2, u3]
    · rintro y z _ _ ⟨hy3, hy4, hy5⟩ ⟨hz3, hz4, hz5⟩; simp [hy3, hy4, hy5, hz3, hz4, hz5]
    · rintro a y _ ⟨hy3, hy4, hy5⟩; simp [hy3, hy4, hy5]
  have c12 : x 1 = 0 ∧ x 2 = 0 := by
    refine Submodule.span_induction (p := fun y _ => y 1 = 0 ∧ y 2 = 0)
      ?_ ⟨rfl, rfl⟩ ?_ ?_ hx1
    · rintro y (rfl | rfl | rfl | rfl) <;> simp [u0, u1, u2, u3]
    · rintro y z _ _ ⟨hy1, hy2⟩ ⟨hz1, hz2⟩; simp [hy1, hy2, hz1, hz2]
    · rintro a y _ ⟨hy1, hy2⟩; simp [hy1, hy2]
  have c0 : x 0 = 0 := by
    refine Submodule.span_induction (p := fun y _ => y 0 = 0)
      ?_ rfl ?_ ?_ hx2
    · rintro y (rfl | rfl | rfl | rfl) <;> simp [u0, u1, u2, u3]
    · rintro y z _ _ hy0 hz0; simp [hy0, hz0]
    · rintro a y _ hy0; simp [hy0]
  rw [Submodule.mem_bot]
  ext i; fin_cases i <;> simp [c0, c12.1, c12.2, c345.1, c345.2.1, c345.2.2]

lemma X_not_in_hyperplane :
    ¬ ∃ H : Submodule ℂ (Fin 6 → ℂ),
        Module.finrank ℂ H = 5 ∧ ∀ W ∈ X_family, W.1 ≤ H := by
  rintro ⟨H, hrank, hle⟩
  have hW : ∀ v : Fin 3 → ℂ, v ≠ 0 → W_vec v ≤ H := by
    intro v hv; rw [← phi_mk v hv]; exact hle _ ⟨_, rfl⟩
  have h0 := hW ![1, 0, 0] (by intro h; simpa using congrFun h 0)
  have h1 := hW ![0, 1, 0] (by intro h; simpa using congrFun h 1)
  have h2 := hW ![0, 0, 1] (by intro h; simpa using congrFun h 2)
  have Htop : H = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = ∑ i : Fin 6, x i • Pi.single i (1 : ℂ) := by
      ext k; simp [Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    fin_cases i <;> dsimp
    · have hu : u1 ![1, 0, 0] = Pi.single 0 (1 : ℂ) := by ext k; fin_cases k <;> simp [u1]
      rw [← hu]; exact h0 (Submodule.subset_span (by simp))
    · have hu : u2 ![1, 0, 0] = Pi.single 1 (1 : ℂ) := by ext k; fin_cases k <;> simp [u2]
      rw [← hu]; exact h0 (Submodule.subset_span (by simp))
    · have hu : u3 ![1, 0, 0] = Pi.single 2 (1 : ℂ) := by ext k; fin_cases k <;> simp [u3]
      rw [← hu]; exact h0 (Submodule.subset_span (by simp))
    · have hu : u2 ![0, 1, 0] = Pi.single 3 (1 : ℂ) := by ext k; fin_cases k <;> simp [u2]
      rw [← hu]; exact h1 (Submodule.subset_span (by simp))
    · have hu : u3 ![0, 1, 0] = Pi.single 4 (1 : ℂ) := by ext k; fin_cases k <;> simp [u3]
      rw [← hu]; exact h1 (Submodule.subset_span (by simp))
    · have hu : u3 ![0, 0, 1] = Pi.single 5 (1 : ℂ) := by ext k; fin_cases k <;> simp [u3]
      rw [← hu]; exact h2 (Submodule.subset_span (by simp))
  rw [Htop, finrank_top, Module.finrank_fin_fun] at hrank
  omega

/-! ### Part 2: Plücker coordinates of `phi` and Plücker injectivity -/

lemma pluckerMap_eq_of_basis {r N : ℕ} (W : Grassmannian ℂ r N)
    (M : Fin r → (Fin N → ℂ)) (hM_ind : LinearIndependent ℂ M)
    (hM_mem : ∀ i, M i ∈ W.1) (v : PluckerIdx r N → ℂ)
    (hc : ∃ c : ℂ, c ≠ 0 ∧ ∀ I : PluckerIdx r N, Matrix.det (fun i j => M i (I.1 j)) = c * v I) :
    ∃ hv : v ≠ 0, pluckerMap ℂ r N W = Projectivization.mk ℂ v hv := by
  let b := Module.finBasisOfFinrankEq ℂ W.1 W.2
  let M_sub : Fin r → W.1 := fun i => ⟨M i, hM_mem i⟩
  have hM_sub_ind : LinearIndependent ℂ M_sub := by
    rw [Fintype.linearIndependent_iff] at hM_ind ⊢
    intro a ha i
    apply hM_ind a _ i
    have := congrArg Subtype.val ha
    simpa [M_sub] using this
  have hspan_top : Submodule.span ℂ (Set.range M_sub) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hM_sub_ind, Fintype.card_fin, W.2])
  let b' : Module.Basis (Fin r) ℂ W.1 := Module.Basis.mk hM_sub_ind hspan_top.ge
  let A : Matrix (Fin r) (Fin r) ℂ := fun i k => b.repr (b' i) k
  have hA_eq : ∀ i, b' i = ∑ k : Fin r, A i k • b k := by
    intro i
    exact (b.sum_repr (b' i)).symm
  have hA_det : A.det ≠ 0 := by
    intro hdet0
    have hT : (Matrix.transpose A).det = 0 := by rw [Matrix.det_transpose, hdet0]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hT with ⟨x, hx0, hAx⟩
    apply hx0
    have hsum : ∑ i : Fin r, x i • b' i = 0 := by
      calc ∑ i : Fin r, x i • b' i
          = ∑ i : Fin r, x i • ∑ k : Fin r, A i k • b k := by simp_rw [hA_eq]
        _ = ∑ k : Fin r, (∑ i : Fin r, x i * A i k) • b k := by
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_smul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk := congrFun hAx k
            simp [Matrix.mulVec, dotProduct, mul_comm] at hk
            simp [hk]
    rw [Fintype.linearIndependent_iff] at hM_sub_ind
    ext i
    exact hM_sub_ind x (by simpa [b'] using hsum) i
  rcases hc with ⟨c, hc0, hdet_eq⟩
  have hrel : ∀ I : PluckerIdx r N, c * v I = A.det * pluckerVec W I := by
    intro I
    rw [← hdet_eq I]
    have hmat : Matrix.of (fun i j => M i (I.1 j)) = A * Matrix.of (fun k j => (b k).1 (I.1 j)) := by
      ext i j
      have hbi := congrArg (fun (y : W.1) => y.1 (I.1 j)) (hA_eq i)
      simp only [b', Module.Basis.coe_mk, M_sub, Submodule.coe_sum, Submodule.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hbi
      simpa [Matrix.mul_apply] using hbi
    change (Matrix.of (fun i j => M i (I.1 j))).det = A.det * pluckerVec W I
    rw [hmat, Matrix.det_mul]
    rfl
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply pluckerVec_ne_zero W
    ext I
    have := hrel I
    rw [hv0, Pi.zero_apply, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hA_det
  refine ⟨hv_ne, ?_⟩
  rw [pluckerMap, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (c / A.det) (div_ne_zero hc0 hA_det), ?_⟩
  ext I
  change (c / A.det) * v I = pluckerVec W I
  calc (c / A.det) * v I = (c * v I) / A.det := by ring
  _ = (A.det * pluckerVec W I) / A.det := by rw [hrel I]
  _ = pluckerVec W I := mul_div_cancel_left₀ _ hA_det

def qEntry (v : Fin 3 → ℂ) (i j k : ℕ) : ℂ :=
  match i, j, k with
  | 0, 1, 2 => v 0 ^ 2
  | 0, 1, 4 => v 0 * v 1
  | 0, 1, 5 => v 0 * v 2
  | 0, 2, 3 => -(v 0 * v 1)
  | 0, 3, 4 => v 1 ^ 2
  | 0, 3, 5 => v 1 * v 2
  | 1, 2, 3 => -(v 0 * v 2)
  | 1, 3, 4 => v 1 * v 2
  | 1, 3, 5 => v 2 ^ 2
  | _, _, _ => 0

def qVec (v : Fin 3 → ℂ) (I : PluckerIdx 3 6) : ℂ :=
  qEntry v (I.1 0).1 (I.1 1).1 (I.1 2).1

def u0_fn (v : Fin 3 → ℂ) (k : ℕ) : ℂ := match k with | 0 => -v 1 | 1 => -v 2 | _ => 0
def u1_fn (v : Fin 3 → ℂ) (k : ℕ) : ℂ := match k with | 0 => v 0 | 3 => -v 2 | _ => 0
def u2_fn (v : Fin 3 → ℂ) (k : ℕ) : ℂ := match k with | 1 => v 0 | 3 => v 1 | _ => 0
def u3_fn (v : Fin 3 → ℂ) (k : ℕ) : ℂ := match k with | 2 => v 0 | 4 => v 1 | 5 => v 2 | _ => 0

lemma u0_fn_vals (v : Fin 3 → ℂ) :
    u0_fn v 0 = -v 1 ∧ u0_fn v 1 = -v 2 ∧ u0_fn v 2 = 0 ∧ u0_fn v 3 = 0 ∧ u0_fn v 4 = 0 ∧ u0_fn v 5 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma u1_fn_vals (v : Fin 3 → ℂ) :
    u1_fn v 0 = v 0 ∧ u1_fn v 1 = 0 ∧ u1_fn v 2 = 0 ∧ u1_fn v 3 = -v 2 ∧ u1_fn v 4 = 0 ∧ u1_fn v 5 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma u2_fn_vals (v : Fin 3 → ℂ) :
    u2_fn v 0 = 0 ∧ u2_fn v 1 = v 0 ∧ u2_fn v 2 = 0 ∧ u2_fn v 3 = v 1 ∧ u2_fn v 4 = 0 ∧ u2_fn v 5 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma u3_fn_vals (v : Fin 3 → ℂ) :
    u3_fn v 0 = 0 ∧ u3_fn v 1 = 0 ∧ u3_fn v 2 = v 0 ∧ u3_fn v 3 = 0 ∧ u3_fn v 4 = v 1 ∧ u3_fn v 5 = v 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma qEntry_vals (v : Fin 3 → ℂ) :
    qEntry v 0 1 2 = v 0 ^ 2 ∧ qEntry v 0 1 3 = 0 ∧ qEntry v 0 1 4 = v 0 * v 1 ∧ qEntry v 0 1 5 = v 0 * v 2 ∧
    qEntry v 0 2 3 = -(v 0 * v 1) ∧ qEntry v 0 2 4 = 0 ∧ qEntry v 0 2 5 = 0 ∧ qEntry v 0 3 4 = v 1 ^ 2 ∧
    qEntry v 0 3 5 = v 1 * v 2 ∧ qEntry v 0 4 5 = 0 ∧ qEntry v 1 2 3 = -(v 0 * v 2) ∧ qEntry v 1 2 4 = 0 ∧
    qEntry v 1 2 5 = 0 ∧ qEntry v 1 3 4 = v 1 * v 2 ∧ qEntry v 1 3 5 = v 2 ^ 2 ∧ qEntry v 1 4 5 = 0 ∧
    qEntry v 2 3 4 = 0 ∧ qEntry v 2 3 5 = 0 ∧ qEntry v 2 4 5 = 0 ∧ qEntry v 3 4 5 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma u0_eq_fn (v : Fin 3 → ℂ) (k : Fin 6) : u0 v k = u0_fn v k.1 := by fin_cases k <;> rfl
lemma u1_eq_fn (v : Fin 3 → ℂ) (k : Fin 6) : u1 v k = u1_fn v k.1 := by fin_cases k <;> rfl
lemma u2_eq_fn (v : Fin 3 → ℂ) (k : Fin 6) : u2 v k = u2_fn v k.1 := by fin_cases k <;> rfl
lemma u3_eq_fn (v : Fin 3 → ℂ) (k : Fin 6) : u3 v k = u3_fn v k.1 := by fin_cases k <;> rfl

def det3Nat (r0 r1 r2 : ℕ → ℂ) (a b c : ℕ) : ℂ :=
  r0 a * r1 b * r2 c - r0 a * r1 c * r2 b - r0 b * r1 a * r2 c +
  r0 b * r1 c * r2 a + r0 c * r1 a * r2 b - r0 c * r1 b * r2 a

lemma det_three_rows (r0 r1 r2 : ℕ → ℂ) (f0 f1 f2 : Fin 6 → ℂ)
    (h0 : ∀ k, f0 k = r0 k.1) (h1 : ∀ k, f1 k = r1 k.1) (h2 : ∀ k, f2 k = r2 k.1)
    (I : PluckerIdx 3 6) :
    Matrix.det (fun i j => (![f0, f1, f2] i) (I.1 j)) =
      det3Nat r0 r1 r2 (I.1 0).1 (I.1 1).1 (I.1 2).1 := by
  rw [show (fun i j => (![f0, f1, f2] i) (I.1 j)) =
      Matrix.of (fun i j => (![f0, f1, f2] i) (I.1 j)) from rfl, Matrix.det_fin_three]
  unfold det3Nat
  simp [h0, h1, h2]

lemma det3Nat_M012 (v : Fin 3 → ℂ) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 6) :
    det3Nat (u1_fn v) (u2_fn v) (u3_fn v) a b c = v 0 * qEntry v a b c ∧
    det3Nat (u0_fn v) (u2_fn v) (u3_fn v) a b c = (-v 1) * qEntry v a b c ∧
    det3Nat (u0_fn v) (u1_fn v) (u3_fn v) a b c = v 2 * qEntry v a b c := by
  rw [det3Nat, det3Nat, det3Nat]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl
  · rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl
    · rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl | rfl <;>
        · simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩
    · rcases (by omega : c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl <;>
        · simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩
    · rcases (by omega : c = 4 ∨ c = 5) with rfl | rfl <;>
        · simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩
    · have : c = 5 := by omega
      subst this; simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩
  · rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl
    · rcases (by omega : c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl <;>
        · simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩
    · rcases (by omega : c = 4 ∨ c = 5) with rfl | rfl <;>
        · simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩
    · have : c = 5 := by omega
      subst this; simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩
  · rcases (by omega : b = 3 ∨ b = 4) with rfl | rfl
    · rcases (by omega : c = 4 ∨ c = 5) with rfl | rfl <;>
        · simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩
    · have : c = 5 := by omega
      subst this; simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩
  · have hb4 : b = 4 := by omega
    have hc5 : c = 5 := by omega
    subst hb4; subst hc5
    simp only [u0_fn_vals, u1_fn_vals, u2_fn_vals, u3_fn_vals, qEntry_vals]; refine ⟨by ring, by ring, by ring⟩

lemma det_M0_eq (v : Fin 3 → ℂ) (I : PluckerIdx 3 6) :
    Matrix.det (fun i j => (![u1 v, u2 v, u3 v] i) (I.1 j)) = v 0 * qVec v I := by
  rw [det_three_rows _ _ _ _ _ _ (u1_eq_fn v) (u2_eq_fn v) (u3_eq_fn v) I]
  exact (det3Nat_M012 v (I.2 (by decide)) (I.2 (by decide)) (I.1 2).2).1

lemma det_M1_eq (v : Fin 3 → ℂ) (I : PluckerIdx 3 6) :
    Matrix.det (fun i j => (![u0 v, u2 v, u3 v] i) (I.1 j)) = (-v 1) * qVec v I := by
  rw [det_three_rows _ _ _ _ _ _ (u0_eq_fn v) (u2_eq_fn v) (u3_eq_fn v) I]
  exact (det3Nat_M012 v (I.2 (by decide)) (I.2 (by decide)) (I.1 2).2).2.1

lemma det_M2_eq (v : Fin 3 → ℂ) (I : PluckerIdx 3 6) :
    Matrix.det (fun i j => (![u0 v, u1 v, u3 v] i) (I.1 j)) = v 2 * qVec v I := by
  rw [det_three_rows _ _ _ _ _ _ (u0_eq_fn v) (u1_eq_fn v) (u3_eq_fn v) I]
  exact (det3Nat_M012 v (I.2 (by decide)) (I.2 (by decide)) (I.1 2).2).2.2

def I012 : PluckerIdx 3 6 := ⟨![0, 1, 2], by decide⟩
def I014 : PluckerIdx 3 6 := ⟨![0, 1, 4], by decide⟩
def I015 : PluckerIdx 3 6 := ⟨![0, 1, 5], by decide⟩
def I023 : PluckerIdx 3 6 := ⟨![0, 2, 3], by decide⟩
def I034 : PluckerIdx 3 6 := ⟨![0, 3, 4], by decide⟩
def I035 : PluckerIdx 3 6 := ⟨![0, 3, 5], by decide⟩
def I123 : PluckerIdx 3 6 := ⟨![1, 2, 3], by decide⟩
def I134 : PluckerIdx 3 6 := ⟨![1, 3, 4], by decide⟩
def I135 : PluckerIdx 3 6 := ⟨![1, 3, 5], by decide⟩

lemma qVec_ne_zero (v : Fin 3 → ℂ) (hv : v ≠ 0) : qVec v ≠ 0 := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h]
  rcases hne with h0 | h1 | h2
  · intro h; apply pow_ne_zero 2 h0
    have := congrFun h I012
    simpa [qVec, qEntry, I012] using this
  · intro h; apply pow_ne_zero 2 h1
    have := congrFun h I034
    simpa [qVec, qEntry, I034] using this
  · intro h; apply pow_ne_zero 2 h2
    have := congrFun h I135
    simpa [qVec, qEntry, I135] using this

lemma pluckerMap_phi (p : Projectivization ℂ (Fin 3 → ℂ)) :
    pluckerMap ℂ 3 6 (phi p) = Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero) := by
  let v := p.rep
  have hv : v ≠ 0 := p.rep_nonzero
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h]
  rcases hne with h0 | h1 | h2
  · have hmem : ∀ i : Fin 3, (![u1 v, u2 v, u3 v] i) ∈ (phi p).1 := by
      intro i; dsimp [phi, W_vec]
      fin_cases i <;> exact Submodule.subset_span (by simp [v])
    obtain ⟨hv', heq⟩ := pluckerMap_eq_of_basis (phi p) ![u1 v, u2 v, u3 v]
      (linInd_M0 v h0) hmem (qVec v) ⟨v 0, h0, det_M0_eq v⟩
    exact heq
  · have hmem : ∀ i : Fin 3, (![u0 v, u2 v, u3 v] i) ∈ (phi p).1 := by
      intro i; dsimp [phi, W_vec]
      fin_cases i <;> exact Submodule.subset_span (by simp [v])
    obtain ⟨hv', heq⟩ := pluckerMap_eq_of_basis (phi p) ![u0 v, u2 v, u3 v]
      (linInd_M1 v h1) hmem (qVec v) ⟨-v 1, neg_ne_zero.mpr h1, det_M1_eq v⟩
    exact heq
  · have hmem : ∀ i : Fin 3, (![u0 v, u1 v, u3 v] i) ∈ (phi p).1 := by
      intro i; dsimp [phi, W_vec]
      fin_cases i <;> exact Submodule.subset_span (by simp [v])
    obtain ⟨hv', heq⟩ := pluckerMap_eq_of_basis (phi p) ![u0 v, u1 v, u3 v]
      (linInd_M2 v h2) hmem (qVec v) ⟨v 2, h2, det_M2_eq v⟩
    exact heq

/-- Matrix `4 × 4` with `y` as row `0`, basis `b` as rows `1..3`, column `0` at `k`,
and columns `1..3` at `I₀`. -/
noncomputable def augMat {W : Grassmannian ℂ 3 6} (b : Module.Basis (Fin 3) ℂ W.1) (I₀ : PluckerIdx 3 6)
    (k : Fin 6) (y : Fin 6 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c =>
    Fin.cases y (fun i => (b i).1) r (Fin.cases k I₀.1 c)

lemma augMat_submatrix_zero {W : Grassmannian ℂ 3 6}
    (b : Module.Basis (Fin 3) ℂ W.1) (I₀ : PluckerIdx 3 6) (k : Fin 6) (y : Fin 6 → ℂ) :
    (augMat b I₀ k y).submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.of (fun i j => (b i).1 (I₀.1 j)) := by
  ext i j
  simp [augMat]

lemma augMat_det_sub {W : Grassmannian ℂ 3 6}
    (b : Module.Basis (Fin 3) ℂ W.1) (I₀ : PluckerIdx 3 6) (k : Fin 6) (x y : Fin 6 → ℂ) :
    (augMat b I₀ k (x - y)).det = (augMat b I₀ k x).det - (augMat b I₀ k y).det := by
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : ((augMat b I₀ k (x - y)).submatrix Fin.succ j.succAbove) =
      ((augMat b I₀ k x).submatrix Fin.succ j.succAbove) := by
    ext i t; simp [augMat]
  have hsub' : ((augMat b I₀ k y).submatrix Fin.succ j.succAbove) =
      ((augMat b I₀ k x).submatrix Fin.succ j.succAbove) := by
    ext i t; simp [augMat]
  rw [hsub, hsub']
  simp only [augMat, Matrix.of_apply, Fin.cases_zero, Pi.sub_apply]
  ring

lemma augMat_det_zero_of_mem {W : Grassmannian ℂ 3 6}
    (b : Module.Basis (Fin 3) ℂ W.1) (I₀ : PluckerIdx 3 6) (k : Fin 6)
    {x : Fin 6 → ℂ} (hx : x ∈ W.1) :
    (augMat b I₀ k x).det = 0 := by
  let α : Fin 3 → ℂ := fun i => b.repr ⟨x, hx⟩ i
  have hx_eq : x = ∑ i : Fin 3, α i • (b i).1 := by
    have h1 : (∑ i : Fin 3, α i • b i) = ⟨x, hx⟩ := b.sum_repr ⟨x, hx⟩
    have h2 := (congrArg Subtype.val h1).symm
    simpa [Submodule.coe_sum, Submodule.coe_smul] using h2
  let u : Fin 4 → ℂ := Fin.cases (-1) α
  have hu : u ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [u] at this
  have hmul : Matrix.mulVec (Matrix.transpose (augMat b I₀ k x)) u = 0 := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, augMat, Matrix.of_apply,
      Fin.sum_univ_four, Fin.cases_zero,
      show (1 : Fin 4) = Fin.succ 0 from rfl,
      show (2 : Fin 4) = Fin.succ 1 from rfl,
      show (3 : Fin 4) = Fin.succ 2 from rfl,
      Fin.cases_succ]
    dsimp [u]
    simp only [show (1 : Fin 4) = Fin.succ 0 from rfl,
      show (2 : Fin 4) = Fin.succ 1 from rfl,
      show (3 : Fin 4) = Fin.succ 2 from rfl,
      Fin.cases_succ]
    have hxc := congrFun hx_eq (Fin.cases k I₀.1 c)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hxc
    linear_combination -hxc
  rw [← Matrix.det_transpose]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, hmul⟩

lemma pluckerMap_inj : Function.Injective (pluckerMap ℂ 3 6) := by
  intro W₁ W₂ hpl
  rw [pluckerMap, pluckerMap, Projectivization.mk_eq_mk_iff] at hpl
  rcases hpl with ⟨c, hc⟩
  change (c : ℂ) • pluckerVec W₂ = pluckerVec W₁ at hc
  have hne : pluckerVec W₁ ≠ 0 := pluckerVec_ne_zero W₁
  have hI : ∃ I₀ : PluckerIdx 3 6, pluckerVec W₁ I₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  rcases hI with ⟨I₀, hI₀⟩
  have hI₀2 : pluckerVec W₂ I₀ ≠ 0 := by
    intro h0
    have := congrFun hc I₀
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero] at this
    exact hI₀ this.symm
  let b₁ := Module.finBasisOfFinrankEq ℂ W₁.1 W₁.2
  let b₂ := Module.finBasisOfFinrankEq ℂ W₂.1 W₂.2
  have hdet_rel : ∀ (f : Fin 3 → Fin 6),
      Matrix.det (fun i j => (b₁ i).1 (f j)) =
        (c : ℂ) * Matrix.det (fun i j => (b₂ i).1 (f j)) := by
    intro f
    by_cases hf : Function.Injective f
    · let S : Finset (Fin 6) := Finset.univ.image f
      have hScard : S.card = 3 := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
      let I' : PluckerIdx 3 6 := ⟨S.orderEmbOfFin hScard, (S.orderEmbOfFin hScard).strictMono⟩
      have hmem' : ∀ k : Fin 3, I'.1 k ∈ Set.range f := by
        intro k
        have hk : I'.1 k ∈ S := Finset.orderEmbOfFin_mem S hScard k
        simpa [S] using hk
      choose σ hσ using hmem'
      have hσ_inj : Function.Injective σ := by
        intro a b hab; apply I'.2.injective; rw [← hσ a, ← hσ b, hab]
      let σe : Equiv.Perm (Fin 3) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
      have hf_eq : f ∘ σe = I'.1 := by apply funext; intro k; exact hσ k
      have hsub1 : (Matrix.transpose (Matrix.of fun i j => (b₁ i).1 (f j))).submatrix σe id =
          Matrix.transpose (Matrix.of fun i j => (b₁ i).1 (I'.1 j)) := by
        ext i j; simp [Matrix.transpose_apply, ← congrFun hf_eq i]
      have hsub2 : (Matrix.transpose (Matrix.of fun i j => (b₂ i).1 (f j))).submatrix σe id =
          Matrix.transpose (Matrix.of fun i j => (b₂ i).1 (I'.1 j)) := by
        ext i j; simp [Matrix.transpose_apply, ← congrFun hf_eq i]
      have hd1 := congrArg Matrix.det hsub1
      have hd2 := congrArg Matrix.det hsub2
      rw [Matrix.det_permute, Matrix.det_transpose, Matrix.det_transpose] at hd1 hd2
      have hpl1 : (Matrix.of fun i j => (b₁ i).1 (I'.1 j)).det = pluckerVec W₁ I' := rfl
      have hpl2 : (Matrix.of fun i j => (b₂ i).1 (I'.1 j)).det = pluckerVec W₂ I' := rfl
      rw [hpl1] at hd1
      rw [hpl2] at hd2
      have hsign : ((Equiv.Perm.sign σe : ℤ) : ℂ) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σe) with h | h <;> simp [h]
      apply mul_left_cancel₀ hsign
      calc ((Equiv.Perm.sign σe : ℤ) : ℂ) * Matrix.det (fun i j => (b₁ i).1 (f j))
          = pluckerVec W₁ I' := hd1
        _ = (c : ℂ) * pluckerVec W₂ I' := by simpa using (congrFun hc I').symm
        _ = (c : ℂ) * (((Equiv.Perm.sign σe : ℤ) : ℂ) * Matrix.det (fun i j => (b₂ i).1 (f j))) := by
            rw [← hd2]; rfl
        _ = ((Equiv.Perm.sign σe : ℤ) : ℂ) * ((c : ℂ) * Matrix.det (fun i j => (b₂ i).1 (f j))) := by
            ring
    · rw [Function.not_injective_iff] at hf
      rcases hf with ⟨j₁, j₂, hfj, hjne⟩
      have hz1 : Matrix.det (fun i j => (b₁ i).1 (f j)) = 0 :=
        Matrix.det_zero_of_column_eq hjne fun k => by simp [hfj]
      have hz2 : Matrix.det (fun i j => (b₂ i).1 (f j)) = 0 :=
        Matrix.det_zero_of_column_eq hjne fun k => by simp [hfj]
      rw [hz1, hz2, mul_zero]
  have haug_rel : ∀ (y : Fin 6 → ℂ) (k : Fin 6),
      (augMat b₁ I₀ k y).det = (c : ℂ) * (augMat b₂ I₀ k y).det := by
    intro y k
    rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : ∀ (W' : Grassmannian ℂ 3 6) (b' : Module.Basis (Fin 3) ℂ W'.1),
        ((augMat b' I₀ k y).submatrix Fin.succ j.succAbove).det =
          Matrix.det (fun i t => (b' i).1 (Fin.cases k I₀.1 (j.succAbove t))) := by
      intro W' b'; congr 1
    rw [hsub W₁ b₁, hsub W₂ b₂, hdet_rel]
    simp only [augMat, Matrix.of_apply, Fin.cases_zero]
    ring
  have hle : W₁.1 ≤ W₂.1 := by
    intro x hx
    let B₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (b₂ i).1 (I₀.1 j)
    have hB2_det : (Matrix.transpose B₂).det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hI₀2
    let α : Fin 3 → ℂ := Matrix.mulVec (Matrix.transpose B₂)⁻¹ (fun j => x (I₀.1 j))
    let x' : Fin 6 → ℂ := ∑ i : Fin 3, α i • (b₂ i).1
    have hx' : x' ∈ W₂.1 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b₂ i).2
    have hagree : ∀ j : Fin 3, x' (I₀.1 j) = x (I₀.1 j) := by
      intro j
      have hmul : Matrix.mulVec (Matrix.transpose B₂) α = fun j => x (I₀.1 j) := by
        dsimp [α]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB2_det), Matrix.one_mulVec]
      have hj := congrFun hmul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B₂, Matrix.of_apply,
        Fin.sum_univ_three] at hj
      simpa [x', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, mul_comm] using hj
    have hxx' : x = x' := by
      ext k
      have haug0 : (augMat b₂ I₀ k (x - x')).det = 0 := by
        rw [augMat_det_sub, augMat_det_zero_of_mem b₂ I₀ k hx', sub_zero]
        have h1 : (augMat b₁ I₀ k x).det = 0 := augMat_det_zero_of_mem b₁ I₀ k hx
        rw [haug_rel x k] at h1
        exact (mul_eq_zero.mp h1).resolve_left c.ne_zero
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at haug0
      have hsub0 : ((augMat b₂ I₀ k (x - x')).submatrix Fin.succ (Fin.succAbove 0)).det =
          pluckerVec W₂ I₀ := by
        rw [augMat_submatrix_zero]; rfl
      have h0_eq : (augMat b₂ I₀ k (x - x')) 0 0 = x k - x' k := by simp [augMat]
      have h1_eq : (augMat b₂ I₀ k (x - x')) 0 1 = 0 := by
        change x (I₀.1 0) - x' (I₀.1 0) = 0; rw [hagree 0, sub_self]
      have h2_eq : (augMat b₂ I₀ k (x - x')) 0 2 = 0 := by
        change x (I₀.1 1) - x' (I₀.1 1) = 0; rw [hagree 1, sub_self]
      have h3_eq : (augMat b₂ I₀ k (x - x')) 0 3 = 0 := by
        change x (I₀.1 2) - x' (I₀.1 2) = 0; rw [hagree 2, sub_self]
      rw [h0_eq, h1_eq, h2_eq, h3_eq, hsub0] at haug0
      simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero] at haug0
      exact sub_eq_zero.mp ((mul_eq_zero.mp haug0).resolve_right hI₀2)
    rw [hxx']
    exact hx'
  apply Subtype.ext
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [W₁.2, W₂.2])

/-! ### Part 3: `X_family` is closed -/

lemma eval_smul_of_hom {I : Type} [Fintype I] {f : MvPolynomial I ℂ} {d : ℕ}
    (hf : MvPolynomial.IsHomogeneous f d) (c : ℂ) (x : I → ℂ) :
    MvPolynomial.eval (c • x) f = c ^ d * MvPolynomial.eval x f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : I, m i = d := by
    have hwf := hf (MvPolynomial.mem_support_iff.mp hm)
    change (Finsupp.weight 1) m = d at hwf
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hwf
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hwf
  have hprod : (∏ i : I, (c * x i) ^ m i) = c ^ d * ∏ i : I, x i ^ m i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  ring

lemma proj_isClosed_iff {I : Type} [Fintype I] (Z : Set (Projectivization ℂ (I → ℂ))) :
    letI := projZariskiTopology ℂ I
    IsClosed Z ↔ IsProjZariskiClosed ℂ I Z := by
  letI := projZariskiTopology ℂ I
  rw [← isOpen_compl_iff]
  change (Zᶜ)ᶜ ∈ { W | IsProjZariskiClosed ℂ I W } ↔ _
  rw [compl_compl]
  rfl

def activeIdx : Set (PluckerIdx 3 6) :=
  {I012, I014, I015, I023, I034, I035, I123, I134, I135}

noncomputable def S_X : Set (MvPolynomial (PluckerIdx 3 6) ℂ) :=
  { f | ∃ I : PluckerIdx 3 6, I ∉ activeIdx ∧ f = MvPolynomial.X I } ∪
  { MvPolynomial.X I023 + MvPolynomial.X I014,
    MvPolynomial.X I123 + MvPolynomial.X I015,
    MvPolynomial.X I134 - MvPolynomial.X I035,
    MvPolynomial.X I012 * MvPolynomial.X I034 - MvPolynomial.X I014 * MvPolynomial.X I014,
    MvPolynomial.X I012 * MvPolynomial.X I135 - MvPolynomial.X I015 * MvPolynomial.X I015,
    MvPolynomial.X I034 * MvPolynomial.X I135 - MvPolynomial.X I035 * MvPolynomial.X I035,
    MvPolynomial.X I012 * MvPolynomial.X I035 - MvPolynomial.X I014 * MvPolynomial.X I015,
    MvPolynomial.X I014 * MvPolynomial.X I035 - MvPolynomial.X I034 * MvPolynomial.X I015,
    MvPolynomial.X I014 * MvPolynomial.X I135 - MvPolynomial.X I035 * MvPolynomial.X I015 }

lemma S_X_hom : ∀ f ∈ S_X, ∃ d : ℕ, MvPolynomial.IsHomogeneous f d := by
  rintro f (⟨I, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
  · exact ⟨1, (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)⟩
  · exact ⟨1, (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)⟩
  · exact ⟨1, (MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_X _ _)⟩
  · exact ⟨2, ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
  · exact ⟨2, ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
  · exact ⟨2, ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
  · exact ⟨2, ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
  · exact ⟨2, ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
  · exact ⟨2, ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩

lemma qVec_eq_zero_of_not_active (v : Fin 3 → ℂ) {I : PluckerIdx 3 6} (hI : I ∉ activeIdx) :
    qVec v I = 0 := by
  have h01 : (I.1 0).1 < (I.1 1).1 := I.2 (by decide)
  have h12 : (I.1 1).1 < (I.1 2).1 := I.2 (by decide)
  rcases h0 : I.1 0 with ⟨a, ha⟩
  rcases h1 : I.1 1 with ⟨b, hb⟩
  rcases h2 : I.1 2 with ⟨c, hc⟩
  simp_rw [h0, h1] at h01
  simp_rw [h1, h2] at h12
  have hm : ∀ x y z : Fin 6, a = x.1 → b = y.1 → c = z.1 → I.1 = ![x, y, z] := by
    intro x y z hx hy hz
    ext k; fin_cases k
    · change (I.1 0).1 = x.1; rw [h0]; exact hx
    · change (I.1 1).1 = y.1; rw [h1]; exact hy
    · change (I.1 2).1 = z.1; rw [h2]; exact hz
  change qEntry v (I.1 0).1 (I.1 1).1 (I.1 2).1 = 0
  rw [h0, h1, h2]
  change qEntry v a b c = 0
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl
  · rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl
    · rcases (by omega : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl | rfl
      · exact False.elim (hI (Or.inl (Subtype.ext (hm 0 1 2 rfl rfl rfl))))
      · rfl
      · exact False.elim (hI (Or.inr (Or.inl (Subtype.ext (hm 0 1 4 rfl rfl rfl)))))
      · exact False.elim (hI (Or.inr (Or.inr (Or.inl (Subtype.ext (hm 0 1 5 rfl rfl rfl))))))
    · rcases (by omega : c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl
      · exact False.elim (hI (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hm 0 2 3 rfl rfl rfl)))))))
      · rfl
      · rfl
    · rcases (by omega : c = 4 ∨ c = 5) with rfl | rfl
      · exact False.elim (hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hm 0 3 4 rfl rfl rfl))))))))
      · exact False.elim (hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hm 0 3 5 rfl rfl rfl)))))))))
    · have : c = 5 := by omega
      subst this; rfl
  · rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl
    · rcases (by omega : c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl
      · exact False.elim (hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hm 1 2 3 rfl rfl rfl))))))))))
      · rfl
      · rfl
    · rcases (by omega : c = 4 ∨ c = 5) with rfl | rfl
      · exact False.elim (hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (hm 1 3 4 rfl rfl rfl)))))))))))
      · exact False.elim (hI (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (hm 1 3 5 rfl rfl rfl)))))))))))
    · have : c = 5 := by omega
      subst this; rfl
  · rcases (by omega : b = 3 ∨ b = 4) with rfl | rfl
    · rcases (by omega : c = 4 ∨ c = 5) with rfl | rfl <;> rfl
    · have : c = 5 := by omega
      subst this; rfl
  · have hb4 : b = 4 := by omega
    have hc5 : c = 5 := by omega
    subst hb4; subst hc5; rfl

lemma qVec_I012 (v : Fin 3 → ℂ) : qVec v I012 = v 0 ^ 2 := rfl
lemma qVec_I014 (v : Fin 3 → ℂ) : qVec v I014 = v 0 * v 1 := rfl
lemma qVec_I015 (v : Fin 3 → ℂ) : qVec v I015 = v 0 * v 2 := rfl
lemma qVec_I023 (v : Fin 3 → ℂ) : qVec v I023 = -(v 0 * v 1) := rfl
lemma qVec_I034 (v : Fin 3 → ℂ) : qVec v I034 = v 1 ^ 2 := rfl
lemma qVec_I035 (v : Fin 3 → ℂ) : qVec v I035 = v 1 * v 2 := rfl
lemma qVec_I123 (v : Fin 3 → ℂ) : qVec v I123 = -(v 0 * v 2) := rfl
lemma qVec_I134 (v : Fin 3 → ℂ) : qVec v I134 = v 1 * v 2 := rfl
lemma qVec_I135 (v : Fin 3 → ℂ) : qVec v I135 = v 2 ^ 2 := rfl

lemma S_X_vanish_qVec (v : Fin 3 → ℂ) : ∀ f ∈ S_X, MvPolynomial.eval (qVec v) f = 0 := by
  rintro f (⟨I, hI, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [qVec_eq_zero_of_not_active v hI]
  · simp only [MvPolynomial.eval_add, MvPolynomial.eval_X]
    rw [qVec_I023, qVec_I014]; ring
  · simp only [MvPolynomial.eval_add, MvPolynomial.eval_X]
    rw [qVec_I123, qVec_I015]; ring
  · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X]
    rw [qVec_I134, qVec_I035]; ring
  · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [qVec_I012, qVec_I034, qVec_I014]; ring
  · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [qVec_I012, qVec_I135, qVec_I015]; ring
  · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [qVec_I034, qVec_I135, qVec_I035]; ring
  · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [qVec_I012, qVec_I035, qVec_I014, qVec_I015]; ring
  · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [qVec_I014, qVec_I035, qVec_I034, qVec_I015]; ring
  · simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [qVec_I014, qVec_I135, qVec_I035, qVec_I015]; ring

lemma qVec_zero (I : PluckerIdx 3 6) : qVec 0 I = 0 := by
  by_cases hI : I ∈ activeIdx
  · rcases hI with h | h | h | h | h | h | h | h | h
    · rw [h, qVec_I012]; simp
    · rw [h, qVec_I014]; simp
    · rw [h, qVec_I015]; simp
    · rw [h, qVec_I023]; simp
    · rw [h, qVec_I034]; simp
    · rw [h, qVec_I035]; simp
    · rw [h, qVec_I123]; simp
    · rw [h, qVec_I134]; simp
    · rw [Set.mem_singleton_iff.mp h, qVec_I135]; simp
  · exact qVec_eq_zero_of_not_active 0 hI

lemma qVec_smul (c : ℂ) (v : Fin 3 → ℂ) (I : PluckerIdx 3 6) :
    qVec (c • v) I = c ^ 2 * qVec v I := by
  by_cases hI : I ∈ activeIdx
  · rcases hI with h | h | h | h | h | h | h | h | h
    · rw [h, qVec_I012, qVec_I012]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [h, qVec_I014, qVec_I014]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [h, qVec_I015, qVec_I015]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [h, qVec_I023, qVec_I023]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [h, qVec_I034, qVec_I034]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [h, qVec_I035, qVec_I035]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [h, qVec_I123, qVec_I123]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [h, qVec_I134, qVec_I134]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [Set.mem_singleton_iff.mp h, qVec_I135, qVec_I135]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [qVec_eq_zero_of_not_active _ hI, qVec_eq_zero_of_not_active _ hI, mul_zero]

lemma mem_X_of_qVec_proportional {W : Grassmannian ℂ 3 6} (v : Fin 3 → ℂ) {d : ℂ} (hd : d ≠ 0)
    (hq : ∀ I : PluckerIdx 3 6, qVec v I = d * (pluckerMap ℂ 3 6 W).rep I) :
    W ∈ X_family := by
  let y := (pluckerMap ℂ 3 6 W).rep
  have hy_ne : y ≠ 0 := (pluckerMap ℂ 3 6 W).rep_nonzero
  have hv : v ≠ 0 := by
    intro hv0
    apply hy_ne
    ext I
    have := hq I
    rw [hv0, qVec_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hd
  let p := Projectivization.mk ℂ v hv
  refine ⟨p, ?_⟩
  apply pluckerMap_inj
  rw [pluckerMap_phi p, ← Projectivization.mk_rep (pluckerMap ℂ 3 6 W)]
  have hrep : ∃ u : ℂˣ, u • v = p.rep := by
    have := (Projectivization.mk_rep p).symm
    rw [Projectivization.mk_eq_mk_iff] at this
    rcases this with ⟨u, hu⟩
    exact ⟨u⁻¹, by rw [← hu, inv_smul_smul]⟩
  rcases hrep with ⟨u, hu⟩
  have hq_rep : ∀ I, qVec p.rep I = ((u : ℂ) ^ 2 * d) * y I := by
    intro I
    rw [← hu]
    change qVec ((u : ℂ) • v) I = ((u : ℂ) ^ 2 * d) * y I
    rw [qVec_smul, hq I]
    ring
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((u : ℂ) ^ 2 * d) (mul_ne_zero (pow_ne_zero 2 u.ne_zero) hd), ?_⟩
  ext I
  change ((u : ℂ) ^ 2 * d) * y I = qVec p.rep I
  exact (hq_rep I).symm

lemma X_isClosed : IsClosed X_family := by
  letI := projZariskiTopology ℂ (PluckerIdx 3 6)
  let Z : Set (Projectivization ℂ (PluckerIdx 3 6 → ℂ)) :=
    { p | ∀ f ∈ S_X, MvPolynomial.eval p.rep f = 0 }
  refine (isClosed_induced_iff (f := pluckerMap ℂ 3 6)).mpr ⟨Z, ?_, ?_⟩
  · rw [proj_isClosed_iff]
    exact ⟨S_X, S_X_hom, rfl⟩
  · ext W
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Z]
    constructor
    · intro hW
      let y := (pluckerMap ℂ 3 6 W).rep
      have hy_ne : y ≠ 0 := (pluckerMap ℂ 3 6 W).rep_nonzero
      have h0 : ∀ I : PluckerIdx 3 6, I ∉ activeIdx → y I = 0 := fun I hI => by
        have := hW (MvPolynomial.X I) (Or.inl ⟨I, hI, rfl⟩)
        simpa only [MvPolynomial.eval_X] using this
      have h023 : y I023 = -y I014 := by
        have := hW _ (Or.inr (Or.inl rfl))
        simp only [MvPolynomial.eval_add, MvPolynomial.eval_X] at this; linear_combination this
      have h123 : y I123 = -y I015 := by
        have := hW _ (Or.inr (Or.inr (Or.inl rfl)))
        simp only [MvPolynomial.eval_add, MvPolynomial.eval_X] at this; linear_combination this
      have h134 : y I134 = y I035 := by
        have := hW _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X] at this; linear_combination this
      have hq1 : y I012 * y I034 = y I014 * y I014 := by
        have := hW _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
      have hq2 : y I012 * y I135 = y I015 * y I015 := by
        have := hW _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
      have hq3 : y I034 * y I135 = y I035 * y I035 := by
        have := hW _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
      have hq4 : y I012 * y I035 = y I014 * y I015 := by
        have := hW _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
      have hq5 : y I014 * y I035 = y I034 * y I015 := by
        have := hW _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
      have hq6 : y I014 * y I135 = y I035 * y I015 := by
        have := hW _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
      have hdiag : y I012 ≠ 0 ∨ y I034 ≠ 0 ∨ y I135 ≠ 0 := by
        by_contra h
        push Not at h
        rcases h with ⟨a0, b0, c0⟩
        have e14 : y I014 = 0 := by
          have : y I014 * y I014 = 0 := by rw [← hq1, a0, zero_mul]
          exact mul_self_eq_zero.mp this
        have e15 : y I015 = 0 := by
          have : y I015 * y I015 = 0 := by rw [← hq2, a0, zero_mul]
          exact mul_self_eq_zero.mp this
        have e35 : y I035 = 0 := by
          have : y I035 * y I035 = 0 := by rw [← hq3, b0, zero_mul]
          exact mul_self_eq_zero.mp this
        apply hy_ne
        ext I
        by_cases hI : I ∈ activeIdx
        · rcases hI with h | h | h | h | h | h | h | h | h
          · rw [h]; exact a0
          · rw [h]; exact e14
          · rw [h]; exact e15
          · rw [h, h023, e14, neg_zero]; rfl
          · rw [h]; exact b0
          · rw [h]; exact e35
          · rw [h, h123, e15, neg_zero]; rfl
          · rw [h, h134, e35]; rfl
          · rw [Set.mem_singleton_iff.mp h]; exact c0
        · exact h0 I hI
      have vec3_vals : ∀ (a b c : ℂ),
          (![a, b, c] : Fin 3 → ℂ) 0 = a ∧
          (![a, b, c] : Fin 3 → ℂ) 1 = b ∧
          (![a, b, c] : Fin 3 → ℂ) 2 = c := fun _ _ _ => ⟨rfl, rfl, rfl⟩
      rcases hdiag with ha0 | hb0 | hc0
      · refine mem_X_of_qVec_proportional ![y I012, y I014, y I015] ha0 fun I => ?_
        change qVec ![y I012, y I014, y I015] I = y I012 * y I
        by_cases hI : I ∈ activeIdx
        · rcases hI with h | h | h | h | h | h | h | h | h
          · rw [h, qVec_I012]; simp only [vec3_vals]; ring
          · rw [h, qVec_I014]; simp only [vec3_vals]
          · rw [h, qVec_I015]; simp only [vec3_vals]
          · rw [h, qVec_I023, h023]; simp only [vec3_vals]; ring
          · rw [h, qVec_I034, hq1]; simp only [vec3_vals]; ring
          · rw [h, qVec_I035, hq4]; simp only [vec3_vals]
          · rw [h, qVec_I123, h123]; simp only [vec3_vals]; ring
          · rw [h, qVec_I134, h134, hq4]; simp only [vec3_vals]
          · rw [Set.mem_singleton_iff.mp h, qVec_I135, hq2]; simp only [vec3_vals]; ring
        · rw [qVec_eq_zero_of_not_active _ hI, h0 I hI, mul_zero]
      · refine mem_X_of_qVec_proportional ![y I014, y I034, y I035] hb0 fun I => ?_
        change qVec ![y I014, y I034, y I035] I = y I034 * y I
        by_cases hI : I ∈ activeIdx
        · rcases hI with h | h | h | h | h | h | h | h | h
          · rw [h, qVec_I012]; simp only [vec3_vals]; linear_combination -hq1
          · rw [h, qVec_I014]; simp only [vec3_vals]; ring
          · rw [h, qVec_I015]; simp only [vec3_vals]; linear_combination hq5
          · rw [h, qVec_I023, h023]; simp only [vec3_vals]; ring
          · rw [h, qVec_I034]; simp only [vec3_vals]; ring
          · rw [h, qVec_I035]; simp only [vec3_vals]
          · rw [h, qVec_I123, h123]; simp only [vec3_vals]; linear_combination -hq5
          · rw [h, qVec_I134, h134]; simp only [vec3_vals]
          · rw [Set.mem_singleton_iff.mp h, qVec_I135, hq3]; simp only [vec3_vals]; ring
        · rw [qVec_eq_zero_of_not_active _ hI, h0 I hI, mul_zero]
      · refine mem_X_of_qVec_proportional ![y I015, y I035, y I135] hc0 fun I => ?_
        change qVec ![y I015, y I035, y I135] I = y I135 * y I
        by_cases hI : I ∈ activeIdx
        · rcases hI with h | h | h | h | h | h | h | h | h
          · rw [h, qVec_I012]; simp only [vec3_vals]; linear_combination -hq2
          · rw [h, qVec_I014]; simp only [vec3_vals]; linear_combination -hq6
          · rw [h, qVec_I015]; simp only [vec3_vals]; ring
          · rw [h, qVec_I023, h023]; simp only [vec3_vals]; linear_combination hq6
          · rw [h, qVec_I034]; simp only [vec3_vals]; linear_combination -hq3
          · rw [h, qVec_I035]; simp only [vec3_vals]; ring
          · rw [h, qVec_I123, h123]; simp only [vec3_vals]; ring
          · rw [h, qVec_I134, h134]; simp only [vec3_vals]; ring
          · rw [Set.mem_singleton_iff.mp h, qVec_I135]; simp only [vec3_vals]; ring
        · rw [qVec_eq_zero_of_not_active _ hI, h0 I hI, mul_zero]
    · rintro ⟨p, rfl⟩ f hf
      have hp := pluckerMap_phi p
      rw [hp]
      have hrep := (Projectivization.mk_rep (Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero))).symm
      rw [Projectivization.mk_eq_mk_iff] at hrep
      rcases hrep with ⟨c, hc⟩
      rcases S_X_hom f hf with ⟨d, hd⟩
      have hsmul : (Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero)).rep =
          (c : ℂ)⁻¹ • qVec p.rep := by
        calc (Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero)).rep
            = (c : ℂ)⁻¹ • ((c : ℂ) • (Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero)).rep) :=
                (inv_smul_smul₀ c.ne_zero _).symm
          _ = (c : ℂ)⁻¹ • qVec p.rep := by rw [← Units.smul_def, hc]
      rw [hsmul, eval_smul_of_hom hd, S_X_vanish_qVec p.rep f hf, mul_zero]

/-! ### Part 4: Irreducibility, homeomorphism `ℙ² ≃ₜ X_family`, and Krull dimension `2` -/

lemma projSpace_isIrreducible (n : ℕ) :
    letI := projZariskiTopology ℂ (Fin (n + 1))
    IsIrreducible (Set.univ : Set (Projectivization ℂ (Fin (n + 1) → ℂ))) := by
  letI := projZariskiTopology ℂ (Fin (n + 1))
  haveI : Nontrivial (Fin (n + 1) → ℂ) := Function.nontrivial
  let e0 : Fin (n + 1) → ℂ := fun i => if i = 0 then 1 else 0
  have he0 : e0 ≠ 0 := by intro h; have := congrFun h 0; simp [e0] at this
  refine ⟨⟨Projectivization.mk ℂ e0 he0, trivial⟩, ?_⟩
  intro u v hu hv ⟨p₁, _, hp₁u⟩ ⟨p₂, _, hp₂v⟩
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have huc : IsClosed uᶜ := hu.isClosed_compl
  have hvc : IsClosed vᶜ := hv.isClosed_compl
  rw [proj_isClosed_iff] at huc hvc
  rcases huc with ⟨S₁, hS₁hom, hS₁eq⟩
  rcases hvc with ⟨S₂, hS₂hom, hS₂eq⟩
  have hp₁_not : p₁ ∉ uᶜ := fun h => h hp₁u
  have hp₂_not : p₂ ∉ vᶜ := fun h => h hp₂v
  rw [hS₁eq] at hp₁_not
  rw [hS₂eq] at hp₂_not
  simp only [Set.mem_ofPred_eq] at hp₁_not hp₂_not
  push Not at hp₁_not hp₂_not
  rcases hp₁_not with ⟨f₁, hf₁S, hf₁ne⟩
  rcases hp₂_not with ⟨f₂, hf₂S, hf₂ne⟩
  have hf₁0 : f₁ ≠ 0 := fun h => hf₁ne (by simp [h])
  have hf₂0 : f₂ ≠ 0 := fun h => hf₂ne (by simp [h])
  let g : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X 0 * f₁ * f₂
  have hg_eval : ∀ x : Fin (n + 1) → ℂ, MvPolynomial.eval x g = 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [g]
    · let q := Projectivization.mk ℂ x hx
      have hq_mem : q ∈ uᶜ ∪ vᶜ := by
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have hq_int : q ∈ (Set.univ ∩ (u ∩ v)) := ⟨trivial, not_not.mp hnot.1, not_not.mp hnot.2⟩
        rw [h_empty] at hq_int
        exact hq_int
      have hrep : ∃ u : ℂˣ, q.rep = (u : ℂ) • x := by
        have := (Projectivization.mk_rep q).symm
        rw [Projectivization.mk_eq_mk_iff] at this
        rcases this with ⟨c, hc⟩
        exact ⟨c⁻¹, by rw [Units.val_inv_eq_inv_val, ← hc, Units.smul_def, inv_smul_smul₀ c.ne_zero]⟩
      rcases hrep with ⟨c, hcreq⟩
      rcases hq_mem with hq_u | hq_v
      · rw [hS₁eq] at hq_u
        have h1 := hq_u f₁ hf₁S
        rcases hS₁hom f₁ hf₁S with ⟨d₁, hd₁⟩
        rw [hcreq, eval_smul_of_hom hd₁] at h1
        have hx1 : MvPolynomial.eval x f₁ = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d₁ c.ne_zero)
        simp [g, hx1]
      · rw [hS₂eq] at hq_v
        have h2 := hq_v f₂ hf₂S
        rcases hS₂hom f₂ hf₂S with ⟨d₂, hd₂⟩
        rw [hcreq, eval_smul_of_hom hd₂] at h2
        have hx2 : MvPolynomial.eval x f₂ = 0 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero d₂ c.ne_zero)
        simp [g, hx2]
  have hg0 : g = 0 := MvPolynomial.funext_iff.mpr hg_eval
  have hX0 : (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ) ≠ 0 :=
    MvPolynomial.X_ne_zero 0
  rcases mul_eq_zero.mp hg0 with h1 | h2
  · rcases mul_eq_zero.mp h1 with hX | hf1
    · exact hX0 hX
    · exact hf₁0 hf1
  · exact hf₂0 h2

lemma isHomogeneous_eval₂ {I J : Type*} [Fintype J] {f : MvPolynomial J ℂ} {g : J → MvPolynomial I ℂ}
    {d k : ℕ} (hf : MvPolynomial.IsHomogeneous f d)
    (hg : ∀ j, MvPolynomial.IsHomogeneous (g j) k) :
    MvPolynomial.IsHomogeneous (MvPolynomial.eval₂ MvPolynomial.C g f) (k * d) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_induction _ (fun p => MvPolynomial.IsHomogeneous p (k * d))
    (fun _ _ hp hq => hp.add hq) (MvPolynomial.isHomogeneous_zero _ _ _) fun m hm => ?_
  have hdeg : ∑ j ∈ m.support, m j = d := by
    have hwf := hf (MvPolynomial.mem_support_iff.mp hm)
    unfold Finsupp.degree at hwf
    rw [Finsupp.weight_apply] at hwf
    simpa [Finsupp.sum] using hwf
  have hprod : ∀ s : Finset J, ∀ d' : ℕ, ∑ j ∈ s, m j = d' →
      MvPolynomial.IsHomogeneous (∏ j ∈ s, g j ^ m j) (k * d') := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro d' hs
      simp only [Finset.sum_empty] at hs
      rw [← hs, mul_zero, Finset.prod_empty]
      exact MvPolynomial.isHomogeneous_one I ℂ
    | @insert a s' has ih =>
      intro d' hs
      rw [Finset.prod_insert has]
      rw [Finset.sum_insert has] at hs
      have ih' := ih (∑ j ∈ s', m j) rfl
      have ha : MvPolynomial.IsHomogeneous (g a ^ m a) (k * m a) := (hg a).pow (m a)
      have hmul := ha.mul ih'
      rwa [← Nat.mul_add, hs] at hmul
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (hprod m.support d hdeg)

noncomputable def qPoly (I : PluckerIdx 3 6) : MvPolynomial (Fin 3) ℂ :=
  if I.1 = I012.1 then MvPolynomial.X 0 * MvPolynomial.X 0
  else if I.1 = I014.1 then MvPolynomial.X 0 * MvPolynomial.X 1
  else if I.1 = I015.1 then MvPolynomial.X 0 * MvPolynomial.X 2
  else if I.1 = I023.1 then 0 - MvPolynomial.X 0 * MvPolynomial.X 1
  else if I.1 = I034.1 then MvPolynomial.X 1 * MvPolynomial.X 1
  else if I.1 = I035.1 then MvPolynomial.X 1 * MvPolynomial.X 2
  else if I.1 = I123.1 then 0 - MvPolynomial.X 0 * MvPolynomial.X 2
  else if I.1 = I134.1 then MvPolynomial.X 1 * MvPolynomial.X 2
  else if I.1 = I135.1 then MvPolynomial.X 2 * MvPolynomial.X 2
  else 0

lemma qPoly_hom (I : PluckerIdx 3 6) : MvPolynomial.IsHomogeneous (qPoly I) 2 := by
  dsimp only [qPoly]
  split_ifs
  · exact (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  · exact (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  · exact (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  · exact (MvPolynomial.isHomogeneous_zero _ _ _).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))
  · exact (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  · exact (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  · exact (MvPolynomial.isHomogeneous_zero _ _ _).sub
      ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))
  · exact (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  · exact (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma qPoly_eval (v : Fin 3 → ℂ) (I : PluckerIdx 3 6) :
    MvPolynomial.eval v (qPoly I) = qVec v I := by
  dsimp only [qPoly]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · have hI : I = I012 := Subtype.ext h1
    rw [hI, qVec_I012]; simp [sq]
  · have hI : I = I014 := Subtype.ext h2
    rw [hI, qVec_I014]; simp
  · have hI : I = I015 := Subtype.ext h3
    rw [hI, qVec_I015]; simp
  · have hI : I = I023 := Subtype.ext h4
    rw [hI, qVec_I023]; simp
  · have hI : I = I034 := Subtype.ext h5
    rw [hI, qVec_I034]; simp [sq]
  · have hI : I = I035 := Subtype.ext h6
    rw [hI, qVec_I035]; simp
  · have hI : I = I123 := Subtype.ext h7
    rw [hI, qVec_I123]; simp
  · have hI : I = I134 := Subtype.ext h8
    rw [hI, qVec_I134]; simp
  · have hI : I = I135 := Subtype.ext h9
    rw [hI, qVec_I135]; simp [sq]
  · have hna : I ∉ activeIdx := by
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h)
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
      · exact h4 rfl
      · exact h5 rfl
      · exact h6 rfl
      · exact h7 rfl
      · exact h8 rfl
      · rw [Set.mem_singleton_iff] at h; subst h; exact h9 rfl
    rw [qVec_eq_zero_of_not_active v hna]
    simp

lemma continuous_proj_of_hom {I J : Type} [Fintype I] [Fintype J]
    (L : J → MvPolynomial I ℂ) (k : ℕ) (hL : ∀ j, MvPolynomial.IsHomogeneous (L j) k)
    (U : Set (Projectivization ℂ (I → ℂ)))
    (hU : ∀ p ∈ U, (fun j => MvPolynomial.eval p.rep (L j)) ≠ 0) :
    letI := projZariskiTopology ℂ I
    letI := projZariskiTopology ℂ J
    Continuous (fun p : U =>
      Projectivization.mk ℂ (fun j => MvPolynomial.eval p.1.rep (L j)) (hU p.1 p.2)) := by
  letI := projZariskiTopology ℂ I
  letI := projZariskiTopology ℂ J
  rw [continuous_iff_isClosed]
  intro Z hZ
  rw [proj_isClosed_iff] at hZ
  rcases hZ with ⟨S, hShom, rfl⟩
  let S' : Set (MvPolynomial I ℂ) := (fun f => MvPolynomial.eval₂ MvPolynomial.C L f) '' S
  have hS'hom : ∀ g ∈ S', ∃ d : ℕ, MvPolynomial.IsHomogeneous g d := by
    rintro g ⟨f, hf, rfl⟩
    rcases hShom f hf with ⟨d, hd⟩
    exact ⟨k * d, isHomogeneous_eval₂ hd hL⟩
  let Z' : Set (Projectivization ℂ (I → ℂ)) :=
    { p | ∀ g ∈ S', MvPolynomial.eval p.rep g = 0 }
  have hZ'closed : IsClosed Z' := by
    rw [proj_isClosed_iff]
    exact ⟨S', hS'hom, rfl⟩
  have hpre : (fun p : U =>
      Projectivization.mk ℂ (fun j => MvPolynomial.eval p.1.rep (L j)) (hU p.1 p.2)) ⁻¹'
        { q | ∀ f ∈ S, MvPolynomial.eval q.rep f = 0 } = Subtype.val ⁻¹' Z' := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Z', S', Set.mem_image]
    constructor
    · rintro hp g ⟨f, hf, rfl⟩
      have hfp := hp f hf
      let q := Projectivization.mk ℂ (fun j => MvPolynomial.eval p.1.rep (L j)) (hU p.1 p.2)
      have hrep := (Projectivization.mk_rep q).symm
      rw [Projectivization.mk_eq_mk_iff] at hrep
      rcases hrep with ⟨c, hc⟩
      have hsmul : q.rep = (c : ℂ)⁻¹ • (fun j => MvPolynomial.eval p.1.rep (L j)) := by
        calc q.rep = (c : ℂ)⁻¹ • ((c : ℂ) • q.rep) := (inv_smul_smul₀ c.ne_zero _).symm
          _ = (c : ℂ)⁻¹ • (fun j => MvPolynomial.eval p.1.rep (L j)) := by rw [← Units.smul_def, hc]
      rcases hShom f hf with ⟨d, hd⟩
      change MvPolynomial.eval q.rep f = 0 at hfp
      rw [hsmul, eval_smul_of_hom hd] at hfp
      have hv0 : MvPolynomial.eval (fun j => MvPolynomial.eval p.1.rep (L j)) f = 0 :=
        (mul_eq_zero.mp hfp).resolve_left (pow_ne_zero d (inv_ne_zero c.ne_zero))
      rw [MvPolynomial.eval_eval₂, show (MvPolynomial.eval p.1.rep).comp MvPolynomial.C = RingHom.id ℂ from by ext c; simp]
      exact hv0
    · intro hp f hf
      have hgp := hp _ ⟨f, hf, rfl⟩
      rw [MvPolynomial.eval_eval₂, show (MvPolynomial.eval p.1.rep).comp MvPolynomial.C = RingHom.id ℂ from by ext c; simp] at hgp
      have hv0 : MvPolynomial.eval (fun j => MvPolynomial.eval p.1.rep (L j)) f = 0 := hgp
      let q := Projectivization.mk ℂ (fun j => MvPolynomial.eval p.1.rep (L j)) (hU p.1 p.2)
      have hrep := (Projectivization.mk_rep q).symm
      rw [Projectivization.mk_eq_mk_iff] at hrep
      rcases hrep with ⟨c, hc⟩
      have hsmul : q.rep = (c : ℂ)⁻¹ • (fun j => MvPolynomial.eval p.1.rep (L j)) := by
        calc q.rep = (c : ℂ)⁻¹ • ((c : ℂ) • q.rep) := (inv_smul_smul₀ c.ne_zero _).symm
          _ = (c : ℂ)⁻¹ • (fun j => MvPolynomial.eval p.1.rep (L j)) := by rw [← Units.smul_def, hc]
      rcases hShom f hf with ⟨d, hd⟩
      change MvPolynomial.eval q.rep f = 0
      rw [hsmul, eval_smul_of_hom hd, hv0, mul_zero]
  rw [hpre]
  exact hZ'closed.preimage continuous_subtype_val

lemma phi_continuous :
    letI := projZariskiTopology ℂ (Fin 3)
    Continuous phi := by
  letI := projZariskiTopology ℂ (Fin 3)
  letI := projZariskiTopology ℂ (PluckerIdx 3 6)
  rw [continuous_induced_rng]
  have hcomp : pluckerMap ℂ 3 6 ∘ phi =
      (fun p : (Set.univ : Set (Projectivization ℂ (Fin 3 → ℂ))) =>
        Projectivization.mk ℂ (fun I => MvPolynomial.eval p.1.rep (qPoly I))
          (by simp only [qPoly_eval]; exact qVec_ne_zero p.1.rep p.1.rep_nonzero)) ∘
      (fun p => ⟨p, trivial⟩) := by
    ext p
    simp only [Function.comp_apply, pluckerMap_phi]
    congr 1
    ext I
    exact (qPoly_eval p.rep I).symm
  rw [hcomp]
  have h1 := continuous_proj_of_hom qPoly 2 qPoly_hom Set.univ
    (fun p _ => by simp only [qPoly_eval]; exact qVec_ne_zero p.rep p.rep_nonzero)
  exact h1.comp (continuous_id.subtype_mk _)

lemma X_isIrreducible : IsIrreducible X_family := by
  letI := projZariskiTopology ℂ (Fin 3)
  rw [X_family, ← Set.image_univ]
  exact (projSpace_isIrreducible 2).image phi phi_continuous.continuousOn

lemma proj_eq_of_cross_eq (p₁ p₂ : Projectivization ℂ (Fin 3 → ℂ))
    (c0 : p₁.rep 0 * p₂.rep 1 = p₁.rep 1 * p₂.rep 0)
    (c1 : p₁.rep 0 * p₂.rep 2 = p₁.rep 2 * p₂.rep 0)
    (c3 : p₁.rep 1 * p₂.rep 2 = p₁.rep 2 * p₂.rep 1) : p₁ = p₂ := by
  let v₁ := p₁.rep
  let v₂ := p₂.rep
  have hv1 : v₁ ≠ 0 := p₁.rep_nonzero
  have hv2 : v₂ ≠ 0 := p₂.rep_nonzero
  rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂, Projectivization.mk_eq_mk_iff]
  have hne2 : v₂ 0 ≠ 0 ∨ v₂ 1 ≠ 0 ∨ v₂ 2 ≠ 0 := by
    by_contra h; push Not at h; apply hv2; ext i; fin_cases i <;> simp [h]
  rcases hne2 with h0 | h1 | h2
  · have hv10 : v₁ 0 ≠ 0 := by
      intro hzero; apply hv1; ext i; fin_cases i
      · exact hzero
      · exact (mul_eq_zero.mp (by change v₁ 0 * v₂ 1 = v₁ 1 * v₂ 0 at c0; rw [hzero, zero_mul] at c0; exact c0.symm)).resolve_right h0
      · exact (mul_eq_zero.mp (by change v₁ 0 * v₂ 2 = v₁ 2 * v₂ 0 at c1; rw [hzero, zero_mul] at c1; exact c1.symm)).resolve_right h0
    refine ⟨Units.mk0 (v₁ 0 / v₂ 0) (div_ne_zero hv10 h0), ?_⟩
    ext i; fin_cases i
    · change (v₁ 0 / v₂ 0) * v₂ 0 = v₁ 0; exact div_mul_cancel₀ _ h0
    · change (v₁ 0 / v₂ 0) * v₂ 1 = v₁ 1
      calc (v₁ 0 / v₂ 0) * v₂ 1 = (v₁ 0 * v₂ 1) / v₂ 0 := by ring
        _ = (v₁ 1 * v₂ 0) / v₂ 0 := by rw [c0]
        _ = v₁ 1 := mul_div_cancel_right₀ _ h0
    · change (v₁ 0 / v₂ 0) * v₂ 2 = v₁ 2
      calc (v₁ 0 / v₂ 0) * v₂ 2 = (v₁ 0 * v₂ 2) / v₂ 0 := by ring
        _ = (v₁ 2 * v₂ 0) / v₂ 0 := by rw [c1]
        _ = v₁ 2 := mul_div_cancel_right₀ _ h0
  · have hv11 : v₁ 1 ≠ 0 := by
      intro hzero; apply hv1; ext i; fin_cases i
      · exact (mul_eq_zero.mp (by change v₁ 0 * v₂ 1 = v₁ 1 * v₂ 0 at c0; rw [hzero, zero_mul] at c0; exact c0)).resolve_right h1
      · exact hzero
      · exact (mul_eq_zero.mp (by change v₁ 1 * v₂ 2 = v₁ 2 * v₂ 1 at c3; rw [hzero, zero_mul] at c3; exact c3.symm)).resolve_right h1
    refine ⟨Units.mk0 (v₁ 1 / v₂ 1) (div_ne_zero hv11 h1), ?_⟩
    ext i; fin_cases i
    · change (v₁ 1 / v₂ 1) * v₂ 0 = v₁ 0
      calc (v₁ 1 / v₂ 1) * v₂ 0 = (v₁ 1 * v₂ 0) / v₂ 1 := by ring
        _ = (v₁ 0 * v₂ 1) / v₂ 1 := by rw [← c0]
        _ = v₁ 0 := mul_div_cancel_right₀ _ h1
    · change (v₁ 1 / v₂ 1) * v₂ 1 = v₁ 1; exact div_mul_cancel₀ _ h1
    · change (v₁ 1 / v₂ 1) * v₂ 2 = v₁ 2
      calc (v₁ 1 / v₂ 1) * v₂ 2 = (v₁ 1 * v₂ 2) / v₂ 1 := by ring
        _ = (v₁ 2 * v₂ 1) / v₂ 1 := by rw [c3]
        _ = v₁ 2 := mul_div_cancel_right₀ _ h1
  · have hv12 : v₁ 2 ≠ 0 := by
      intro hzero; apply hv1; ext i; fin_cases i
      · exact (mul_eq_zero.mp (by change v₁ 0 * v₂ 2 = v₁ 2 * v₂ 0 at c1; rw [hzero, zero_mul] at c1; exact c1)).resolve_right h2
      · exact (mul_eq_zero.mp (by change v₁ 1 * v₂ 2 = v₁ 2 * v₂ 1 at c3; rw [hzero, zero_mul] at c3; exact c3)).resolve_right h2
      · exact hzero
    refine ⟨Units.mk0 (v₁ 2 / v₂ 2) (div_ne_zero hv12 h2), ?_⟩
    ext i; fin_cases i
    · change (v₁ 2 / v₂ 2) * v₂ 0 = v₁ 0
      calc (v₁ 2 / v₂ 2) * v₂ 0 = (v₁ 2 * v₂ 0) / v₂ 2 := by ring
        _ = (v₁ 0 * v₂ 2) / v₂ 2 := by rw [← c1]
        _ = v₁ 0 := mul_div_cancel_right₀ _ h2
    · change (v₁ 2 / v₂ 2) * v₂ 1 = v₁ 1
      calc (v₁ 2 / v₂ 2) * v₂ 1 = (v₁ 2 * v₂ 1) / v₂ 2 := by ring
        _ = (v₁ 1 * v₂ 2) / v₂ 2 := by rw [← c3]
        _ = v₁ 1 := mul_div_cancel_right₀ _ h2
    · change (v₁ 2 / v₂ 2) * v₂ 2 = v₁ 2; exact div_mul_cancel₀ _ h2

lemma phi_inj : Function.Injective phi := by
  intro p₁ p₂ hphi
  have hW : W_vec p₁.rep = W_vec p₂.rep := congrArg Subtype.val hphi
  let v₁ := p₁.rep
  let v₂ := p₂.rep
  have hinv : ∀ y ∈ W_vec v₂, v₂ 0 * y 3 - v₂ 1 * y 1 + v₂ 2 * y 0 = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => v₂ 0 * y 3 - v₂ 1 * y 1 + v₂ 2 * y 0 = 0)
      ?_ (by simp) ?_ ?_ hy
    · rintro y (rfl | rfl | rfl | rfl) <;> dsimp [u0, u1, u2, u3] <;> simp <;> ring
    · intro y z _ _ hy hz
      simp only [Pi.add_apply]
      linear_combination hy + hz
    · intro a y _ hy; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination a * hy
  have hu0 : u0 v₁ ∈ W_vec v₂ := hW ▸ Submodule.subset_span (by simp [v₁])
  have hu1 : u1 v₁ ∈ W_vec v₂ := hW ▸ Submodule.subset_span (by simp [v₁])
  have hu2 : u2 v₁ ∈ W_vec v₂ := hW ▸ Submodule.subset_span (by simp [v₁])
  have e0 := hinv (u0 v₁) hu0
  have e1 := hinv (u1 v₁) hu1
  have e2 := hinv (u2 v₁) hu2
  dsimp [u0, u1, u2] at e0 e1 e2
  simp only [mul_zero, sub_zero] at e0 e1 e2
  exact proj_eq_of_cross_eq p₁ p₂
    (by linear_combination -e2)
    (by linear_combination e1)
    (by linear_combination -e0)

noncomputable def phiSub :
    Projectivization ℂ (Fin 3 → ℂ) → X_family :=
  fun p => ⟨phi p, p, rfl⟩

lemma phiSub_bijective : Function.Bijective phiSub := by
  refine ⟨fun p₁ p₂ h => phi_inj (congrArg Subtype.val h), ?_⟩
  rintro ⟨W, p, rfl⟩
  exact ⟨p, rfl⟩

noncomputable def phiEquiv :
    Projectivization ℂ (Fin 3 → ℂ) ≃ X_family :=
  Equiv.ofBijective phiSub phiSub_bijective

lemma open_chart_proj {I : Type} [Fintype I] (i₀ : I) :
    letI := projZariskiTopology ℂ I
    IsOpen { q : Projectivization ℂ (I → ℂ) | q.rep i₀ ≠ 0 } := by
  letI := projZariskiTopology ℂ I
  rw [← isClosed_compl_iff]
  have hcomp : ({ q : Projectivization ℂ (I → ℂ) | q.rep i₀ ≠ 0 })ᶜ =
      { q : Projectivization ℂ (I → ℂ) | ∀ f ∈ ({MvPolynomial.X i₀} : Set (MvPolynomial I ℂ)),
        MvPolynomial.eval q.rep f = 0 } := by
    ext q; simp
  rw [hcomp, proj_isClosed_iff]
  refine ⟨{MvPolynomial.X i₀}, ?_, rfl⟩
  intro f hf; rw [Set.mem_singleton_iff] at hf; subst hf
  exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩

lemma phiEquiv_symm_continuous :
    letI := projZariskiTopology ℂ (Fin 3)
    Continuous phiEquiv.symm := by
  letI := projZariskiTopology ℂ (Fin 3)
  letI := projZariskiTopology ℂ (PluckerIdx 3 6)
  let pl : X_family → Projectivization ℂ (PluckerIdx 3 6 → ℂ) := fun w => pluckerMap ℂ 3 6 w.1
  have hpl_cont : Continuous pl := by
    have h1 : @Continuous (Grassmannian ℂ 3 6) (Projectivization ℂ (PluckerIdx 3 6 → ℂ))
        _ (projZariskiTopology ℂ (PluckerIdx 3 6)) (pluckerMap ℂ 3 6) :=
      continuous_induced_dom
    exact h1.comp continuous_subtype_val
  let U0 : Set X_family := pl ⁻¹' { q | q.rep I012 ≠ 0 }
  let U1 : Set X_family := pl ⁻¹' { q | q.rep I034 ≠ 0 }
  let U2 : Set X_family := pl ⁻¹' { q | q.rep I135 ≠ 0 }
  have hU0_open : IsOpen U0 := (open_chart_proj I012).preimage hpl_cont
  have hU1_open : IsOpen U1 := (open_chart_proj I034).preimage hpl_cont
  have hU2_open : IsOpen U2 := (open_chart_proj I135).preimage hpl_cont
  have hcov : U0 ∪ U1 ∪ U2 = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true, Set.mem_preimage, Set.mem_ofPred_eq, U0, U1, U2, pl]
    rcases w.2 with ⟨p, hp⟩
    have hplw : pluckerMap ℂ 3 6 w.1 = Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero) := by
      rw [← hp, pluckerMap_phi]
    have hrep : ∃ c : ℂˣ, (pluckerMap ℂ 3 6 w.1).rep = (c : ℂ) • qVec p.rep := by
      have := (Projectivization.mk_rep (pluckerMap ℂ 3 6 w.1)).symm
      rw [hplw, Projectivization.mk_eq_mk_iff] at this
      rcases this with ⟨c, hc⟩
      refine ⟨c⁻¹, ?_⟩
      rw [hplw, Units.val_inv_eq_inv_val]
      conv_rhs => rw [← hc]
      rw [Units.smul_def, inv_smul_smul₀ c.ne_zero]
    rcases hrep with ⟨c, hcreq⟩
    have hne : p.rep 0 ≠ 0 ∨ p.rep 1 ≠ 0 ∨ p.rep 2 ≠ 0 := by
      by_contra h; push Not at h; apply p.rep_nonzero; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1 | h2
    · left; left; rw [hcreq, Pi.smul_apply, smul_eq_mul, qVec_I012]
      exact mul_ne_zero c.ne_zero (pow_ne_zero 2 h0)
    · left; right; rw [hcreq, Pi.smul_apply, smul_eq_mul, qVec_I034]
      exact mul_ne_zero c.ne_zero (pow_ne_zero 2 h1)
    · right; rw [hcreq, Pi.smul_apply, smul_eq_mul, qVec_I135]
      exact mul_ne_zero c.ne_zero (pow_ne_zero 2 h2)
  have hchart_cont : ∀ (d0 d1 d2 : PluckerIdx 3 6) (U : Set X_family)
      (hU : ∀ w ∈ U, (pl w).rep d0 ≠ 0 ∨ (pl w).rep d1 ≠ 0 ∨ (pl w).rep d2 ≠ 0)
      (heq : ∀ w (hw : w ∈ U), phiEquiv.symm w =
        Projectivization.mk ℂ ![(pl w).rep d0, (pl w).rep d1, (pl w).rep d2]
          (fun h => by
            rcases hU w hw with h0 | h1 | h2
            · exact h0 (by have := congrFun h 0; simpa using this)
            · exact h1 (by have := congrFun h 1; simpa using this)
            · exact h2 (by have := congrFun h 2; simpa using this))),
      ContinuousOn phiEquiv.symm U := by
    intro d0 d1 d2 U hU heq
    rw [continuousOn_iff_continuous_restrict]
    let L : Fin 3 → MvPolynomial (PluckerIdx 3 6) ℂ :=
      ![MvPolynomial.X d0, MvPolynomial.X d1, MvPolynomial.X d2]
    have hL : ∀ j, MvPolynomial.IsHomogeneous (L j) 1 := fun j => by
      fin_cases j <;> exact MvPolynomial.isHomogeneous_X _ _
    let V : Set (Projectivization ℂ (PluckerIdx 3 6 → ℂ)) :=
      { q | q.rep d0 ≠ 0 ∨ q.rep d1 ≠ 0 ∨ q.rep d2 ≠ 0 }
    have hV : ∀ q ∈ V, (fun j => MvPolynomial.eval q.rep (L j)) ≠ 0 := by
      intro q hq h0
      rcases hq with hq0 | hq1 | hq2
      · exact hq0 (by have := congrFun h0 0; simpa [L] using this)
      · exact hq1 (by have := congrFun h0 1; simpa [L] using this)
      · exact hq2 (by have := congrFun h0 2; simpa [L] using this)
    have hbase := continuous_proj_of_hom L 1 hL V hV
    let g : U → V := fun w => ⟨pl w.1, hU w.1 w.2⟩
    have hg : Continuous g := (hpl_cont.comp continuous_subtype_val).subtype_mk _
    have hcomp : U.domRestrict phiEquiv.symm =
        (fun q : V => Projectivization.mk ℂ (fun j => MvPolynomial.eval q.1.rep (L j)) (hV q.1 q.2)) ∘ g := by
      ext w
      change phiEquiv.symm w.1 = Projectivization.mk ℂ _ _
      rw [heq w.1 w.2]
      congr 1
      ext j
      fin_cases j <;> simp [L, g]
    rw [hcomp]
    exact hbase.comp hg
  have heq_chart : ∀ (w : X_family) (v : Fin 3 → ℂ) (hv : v ≠ 0) (d : ℂ) (hd : d ≠ 0)
      (hq : ∀ I : PluckerIdx 3 6, qVec v I = d * (pl w).rep I),
      phiEquiv.symm w = Projectivization.mk ℂ v hv := by
    intro w v hv d hd hq
    apply phiEquiv.injective
    rw [phiEquiv.apply_symm_apply]
    apply Subtype.ext
    change w.1 = phi (Projectivization.mk ℂ v hv)
    apply pluckerMap_inj
    rw [pluckerMap_phi, ← Projectivization.mk_rep (pluckerMap ℂ 3 6 w.1)]
    have hrep : ∃ u : ℂˣ, u • v = (Projectivization.mk ℂ v hv).rep := by
      have := (Projectivization.mk_rep (Projectivization.mk ℂ v hv)).symm
      rw [Projectivization.mk_eq_mk_iff] at this
      rcases this with ⟨u, hu⟩
      refine ⟨u⁻¹, ?_⟩
      calc ((u⁻¹ : ℂˣ) : ℂ) • v = u⁻¹ • v := rfl
        _ = u⁻¹ • (u • (Projectivization.mk ℂ v hv).rep) := by rw [hu]
        _ = (Projectivization.mk ℂ v hv).rep := inv_smul_smul u _
    rcases hrep with ⟨u, hu⟩
    have hnz : (u : ℂ) ^ 2 * d ≠ 0 := mul_ne_zero (pow_ne_zero 2 u.ne_zero) hd
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 ((u : ℂ) ^ 2 * d) hnz)⁻¹, ?_⟩
    ext I
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← hu]
    change ((u : ℂ) ^ 2 * d)⁻¹ * qVec ((u : ℂ) • v) I = (pl w).rep I
    rw [qVec_smul, hq I]
    rw [show ((u : ℂ) ^ 2 * d)⁻¹ * ((u : ℂ) ^ 2 * (d * (pl w).rep I)) =
        (((u : ℂ) ^ 2 * d)⁻¹ * ((u : ℂ) ^ 2 * d)) * (pl w).rep I by ring,
      inv_mul_cancel₀ hnz, one_mul]
  have hS_rel : ∀ w : X_family, ∀ f ∈ S_X, MvPolynomial.eval (pl w).rep f = 0 := by
    intro w f hf
    rcases w.2 with ⟨p, hp⟩
    have hplw : pl w = Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero) := by
      dsimp [pl]; rw [← hp, pluckerMap_phi]
    have hrep := (Projectivization.mk_rep (Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero))).symm
    rw [Projectivization.mk_eq_mk_iff] at hrep
    rcases hrep with ⟨c, hc⟩
    rcases S_X_hom f hf with ⟨d, hd⟩
    have hsmul : (pl w).rep = (c : ℂ)⁻¹ • qVec p.rep := by
      rw [hplw]
      calc (Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero)).rep
          = (c : ℂ)⁻¹ • ((c : ℂ) • (Projectivization.mk ℂ (qVec p.rep) (qVec_ne_zero p.rep p.rep_nonzero)).rep) :=
              (inv_smul_smul₀ c.ne_zero _).symm
        _ = (c : ℂ)⁻¹ • qVec p.rep := by rw [← Units.smul_def, hc]
    rw [hsmul, eval_smul_of_hom hd, S_X_vanish_qVec p.rep f hf, mul_zero]
  have hrel : ∀ w : X_family,
      let y := (pl w).rep
      y I023 = -y I014 ∧ y I123 = -y I015 ∧ y I134 = y I035 ∧
      y I012 * y I034 = y I014 * y I014 ∧
      y I012 * y I135 = y I015 * y I015 ∧
      y I034 * y I135 = y I035 * y I035 ∧
      y I012 * y I035 = y I014 * y I015 ∧
      y I014 * y I035 = y I034 * y I015 ∧
      y I014 * y I135 = y I035 * y I015 ∧
      (∀ I ∉ activeIdx, y I = 0) := by
    intro w
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hS_rel w _ (Or.inr (Or.inl rfl))
      simp only [MvPolynomial.eval_add, MvPolynomial.eval_X] at this; linear_combination this
    · have := hS_rel w _ (Or.inr (Or.inr (Or.inl rfl)))
      simp only [MvPolynomial.eval_add, MvPolynomial.eval_X] at this; linear_combination this
    · have := hS_rel w _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X] at this; linear_combination this
    · have := hS_rel w _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
    · have := hS_rel w _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
    · have := hS_rel w _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
    · have := hS_rel w _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
    · have := hS_rel w _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
    · have := hS_rel w _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X] at this; linear_combination this
    · intro I hI
      have := hS_rel w _ (Or.inl ⟨I, hI, rfl⟩)
      simpa only [MvPolynomial.eval_X] using this
  have vec3_vals : ∀ (a b c : ℂ),
      (![a, b, c] : Fin 3 → ℂ) 0 = a ∧
      (![a, b, c] : Fin 3 → ℂ) 1 = b ∧
      (![a, b, c] : Fin 3 → ℂ) 2 = c := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have hc0 : ContinuousOn phiEquiv.symm U0 := by
    refine hchart_cont I012 I014 I015 U0 (fun w hw => Or.inl hw) fun w hw => ?_
    rcases hrel w with ⟨h023, h123, h134, hq1, hq2, hq3, hq4, hq5, hq6, h0⟩
    refine heq_chart w ![(pl w).rep I012, (pl w).rep I014, (pl w).rep I015] _ ((pl w).rep I012) hw fun I => ?_
    change qVec ![(pl w).rep I012, (pl w).rep I014, (pl w).rep I015] I = (pl w).rep I012 * (pl w).rep I
    by_cases hI : I ∈ activeIdx
    · rcases hI with h | h | h | h | h | h | h | h | h
      · rw [h, qVec_I012]; simp only [vec3_vals]; ring
      · rw [h, qVec_I014]; simp only [vec3_vals]
      · rw [h, qVec_I015]; simp only [vec3_vals]
      · rw [h, qVec_I023]; simp only [vec3_vals]; linear_combination -(pl w).rep I012 * h023
      · rw [h, qVec_I034]; simp only [vec3_vals]; linear_combination -hq1
      · rw [h, qVec_I035]; simp only [vec3_vals]; linear_combination -hq4
      · rw [h, qVec_I123]; simp only [vec3_vals]; linear_combination -(pl w).rep I012 * h123
      · rw [h, qVec_I134]; simp only [vec3_vals]; linear_combination -(pl w).rep I012 * h134 - hq4
      · rw [Set.mem_singleton_iff.mp h, qVec_I135]; simp only [vec3_vals]; linear_combination -hq2
    · rw [qVec_eq_zero_of_not_active _ hI, h0 I hI, mul_zero]
  have hc1 : ContinuousOn phiEquiv.symm U1 := by
    refine hchart_cont I014 I034 I035 U1 (fun w hw => Or.inr (Or.inl hw)) fun w hw => ?_
    rcases hrel w with ⟨h023, h123, h134, hq1, hq2, hq3, hq4, hq5, hq6, h0⟩
    refine heq_chart w ![(pl w).rep I014, (pl w).rep I034, (pl w).rep I035] _ ((pl w).rep I034) hw fun I => ?_
    change qVec ![(pl w).rep I014, (pl w).rep I034, (pl w).rep I035] I = (pl w).rep I034 * (pl w).rep I
    by_cases hI : I ∈ activeIdx
    · rcases hI with h | h | h | h | h | h | h | h | h
      · rw [h, qVec_I012]; simp only [vec3_vals]; linear_combination -hq1
      · rw [h, qVec_I014]; simp only [vec3_vals]; ring
      · rw [h, qVec_I015]; simp only [vec3_vals]; linear_combination hq5
      · rw [h, qVec_I023]; simp only [vec3_vals]; linear_combination -(pl w).rep I034 * h023
      · rw [h, qVec_I034]; simp only [vec3_vals]; ring
      · rw [h, qVec_I035]; simp only [vec3_vals]
      · rw [h, qVec_I123]; simp only [vec3_vals]; linear_combination -(pl w).rep I034 * h123 - hq5
      · rw [h, qVec_I134]; simp only [vec3_vals]; linear_combination -(pl w).rep I034 * h134
      · rw [Set.mem_singleton_iff.mp h, qVec_I135]; simp only [vec3_vals]; linear_combination -hq3
    · rw [qVec_eq_zero_of_not_active _ hI, h0 I hI, mul_zero]
  have hc2 : ContinuousOn phiEquiv.symm U2 := by
    refine hchart_cont I015 I035 I135 U2 (fun w hw => Or.inr (Or.inr hw)) fun w hw => ?_
    rcases hrel w with ⟨h023, h123, h134, hq1, hq2, hq3, hq4, hq5, hq6, h0⟩
    refine heq_chart w ![(pl w).rep I015, (pl w).rep I035, (pl w).rep I135] _ ((pl w).rep I135) hw fun I => ?_
    change qVec ![(pl w).rep I015, (pl w).rep I035, (pl w).rep I135] I = (pl w).rep I135 * (pl w).rep I
    by_cases hI : I ∈ activeIdx
    · rcases hI with h | h | h | h | h | h | h | h | h
      · rw [h, qVec_I012]; simp only [vec3_vals]; linear_combination -hq2
      · rw [h, qVec_I014]; simp only [vec3_vals]; linear_combination -hq6
      · rw [h, qVec_I015]; simp only [vec3_vals]; ring
      · rw [h, qVec_I023]; simp only [vec3_vals]; linear_combination -(pl w).rep I135 * h023 + hq6
      · rw [h, qVec_I034]; simp only [vec3_vals]; linear_combination -hq3
      · rw [h, qVec_I035]; simp only [vec3_vals]; ring
      · rw [h, qVec_I123]; simp only [vec3_vals]; linear_combination -(pl w).rep I135 * h123
      · rw [h, qVec_I134]; simp only [vec3_vals]; linear_combination -(pl w).rep I135 * h134
      · rw [Set.mem_singleton_iff.mp h, qVec_I135]; simp only [vec3_vals]; ring
    · rw [qVec_eq_zero_of_not_active _ hI, h0 I hI, mul_zero]
  rw [continuous_def]
  intro s hs
  have hpre : phiEquiv.symm ⁻¹' s =
      (U0 ∩ phiEquiv.symm ⁻¹' s) ∪ (U1 ∩ phiEquiv.symm ⁻¹' s) ∪ (U2 ∩ phiEquiv.symm ⁻¹' s) := by
    ext w
    have hw : w ∈ U0 ∪ U1 ∪ U2 := by rw [hcov]; trivial
    rcases hw with (h | h) | h <;> (simp [h]; try tauto)
  have hopen_inter : ∀ {U : Set X_family}, IsOpen U → ContinuousOn phiEquiv.symm U →
      IsOpen (U ∩ phiEquiv.symm ⁻¹' s) := by
    intro U hU hcU
    have hset : U ∩ phiEquiv.symm ⁻¹' s = Subtype.val '' (U.domRestrict phiEquiv.symm ⁻¹' s) := by
      ext w
      constructor
      · rintro ⟨hwU, hws⟩; exact ⟨⟨w, hwU⟩, hws, rfl⟩
      · rintro ⟨⟨a, haU⟩, has, rfl⟩; exact ⟨haU, has⟩
    rw [hset]
    exact hU.isOpenMap_subtype_val _ ((continuousOn_iff_continuous_domRestrict.mp hcU).isOpen_preimage s hs)
  rw [hpre]
  exact ((hopen_inter hU0_open hc0).union (hopen_inter hU1_open hc1)).union (hopen_inter hU2_open hc2)

noncomputable def phiHomeo :
    letI := projZariskiTopology ℂ (Fin 3)
    Projectivization ℂ (Fin 3 → ℂ) ≃ₜ X_family :=
  letI := projZariskiTopology ℂ (Fin 3)
  { toEquiv := phiEquiv
    continuous_toFun := phi_continuous.subtype_mk _
    continuous_invFun := phiEquiv_symm_continuous }

lemma topologicalKrullDim_eq_of_homeomorph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (h : α ≃ₜ β) : topologicalKrullDim α = topologicalKrullDim β := by
  let fwd : TopologicalSpace.IrreducibleCloseds α → TopologicalSpace.IrreducibleCloseds β := fun c =>
    ⟨h '' c.carrier, c.isIrreducible'.image h h.continuous.continuousOn, h.isClosed_image.mpr c.isClosed'⟩
  let bwd : TopologicalSpace.IrreducibleCloseds β → TopologicalSpace.IrreducibleCloseds α := fun c =>
    ⟨h.symm '' c.carrier, c.isIrreducible'.image h.symm h.symm.continuous.continuousOn,
      h.symm.isClosed_image.mpr c.isClosed'⟩
  have iso : TopologicalSpace.IrreducibleCloseds α ≃o TopologicalSpace.IrreducibleCloseds β :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun c => TopologicalSpace.IrreducibleCloseds.ext (h.symm_image_image c.carrier)
      right_inv := fun c => TopologicalSpace.IrreducibleCloseds.ext (h.image_symm_image c.carrier)
      map_rel_iff' := fun {c₁ c₂} => by
        change (h '' c₁.carrier ⊆ h '' c₂.carrier) ↔ (c₁.carrier ⊆ c₂.carrier)
        exact Set.image_subset_image_iff h.injective }
  exact Order.krullDim_eq_of_orderIso iso

lemma two_le_topologicalKrullDim_P2 :
    letI := projZariskiTopology ℂ (Fin 3)
    (2 : WithBot ℕ∞) ≤ topologicalKrullDim (Projectivization ℂ (Fin 3 → ℂ)) := by
  letI := projZariskiTopology ℂ (Fin 3)
  have he0 : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := by intro h; have := congrFun h 0; simp at this
  have he1 : (![0, 1, 0] : Fin 3 → ℂ) ≠ 0 := by intro h; have := congrFun h 1; simp at this
  have he2 : (![0, 0, 1] : Fin 3 → ℂ) ≠ 0 := by intro h; have := congrFun h 2; simp at this
  let p0 := Projectivization.mk ℂ ![1, 0, 0] he0
  let p1 := Projectivization.mk ℂ ![0, 1, 0] he1
  let p2 := Projectivization.mk ℂ ![0, 0, 1] he2
  let Z0 : Set (Projectivization ℂ (Fin 3 → ℂ)) := {p0}
  have hZ0_closed : IsClosed Z0 := by
    rw [proj_isClosed_iff]
    refine ⟨{MvPolynomial.X 1, MvPolynomial.X 2}, ?_, ?_⟩
    · rintro f (rfl | rfl) <;> exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
    · ext q
      simp only [Z0, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro rfl f (rfl | rfl)
        · have hrep := (Projectivization.mk_rep p0).symm
          rw [Projectivization.mk_eq_mk_iff] at hrep
          rcases hrep with ⟨c, hc⟩
          have h1 := congrFun hc 1
          change (c : ℂ) * p0.rep 1 = 0 at h1
          have : p0.rep 1 = 0 := (mul_eq_zero.mp h1).resolve_left c.ne_zero
          simpa using this
        · have hrep := (Projectivization.mk_rep p0).symm
          rw [Projectivization.mk_eq_mk_iff] at hrep
          rcases hrep with ⟨c, hc⟩
          have h2 := congrFun hc 2
          change (c : ℂ) * p0.rep 2 = 0 at h2
          have : p0.rep 2 = 0 := (mul_eq_zero.mp h2).resolve_left c.ne_zero
          simpa using this
      · intro hq
        have h1 : q.rep 1 = 0 := by simpa using hq _ (Or.inl rfl)
        have h2 : q.rep 2 = 0 := by simpa using hq _ (Or.inr rfl)
        have h0 : q.rep 0 ≠ 0 := by
          intro h0; apply q.rep_nonzero; ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (q.rep 0) h0, ?_⟩
        ext i; fin_cases i <;> simp [h1, h2]
  have hZ0_irred : IsIrreducible Z0 := isIrreducible_singleton
  let g1 : Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (Fin 3 → ℂ) :=
    fun r => Projectivization.mk ℂ ![r.rep 0, r.rep 1, 0]
      (fun h => r.rep_nonzero (by ext i; fin_cases i; exact congrFun h 0; exact congrFun h 1))
  let Z1 : Set (Projectivization ℂ (Fin 3 → ℂ)) := { q | q.rep 2 = 0 }
  have hZ1_closed : IsClosed Z1 := by
    rw [proj_isClosed_iff]
    refine ⟨{MvPolynomial.X 2}, ?_, ?_⟩
    · intro f hf; rw [Set.mem_singleton_iff] at hf; subst hf; exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
    · ext q; simp [Z1]
  have hZ1_eq_range : Z1 = Set.range g1 := by
    ext q
    simp only [Z1, Set.mem_ofPred_eq, Set.mem_range, g1]
    constructor
    · intro hq2
      have hne12 : ![q.rep 0, q.rep 1] ≠ 0 := by
        intro h; apply q.rep_nonzero; ext i; fin_cases i
        · exact congrFun h 0
        · exact congrFun h 1
        · exact hq2
      let r := Projectivization.mk ℂ ![q.rep 0, q.rep 1] hne12
      refine ⟨r, ?_⟩
      have hrep := (Projectivization.mk_rep r).symm
      rw [Projectivization.mk_eq_mk_iff] at hrep
      rcases hrep with ⟨c, hc⟩
      rw [← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff]
      refine ⟨c⁻¹, ?_⟩
      ext i; fin_cases i
      · simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_inv_eq_inv_val]
        rw [inv_mul_eq_iff_eq_mul₀ c.ne_zero]
        simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congrFun hc 0).symm
      · simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_inv_eq_inv_val]
        rw [inv_mul_eq_iff_eq_mul₀ c.ne_zero]
        simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congrFun hc 1).symm
      · simp [hq2]
    · rintro ⟨r, rfl⟩
      have hrep := (Projectivization.mk_rep
        (Projectivization.mk ℂ ![r.rep 0, r.rep 1, 0]
          (fun h => r.rep_nonzero (by ext i; fin_cases i; exact congrFun h 0; exact congrFun h 1)))).symm
      rw [Projectivization.mk_eq_mk_iff] at hrep
      rcases hrep with ⟨c, hc⟩
      have h2 := congrFun hc 2
      change (c : ℂ) * _ = 0 at h2
      exact (mul_eq_zero.mp h2).resolve_left c.ne_zero
  have hg1_cont :
      letI := projZariskiTopology ℂ (Fin 2)
      Continuous g1 := by
    letI := projZariskiTopology ℂ (Fin 2)
    let L : Fin 3 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0, MvPolynomial.X 1, 0]
    have hL : ∀ j, MvPolynomial.IsHomogeneous (L j) 1 := fun j => by
      fin_cases j
      · exact MvPolynomial.isHomogeneous_X _ _
      · exact MvPolynomial.isHomogeneous_X _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    have h1 := continuous_proj_of_hom L 1 hL Set.univ fun r _ h0 =>
      r.rep_nonzero (by ext i; fin_cases i; simpa [L] using congrFun h0 0; simpa [L] using congrFun h0 1)
    have hcomp : g1 = (fun r : (Set.univ : Set (Projectivization ℂ (Fin 2 → ℂ))) =>
        Projectivization.mk ℂ (fun j => MvPolynomial.eval r.1.rep (L j))
          (fun h0 => r.1.rep_nonzero (by ext i; fin_cases i; simpa [L] using congrFun h0 0; simpa [L] using congrFun h0 1))) ∘
        (fun r => ⟨r, trivial⟩) := by
      ext r
      dsimp [g1, Function.comp_apply]
      congr 1
      ext j; fin_cases j <;> simp [L]
    rw [hcomp]
    exact h1.comp (continuous_id.subtype_mk _)
  have hZ1_irred : IsIrreducible Z1 := by
    letI := projZariskiTopology ℂ (Fin 2)
    rw [hZ1_eq_range, ← Set.image_univ]
    exact (projSpace_isIrreducible 1).image g1 hg1_cont.continuousOn
  let Z2 : Set (Projectivization ℂ (Fin 3 → ℂ)) := Set.univ
  have hZ2_closed : IsClosed Z2 := isClosed_univ
  have hZ2_irred : IsIrreducible Z2 := projSpace_isIrreducible 2
  let C0 : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ)) :=
    ⟨Z0, hZ0_irred, hZ0_closed⟩
  let C1 : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ)) :=
    ⟨Z1, hZ1_irred, hZ1_closed⟩
  let C2 : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ)) :=
    ⟨Z2, hZ2_irred, hZ2_closed⟩
  have h01 : C0 < C1 := by
    rw [lt_iff_le_not_ge]
    constructor
    · change Z0 ⊆ Z1
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hrep := (Projectivization.mk_rep p0).symm
      rw [Projectivization.mk_eq_mk_iff] at hrep
      rcases hrep with ⟨c, hc⟩
      have h2 := congrFun hc 2
      change (c : ℂ) * p0.rep 2 = 0 at h2
      exact (mul_eq_zero.mp h2).resolve_left c.ne_zero
    · intro hle
      have hp1_mem : p1 ∈ Z1 := by
        have hrep := (Projectivization.mk_rep p1).symm
        rw [Projectivization.mk_eq_mk_iff] at hrep
        rcases hrep with ⟨c, hc⟩
        have h2 := congrFun hc 2
        change (c : ℂ) * p1.rep 2 = 0 at h2
        exact (mul_eq_zero.mp h2).resolve_left c.ne_zero
      have hp1_in_Z0 : p1 ∈ Z0 := hle hp1_mem
      rw [Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff] at hp1_in_Z0
      rcases hp1_in_Z0 with ⟨c, hc⟩
      have h0 := congrFun hc 0
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
      exact c.ne_zero h0
  have h12 : C1 < C2 := by
    rw [lt_iff_le_not_ge]
    refine ⟨fun _ _ => trivial, fun hle => ?_⟩
    have hp2_mem : p2 ∈ Z1 := hle trivial
    have hrep := (Projectivization.mk_rep p2).symm
    rw [Projectivization.mk_eq_mk_iff] at hrep
    rcases hrep with ⟨c, hc⟩
    have h2 := congrFun hc 2
    change (c : ℂ) * p2.rep 2 = 1 at h2
    rw [hp2_mem, mul_zero] at h2
    exact zero_ne_one h2
  let s : LTSeries (TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ))) :=
    ⟨2, ![C0, C1, C2], fun i => by fin_cases i; exact h01; exact h12⟩
  exact le_iSup (fun t : LTSeries (TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ))) =>
    (t.length : WithBot ℕ∞)) s

lemma poly_pseudo_div {B : Type*} [CommRing B] [IsDomain B] (f g : Polynomial B) (hg : g ≠ 0) :
    ∃ (k : ℕ) (q r : Polynomial B),
      Polynomial.C (g.leadingCoeff ^ k) * f = q * g + r ∧
      (r = 0 ∨ r.natDegree < g.natDegree) := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hf0 : f = 0
    · exact ⟨0, 0, 0, by simp [hf0], Or.inl rfl⟩
    · by_cases hlt : f.natDegree < g.natDegree
      · exact ⟨0, 0, f, by simp, Or.inr hlt⟩
      · have hle : g.natDegree ≤ f.natDegree := Nat.le_of_not_lt hlt
        let p : Polynomial B := Polynomial.C g.leadingCoeff * f
        let t : Polynomial B := Polynomial.C f.leadingCoeff * Polynomial.X ^ (f.natDegree - g.natDegree)
        let q0 : Polynomial B := t * g
        have hglc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
        have hflc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
        have hp_ne : p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hglc) hf0
        have hp_deg : p.degree = f.degree := Polynomial.degree_C_mul hglc
        have hq0_deg : q0.degree = f.degree := by
          dsimp [q0, t]
          rw [Polynomial.degree_mul, Polynomial.degree_C_mul_X_pow _ hflc,
            Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hg]
          norm_cast
          exact Nat.sub_add_cancel hle
        have hdeg_eq : p.degree = q0.degree := hp_deg.trans hq0_deg.symm
        have hlc_eq : p.leadingCoeff = q0.leadingCoeff := by
          dsimp [p, q0, t]
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C_mul_X_pow]
          ring
        have hsub_deg : (p - q0).degree < p.degree := Polynomial.degree_sub_lt_left hdeg_eq hp_ne hlc_eq
        rw [hp_deg] at hsub_deg
        by_cases hsub0 : p - q0 = 0
        · refine ⟨1, t, 0, ?_, Or.inl rfl⟩
          rw [pow_one, add_zero]
          exact sub_eq_zero.mp hsub0
        · have hsub_nat : (p - q0).natDegree < f.natDegree :=
            Polynomial.natDegree_lt_natDegree hsub0 hsub_deg
          rw [hn] at hsub_nat
          rcases ih (p - q0).natDegree hsub_nat (p - q0) rfl with ⟨k, q1, r, hrel, hr⟩
          refine ⟨k + 1, q1 + Polynomial.C (g.leadingCoeff ^ k) * t, r, ?_, hr⟩
          calc Polynomial.C (g.leadingCoeff ^ (k + 1)) * f
              = Polynomial.C (g.leadingCoeff ^ k) * p := by
                  rw [pow_succ, map_mul, mul_assoc]
            _ = Polynomial.C (g.leadingCoeff ^ k) * (p - q0) +
                  Polynomial.C (g.leadingCoeff ^ k) * q0 := by ring
            _ = (q1 * g + r) + Polynomial.C (g.leadingCoeff ^ k) * (t * g) := by rw [hrel]
            _ = (q1 + Polynomial.C (g.leadingCoeff ^ k) * t) * g + r := by ring

lemma no_three_primes_comap_bot {B : Type*} [CommRing B] [IsDomain B]
    (Q0 Q1 Q2 : Ideal (Polynomial B)) [Q0.IsPrime] [Q1.IsPrime] [Q2.IsPrime]
    (h01 : Q0 < Q1) (h12 : Q1 < Q2)
    (hc1 : Q1.comap Polynomial.C = ⊥) (hc2 : Q2.comap Polynomial.C = ⊥) : False := by
  classical
  have hQ1_ne : ∃ f ∈ Q1, f ≠ (0 : Polynomial B) := by
    have : ∃ f ∈ Q1, f ∉ Q0 := SetLike.exists_of_lt h01
    rcases this with ⟨f, hf1, hf0⟩
    exact ⟨f, hf1, fun h => hf0 (h ▸ Q0.zero_mem)⟩
  have hQ2_ne : ∃ f ∈ Q2, f ≠ (0 : Polynomial B) := by
    rcases hQ1_ne with ⟨f, hf1, hf0⟩
    exact ⟨f, h12.le hf1, hf0⟩
  have hS1_ne : ∃ d : ℕ, ∃ f ∈ Q1, f ≠ (0 : Polynomial B) ∧ f.natDegree = d := by
    rcases hQ1_ne with ⟨f, hf1, hf0⟩; exact ⟨f.natDegree, f, hf1, hf0, rfl⟩
  have hS2_ne : ∃ d : ℕ, ∃ f ∈ Q2, f ≠ (0 : Polynomial B) ∧ f.natDegree = d := by
    rcases hQ2_ne with ⟨f, hf2, hf0⟩; exact ⟨f.natDegree, f, hf2, hf0, rfl⟩
  rcases Nat.find_spec hS1_ne with ⟨f1, hf1_mem, hf1_ne, hf1_deg⟩
  rcases Nat.find_spec hS2_ne with ⟨f2, hf2_mem, hf2_ne, hf2_deg⟩
  have hf2_pos : 1 ≤ f2.natDegree := by
    by_contra h0
    have hd0 : f2.natDegree = 0 := by omega
    have hf2C : Polynomial.C (f2.coeff 0) = f2 := (Polynomial.eq_C_of_natDegree_eq_zero hd0).symm
    have hc0 : f2.coeff 0 ≠ 0 := fun h => hf2_ne (by rw [← hf2C, h, map_zero])
    have hmem : f2.coeff 0 ∈ Q2.comap Polynomial.C := by simpa [Ideal.mem_comap, hf2C] using hf2_mem
    rw [hc2, Ideal.mem_bot] at hmem
    exact hc0 hmem
  rcases poly_pseudo_div f1 f2 hf2_ne with ⟨k, q, r, hrel, hr⟩
  have hr_mem : r ∈ Q2 := by
    have : r = Polynomial.C (f2.leadingCoeff ^ k) * f1 - q * f2 := by linear_combination -hrel
    rw [this]
    exact Q2.sub_mem (Q2.mul_mem_left _ (h12.le hf1_mem)) (Q2.mul_mem_left _ hf2_mem)
  have hr0 : r = 0 := by
    rcases hr with rfl | hlt
    · rfl
    · by_contra hrne
      exact Nat.find_min hS2_ne (hf2_deg ▸ hlt) ⟨r, hr_mem, hrne, rfl⟩
  rw [hr0, add_zero] at hrel
  have hprod : q * f2 ∈ Q1 := by rw [← hrel]; exact Q1.mul_mem_left _ hf1_mem
  rcases Ideal.IsPrime.mem_or_mem ‹Q1.IsPrime› hprod with hq1 | hf2_in_Q1
  · have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, zero_mul] at hrel
      have hlc : f2.leadingCoeff ^ k ≠ 0 := pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf2_ne)
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hlc) hf1_ne hrel
    have hdeg1 : (Polynomial.C (f2.leadingCoeff ^ k) * f1).natDegree = f1.natDegree :=
      Polynomial.natDegree_C_mul (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf2_ne))
    have hdeg2 : (q * f2).natDegree = q.natDegree + f2.natDegree :=
      Polynomial.natDegree_mul hq_ne hf2_ne
    rw [hrel, hdeg2] at hdeg1
    have hq_lt : q.natDegree < f1.natDegree := by omega
    exact Nat.find_min hS1_ne (hf1_deg ▸ hq_lt) ⟨q, hq1, hq_ne, rfl⟩
  · apply h12.not_ge
    intro g hg2
    rcases poly_pseudo_div g f2 hf2_ne with ⟨m, q', r', hrel', hr'⟩
    have hr'_mem : r' ∈ Q2 := by
      have : r' = Polynomial.C (f2.leadingCoeff ^ m) * g - q' * f2 := by linear_combination -hrel'
      rw [this]
      exact Q2.sub_mem (Q2.mul_mem_left _ hg2) (Q2.mul_mem_left _ hf2_mem)
    have hr'0 : r' = 0 := by
      rcases hr' with rfl | hlt
      · rfl
      · by_contra hrne
        exact Nat.find_min hS2_ne (hf2_deg ▸ hlt) ⟨r', hr'_mem, hrne, rfl⟩
    rw [hr'0, add_zero] at hrel'
    have hprod' : Polynomial.C (f2.leadingCoeff ^ m) * g ∈ Q1 := by
      rw [hrel']; exact Q1.mul_mem_left _ hf2_in_Q1
    rcases Ideal.IsPrime.mem_or_mem ‹Q1.IsPrime› hprod' with hc_mem | hg1
    · have hcom : f2.leadingCoeff ^ m ∈ Q1.comap Polynomial.C := hc_mem
      rw [hc1, Ideal.mem_bot] at hcom
      exact False.elim (pow_ne_zero m (Polynomial.leadingCoeff_ne_zero.mpr hf2_ne) hcom)
    · exact hg1

lemma not_le_map_maximal (m : Ideal (Polynomial ℂ)) (P : Ideal (Polynomial (Polynomial ℂ)))
    [m.IsPrime] [P.IsPrime]
    (hm0 : m ≠ ⊥) (hm_top : m ≠ ⊤) (hP0 : P ≠ ⊥) (hPc : P.comap Polynomial.C = ⊥) :
    ¬ (P ≤ Ideal.map Polynomial.C m) := by
  classical
  intro hle
  obtain ⟨a, ha_gen⟩ : ∃ a : Polynomial ℂ, m = Ideal.span {a} :=
    ⟨Submodule.IsPrincipal.generator m, (Submodule.IsPrincipal.span_singleton_generator m).symm⟩
  have ha0 : a ≠ 0 := by
    intro h; apply hm0; rw [ha_gen, h, Ideal.span_singleton_zero]
  have ha_nu : ¬ IsUnit a := by
    intro hu; apply hm_top; rw [ha_gen, Ideal.span_singleton_eq_top.mpr hu]
  have ha_deg : 1 ≤ a.natDegree := by
    by_contra h0
    have hd0 : a.natDegree = 0 := by omega
    have haC : Polynomial.C (a.coeff 0) = a := (Polynomial.eq_C_of_natDegree_eq_zero hd0).symm
    have hc0 : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [← haC, h, map_zero])
    exact ha_nu (haC ▸ (IsUnit.map Polynomial.C (Ne.isUnit hc0)))
  have hP_ne : ∃ f ∈ P, f ≠ (0 : Polynomial (Polynomial ℂ)) := by
    by_contra h; push Not at h; apply hP0; ext f; constructor
    · intro hf; exact h f hf
    · intro hf; rw [Ideal.mem_bot.mp hf]; exact P.zero_mem
  have hS_ne : ∃ d : ℕ, ∃ f ∈ P, f ≠ (0 : Polynomial (Polynomial ℂ)) ∧ f.leadingCoeff.natDegree = d := by
    rcases hP_ne with ⟨f, hf, hf0⟩; exact ⟨_, f, hf, hf0, rfl⟩
  rcases Nat.find_spec hS_ne with ⟨f, hfP, hf0, hfdeg⟩
  have hf_map : f ∈ Ideal.map Polynomial.C (Ideal.span {a}) := ha_gen ▸ hle hfP
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hf_map
  rcases hf_map with ⟨g, hg⟩
  have hg0 : g ≠ 0 := by intro h; apply hf0; rw [hg, h, mul_zero]
  have hgP : g ∈ P := by
    have hprod : Polynomial.C a * g ∈ P := by rw [← hg]; exact hfP
    rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hprod with hCa | hgP
    · have ha_com : a ∈ P.comap Polynomial.C := hCa
      rw [hPc, Ideal.mem_bot] at ha_com
      exact False.elim (ha0 ha_com)
    · exact hgP
  have hlc : f.leadingCoeff = a * g.leadingCoeff := by
    rw [hg, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hdeg_lt : g.leadingCoeff.natDegree < f.leadingCoeff.natDegree := by
    rw [hlc, Polynomial.natDegree_mul ha0 (Polynomial.leadingCoeff_ne_zero.mpr hg0)]
    omega
  exact Nat.find_min hS_ne (hfdeg ▸ hdeg_lt) ⟨g, hgP, hg0, rfl⟩

lemma no_four_primes_poly_poly
    (P0 P1 P2 P3 : Ideal (Polynomial (Polynomial ℂ)))
    [P0.IsPrime] [P1.IsPrime] [P2.IsPrime] [P3.IsPrime]
    (h01 : P0 < P1) (h12 : P1 < P2) (h23 : P2 < P3) : False := by
  let q0 := P0.comap (Polynomial.C : Polynomial ℂ →+* Polynomial (Polynomial ℂ))
  let q1 := P1.comap (Polynomial.C : Polynomial ℂ →+* Polynomial (Polynomial ℂ))
  let q2 := P2.comap (Polynomial.C : Polynomial ℂ →+* Polynomial (Polynomial ℂ))
  let q3 := P3.comap (Polynomial.C : Polynomial ℂ →+* Polynomial (Polynomial ℂ))
  haveI : q0.IsPrime := Ideal.IsPrime.comap Polynomial.C
  haveI : q1.IsPrime := Ideal.IsPrime.comap Polynomial.C
  haveI : q2.IsPrime := Ideal.IsPrime.comap Polynomial.C
  haveI : q3.IsPrime := Ideal.IsPrime.comap Polynomial.C
  have hq01 : q0 ≤ q1 := Ideal.comap_mono h01.le
  have hq12 : q1 ≤ q2 := Ideal.comap_mono h12.le
  have hq23 : q2 ≤ q3 := Ideal.comap_mono h23.le
  have hker_eq : ∀ (q : Ideal (Polynomial ℂ)),
      RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk q)) = Ideal.map Polynomial.C q := by
    intro q
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker, Polynomial.coe_mapRingHom] at hf
      rw [Polynomial.as_sum_range_C_mul_X_pow f]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
      have hi := congrArg (fun p => p.coeff i) hf
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at hi
      exact hi
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change Polynomial.map (Ideal.Quotient.mk q) (Polynomial.C a) = 0
      rw [Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have pass_quot : ∀ (q : Ideal (Polynomial ℂ)) [q.IsPrime] (Q : Ideal (Polynomial (Polynomial ℂ)))
      [Q.IsPrime] (hqQ : q ≤ Q.comap Polynomial.C),
      let π := Polynomial.mapRingHom (Ideal.Quotient.mk q)
      (Ideal.map π Q).IsPrime ∧
      Ideal.comap π (Ideal.map π Q) = Q ∧
      (Q.comap Polynomial.C = q → (Ideal.map π Q).comap Polynomial.C = ⊥) := by
    intro q _ Q _ hqQ
    let π := Polynomial.mapRingHom (Ideal.Quotient.mk q)
    have hsurj : Function.Surjective π := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
    have hker : Ideal.comap π ⊥ ≤ Q := by
      change RingHom.ker π ≤ Q
      rw [hker_eq q, Ideal.map_le_iff_le_comap]; exact hqQ
    have hcom : Ideal.comap π (Ideal.map π Q) = Q := by
      rw [Ideal.comap_map_of_surjective π hsurj, sup_eq_left.mpr hker]
    refine ⟨⟨?_, ?_⟩, hcom, ?_⟩
    · intro htop
      apply ‹Q.IsPrime›.ne_top
      rw [← hcom, htop, Ideal.comap_top]
    · intro u v huv
      rcases hsurj u with ⟨f, rfl⟩
      rcases hsurj v with ⟨g, rfl⟩
      have hfg : f * g ∈ Ideal.comap π (Ideal.map π Q) := by simpa [Ideal.mem_comap, map_mul] using huv
      rw [hcom] at hfg
      rcases Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› hfg with hf | hg
      · exact Or.inl (Ideal.mem_map_of_mem _ hf)
      · exact Or.inr (Ideal.mem_map_of_mem _ hg)
    · intro hQc
      rw [eq_bot_iff]
      intro x hx
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      have hCa : Polynomial.C a ∈ Ideal.comap π (Ideal.map π Q) := by
        simpa [Ideal.mem_comap, π, Polynomial.map_C] using hx
      rw [hcom] at hCa
      have haq : a ∈ q := by rw [← hQc]; exact hCa
      exact Ideal.Quotient.eq_zero_iff_mem.mpr haq
  by_cases hq2 : q2 = ⊥
  · have hq1 : q1 = ⊥ := eq_bot_iff.mpr (hq2 ▸ hq12)
    exact no_three_primes_comap_bot P0 P1 P2 h01 h12 hq1 hq2
  · have hq2_max : q2.IsMaximal := ‹q2.IsPrime›.isMaximal hq2
    have hq3_eq : q3 = q2 := (hq2_max.eq_of_le ‹q3.IsPrime›.ne_top hq23).symm
    let π := Polynomial.mapRingHom (Ideal.Quotient.mk q2)
    letI : Field (Polynomial ℂ ⧸ q2) := Ideal.Quotient.field q2
    obtain ⟨hP2p, hP2c, hP2cb⟩ := pass_quot q2 P2 le_rfl
    obtain ⟨hP3p, hP3c, hP3cb⟩ := pass_quot q2 P3 hq23
    have hlt23 : Ideal.map π P2 < Ideal.map π P3 := by
      rw [lt_iff_le_not_ge]
      refine ⟨Ideal.map_mono h23.le, fun hge => h23.not_ge ?_⟩
      rw [← hP2c, ← hP3c]
      exact Ideal.comap_mono hge
    by_cases hq1 : q1 = ⊥
    · have hP1_ne : P1 ≠ ⊥ := by
        intro h1; rw [h1] at h01; exact not_lt_bot h01
      have hP2'_bot : Ideal.map π P2 = ⊥ := by
        by_contra hne
        have hmax := hP2p.isMaximal hne
        exact hlt23.ne (hmax.eq_of_le hP3p.ne_top hlt23.le)
      have hP2_ker : P2 = RingHom.ker π := by
        rw [← hP2c, hP2'_bot]; rfl
      exact not_le_map_maximal q2 P1 hq2 ‹q2.IsPrime›.ne_top hP1_ne hq1
        (h12.le.trans (by rw [hP2_ker, hker_eq q2]))
    · have hq1_max : q1.IsMaximal := ‹q1.IsPrime›.isMaximal hq1
      have hq2_eq : q2 = q1 := (hq1_max.eq_of_le ‹q2.IsPrime›.ne_top hq12).symm
      obtain ⟨hP1p, hP1c, _⟩ := pass_quot q2 P1 (hq2_eq.le)
      have hlt12 : Ideal.map π P1 < Ideal.map π P2 := by
        rw [lt_iff_le_not_ge]
        refine ⟨Ideal.map_mono h12.le, fun hge => h12.not_ge ?_⟩
        rw [← hP1c, ← hP2c]
        exact Ideal.comap_mono hge
      have hP2'_ne : Ideal.map π P2 ≠ ⊥ := by
        intro h2; rw [h2] at hlt12; exact not_lt_bot hlt12
      have hmax := hP2p.isMaximal hP2'_ne
      exact hlt23.ne (hmax.eq_of_le hP3p.ne_top hlt23.le)

noncomputable def polyToMvTwo : Polynomial (Polynomial ℂ) →+* MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

noncomputable def mvTwoToPoly : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]

noncomputable def evalPolyPoly (x : Fin 2 → ℂ) : Polynomial (Polynomial ℂ) →+* ℂ :=
  (Polynomial.evalRingHom (x 1)).comp (Polynomial.mapRingHom (Polynomial.evalRingHom (x 0)))

lemma eval_polyToMvTwo (x : Fin 2 → ℂ) (g : Polynomial (Polynomial ℂ)) :
    MvPolynomial.eval x (polyToMvTwo g) = evalPolyPoly x g := by
  have h1 : (MvPolynomial.eval x : MvPolynomial (Fin 2) ℂ →+* ℂ).comp polyToMvTwo = evalPolyPoly x := by
    apply Polynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, polyToMvTwo, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [evalPolyPoly, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.coe_evalRingHom, Polynomial.eval_C]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n a =>
        simp [Polynomial.eval₂RingHom, Polynomial.evalRingHom, Polynomial.eval₂_monomial, Polynomial.eval_monomial]
    · simp [polyToMvTwo, evalPolyPoly]
  exact congrFun (congrArg DFunLike.coe h1) g

lemma eval_mvTwoToPoly (x : Fin 2 → ℂ) (F : MvPolynomial (Fin 2) ℂ) :
    evalPolyPoly x (mvTwoToPoly F) = MvPolynomial.eval x F := by
  have h1 : (evalPolyPoly x).comp mvTwoToPoly = MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [mvTwoToPoly, evalPolyPoly]
    · intro i; fin_cases i <;> simp [mvTwoToPoly, evalPolyPoly]
  exact congrFun (congrArg DFunLike.coe h1) F

noncomputable def dehomog (k0 : Fin 3) (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (Fin.insertNth (α := fun _ => MvPolynomial (Fin 2) ℂ) k0 1 MvPolynomial.X) F

lemma eval_dehomog (k0 : Fin 3) (x : Fin 2 → ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval x (dehomog k0 F) =
      MvPolynomial.eval (Fin.insertNth (α := fun _ => ℂ) k0 1 x) F := by
  unfold dehomog
  rw [MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval x).comp (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) = RingHom.id ℂ := by
    ext c; simp
  have hvar : (fun j => MvPolynomial.eval x
      (Fin.insertNth (α := fun _ => MvPolynomial (Fin 2) ℂ) k0 1 MvPolynomial.X j)) =
      Fin.insertNth (α := fun _ => ℂ) k0 1 x := by
    ext j
    refine k0.succAboveCases ?_ (fun i => ?_) j
    · simp [Fin.insertNth_apply_same]
    · simp [Fin.insertNth_apply_succAbove]
  rw [hcomp, hvar]
  rfl

noncomputable def homog (k0 : Fin 3) (g : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ m ∈ g.support,
    MvPolynomial.monomial
      (Finsupp.mapDomain k0.succAbove m + Finsupp.single k0 (g.totalDegree - (m 0 + m 1)))
      (g.coeff m)

lemma homog_isHomogeneous (k0 : Fin 3) (g : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.IsHomogeneous (homog k0 g) g.totalDegree := by
  unfold homog
  refine Finset.sum_induction _ (fun p => MvPolynomial.IsHomogeneous p g.totalDegree)
    (fun _ _ hp hq => hp.add hq) (MvPolynomial.isHomogeneous_zero _ _ _) fun m hm => ?_
  apply MvPolynomial.isHomogeneous_monomial
  have hmdeg : m 0 + m 1 ≤ g.totalDegree := by
    have hle := MvPolynomial.le_totalDegree hm
    change m.sum (fun _ e => e) ≤ g.totalDegree at hle
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    exact hle
  have h1 : (Finsupp.mapDomain k0.succAbove m).degree = m 0 + m 1 := by
    change (Finsupp.mapDomain k0.succAbove m).sum (fun _ e => e) = m 0 + m 1
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have h2 : (Finsupp.single k0 (g.totalDegree - (m 0 + m 1))).degree = g.totalDegree - (m 0 + m 1) := by
    change (Finsupp.single k0 (g.totalDegree - (m 0 + m 1))).sum (fun _ e => e) = g.totalDegree - (m 0 + m 1)
    rw [Finsupp.sum_single_index rfl]
  rw [map_add, h1, h2]
  omega

lemma eval_homog (k0 : Fin 3) (x : Fin 2 → ℂ) (g : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval (Fin.insertNth (α := fun _ => ℂ) k0 1 x) (homog k0 g) = MvPolynomial.eval x g := by
  unfold homog
  rw [map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Finsupp.prod_single_index, pow_zero, Fin.insertNth_apply_same, one_pow, mul_one]
  congr 1
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Fin.insertNth_apply_succAbove]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

lemma topologicalKrullDim_P2_le_two :
    letI := projZariskiTopology ℂ (Fin 3)
    topologicalKrullDim (Projectivization ℂ (Fin 3 → ℂ)) ≤ (2 : WithBot ℕ∞) := by
  letI := projZariskiTopology ℂ (Fin 3)
  refine iSup_le fun s => ?_
  by_contra hlt
  have hs3 : 3 ≤ s.length := by
    have h : ¬ ((s.length : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞)) := hlt
    rw [Nat.cast_le] at h
    omega
  let Z0 := s ⟨0, by omega⟩
  let Z1 := s ⟨1, by omega⟩
  let Z2 := s ⟨2, by omega⟩
  let Z3 := s ⟨3, by omega⟩
  have h01 : Z0 < Z1 := s.step ⟨0, by omega⟩
  have h12 : Z1 < Z2 := s.step ⟨1, by omega⟩
  have h23 : Z2 < Z3 := s.step ⟨2, by omega⟩
  rcases Z0.isIrreducible'.nonempty with ⟨p0, hp0⟩
  have hk0 : ∃ k0 : Fin 3, p0.rep k0 ≠ 0 := by
    by_contra h; push Not at h; apply p0.rep_nonzero; ext i; exact h i
  rcases hk0 with ⟨k0, hk0_ne⟩
  let U : Set (Projectivization ℂ (Fin 3 → ℂ)) := { p | p.rep k0 ≠ 0 }
  have hU_open : IsOpen U := open_chart_proj k0
  let chart : (Fin 2 → ℂ) → Projectivization ℂ (Fin 3 → ℂ) := fun x =>
    Projectivization.mk ℂ (Fin.insertNth (α := fun _ => ℂ) k0 1 x) (fun h => by
      have := congrFun h k0; simp [Fin.insertNth_apply_same] at this)
  have hchart_mem_U : ∀ x, chart x ∈ U := fun x => by
    have hrep := (Projectivization.mk_rep (chart x)).symm
    rw [Projectivization.mk_eq_mk_iff] at hrep
    rcases hrep with ⟨c, hc⟩
    have hck := congrFun hc k0
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.insertNth_apply_same] at hck
    intro h0; rw [h0, mul_zero] at hck; exact zero_ne_one hck
  have hU_eq_range : ∀ p ∈ U, ∃ x : Fin 2 → ℂ, chart x = p := by
    intro p hp
    let x : Fin 2 → ℂ := fun i => p.rep (k0.succAbove i) / p.rep k0
    refine ⟨x, ?_⟩
    rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 (p.rep k0) hp)⁻¹, ?_⟩
    ext j
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    refine k0.succAboveCases ?_ (fun i => ?_) j
    · simp [Fin.insertNth_apply_same, inv_mul_cancel₀ hp]
    · simp [Fin.insertNth_apply_succAbove, x, inv_mul_eq_div]
  have hp0U : p0 ∈ Z0.carrier ∩ U := ⟨hp0, hk0_ne⟩
  have hZ_ne_U : ∀ (Z : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ))),
      Z0 ≤ Z → (Z.carrier ∩ U).Nonempty := fun Z hZ => ⟨p0, hZ hp0, hk0_ne⟩
  have hirred_union : ∀ (Z : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ)))
      (A B : Set (Projectivization ℂ (Fin 3 → ℂ))),
      IsClosed A → IsClosed B → Z.carrier ⊆ A ∪ B → Z.carrier ⊆ A ∨ Z.carrier ⊆ B := by
    intro Z A B hA hB hcov
    by_contra hnot; rw [not_or] at hnot
    rcases Set.not_subset.mp hnot.1 with ⟨a, haZ, haA⟩
    rcases Set.not_subset.mp hnot.2 with ⟨b, hbZ, hbB⟩
    rcases Z.isIrreducible'.isPreirreducible Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl
      ⟨a, haZ, haA⟩ ⟨b, hbZ, hbB⟩ with ⟨q, hqZ, hqA, hqB⟩
    rcases hcov hqZ with h | h
    · exact hqA h
    · exact hqB h
  have hdense : ∀ (Z : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ))),
      Z0 ≤ Z → closure (Z.carrier ∩ U) = Z.carrier := by
    intro Z hZ
    have hsub : closure (Z.carrier ∩ U) ⊆ Z.carrier := Z.isClosed'.closure_subset_iff.mpr Set.inter_subset_left
    have hcov : Z.carrier ⊆ (Z.carrier ∩ Uᶜ) ∪ closure (Z.carrier ∩ U) := fun q hq => by
      by_cases hqU : q ∈ U
      · exact Or.inr (subset_closure ⟨hq, hqU⟩)
      · exact Or.inl ⟨hq, hqU⟩
    rcases hirred_union Z (Z.carrier ∩ Uᶜ) (closure (Z.carrier ∩ U))
      (Z.isClosed'.inter hU_open.isClosed_compl) isClosed_closure hcov with h1 | h2
    · exfalso
      rcases hZ_ne_U Z hZ with ⟨q, hqZ, hqU⟩
      exact (h1 hqZ).2 hqU
    · exact subset_antisymm hsub h2
  have hU_strict : ∀ (A B : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ))),
      Z0 ≤ A → A < B → ∃ p ∈ B.carrier ∩ U, p ∉ A.carrier := by
    intro A B hZA hAB
    by_contra h
    push Not at h
    have hsub : B.carrier ∩ U ⊆ A.carrier ∩ U := fun q ⟨hqB, hqU⟩ => ⟨h q ⟨hqB, hqU⟩, hqU⟩
    have hcl : closure (B.carrier ∩ U) ⊆ closure (A.carrier ∩ U) := closure_mono hsub
    rw [hdense B (hZA.trans hAB.le), hdense A hZA] at hcl
    exact hAB.not_ge hcl
  let mkIdeal : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ)) →
      Ideal (Polynomial (Polynomial ℂ)) := fun Z =>
    { carrier := { g | ∀ x : Fin 2 → ℂ, chart x ∈ Z.carrier → evalPolyPoly x g = 0 }
      zero_mem' := fun x _ => map_zero _
      add_mem' := fun {a b} ha hb x hx => by rw [map_add, ha x hx, hb x hx, add_zero]
      smul_mem' := fun c {a} ha x hx => by rw [smul_eq_mul, map_mul, ha x hx, mul_zero] }
  have hprime : ∀ (Z : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ))),
      Z0 ≤ Z → (mkIdeal Z).IsPrime := by
    intro Z hZ
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : Polynomial (Polynomial ℂ)) ∈ mkIdeal Z := htop ▸ Submodule.mem_top
      rcases hZ_ne_U Z hZ with ⟨q, hqZ, hqU⟩
      rcases hU_eq_range q hqU with ⟨x, rfl⟩
      have hx1 := h1 x hqZ
      rw [map_one] at hx1
      exact one_ne_zero hx1
    · intro a b hab
      let Ha := homog k0 (polyToMvTwo a)
      let Hb := homog k0 (polyToMvTwo b)
      let Va : Set (Projectivization ℂ (Fin 3 → ℂ)) :=
        { q | ∀ f ∈ ({Ha} : Set (MvPolynomial (Fin 3) ℂ)), MvPolynomial.eval q.rep f = 0 }
      let Vb : Set (Projectivization ℂ (Fin 3 → ℂ)) :=
        { q | ∀ f ∈ ({Hb} : Set (MvPolynomial (Fin 3) ℂ)), MvPolynomial.eval q.rep f = 0 }
      have hVa_closed : IsClosed Va := by
        rw [proj_isClosed_iff]; exact ⟨{Ha}, fun f hf => by rw [Set.mem_singleton_iff.mp hf]; exact ⟨_, homog_isHomogeneous _ _⟩, rfl⟩
      have hVb_closed : IsClosed Vb := by
        rw [proj_isClosed_iff]; exact ⟨{Hb}, fun f hf => by rw [Set.mem_singleton_iff.mp hf]; exact ⟨_, homog_isHomogeneous _ _⟩, rfl⟩
      have heval_H : ∀ (g : Polynomial (Polynomial ℂ)) (x : Fin 2 → ℂ),
          evalPolyPoly x g = 0 ↔ chart x ∈ { q | ∀ f ∈ ({homog k0 (polyToMvTwo g)} : Set (MvPolynomial (Fin 3) ℂ)),
            MvPolynomial.eval q.rep f = 0 } := by
        intro g x
        have hrep := (Projectivization.mk_rep (chart x)).symm
        rw [Projectivization.mk_eq_mk_iff] at hrep
        rcases hrep with ⟨c, hc⟩
        have hsmul : (chart x).rep = (c : ℂ)⁻¹ • Fin.insertNth k0 1 x := by
          calc (chart x).rep = (c : ℂ)⁻¹ • ((c : ℂ) • (chart x).rep) := (inv_smul_smul₀ c.ne_zero _).symm
            _ = (c : ℂ)⁻¹ • Fin.insertNth k0 1 x := by rw [← Units.smul_def, hc]
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
        rw [hsmul, eval_smul_of_hom (homog_isHomogeneous k0 (polyToMvTwo g)),
          eval_homog, eval_polyToMvTwo]
        constructor
        · intro h; rw [h, mul_zero]
        · intro h; exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero c.ne_zero))
      have hcov : Z.carrier ⊆ (Z.carrier ∩ Uᶜ) ∪ (Va ∪ Vb) := by
        intro q hqZ
        by_cases hqU : q ∈ U
        · right
          rcases hU_eq_range q hqU with ⟨x, rfl⟩
          have habx := hab x hqZ
          rw [map_mul, mul_eq_zero] at habx
          rcases habx with ha | hb
          · exact Or.inl ((heval_H a x).mp ha)
          · exact Or.inr ((heval_H b x).mp hb)
        · exact Or.inl ⟨hqZ, hqU⟩
      rcases hirred_union Z (Z.carrier ∩ Uᶜ) (Va ∪ Vb)
        (Z.isClosed'.inter hU_open.isClosed_compl) (hVa_closed.union hVb_closed) hcov with h1 | h2
      · exfalso; rcases hZ_ne_U Z hZ with ⟨q, hqZ, hqU⟩; exact (h1 hqZ).2 hqU
      · rcases hirred_union Z Va Vb hVa_closed hVb_closed h2 with hZa | hZb
        · exact Or.inl fun x hx => (heval_H a x).mpr (hZa hx)
        · exact Or.inr fun x hx => (heval_H b x).mpr (hZb hx)
  have hanti : ∀ (A B : TopologicalSpace.IrreducibleCloseds (Projectivization ℂ (Fin 3 → ℂ))),
      Z0 ≤ A → A < B → mkIdeal B < mkIdeal A := by
    intro A B hZA hAB
    rw [lt_iff_le_not_ge]
    constructor
    · intro g hg x hxA; exact hg x (hAB.le hxA)
    · intro hle
      rcases hU_strict A B hZA hAB with ⟨p, ⟨hpB, hpU⟩, hp_not_A⟩
      have hAc := A.isClosed'
      rw [proj_isClosed_iff] at hAc
      rcases hAc with ⟨S, hShom, hSeq⟩
      have hp_not_S : p ∉ A.carrier := hp_not_A
      rw [hSeq] at hp_not_S
      simp only [Set.mem_ofPred_eq, Set.mem_setOf_eq] at hp_not_S
      push Not at hp_not_S
      rcases hp_not_S with ⟨F, hFS, hFp⟩
      rcases hU_eq_range p hpU with ⟨x, rfl⟩
      let g := mvTwoToPoly (dehomog k0 F)
      have hgA : g ∈ mkIdeal A := by
        intro y hyA
        rw [eval_mvTwoToPoly, eval_dehomog]
        rw [hSeq] at hyA
        have hyF := hyA F hFS
        have hrep := (Projectivization.mk_rep (chart y)).symm
        rw [Projectivization.mk_eq_mk_iff] at hrep
        rcases hrep with ⟨c, hc⟩
        have hsmul : Fin.insertNth k0 1 y = (c : ℂ) • (chart y).rep := by
          rw [← hc, Units.smul_def]
        rcases hShom F hFS with ⟨d, hd⟩
        rw [hsmul, eval_smul_of_hom hd, hyF, mul_zero]
      have hgB : g ∈ mkIdeal B := hle hgA
      have hgx := hgB x hpB
      rw [eval_mvTwoToPoly, eval_dehomog] at hgx
      have hrep := (Projectivization.mk_rep (chart x)).symm
      rw [Projectivization.mk_eq_mk_iff] at hrep
      rcases hrep with ⟨c, hc⟩
      have hsmul : Fin.insertNth k0 1 x = (c : ℂ) • (chart x).rep := by
        rw [← hc, Units.smul_def]
      rcases hShom F hFS with ⟨d, hd⟩
      rw [hsmul, eval_smul_of_hom hd] at hgx
      exact hFp ((mul_eq_zero.mp hgx).resolve_left (pow_ne_zero d c.ne_zero))
  letI := hprime Z0 le_rfl
  letI := hprime Z1 h01.le
  letI := hprime Z2 (h01.le.trans h12.le)
  letI := hprime Z3 (h01.le.trans (h12.le.trans h23.le))
  exact no_four_primes_poly_poly (mkIdeal Z3) (mkIdeal Z2) (mkIdeal Z1) (mkIdeal Z0)
    (hanti Z2 Z3 (h01.le.trans h12.le) h23)
    (hanti Z1 Z2 h01.le h12)
    (hanti Z0 Z1 le_rfl h01)

lemma X_krullDim_eq_two : topologicalKrullDim X_family = (2 : WithBot ℕ∞) := by
  letI := projZariskiTopology ℂ (Fin 3)
  rw [← topologicalKrullDim_eq_of_homeomorph phiHomeo]
  exact le_antisymm topologicalKrullDim_P2_le_two two_le_topologicalKrullDim_P2

end P_mo_188681

open P_mo_188681 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188681.main) := by
  intro hmain
  obtain ⟨H, hH_fin, hH_le⟩ := hmain ℂ 2 (by omega) X_family
    X_isClosed X_isIrreducible X_krullDim_eq_two X_base_point_free X_pairwise_intersect
  exact X_not_in_hyperplane ⟨H, hH_fin, hH_le⟩

