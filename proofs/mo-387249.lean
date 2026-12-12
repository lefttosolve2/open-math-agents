import OMAStatements.S_mo_387249
import Mathlib
namespace OMA.S_mo_387249
open ComplexConjugate

variable {n : ℕ}

theorem mv_add (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℂ) :
    mulVecC A (u + v) = mulVecC A u + mulVecC A v := by
  funext i; simp [mulVecC, mul_add, Finset.sum_add_distrib]

theorem mv_smul (A : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (u : Fin n → ℂ) :
    mulVecC A (c • u) = c • mulVecC A u := by
  funext i; simp only [mulVecC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem mv_neg (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC A (-u) = -mulVecC A u := by
  funext i; simp [mulVecC]

theorem mv_zero (A : Matrix (Fin n) (Fin n) ℝ) : mulVecC A 0 = 0 := by
  funext i; simp [mulVecC]

theorem mv_mul (A B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC (A * B) u = mulVecC A (mulVecC B u) := by
  funext i
  simp only [mulVecC, Matrix.mul_apply]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

theorem mv_conj (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC A (conjVec u) = conjVec (mulVecC A u) := by
  funext i; simp [mulVecC, conjVec, map_sum, Complex.conj_ofReal]

theorem conjVec_smul (c : ℂ) (u : Fin n → ℂ) : conjVec (c • u) = conj c • conjVec u := by
  funext i; simp [conjVec]

theorem conjVec_neg (u : Fin n → ℂ) : conjVec (-u) = -conjVec u := by
  funext i; simp [conjVec]

theorem iC_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsRealSymm A) (u v : Fin n → ℂ) :
    innerC u (mulVecC A v) = innerC (mulVecC A u) v := by
  simp only [innerC, mulVecC, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hA j i]; ring

theorem iC_smul_right (u : Fin n → ℂ) (c : ℂ) (v : Fin n → ℂ) :
    innerC u (c • v) = c * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem iC_smul_left (c : ℂ) (u v : Fin n → ℂ) :
    innerC (c • u) v = conj c * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem iC_neg_right (u v : Fin n → ℂ) : innerC u (-v) = -innerC u v := by
  simp [innerC]

theorem iC_neg_left (u v : Fin n → ℂ) : innerC (-u) v = -innerC u v := by
  simp [innerC]

theorem iC_zero_left (v : Fin n → ℂ) : innerC 0 v = 0 := by simp [innerC]

theorem iC_add_left (u w v : Fin n → ℂ) : innerC (u + w) v = innerC u v + innerC w v := by
  simp [innerC, add_mul, Finset.sum_add_distrib]

theorem iC_add_right (u w v : Fin n → ℂ) : innerC u (w + v) = innerC u w + innerC u v := by
  simp [innerC, mul_add, Finset.sum_add_distrib]

theorem iC_conj (u v : Fin n → ℂ) : innerC v u = conj (innerC u v) := by
  simp [innerC, map_sum, mul_comm]

theorem iC_self_eq_zero (u : Fin n → ℂ) (h : (innerC u u).re = 0) : u = 0 := by
  have e : (innerC u u).re = ∑ i, Complex.normSq (u i) := by
    simp [innerC, Complex.normSq_apply, Complex.mul_re]
  rw [e] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (u i))).1 h
  funext i
  exact Complex.normSq_eq_zero.1 (this i (Finset.mem_univ i))

theorem psd_ker {A : Matrix (Fin n) (Fin n) ℝ} (hs : IsRealSymm A) (hp : IsPosSemiDef A)
    (v : Fin n → ℂ) (h0 : innerC v (mulVecC A v) = 0) : mulVecC A v = 0 := by
  have key : ∀ w, (innerC w (mulVecC A v)).re = 0 := by
    intro w
    set c := (innerC w (mulVecC A v)).re with hc
    set d := (innerC w (mulVecC A w)).re with hd
    have hd0 : 0 ≤ d := hp w
    have ht : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * d := by
      intro t
      have h := hp (v + (t : ℂ) • w)
      rw [mv_add, mv_smul, iC_add_left, iC_add_right, iC_add_right, iC_smul_left,
        iC_smul_left, iC_smul_right, iC_smul_right, h0, Complex.conj_ofReal] at h
      have e : innerC v (mulVecC A w) = conj (innerC w (mulVecC A v)) := by
        rw [iC_symm hs, iC_conj]
      rw [e] at h
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.zero_re] at h
      nlinarith [h]
    by_contra hc0
    have hs1 : 0 < d + 1 := by linarith
    have h := ht (-c / (d + 1))
    have e : 2 * (-c / (d + 1)) * c + (-c / (d + 1)) ^ 2 * d = -(c ^ 2 * (d + 2)) / (d + 1) ^ 2 := by
      field_simp; ring
    rw [e] at h
    have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc0))
    have : 0 < c ^ 2 * (d + 2) / (d + 1) ^ 2 := by positivity
    rw [neg_div] at h
    linarith
  have hz : ∀ w, innerC w (mulVecC A v) = 0 := by
    intro w
    have h1 := key w
    have h2 := key (Complex.I • w)
    rw [iC_smul_left] at h2
    simp only [Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im,
      Complex.I_im] at h2
    apply Complex.ext
    · simpa using h1
    · simp at h2 ⊢; linarith
  exact iC_self_eq_zero _ (by rw [hz]; simp)

theorem mv2_0 (p q r s : ℝ) (u : Fin 2 → ℂ) :
    mulVecC (mat2R p q r s) u 0 = (p : ℂ) * u 0 + (q : ℂ) * u 1 := by
  simp [mulVecC, mat2R, Fin.sum_univ_two]

theorem mv2_1 (p q r s : ℝ) (u : Fin 2 → ℂ) :
    mulVecC (mat2R p q r s) u 1 = (r : ℂ) * u 0 + (s : ℂ) * u 1 := by
  simp [mulVecC, mat2R, Fin.sum_univ_two]

theorem inner2 (u v : Fin 2 → ℂ) : innerC u v = conj (u 0) * v 0 + conj (u 1) * v 1 := by
  simp [innerC, Fin.sum_univ_two]

end OMA.S_mo_387249

open ComplexConjugate OMA.S_mo_387249 in
/-- Linear-algebra identities for the Hamiltonian operator with real symmetric L₀, L₁: adjointness gives the energy/Krein relations, positivity forces purely imaginary spectrum, and the 2×2 example is computed explicitly. -/
theorem OMA.solution : type_of% @OMA.S_mo_387249.main := by
  have P1 : ∀ {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (u v : Fin n → ℂ),
      nlsOp L₀ L₁ (nlsOp L₀ L₁ (u, v)) = (-mulVecC (L₀ * L₁) u, -mulVecC (L₁ * L₀) v) ∧
      (nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) →
        nlsOp L₀ L₁ (u, -v) = ((-μ) • u, (-μ) • (-v)) ∧
        nlsOp L₀ L₁ (conjVec u, conjVec v) = ((conj μ) • conjVec u, (conj μ) • conjVec v) ∧
        nlsOp L₀ L₁ (conjVec u, -conjVec v) = ((-conj μ) • conjVec u, (-conj μ) • (-conjVec v)) ∧
        mulVecC (L₀ * L₁) u = (-(μ ^ 2)) • u ∧
        mulVecC (L₁ * L₀) v = (-(μ ^ 2)) • v) := by
    intro n L₀ L₁ μ u v
    refine ⟨?_, fun h => ?_⟩
    · simp only [nlsOp, mv_neg, mv_mul]
    · simp only [nlsOp, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have h2' : mulVecC L₁ u = -(μ • v) := by rw [← h2, neg_neg]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [nlsOp, mv_neg, h1, h2, Prod.mk.injEq]
        constructor <;> simp [neg_smul, smul_neg]
      · simp only [nlsOp, mv_conj, h1, h2', conjVec_neg, conjVec_smul, neg_neg]
      · simp only [nlsOp, mv_neg, mv_conj, h1, h2', conjVec_neg, conjVec_smul, neg_neg,
          Prod.mk.injEq]
        constructor <;> simp [neg_smul, smul_neg]
      · rw [mv_mul, h2', mv_neg, mv_smul, h1, smul_smul]
        rw [← neg_smul, pow_two]
      · rw [mv_mul, h1, mv_smul, h2', smul_neg, smul_smul, ← neg_smul, pow_two]
  have P3 : ∀ {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ),
      IsRealSymm L₀ → IsRealSymm L₁ →
      ∀ (μ : ℂ) (u v : Fin n → ℂ),
        nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) →
        (((2 * μ.re : ℝ) : ℂ) * hamEnergy L₀ L₁ u v = 0) ∧
        (innerC v (mulVecC L₀ v) * innerC u (mulVecC L₁ u) =
          -(μ ^ 2) * (Complex.normSq (innerC u v) : ℂ)) ∧
        (μ ≠ 0 →
          (∀ φ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ u = 0) ∧
          (∀ ψ : Fin n → ℂ, mulVecC L₁ ψ = 0 → innerC ψ v = 0)) ∧
        (IsPosSemiDef L₀ → IsPosDefOnOrthKer L₀ L₁ → (u, v) ≠ (0, 0) → μ.re = 0) ∧
        (IsPosSemiDef L₀ → μ.re ≠ 0 → (u, v) ≠ (0, 0) → (innerC u (mulVecC L₁ u)).re < 0) := by
    intro n L₀ L₁ h0s h1s μ u v h
    simp only [nlsOp, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : mulVecC L₁ u = -(μ • v) := by rw [← h2, neg_neg]
    set X := innerC u v with hX
    have ha1 : innerC v (mulVecC L₀ v) = μ * conj X := by
      rw [h1, iC_smul_right, iC_conj]
    have ha2 : innerC v (mulVecC L₀ v) = conj μ * X := by
      rw [iC_symm h0s, h1, iC_smul_left]
    have hb1 : innerC u (mulVecC L₁ u) = -(μ * X) := by
      rw [h2', iC_neg_right, iC_smul_right]
    have hb2 : innerC u (mulVecC L₁ u) = -(conj μ * conj X) := by
      rw [iC_symm h1s, h2', iC_neg_left, iC_smul_left, ← iC_conj]
    have E1 : μ * conj X = conj μ * X := ha1.symm.trans ha2
    have E2 : μ * X = conj μ * conj X := by
      have := hb1.symm.trans hb2; linear_combination -this
    have hre2 : ((2 * μ.re : ℝ) : ℂ) = μ + conj μ := by
      rw [Complex.add_conj]; try push_cast; try ring
    have hc : μ ≠ 0 →
        (∀ φ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ u = 0) ∧
        (∀ ψ : Fin n → ℂ, mulVecC L₁ ψ = 0 → innerC ψ v = 0) := by
      intro hμ
      refine ⟨fun φ hφ => ?_, fun ψ hψ => ?_⟩
      · have hu : u = μ⁻¹ • mulVecC L₀ v := by
          rw [h1, smul_smul, inv_mul_cancel₀ hμ, one_smul]
        rw [hu, iC_smul_right, iC_symm h0s, hφ, iC_zero_left, mul_zero]
      · have hv : v = (-μ⁻¹) • mulVecC L₁ u := by
          rw [h2', smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hμ, neg_smul, one_smul, neg_neg]
        rw [hv, iC_smul_right, iC_symm h1s, hψ, iC_zero_left, mul_zero]
    have hXreal : μ.re ≠ 0 → conj X = X := by
      intro hre
      have h3 : (μ + conj μ) * (X - conj X) = 0 := by linear_combination E2 - E1
      rw [← hre2] at h3
      have h4 : ((2 * μ.re : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; exact mul_ne_zero two_ne_zero hre
      have := (mul_eq_zero.1 h3).resolve_left h4
      exact (sub_eq_zero.1 this).symm
    have hμ0 : μ.re ≠ 0 → μ ≠ 0 := by rintro hre rfl; simp at hre
    refine ⟨?_, ?_, hc, fun hpsd hpos hne => ?_, fun hpsd hre hne => ?_⟩
    · rw [hamEnergy, hb1, ha1, hre2]
      linear_combination μ * E1 - μ * E2
    · rw [ha1, hb1, ← Complex.mul_conj]; ring
    · by_contra hre
      have hX := hXreal hre
      have hu0 : u ≠ 0 := by
        rintro rfl
        apply hne
        have : μ • v = 0 := by rw [← h2, mv_zero, neg_zero]
        rcases smul_eq_zero.1 this with h | h
        · exact absurd h (hμ0 hre)
        · rw [h]
      have hp := hpos u hu0 (hc (hμ0 hre)).1
      have hq := hpsd v
      rw [hb1] at hp
      rw [ha1, hX] at hq
      rw [Complex.neg_re] at hp
      linarith
    · have hX := hXreal hre
      have hq := hpsd v
      rw [ha1, hX] at hq
      rw [hb1, Complex.neg_re]
      rcases lt_or_eq_of_le hq with hlt | heq
      · linarith
      · exfalso
        have hXim : X.im = 0 := by
          have := congrArg Complex.im hX; simp at this; linarith
        have hXre : X.re = 0 := by
          have : (μ * X).re = μ.re * X.re := by simp [Complex.mul_re, hXim]
          rw [this] at heq
          rcases mul_eq_zero.1 heq.symm with h | h
          · exact absurd h hre
          · exact h
        have hX0 : X = 0 := Complex.ext hXre hXim
        have ha0 : innerC v (mulVecC L₀ v) = 0 := by rw [ha1, hX0]; simp
        have hL0 := psd_ker h0s hpsd v ha0
        have hu : u = 0 := by
          have : μ • u = 0 := by rw [← h1, hL0]
          exact (smul_eq_zero.1 this).resolve_left (hμ0 hre)
        have hv : v = 0 := by
          have : μ • v = 0 := by rw [← h2, hu, mv_zero, neg_zero]
          exact (smul_eq_zero.1 this).resolve_left (hμ0 hre)
        exact hne (by rw [hu, hv])
  refine ⟨P1, ?_, P3, ?_⟩
  · intro n L₀ L₁ h0s h1s
    refine ⟨fun u v => ?_, fun φ ψ hφ hψ => ?_, fun φ ψ hφ hne => ?_⟩
    · simp only [nlsOp, Prod.mk.injEq, neg_eq_zero, Prod.mk_eq_zero]
      exact and_comm
    · constructor
      · simp only [nlsOp, mv_zero, hψ, neg_neg]
      · simp only [nlsOp, mv_zero, hψ, neg_neg, hφ, neg_zero]
    · rintro ⟨w₁, w₂, h⟩
      simp only [nlsOp, Prod.mk.injEq] at h
      apply hne
      rw [← h.1, iC_symm h0s, hφ, iC_zero_left]
  · intro α a b c hα
    dsimp only
    have hs0 : IsRealSymm (mat2R 0 0 0 α) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [mat2R]
    have hs1 : IsRealSymm (mat2R a b b c) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [mat2R]
    have hpsd : IsPosSemiDef (mat2R 0 0 0 α) := by
      intro u
      rw [inner2, mv2_0, mv2_1]
      simp [Complex.mul_re]
      nlinarith [sq_nonneg (u 1).re, sq_nonneg (u 1).im]
    refine ⟨hs0, hs1, hpsd, fun hc => ?_, fun r hr hr2 => ?_, fun hD => ?_⟩
    · have hpos : IsPosDefOnOrthKer (mat2R 0 0 0 α) (mat2R a b b c) := by
        intro u hu horth
        have he : mulVecC (mat2R 0 0 0 α) (fun i => if i = 0 then 1 else 0) = 0 := by
          funext i; fin_cases i <;> simp [mv2_0, mv2_1]
        have h0 := horth _ he
        rw [inner2] at h0
        simp at h0
        have hu1 : u 1 ≠ 0 := by
          intro h1; apply hu; funext i; fin_cases i
          · exact h0
          · exact h1
        have : (innerC u (mulVecC (mat2R a b b c) u)).re = c * Complex.normSq (u 1) := by
          rw [inner2, mv2_0, mv2_1, h0]
          simp [Complex.mul_re, Complex.normSq_apply]; ring
        rw [this]
        have := Complex.normSq_pos.2 hu1
        positivity
      refine ⟨hpos, fun μ u v h hne => ⟨(P3 _ _ hs0 hs1 μ u v h).2.2.2.1 hpsd hpos hne, ?_⟩⟩
      obtain ⟨-, himp⟩ := P1 (mat2R 0 0 0 α) (mat2R a b b c) μ u v
      obtain ⟨-, -, -, e01, e10⟩ := himp h
      rw [mv_mul] at e01 e10
      have u0 := congrFun e01 0
      have u1 := congrFun e01 1
      have v0 := congrFun e10 0
      have v1 := congrFun e10 1
      simp only [mv2_0, mv2_1, Pi.smul_apply, smul_eq_mul] at u0 u1 v0 v1
      simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add] at u0 u1 v0 v1
      by_cases hμ : μ ^ 2 = 0
      · exact Or.inl hμ
      · right
        have hu0 : u 0 = 0 := by
          have : μ ^ 2 * u 0 = 0 := by linear_combination u0
          exact (mul_eq_zero.1 this).resolve_left hμ
        by_cases hu1 : u 1 = 0
        · have hv1 : v 1 ≠ 0 := by
            intro hv1
            apply hne
            have hv0 : v 0 = 0 := by
              have : μ ^ 2 * v 0 = 0 := by rw [hv1] at v0; linear_combination v0
              exact (mul_eq_zero.1 this).resolve_left hμ
            have hu : u = 0 := by funext i; fin_cases i <;> simp [hu0, hu1]
            have hv : v = 0 := by funext i; fin_cases i <;> simp [hv0, hv1]
            rw [hu, hv]
          have : (μ ^ 2 + ((α * c : ℝ) : ℂ)) * v 1 = 0 := by push_cast; linear_combination v1
          have := (mul_eq_zero.1 this).resolve_right hv1
          linear_combination this
        · have : (μ ^ 2 + ((α * c : ℝ) : ℂ)) * u 1 = 0 := by
            rw [hu0] at u1; push_cast; linear_combination u1
          have := (mul_eq_zero.1 this).resolve_right hu1
          linear_combination this
    · have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hr2' : (r : ℂ) ^ 2 = (α : ℂ) * (-(c : ℂ)) := by exact_mod_cast hr2
      refine ⟨fun i => if i = 1 then 1 else 0,
        fun i => if i = 0 then -((b : ℂ) / r) else -((c : ℂ) / r), ?_, ?_⟩
      · intro h
        have := congrArg (fun p => p.1 1) h
        simp at this
      · simp only [nlsOp, Prod.mk.injEq]
        constructor
        · funext i; fin_cases i
          · simp [mv2_0]
          · simp [mv2_1]; field_simp; linear_combination -hr2'
        · funext i; fin_cases i
          · simp [mv2_0]; field_simp
          · simp [mv2_1]; field_simp
    · have hD' : (a * c - b ^ 2 : ℝ) ≠ 0 := hD.ne
      have hDc : ((a : ℂ) * c - (b : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hD'
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext i; fin_cases i <;> simp [mv2_0, mv2_1]
      · funext i; fin_cases i
        · simp [mv2_0]; push_cast; field_simp; ring
        · simp [mv2_1]; push_cast; field_simp; ring
      · rw [inner2]
        show (conj (1 : ℂ) * ((-c / (a * c - b ^ 2) : ℝ) : ℂ) +
          conj (0 : ℂ) * ((b / (a * c - b ^ 2) : ℝ) : ℂ)).re = _
        simp only [map_one, map_zero, one_mul, zero_mul, add_zero, Complex.ofReal_re]
      · rw [inner2]
        show 0 < (conj (1 : ℂ) * ((-c / (a * c - b ^ 2) : ℝ) : ℂ) +
          conj (0 : ℂ) * ((b / (a * c - b ^ 2) : ℝ) : ℂ)).re ↔ _
        simp only [map_one, map_zero, one_mul, zero_mul, add_zero, Complex.ofReal_re]
        rw [show -c / (a * c - b ^ 2) = c / (-(a * c - b ^ 2)) by rw [div_neg, neg_div]]
        exact div_pos_iff_of_pos_right (by linarith)
