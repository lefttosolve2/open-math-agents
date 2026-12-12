import OMAStatements.S_mo_407293

namespace OMA.P_mo_407293

open OMA.S_mo_407293

/-! ### Section 1: Elementary `√2` and basis-projection helpers -/

private lemma sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt2_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt sqrt2_pos)

private lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sqrt2_mul_inv :
    ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 :=
  mul_inv_cancel₀ sqrt2_ne_zero

private lemma conj_inv_sqrt2 :
    starRingEnd ℂ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal]

private lemma pi01_stdBasis_0 :
    pi01 (stdBasis 0) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0) := by
  ext <;> simp [pi01, stdBasis]

private lemma pi01_stdBasis_1 :
    pi01 (stdBasis 1) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I, 0) := by
  ext <;> simp [pi01, stdBasis]

private lemma pi01_stdBasis_2 :
    pi01 (stdBasis 2) = (0, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
  ext <;> simp [pi01, stdBasis]

private lemma pi01_stdBasis_3 :
    pi01 (stdBasis 3) = (0, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I) := by
  ext <;> simp [pi01, stdBasis]

/-! ### Section 2: Part 1 — Canonical `Spin^c` Clifford module on `Λ^{0,•}(ℂ²)` -/

private lemma hermInner_conj_symm (ω η : Spinor4) :
    hermInner ω η = starRingEnd ℂ (hermInner η ω) := by
  simp only [hermInner, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private lemma hermInner_wedge_eq_contract (α : ℂ × ℂ) (ω η : Spinor4) :
    hermInner (wedgeOp α ω) η = hermInner ω (contractOp α η) := by
  simp only [hermInner, wedgeOp, contractOp, smul_eq_mul, map_zero, zero_mul, zero_add,
    map_mul, map_sub]
  ring

private lemma cliffordOp_spinor_expand (v : Fin 4 → ℝ) (ω : Spinor4) :
    cliffordOp v ω =
      (-(((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) * ω.2.1.1 +
          ((v 2 : ℂ) - Complex.I * (v 3 : ℂ)) * ω.2.1.2),
       (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) * ω.1 +
          ((v 2 : ℂ) - Complex.I * (v 3 : ℂ)) * ω.2.2,
        ((v 2 : ℂ) + Complex.I * (v 3 : ℂ)) * ω.1 -
          ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) * ω.2.2),
       ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) * ω.2.1.2 -
          ((v 2 : ℂ) + Complex.I * (v 3 : ℂ)) * ω.2.1.1) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp only [cliffordOp, wedgeOp, contractOp, pi01, Prod.smul_fst, Prod.fst_sub, smul_eq_mul,
      map_mul, map_add, conj_inv_sqrt2, Complex.conj_ofReal, Complex.conj_I, zero_sub,
      mul_neg, mul_add, ← mul_assoc, sqrt2_mul_inv, one_mul]
    ring
  · simp only [cliffordOp, wedgeOp, contractOp, pi01, Prod.smul_snd, Prod.smul_fst,
      Prod.snd_sub, Prod.fst_sub, smul_eq_mul, map_mul, map_add, conj_inv_sqrt2,
      Complex.conj_ofReal, Complex.conj_I, mul_sub, neg_mul, mul_neg, ← mul_assoc,
      sqrt2_mul_inv, one_mul]
    ring
  · simp only [cliffordOp, wedgeOp, contractOp, pi01, Prod.smul_snd, Prod.smul_fst,
      Prod.snd_sub, Prod.fst_sub, smul_eq_mul, map_mul, map_add, conj_inv_sqrt2,
      Complex.conj_ofReal, Complex.conj_I, mul_sub, ← mul_assoc, sqrt2_mul_inv, one_mul]
    ring
  · simp only [cliffordOp, wedgeOp, contractOp, pi01, Prod.smul_snd, Prod.snd_sub, smul_eq_mul,
      sub_zero, mul_sub, ← mul_assoc, sqrt2_mul_inv, one_mul]

private lemma clifford_anticomm (u v : Fin 4 → ℝ) (ω : Spinor4) :
    cliffordOp u (cliffordOp v ω) + cliffordOp v (cliffordOp u ω) =
      ((-2 * euclidInner u v : ℝ) : ℂ) • ω := by
  rcases ω with ⟨w0, ⟨w1, w2⟩, w12⟩
  rw [cliffordOp_spinor_expand u (cliffordOp v _), cliffordOp_spinor_expand v (cliffordOp u _),
    cliffordOp_spinor_expand v _, cliffordOp_spinor_expand u _]
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      euclidInner, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
     ring_nf
     rw [Complex.I_sq]
     ring)

private lemma hermInner_clifford_skew (v : Fin 4 → ℝ) (ω η : Spinor4) :
    hermInner (cliffordOp v ω) η = -hermInner ω (cliffordOp v η) := by
  have h1 : hermInner (wedgeOp (pi01 v) ω) η = hermInner ω (contractOp (pi01 v) η) :=
    hermInner_wedge_eq_contract (pi01 v) ω η
  have h2 : hermInner (contractOp (pi01 v) ω) η = hermInner ω (wedgeOp (pi01 v) η) := by
    rw [hermInner_conj_symm (contractOp (pi01 v) ω) η,
      ← hermInner_wedge_eq_contract (pi01 v) η ω,
      ← hermInner_conj_symm ω (wedgeOp (pi01 v) η)]
  have hL : hermInner (cliffordOp v ω) η =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        (hermInner (wedgeOp (pi01 v) ω) η - hermInner (contractOp (pi01 v) ω) η) := by
    simp only [cliffordOp, hermInner, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, map_mul, map_sub, Complex.conj_ofReal]
    ring
  have hR : hermInner ω (cliffordOp v η) =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        (hermInner ω (wedgeOp (pi01 v) η) - hermInner ω (contractOp (pi01 v) η)) := by
    simp only [cliffordOp, hermInner, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    ring
  rw [hL, hR, h1, h2]
  ring

private lemma clifford_even_to_odd (v : Fin 4 → ℝ) (ω : Spinor4) (h : ω.2.1 = (0, 0)) :
    (cliffordOp v ω).1 = 0 ∧ (cliffordOp v ω).2.2 = 0 := by
  rcases ω with ⟨w0, ⟨w1, w2⟩, w12⟩
  have hw1 : w1 = 0 := congr_arg Prod.fst h
  have hw2 : w2 = 0 := congr_arg Prod.snd h
  subst hw1 hw2
  constructor <;> simp [cliffordOp, wedgeOp, contractOp]

private lemma clifford_odd_to_even (v : Fin 4 → ℝ) (ω : Spinor4) (h : ω.1 = 0 ∧ ω.2.2 = 0) :
    (cliffordOp v ω).2.1 = (0, 0) := by
  rcases ω with ⟨w0, ⟨w1, w2⟩, w12⟩
  rcases h with ⟨h0, h12⟩
  dsimp only at h0 h12
  subst h0 h12
  ext <;> simp [cliffordOp, wedgeOp, contractOp]

/-! ### Section 3: Linearity of `wedgeOp`, `contractOp`, `cliffordOp` and general Dirac-Dolbeault identity -/

private lemma wedgeOp_add {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ × ℂ) (x y : TwistedSpinor4 M) :
    wedgeOp α (x + y) = wedgeOp α x + wedgeOp α y := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp [wedgeOp]
  · simp [wedgeOp, smul_add]
  · simp [wedgeOp, smul_add]
  · simp only [wedgeOp, Prod.snd_add, Prod.fst_add, smul_add]
    abel

private lemma wedgeOp_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ × ℂ) (c : ℂ) (x : TwistedSpinor4 M) :
    wedgeOp α (c • x) = c • wedgeOp α x := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp [wedgeOp]
  · simp only [wedgeOp, Prod.smul_snd, Prod.smul_fst]; exact smul_comm α.1 c x.1
  · simp only [wedgeOp, Prod.smul_snd, Prod.smul_fst]; exact smul_comm α.2 c x.1
  · simp only [wedgeOp, Prod.smul_snd, Prod.smul_fst, smul_sub]
    rw [smul_comm α.1 c x.2.1.2, smul_comm α.2 c x.2.1.1]

private lemma contractOp_add {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ × ℂ) (x y : TwistedSpinor4 M) :
    contractOp α (x + y) = contractOp α x + contractOp α y := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp only [contractOp, Prod.fst_add, Prod.snd_add, smul_add]
    abel
  · simp [contractOp, smul_add]
  · simp [contractOp, smul_add]
  · simp [contractOp]

private lemma contractOp_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ × ℂ) (c : ℂ) (x : TwistedSpinor4 M) :
    contractOp α (c • x) = c • contractOp α x := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp only [contractOp, Prod.smul_fst, Prod.smul_snd, smul_add]
    rw [smul_comm (starRingEnd ℂ α.1) c x.2.1.1, smul_comm (starRingEnd ℂ α.2) c x.2.1.2]
  · simp only [contractOp, Prod.smul_snd, Prod.smul_fst]
    exact smul_comm (-starRingEnd ℂ α.2) c x.2.2
  · simp only [contractOp, Prod.smul_snd, Prod.smul_fst]
    exact smul_comm (starRingEnd ℂ α.1) c x.2.2
  · simp [contractOp]

private lemma contractOp_sub {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ × ℂ) (x y : TwistedSpinor4 M) :
    contractOp α (x - y) = contractOp α x - contractOp α y := by
  rw [sub_eq_add_neg, contractOp_add, ← neg_one_smul ℂ y, contractOp_smul, neg_one_smul,
    sub_eq_add_neg]

private lemma cliffordOp_add {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin 4 → ℝ) (x y : TwistedSpinor4 M) :
    cliffordOp v (x + y) = cliffordOp v x + cliffordOp v y := by
  simp only [cliffordOp, wedgeOp_add, contractOp_add, ← smul_add]
  congr 1
  abel

private lemma pureTensor_add_left {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s₁ s₂ : Spinor4) (t : M) :
    pureTensor (s₁ + s₂) t = pureTensor s₁ t + pureTensor s₂ t := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [pureTensor, add_smul]

private lemma pureTensor_sub_left {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s₁ s₂ : Spinor4) (t : M) :
    pureTensor (s₁ - s₂) t = pureTensor s₁ t - pureTensor s₂ t := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [pureTensor, sub_smul]

private lemma pureTensor_smul_left {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : ℂ) (s : Spinor4) (t : M) :
    pureTensor (c • s) t = c • pureTensor s t := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [pureTensor, mul_smul]

private lemma pureTensor_add_right {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (t₁ t₂ : M) :
    pureTensor s (t₁ + t₂) = pureTensor s t₁ + pureTensor s t₂ := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [pureTensor, smul_add]

private lemma pureTensor_sub_right {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (t₁ t₂ : M) :
    pureTensor s (t₁ - t₂) = pureTensor s t₁ - pureTensor s t₂ := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [pureTensor, smul_sub]

private lemma pureTensor_smul_right {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (c : ℂ) (t : M) :
    pureTensor s (c • t) = c • pureTensor s t := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp only [pureTensor, Prod.smul_fst]; exact smul_comm s.1 c t
  · simp only [pureTensor, Prod.smul_snd, Prod.smul_fst]; exact smul_comm s.2.1.1 c t
  · simp only [pureTensor, Prod.smul_snd, Prod.smul_fst]; exact smul_comm s.2.1.2 c t
  · simp only [pureTensor, Prod.smul_snd]; exact smul_comm s.2.2 c t

private lemma wedgeOp_pureTensor {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ × ℂ) (s : Spinor4) (t : M) :
    wedgeOp α (pureTensor s t) = pureTensor (wedgeOp α s) t := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp [wedgeOp, pureTensor]
  · simp [wedgeOp, pureTensor, mul_smul]
  · simp [wedgeOp, pureTensor, mul_smul]
  · simp [wedgeOp, pureTensor, sub_smul, mul_smul]

private lemma contractOp_pureTensor {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ × ℂ) (s : Spinor4) (t : M) :
    contractOp α (pureTensor s t) = pureTensor (contractOp α s) t := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp [contractOp, pureTensor, add_smul, mul_smul]
  · simp [contractOp, pureTensor, mul_smul]
  · simp [contractOp, pureTensor, mul_smul]
  · simp [contractOp, pureTensor]

private lemma cliffordOp_pureTensor {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin 4 → ℝ) (s : Spinor4) (t : M) :
    cliffordOp v (pureTensor s t) = pureTensor (cliffordOp v s) t := by
  simp only [cliffordOp, wedgeOp_pureTensor, contractOp_pureTensor,
    ← pureTensor_sub_left, ← pureTensor_smul_left]

private lemma cliffordOp_stdBasis_0 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ω : TwistedSpinor4 M) :
    cliffordOp (stdBasis 0) ω = wedgeOp (barTheta 0) ω - contractOp (barTheta 0) ω := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [cliffordOp, pi01_stdBasis_0, wedgeOp, contractOp, barTheta, smul_smul]

private lemma cliffordOp_stdBasis_1 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ω : TwistedSpinor4 M) :
    cliffordOp (stdBasis 1) ω =
      Complex.I • wedgeOp (barTheta 0) ω + Complex.I • contractOp (barTheta 0) ω := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [cliffordOp, pi01_stdBasis_1, wedgeOp, contractOp, barTheta,
      Complex.conj_I, smul_smul]

private lemma cliffordOp_stdBasis_2 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ω : TwistedSpinor4 M) :
    cliffordOp (stdBasis 2) ω = wedgeOp (barTheta 1) ω - contractOp (barTheta 1) ω := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [cliffordOp, pi01_stdBasis_2, wedgeOp, contractOp, barTheta, smul_smul]

private lemma cliffordOp_stdBasis_3 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ω : TwistedSpinor4 M) :
    cliffordOp (stdBasis 3) ω =
      Complex.I • wedgeOp (barTheta 1) ω + Complex.I • contractOp (barTheta 1) ω := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [cliffordOp, pi01_stdBasis_3, wedgeOp, contractOp, barTheta,
      Complex.conj_I, smul_smul]

/-- Core Dirac-Dolbeault identity on any covariant derivative jet `d : Fin 4 → TwistedSpinor4 M`:
$D(d) = \sqrt{2}(\bar\partial(d) + \bar\partial^*(d))$. -/
private lemma diracJet_eq_sqrt2_delbar_add_adj {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : Fin 4 → TwistedSpinor4 M) :
    diracJet d = ((Real.sqrt 2 : ℝ) : ℂ) • (delbarJet d + delbarAdjJet d) := by
  have hI : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I) = Complex.I := by
    rw [← mul_assoc, sqrt2_mul_inv, one_mul]
  simp only [diracJet, delbarJet, delbarAdjJet, antiHolDeriv, holDeriv,
    cliffordOp_stdBasis_0, cliffordOp_stdBasis_1, cliffordOp_stdBasis_2, cliffordOp_stdBasis_3,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    wedgeOp_smul, wedgeOp_add, contractOp_sub, contractOp_smul,
    smul_add, smul_neg, smul_sub, smul_smul, sqrt2_mul_inv, hI, one_smul]
  abel

/-! ### Section 4: Part 2 — Coupled Dirac operator and exact coupling remainder -/

private lemma part2 :
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M]
        (s : Spinor4) (ds : Fin 4 → Spinor4) (t : M) (dt : Fin 4 → M),
      let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
      diracJet (coupledJet s ds t dt) =
        pureTensor (diracJet ds) t + couplingRemainder s dt ∧
      couplingRemainder s dt =
        r2 • (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
              pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1) -
              pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) -
              pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1)) ∧
      (s.2.1 = (0, 0) → s.2.2 = 0 →
        couplingRemainder s dt =
          r2 • (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
                pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1))) ∧
      (s.1 = 0 → s.2.1 = (0, 0) →
        couplingRemainder s dt =
          -(r2 • (pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) +
                  pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1)))) ∧
      diracJet (coupledJet s ds t dt) =
        r2 • (delbarJet (coupledJet s ds t dt) + delbarAdjJet (coupledJet s ds t dt)) := by
  intro M _ _ s ds t dt r2
  have hrem : couplingRemainder s dt =
      r2 • (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
            pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1) -
            pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) -
            pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1)) := by
    have hdir := diracJet_eq_sqrt2_delbar_add_adj (fun j => pureTensor s (dt j))
    have h1 : couplingRemainder s dt = diracJet (fun j => pureTensor s (dt j)) := by
      simp only [couplingRemainder, diracJet, cliffordOp_pureTensor]
    rw [h1, hdir]
    congr 1
    have ha0 : antiHolDeriv (fun j => pureTensor s (dt j)) 0 = pureTensor s (antiHolDeriv dt 0) := by
      simp only [antiHolDeriv, ↓reduceIte, pureTensor_smul_right, pureTensor_add_right]
    have ha1 : antiHolDeriv (fun j => pureTensor s (dt j)) 1 = pureTensor s (antiHolDeriv dt 1) := by
      simp only [antiHolDeriv, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
        pureTensor_smul_right, pureTensor_add_right]
    have hh0 : holDeriv (fun j => pureTensor s (dt j)) 0 = pureTensor s (holDeriv dt 0) := by
      simp only [holDeriv, ↓reduceIte, pureTensor_smul_right, pureTensor_sub_right]
    have hh1 : holDeriv (fun j => pureTensor s (dt j)) 1 = pureTensor s (holDeriv dt 1) := by
      simp only [holDeriv, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
        pureTensor_smul_right, pureTensor_sub_right]
    simp only [delbarJet, delbarAdjJet, ha0, ha1, hh0, hh1,
      wedgeOp_pureTensor, contractOp_pureTensor]
    abel
  refine ⟨?_, hrem, ?_, ?_, diracJet_eq_sqrt2_delbar_add_adj (coupledJet s ds t dt)⟩
  · simp only [diracJet, coupledJet, couplingRemainder, cliffordOp_add, cliffordOp_pureTensor,
      pureTensor_add_left]
    abel
  · intro hs1 hs2
    rw [hrem]
    rcases s with ⟨s0, ⟨s1, s2⟩, s12⟩
    have h1 : s1 = 0 := congr_arg Prod.fst hs1
    have h2 : s2 = 0 := congr_arg Prod.snd hs1
    dsimp only at hs2
    subst h1 h2 hs2
    have hc0 : contractOp (barTheta 0) (s0, (0, 0), 0) = 0 := by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [contractOp]
    have hc1 : contractOp (barTheta 1) (s0, (0, 0), 0) = 0 := by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [contractOp]
    have hp0 : ∀ m : M, pureTensor (0 : Spinor4) m = 0 := fun m => by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [pureTensor]
    rw [hc0, hc1, hp0, hp0, sub_zero, sub_zero]
  · intro hs0 hs1
    rw [hrem]
    rcases s with ⟨s0, ⟨s1, s2⟩, s12⟩
    have h1 : s1 = 0 := congr_arg Prod.fst hs1
    have h2 : s2 = 0 := congr_arg Prod.snd hs1
    dsimp only at hs0
    subst hs0 h1 h2
    have hw0 : wedgeOp (barTheta 0) (0, (0, 0), s12) = 0 := by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [wedgeOp]
    have hw1 : wedgeOp (barTheta 1) (0, (0, 0), s12) = 0 := by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [wedgeOp]
    have hp0 : ∀ m : M, pureTensor (0 : Spinor4) m = 0 := fun m => by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [pureTensor]
    rw [hw0, hw1, hp0, hp0, add_zero, zero_sub, ← neg_add', smul_neg]

/-! ### Section 5: Part 3 — Global Kähler-compatible operators and `D_A² = 2(∂̄∂̄* + ∂̄*∂̄)` -/

private lemma wedge_barTheta_self {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a : Fin 2) (ω : TwistedSpinor4 M) :
    wedgeOp (barTheta a) (wedgeOp (barTheta a) ω) = 0 := by
  by_cases ha : a = 0 <;>
    (refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [wedgeOp, barTheta, ha])

private lemma wedge_barTheta_anticomm {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ω : TwistedSpinor4 M) :
    wedgeOp (barTheta 0) (wedgeOp (barTheta 1) ω) +
    wedgeOp (barTheta 1) (wedgeOp (barTheta 0) ω) = 0 := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [wedgeOp, barTheta]

private lemma contract_barTheta_self {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a : Fin 2) (ω : TwistedSpinor4 M) :
    contractOp (barTheta a) (contractOp (barTheta a) ω) = 0 := by
  by_cases ha : a = 0 <;>
    (refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [contractOp, barTheta, ha])

private lemma contract_barTheta_anticomm {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ω : TwistedSpinor4 M) :
    contractOp (barTheta 0) (contractOp (barTheta 1) ω) +
    contractOp (barTheta 1) (contractOp (barTheta 0) ω) = 0 := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [contractOp, barTheta]

private lemma part3 :
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M]
        (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M),
      let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
      let f : Fin 4 → TwistedSpinor4 M → TwistedSpinor4 M := fun j ω => nab j ω
      (∀ ω : TwistedSpinor4 M,
        diracOp f ω = r2 • (delbarOp f ω + delbarAdjOp f ω)) ∧
      ((∀ (j : Fin 4) (a : Fin 2) (ω : TwistedSpinor4 M),
          nab j (wedgeOp (barTheta a) ω) = wedgeOp (barTheta a) (nab j ω) ∧
          nab j (contractOp (barTheta a) ω) = contractOp (barTheta a) (nab j ω)) →
       (∀ ω : TwistedSpinor4 M,
          antiHolDeriv (fun j => nab j (antiHolDeriv (fun k => nab k ω) 1)) 0 =
          antiHolDeriv (fun j => nab j (antiHolDeriv (fun k => nab k ω) 0)) 1) →
       (∀ ω : TwistedSpinor4 M,
          holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 1)) 0 =
          holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 0)) 1) →
       ∀ ω : TwistedSpinor4 M,
         delbarOp f (delbarOp f ω) = 0 ∧
         delbarAdjOp f (delbarAdjOp f ω) = 0 ∧
         diracOp f (diracOp f ω) =
           (2 : ℂ) • (delbarOp f (delbarAdjOp f ω) + delbarAdjOp f (delbarOp f ω))) := by
  intro M _ _ nab r2 f
  have hdir : ∀ ω : TwistedSpinor4 M, diracOp f ω = r2 • (delbarOp f ω + delbarAdjOp f ω) :=
    fun ω => diracJet_eq_sqrt2_delbar_add_adj (fun j => nab j ω)
  refine ⟨hdir, ?_⟩
  intro hcomm h02 h20 ω
  have hAnti_add : ∀ (a : Fin 2) (x y : TwistedSpinor4 M),
      antiHolDeriv (fun j => nab j (x + y)) a =
        antiHolDeriv (fun j => nab j x) a + antiHolDeriv (fun j => nab j y) a := by
    intro a x y
    by_cases ha : a = 0 <;> (simp only [antiHolDeriv, ha, ↓reduceIte, map_add, smul_add]; abel)
  have hAnti_smul : ∀ (a : Fin 2) (c : ℂ) (x : TwistedSpinor4 M),
      antiHolDeriv (fun j => nab j (c • x)) a = c • antiHolDeriv (fun j => nab j x) a := by
    intro a c x
    by_cases ha : a = 0 <;>
      (simp only [antiHolDeriv, ha, ↓reduceIte, map_smul, smul_add]
       rw [smul_comm (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) c,
         smul_comm Complex.I c, smul_comm (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) c])
  have hHol_add : ∀ (a : Fin 2) (x y : TwistedSpinor4 M),
      holDeriv (fun j => nab j (x + y)) a =
        holDeriv (fun j => nab j x) a + holDeriv (fun j => nab j y) a := by
    intro a x y
    by_cases ha : a = 0 <;>
      (simp only [holDeriv, ha, ↓reduceIte, map_add, smul_sub, smul_add]; abel)
  have hHol_smul : ∀ (a : Fin 2) (c : ℂ) (x : TwistedSpinor4 M),
      holDeriv (fun j => nab j (c • x)) a = c • holDeriv (fun j => nab j x) a := by
    intro a c x
    by_cases ha : a = 0 <;>
      (simp only [holDeriv, ha, ↓reduceIte, map_smul, smul_sub]
       rw [smul_comm (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) c,
         smul_comm Complex.I c, smul_comm (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) c])
  have hAnti_wedge : ∀ (a b : Fin 2) (x : TwistedSpinor4 M),
      antiHolDeriv (fun j => nab j (wedgeOp (barTheta b) x)) a =
        wedgeOp (barTheta b) (antiHolDeriv (fun j => nab j x) a) := by
    intro a b x
    by_cases ha : a = 0 <;>
      simp only [antiHolDeriv, ha, ↓reduceIte, (hcomm _ b _).1, wedgeOp_smul, wedgeOp_add]
  have hHol_contract : ∀ (a b : Fin 2) (x : TwistedSpinor4 M),
      holDeriv (fun j => nab j (contractOp (barTheta b) x)) a =
        contractOp (barTheta b) (holDeriv (fun j => nab j x) a) := by
    intro a b x
    by_cases ha : a = 0 <;>
      simp only [holDeriv, ha, ↓reduceIte, (hcomm _ b _).2, contractOp_smul, contractOp_sub]
  have hdelbar2 : delbarOp f (delbarOp f ω) = 0 := by
    change wedgeOp (barTheta 0) (antiHolDeriv (fun j => nab j (delbarOp f ω)) 0) +
      wedgeOp (barTheta 1) (antiHolDeriv (fun j => nab j (delbarOp f ω)) 1) = 0
    simp only [delbarOp, delbarJet, f, hAnti_add, hAnti_wedge, wedgeOp_add,
      wedge_barTheta_self, zero_add, add_zero]
    rw [h02 ω]
    exact wedge_barTheta_anticomm _
  have hdelbarAdj2 : delbarAdjOp f (delbarAdjOp f ω) = 0 := by
    have hneg_hol : ∀ (a : Fin 2) (x : TwistedSpinor4 M),
        holDeriv (fun j => nab j (-x)) a = -holDeriv (fun j => nab j x) a := by
      intro a x
      rw [← neg_one_smul ℂ x, hHol_smul, neg_one_smul]
    have hneg_con : ∀ (a : Fin 2) (x : TwistedSpinor4 M),
        contractOp (barTheta a) (-x) = -contractOp (barTheta a) x := by
      intro a x
      rw [← neg_one_smul ℂ x, contractOp_smul, neg_one_smul]
    change -(contractOp (barTheta 0) (holDeriv (fun j => nab j (delbarAdjOp f ω)) 0) +
      contractOp (barTheta 1) (holDeriv (fun j => nab j (delbarAdjOp f ω)) 1)) = 0
    simp only [delbarAdjOp, delbarAdjJet, f, hneg_hol, hneg_con, hHol_add, hHol_contract,
      contractOp_add, contract_barTheta_self, zero_add, add_zero]
    rw [h20 ω]
    have h0 := contract_barTheta_anticomm
      (holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 0)) 1)
    have hsum : -(contractOp (barTheta 0) (contractOp (barTheta 1)
          (holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 0)) 1))) +
        -(contractOp (barTheta 1) (contractOp (barTheta 0)
          (holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 0)) 1))) = 0 := by
      rw [← neg_add, h0, neg_zero]
    rw [hsum, neg_zero]
  have hdelbar_add : ∀ x y : TwistedSpinor4 M,
      delbarOp f (x + y) = delbarOp f x + delbarOp f y := by
    intro x y
    simp only [delbarOp, delbarJet, f, hAnti_add, wedgeOp_add]
    abel
  have hdelbar_smul : ∀ (c : ℂ) (x : TwistedSpinor4 M),
      delbarOp f (c • x) = c • delbarOp f x := by
    intro c x
    simp only [delbarOp, delbarJet, f, hAnti_smul, wedgeOp_smul, smul_add]
  have hdelbarAdj_add : ∀ x y : TwistedSpinor4 M,
      delbarAdjOp f (x + y) = delbarAdjOp f x + delbarAdjOp f y := by
    intro x y
    simp only [delbarAdjOp, delbarAdjJet, f, hHol_add, contractOp_add]
    abel
  have hdelbarAdj_smul : ∀ (c : ℂ) (x : TwistedSpinor4 M),
      delbarAdjOp f (c • x) = c • delbarAdjOp f x := by
    intro c x
    simp only [delbarAdjOp, delbarAdjJet, f, hHol_smul, contractOp_smul, smul_neg, smul_add]
  refine ⟨hdelbar2, hdelbarAdj2, ?_⟩
  rw [hdir, hdir, hdelbar_smul, hdelbarAdj_smul, ← smul_add, smul_smul, ← sq, sqrt2_sq,
    hdelbar_add, hdelbarAdj_add, hdelbar2, hdelbarAdj2, zero_add, add_zero]

/-! ### Section 6: Part 4 — Determinant line bundle connection relation `A₀² = A_K ⊗ A` -/

private lemma part4 :
    ∀ (αK α α0 : Fin 4 → ℂ),
      (∀ j, α j = -αK j + 2 * α0 j) ↔ (∀ j, 2 * α0 j = αK j + α j) := by
  intro αK α α0
  constructor
  · intro h j; rw [h j]; ring
  · intro h j; rw [h j]; ring

end OMA.P_mo_407293

theorem OMA.solution : type_of% @OMA.S_mo_407293.main :=
  ⟨⟨OMA.P_mo_407293.hermInner_wedge_eq_contract,
    OMA.P_mo_407293.clifford_anticomm,
    OMA.P_mo_407293.hermInner_clifford_skew,
    OMA.P_mo_407293.clifford_even_to_odd,
    OMA.P_mo_407293.clifford_odd_to_even⟩,
   OMA.P_mo_407293.part2,
   OMA.P_mo_407293.part3,
   OMA.P_mo_407293.part4⟩
