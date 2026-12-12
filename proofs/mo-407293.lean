import OMAStatements.S_mo_407293
import Mathlib.Tactic

open OMA.S_mo_407293

namespace OMA.P_mo_407293

noncomputable abbrev r : ℂ := (Real.sqrt 2 : ℝ)

theorem r_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)

theorem complex_algebraMap (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl

theorem r_sq : r * r = 2 := by
  change ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem cliff {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin 4 → ℝ) (x : TwistedSpinor4 M) :
    cliffordOp v x =
      let a := (v 0 : ℂ) + Complex.I * (v 1 : ℂ)
      let b := (v 2 : ℂ) + Complex.I * (v 3 : ℂ)
      (-starRingEnd ℂ a • x.2.1.1 - starRingEnd ℂ b • x.2.1.2,
       (a • x.1 + starRingEnd ℂ b • x.2.2, b • x.1 - starRingEnd ℂ a • x.2.2),
       a • x.2.1.2 - b • x.2.1.1) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [cliffordOp, wedgeOp, contractOp, pi01, map_mul, map_inv₀, Complex.conj_ofReal,
      smul_add, smul_sub, smul_smul, smul_neg, neg_smul, ← mul_assoc, mul_inv_cancel₀ r_ne] <;>
    module

theorem jet {M : Type*} [AddCommGroup M] [Module ℂ M] (d : Fin 4 → TwistedSpinor4 M) :
    diracJet d = r • (delbarJet d + delbarAdjJet d) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    norm_num [diracJet, cliff, stdBasis, delbarJet, delbarAdjJet, wedgeOp, contractOp,
      barTheta, antiHolDeriv, holDeriv, Complex.conj_I, smul_add, smul_sub, smul_neg,
      neg_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ r_ne] <;>
    simp [smul_eq_mul] <;> module

theorem cliff_tensor {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin 4 → ℝ) (s ds : Spinor4) (x y : M) :
    cliffordOp v (pureTensor ds x + pureTensor s y) =
      pureTensor (cliffordOp v ds) x + pureTensor (cliffordOp v s) y := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp [cliff, pureTensor, smul_eq_mul] <;> module

noncomputable def wedge {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 2) :
    TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M where
  toFun := wedgeOp (barTheta a)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [wedgeOp] <;> module
  map_smul' z x := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [wedgeOp] <;> module

noncomputable def contract {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 2) :
    TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M where
  toFun := contractOp (barTheta a)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [contractOp] <;> module
  map_smul' z x := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [contractOp] <;> module

theorem square_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (U V A B : M →ₗ[ℂ] M) (hUU : ∀ x, U (U x) = 0) (hVV : ∀ x, V (V x) = 0)
    (hUV : ∀ x, U (V x) = -V (U x))
    (hAU : ∀ x, A (U x) = U (A x)) (hAV : ∀ x, A (V x) = V (A x))
    (hBU : ∀ x, B (U x) = U (B x)) (hBV : ∀ x, B (V x) = V (B x))
    (hAB : ∀ x, A (B x) = B (A x)) (x : M) :
    (U.comp A + V.comp B) ((U.comp A + V.comp B) x) = 0 := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add,
    hAU, hAV, hBU, hBV, hUU, hVV, hAB, hUV, zero_add, add_zero, neg_add_cancel, add_neg_cancel]

end OMA.P_mo_407293

open OMA.P_mo_407293

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_407293.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a x y
    simp [hermInner, wedgeOp, contractOp, smul_eq_mul]
    ring
  · intro u v x
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
      simp [cliff, euclidInner, smul_eq_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_add, Complex.ofReal_mul] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · intro v x y
    simp [cliff, hermInner, smul_eq_mul]
    ring
  · intro v x h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simpa [cliff, h1, h2]
  · rintro v x ⟨h1, h2⟩
    simp [cliff, h1, h2]
  · intro M _ _ s ds t dt
    have split : diracJet (coupledJet s ds t dt) =
        pureTensor (diracJet ds) t + couplingRemainder s dt := by
      simp only [diracJet, coupledJet, couplingRemainder, cliff_tensor]
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp [pureTensor, add_smul] <;> abel
    have remainder :
        couplingRemainder s dt = r •
          (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
           pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1) -
           pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) -
           pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1)) := by
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        norm_num [couplingRemainder, cliff, stdBasis, pureTensor, wedgeOp, contractOp,
          barTheta, antiHolDeriv, holDeriv, Complex.conj_I, smul_eq_mul, Fin.ext_iff] <;>
        match_scalars <;> simp only [complex_algebraMap] <;>
        field_simp [r_ne] <;> ring <;> rfl
    refine ⟨split, remainder, ?_, ?_, jet _⟩
    · intro h hz
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simpa [contractOp, h1, h2, hz, pureTensor] using remainder
    · intro h h12
      rw [remainder]
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp [wedgeOp, h, h12, pureTensor, smul_add, smul_sub, smul_neg] <;> abel
  · intro M _ _ n
    have J (x : TwistedSpinor4 M) := jet (fun j => n j x)
    refine ⟨J, ?_⟩
    intro comm ha hb x
    let A := r⁻¹ • (n 0 + Complex.I • n 1)
    let B := r⁻¹ • (n 2 + Complex.I • n 3)
    let C := r⁻¹ • (n 0 - Complex.I • n 1)
    let E := r⁻¹ • (n 2 - Complex.I • n 3)
    let P := (wedge 0).comp A + (wedge 1).comp B
    let Q := -((contract 0).comp C + (contract 1).comp E)
    have hw j a y : n j (wedge a y) = wedge a (n j y) := (comm j a y).1
    have hc j a y : n j (contract a y) = contract a (n j y) := (comm j a y).2
    have hP (y : TwistedSpinor4 M) : P (P y) = 0 := by
      apply square_zero
      · intro z; simp [wedge, wedgeOp, barTheta]
      · intro z; norm_num [wedge, wedgeOp, barTheta]
      · intro z; norm_num [wedge, wedgeOp, barTheta]
      all_goals
        first
        | exact ha
        | intro z; simp [A, B, hw, map_add, map_smul]
    have hQ (y : TwistedSpinor4 M) : Q (Q y) = 0 := by
      simp only [Q, LinearMap.neg_apply, map_neg, neg_neg]
      apply square_zero
      · intro z; simp [contract, contractOp, barTheta]
      · intro z; norm_num [contract, contractOp, barTheta]
      · intro z; norm_num [contract, contractOp, barTheta]
      all_goals
        first
        | exact hb
        | intro z; simp [C, E, hc, map_sub, map_smul]
    change P (P x) = 0 ∧ Q (Q x) = 0 ∧ _ = (2 : ℂ) • (P (Q x) + Q (P x))
    refine ⟨hP x, hQ x, ?_⟩
    change diracJet (fun j => n j (diracJet (fun k => n k x))) = _
    rw [J (diracJet (fun k => n k x)), J x]
    change r • (P (r • (P x + Q x)) + Q (r • (P x + Q x))) = _
    simp [map_smul, map_add, hP, hQ, ← smul_add, smul_smul, r_sq] <;> rfl
  · intro a b c
    constructor <;> intro h j <;> have hj := h j <;> linear_combination -hj
