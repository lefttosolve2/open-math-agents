import OMAStatements.S_mo_258916

/-!
# Refutation of universal global geodesic symmetry for higher-rank locally symmetric spaces

We construct a torsion-free irreducible lattice `Γ < SL(3, ℝ)` whose locally symmetric space
`M = Γ \ SL(3, ℝ) / SO(3)` admits no global geodesic symmetry.
-/

namespace MO258916Proof

open Matrix MeasureTheory OMA.S_mo_258916
open scoped ENNReal

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-! ### Section 1: `NormedSpace.exp` lemmas on `Mat3` -/

private abbrev piTop : TopologicalSpace Mat3 := inferInstance
private abbrev piTR : @IsTopologicalRing Mat3 piTop _ := inferInstance

section ExpBridge
open scoped Matrix.Norms.L2Operator

noncomputable local instance : NormedAlgebra ℚ Mat3 := NormedAlgebra.restrictScalars ℚ ℝ Mat3

private lemma l2Op_top_eq :
    (inferInstance : TopologicalSpace Mat3) = piTop := by
  let e : Mat3 ≃ₗ[ℝ] (Fin 3 → Fin 3 → ℝ) := LinearEquiv.refl ℝ (Fin 3 → Fin 3 → ℝ)
  have h1 : Continuous (e : Mat3 → (Fin 3 → Fin 3 → ℝ)) :=
    e.toLinearMap.continuous_of_finiteDimensional
  have h2 : Continuous (e.symm : (Fin 3 → Fin 3 → ℝ) → Mat3) :=
    e.symm.toLinearMap.continuous_of_finiteDimensional
  ext s
  exact ⟨fun hs => hs.preimage h2, fun hs => hs.preimage h1⟩

private lemma piExp_eq_l2OpExp (X : Mat3) :
    @NormedSpace.exp Mat3 _ piTop piTR X = NormedSpace.exp X := by
  have h := l2Op_top_eq
  generalize ht : (inferInstance : TopologicalSpace Mat3) = t2 at h ⊢
  subst h
  rfl

private lemma piExp_add_of_commute {X Y : Mat3} (h : Commute X Y) :
    @NormedSpace.exp Mat3 _ piTop piTR (X + Y) =
    @NormedSpace.exp Mat3 _ piTop piTR X * @NormedSpace.exp Mat3 _ piTop piTR Y := by
  rw [piExp_eq_l2OpExp, piExp_eq_l2OpExp, piExp_eq_l2OpExp]
  exact NormedSpace.exp_add_of_commute h

private lemma piExp_units_conj (U : Mat3ˣ) (X : Mat3) :
    @NormedSpace.exp Mat3 _ piTop piTR ((U : Mat3) * X * (U⁻¹ : Mat3ˣ)) =
    (U : Mat3) * @NormedSpace.exp Mat3 _ piTop piTR X * (U⁻¹ : Mat3ˣ) := by
  rw [piExp_eq_l2OpExp, piExp_eq_l2OpExp]
  exact NormedSpace.exp_units_conj U X

private lemma piExp_hasDerivAt_entry (X : Mat3) (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun u : ℝ => (@NormedSpace.exp Mat3 _ piTop piTR (u • X)) i j)
      ((@NormedSpace.exp Mat3 _ piTop piTR (t • X) * X) i j) t := by
  have hfn : (fun u : ℝ => (@NormedSpace.exp Mat3 _ piTop piTR (u • X)) i j) =
      fun u => (NormedSpace.exp (u • X)) i j := by
    ext u; rw [piExp_eq_l2OpExp]
  rw [hfn, piExp_eq_l2OpExp]
  let entryL : Mat3 →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let entryCL : Mat3 →L[ℝ] ℝ := entryL.toContinuousLinearMap
  exact entryCL.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const X t)

end ExpBridge

lemma matExp_add_of_commute {X Y : Mat3} (h : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y :=
  piExp_add_of_commute h

lemma matExp_units_conj (U : Mat3ˣ) (X : Mat3) :
    NormedSpace.exp ((U : Mat3) * X * (U⁻¹ : Mat3ˣ)) =
      (U : Mat3) * NormedSpace.exp X * (U⁻¹ : Mat3ˣ) :=
  piExp_units_conj U X

lemma matExp_mul_neg (X : Mat3) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← matExp_add_of_commute (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

lemma matExp_neg_mul (X : Mat3) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← matExp_add_of_commute (Commute.neg_left (Commute.refl X)), neg_add_cancel,
    NormedSpace.exp_zero]

lemma hasDerivAt_matExp_entry (X : Mat3) (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X) i j)
      ((NormedSpace.exp (t • X) * X) i j) t :=
  piExp_hasDerivAt_entry X t i j

lemma det3_eq (M : Mat3) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  rw [Matrix.det_fin_three]
  ring

lemma continuous_det3 : Continuous (fun M : Mat3 => M.det) := by
  have he : ∀ i j : Fin 3, Continuous (fun M : Mat3 => M i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have hfn : (fun M : Mat3 => M.det) = fun M =>
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := funext det3_eq
  rw [hfn]
  exact (((he 0 0).mul (((he 1 1).mul (he 2 2)).sub ((he 1 2).mul (he 2 1)))).sub
    ((he 0 1).mul (((he 1 0).mul (he 2 2)).sub ((he 1 2).mul (he 2 0))))).add
    ((he 0 2).mul (((he 1 0).mul (he 2 1)).sub ((he 1 1).mul (he 2 0))))

lemma mul_eq_one_symm {A B : Mat3} (h : A * B = 1) : B * A = 1 :=
  mul_eq_one_comm.mp h

lemma hasDerivAt_det_matExp_zero (X : Mat3) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • X)).det) X.trace 0 := by
  have h := fun i j => hasDerivAt_matExp_entry X 0 i j
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have hfn : (fun u : ℝ => (NormedSpace.exp (u • X)).det) = fun u =>
      NormedSpace.exp (u • X) 0 0 *
        (NormedSpace.exp (u • X) 1 1 * NormedSpace.exp (u • X) 2 2 -
          NormedSpace.exp (u • X) 1 2 * NormedSpace.exp (u • X) 2 1) -
      NormedSpace.exp (u • X) 0 1 *
        (NormedSpace.exp (u • X) 1 0 * NormedSpace.exp (u • X) 2 2 -
          NormedSpace.exp (u • X) 1 2 * NormedSpace.exp (u • X) 2 0) +
      NormedSpace.exp (u • X) 0 2 *
        (NormedSpace.exp (u • X) 1 0 * NormedSpace.exp (u • X) 2 1 -
          NormedSpace.exp (u • X) 1 1 * NormedSpace.exp (u • X) 2 0) := by
    ext u; exact det3_eq _
  rw [hfn]
  have hd :=
    ((((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).sub
      ((h 0 1).mul (((h 1 0).mul (h 2 2)).sub ((h 1 2).mul (h 2 0))))).add
      ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0)))))
  simp only [zero_smul, NormedSpace.exp_zero] at hd
  exact hd.congr_deriv (by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    ring)

lemma det_matExp_eq_one_of_trace_zero {X : Mat3} (hX : X.trace = 0) (t : ℝ) :
    (NormedSpace.exp (t • X)).det = 1 := by
  let f : ℝ → ℝ := fun u => (NormedSpace.exp (u • X)).det
  have hderiv : ∀ u : ℝ, HasDerivAt f 0 u := by
    intro u
    have hshift : ∀ h : ℝ, f (u + h) = f u * f h := by
      intro h
      dsimp [f]
      rw [add_smul, matExp_add_of_commute ((Commute.refl X).smul_left u |>.smul_right h),
        Matrix.det_mul]
    have hd0 : HasDerivAt (fun h : ℝ => f u * f h) (f u * X.trace) 0 :=
      (hasDerivAt_det_matExp_zero X).const_mul (f u)
    rw [hX, mul_zero] at hd0
    have hd1 : HasDerivAt (fun h : ℝ => f (u + h)) 0 0 := by
      simpa only [hshift] using hd0
    have hd2 : HasDerivAt (fun v : ℝ => f (u + (v - u))) (0 * 1) u := by
      have hsub : HasDerivAt (fun v : ℝ => v - u) 1 u := (hasDerivAt_id u).sub_const u
      exact HasDerivAt.comp u (by rw [sub_self]; exact hd1) hsub
    simpa only [add_sub_cancel, mul_one] using hd2
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
      (fun u => (hderiv u).deriv) t 0
  simpa [f, NormedSpace.exp_zero] using hconst

/-! ### Section 2: `SL3`, `SO3`, `sl3`, `cartanTheta`, Killing form, and rank ≥ 2 -/

def SL3 : Subgroup (GL (Fin 3) ℝ) where
  carrier := {g | (g : Mat3).det = 1}
  mul_mem' := fun {a b} ha hb => by
    change ((a : Mat3) * (b : Mat3)).det = 1
    rw [Matrix.det_mul, ha, hb, mul_one]
  one_mem' := by change (1 : Mat3).det = 1; exact Matrix.det_one
  inv_mem' := fun {a} ha => by
    have hmul : ((a : Mat3) * (a⁻¹ : GL (Fin 3) ℝ)).det = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [Matrix.det_mul, ha, one_mul] at hmul
    exact hmul

def SO3 : Subgroup (GL (Fin 3) ℝ) where
  carrier := {g | (g : Mat3).det = 1 ∧ (g : Mat3)ᵀ * (g : Mat3) = 1}
  mul_mem' := fun {a b} ha hb => by
    refine ⟨by
      change ((a : Mat3) * (b : Mat3)).det = 1
      rw [Matrix.det_mul, ha.1, hb.1, mul_one], ?_⟩
    change ((a : Mat3) * (b : Mat3))ᵀ * ((a : Mat3) * (b : Mat3)) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (a : Mat3)ᵀ, ha.2, one_mul, hb.2]
  one_mem' := ⟨Matrix.det_one, by simp⟩
  inv_mem' := fun {a} ha => by
    have hinv : ((a⁻¹ : GL (Fin 3) ℝ) : Mat3) = (a : Mat3)ᵀ := by
      have h1 : (a : Mat3)ᵀ * (a : Mat3) * ((a⁻¹ : GL (Fin 3) ℝ) : Mat3) =
          ((a⁻¹ : GL (Fin 3) ℝ) : Mat3) := by rw [ha.2, one_mul]
      rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h1
      exact h1.symm
    refine ⟨?_, ?_⟩
    · change ((a⁻¹ : GL (Fin 3) ℝ) : Mat3).det = 1
      rw [hinv, Matrix.det_transpose, ha.1]
    · change ((a⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ * ((a⁻¹ : GL (Fin 3) ℝ) : Mat3) = 1
      rw [hinv, Matrix.transpose_transpose]
      exact mul_eq_one_symm ha.2

def sl3 : Submodule ℝ Mat3 where
  carrier := {X | X.trace = 0}
  add_mem' := fun {a b} ha hb => by
    change (a + b).trace = 0
    rw [Matrix.trace_add, ha, hb, add_zero]
  zero_mem' := by change (0 : Mat3).trace = 0; exact Matrix.trace_zero _ _
  smul_mem' := fun c {a} ha => by
    change (c • a).trace = 0
    rw [Matrix.trace_smul, ha, smul_zero]

lemma sl3_lie : ∀ X ∈ sl3, ∀ Y ∈ sl3, X * Y - Y * X ∈ sl3 := by
  intro X _ Y _
  change (X * Y - Y * X).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

def cartanTheta : sl3 ≃ₗ[ℝ] sl3 where
  toFun := fun X => ⟨-X.1ᵀ, by
    change (-X.1ᵀ).trace = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, X.2, neg_zero]⟩
  invFun := fun X => ⟨-X.1ᵀ, by
    change (-X.1ᵀ).trace = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, X.2, neg_zero]⟩
  left_inv := fun X => Subtype.ext (by simp)
  right_inv := fun X => Subtype.ext (by simp)
  map_add' := fun X Y => Subtype.ext (by simp [Matrix.transpose_add]; abel)
  map_smul' := fun c X => Subtype.ext (by simp [Matrix.transpose_smul])

def sl3FromVec (v : Fin 8 → ℝ) : Mat3 :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => v 0
    | 0, 1 => v 2
    | 0, 2 => v 3
    | 1, 0 => v 4
    | 1, 1 => v 1
    | 1, 2 => v 5
    | 2, 0 => v 6
    | 2, 1 => v 7
    | 2, 2 => -(v 0 + v 1)

def sl3ToVec (X : Mat3) : Fin 8 → ℝ := fun k => match k with
  | 0 => X 0 0
  | 1 => X 1 1
  | 2 => X 0 1
  | 3 => X 0 2
  | 4 => X 1 0
  | 5 => X 1 2
  | 6 => X 2 0
  | 7 => X 2 1

def sl3CoordEquiv : sl3 ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun := fun X => sl3ToVec X.1
  invFun := fun v =>
    ⟨sl3FromVec v, by
      change (sl3FromVec v).trace = 0
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, sl3FromVec, Matrix.of_apply]
      ring⟩
  left_inv := fun X => by
    apply Subtype.ext
    ext i j
    have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 = 0 := by
      have h := X.2; change X.1.trace = 0 at h
      simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using h
    fin_cases i <;> fin_cases j <;> (simp [sl3FromVec, sl3ToVec]; try linarith)
  right_inv := fun v => by
    ext k; fin_cases k <;> rfl
  map_add' := fun X Y => by
    ext k; fin_cases k <;> rfl
  map_smul' := fun c X => by
    ext k; fin_cases k <;> rfl

noncomputable def sl3Basis : Module.Basis (Fin 8) ℝ sl3 :=
  Module.Basis.ofEquivFun sl3CoordEquiv

lemma sl3Basis_val (k : Fin 8) :
    (sl3Basis k).1 = sl3FromVec (Pi.single k 1) := by
  simp [sl3Basis, sl3CoordEquiv]

lemma killingForm_sl3_term (X Y : sl3) (k : Fin 8) :
    (sl3Basis.repr ((adMap sl3 sl3_lie X) ((adMap sl3 sl3_lie Y) (sl3Basis k)))) k =
      sl3ToVec (X.1 * (Y.1 * sl3FromVec (Pi.single k 1) - sl3FromVec (Pi.single k 1) * Y.1) -
        (Y.1 * sl3FromVec (Pi.single k 1) - sl3FromVec (Pi.single k 1) * Y.1) * X.1) k := by
  simp [sl3Basis, sl3CoordEquiv, adMap]

lemma killingForm_sl3 (X Y : sl3) :
    OMA.S_mo_258916.killingForm sl3 sl3_lie X Y = 6 * (X.1 * Y.1).trace := by
  unfold OMA.S_mo_258916.killingForm
  rw [LinearMap.trace_eq_matrix_trace ℝ sl3Basis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    killingForm_sl3_term, Fin.sum_univ_eight]
  have hX : X.1 2 2 = -(X.1 0 0 + X.1 1 1) := by
    have h := X.2; change X.1.trace = 0 at h
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  have hY : Y.1 2 2 = -(Y.1 0 0 + Y.1 1 1) := by
    have h := Y.2; change Y.1.trace = 0 at h
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h; linarith
  simp [sl3ToVec, sl3FromVec, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hX, hY]
  ring

lemma isCartanInvolution_sl3 : IsCartanInvolution sl3 sl3_lie cartanTheta := by
  refine ⟨fun X => Subtype.ext (by simp [cartanTheta]), ?_, ?_⟩
  · intro X Y
    change -((X.1 * Y.1 - Y.1 * X.1)ᵀ) = (-X.1ᵀ) * (-Y.1ᵀ) - (-Y.1ᵀ) * (-X.1ᵀ)
    simp [Matrix.transpose_sub, Matrix.transpose_mul]
  · intro X hX
    rw [killingForm_sl3]
    have htr : -(6 * (X.1 * (cartanTheta X).1).trace) =
        6 * ∑ i : Fin 3, ∑ j : Fin 3, (X.1 i j) ^ 2 := by
      change -(6 * (X.1 * (-X.1ᵀ)).trace) = _
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.neg_apply,
        Matrix.transpose_apply, mul_neg, Finset.sum_neg_distrib, sq]
      ring
    rw [htr]
    have hne : ∃ i j : Fin 3, X.1 i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hX
      apply Subtype.ext
      ext i j
      exact hall i j
    rcases hne with ⟨i₀, j₀, hij⟩
    have hpos : 0 < (X.1 i₀ j₀) ^ 2 := sq_pos_of_ne_zero hij
    have hle : (X.1 i₀ j₀) ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (X.1 i j) ^ 2 := by
      calc (X.1 i₀ j₀) ^ 2
          ≤ ∑ j : Fin 3, (X.1 i₀ j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (X.1 i j) ^ 2 :=
            Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
              (Finset.mem_univ i₀)
    linarith

def cartanA : Submodule ℝ sl3 :=
  Submodule.span ℝ {sl3Basis 0, sl3Basis 1}

lemma hasRealRankGeTwo_sl3 : HasRealRankGeTwo sl3 cartanTheta := by
  refine ⟨cartanA, ?_, ?_, ?_⟩
  · intro X hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro Y (rfl | rfl) <;>
      · apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [cartanTheta, sl3Basis_val, sl3FromVec]
    · simp
    · intro Y Z _ _ hY hZ; rw [map_add, hY, hZ, neg_add]
    · intro c Y _ hY; rw [map_smul, hY, smul_neg]
  · intro X hX Y hY
    have hdiag : ∀ Z ∈ cartanA, ∀ i j : Fin 3, i ≠ j → Z.1 i j = 0 := by
      intro Z hZ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
      · rintro W (rfl | rfl) i j hij <;>
        · rw [sl3Basis_val]
          fin_cases i <;> fin_cases j <;> simp_all [sl3FromVec]
      · intro i j _; rfl
      · intro W₁ W₂ _ _ h1 h2 i j hij; simp [h1 i j hij, h2 i j hij]
      · intro c W _ hW i j hij; simp [hW i j hij]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three]
    have hX0 := hdiag X hX
    have hY0 := hdiag Y hY
    fin_cases i <;> fin_cases j <;> simp [hX0, hY0] <;> ring
  · have hli : LinearIndependent ℝ (sl3Basis ∘ ![0, 1]) := by
      refine LinearIndependent.comp sl3Basis.linearIndependent ![0, 1] ?_
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hspan : cartanA = Submodule.span ℝ (Set.range (sl3Basis ∘ ![0, 1])) := by
      unfold cartanA
      congr 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Function.comp_apply,
        Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [hspan, finrank_span_eq_card hli]
    simp

/-! ### Section 3: Closedness, Connectedness, and Elementary Generation of `SL3` -/

lemma isClosed_SL3 : IsClosed (SL3 : Set (GL (Fin 3) ℝ)) :=
  isClosed_singleton.preimage (continuous_det3.comp Units.continuous_val)

def elemMat (i j : Fin 3) (c : ℝ) : Mat3 :=
  1 + Matrix.single i j c

lemma elemMat_det {i j : Fin 3} (hij : i ≠ j) (c : ℝ) : (elemMat i j c).det = 1 := by
  rw [det3_eq]
  fin_cases i <;> fin_cases j <;> simp_all [elemMat, Matrix.single]

lemma elemMat_mul_neg {i j : Fin 3} (hij : i ≠ j) (c : ℝ) :
    elemMat i j c * elemMat i j (-c) = 1 := by
  ext a b
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  all_goals
    first | exact absurd rfl hij
          | (fin_cases a <;> fin_cases b <;>
              (simp [elemMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three]; try ring))

def elemGL {i j : Fin 3} (hij : i ≠ j) (c : ℝ) : GL (Fin 3) ℝ :=
  ⟨elemMat i j c, elemMat i j (-c), elemMat_mul_neg hij c,
    by simpa using elemMat_mul_neg hij (-c)⟩

lemma coe_elemGL {i j : Fin 3} (hij : i ≠ j) (c : ℝ) :
    (elemGL hij c : Mat3) = elemMat i j c := rfl

lemma coe_elemGL_inv {i j : Fin 3} (hij : i ≠ j) (c : ℝ) :
    ((elemGL hij c)⁻¹ : GL (Fin 3) ℝ).1 = elemMat i j (-c) := rfl

lemma elemGL_mem_SL3 {i j : Fin 3} (hij : i ≠ j) (c : ℝ) : elemGL hij c ∈ SL3 :=
  elemMat_det hij c

lemma elemMat_mul_apply {i j : Fin 3} (_hij : i ≠ j) (c : ℝ) (M : Mat3) (a b : Fin 3) :
    (elemMat i j c * M) a b = M a b + (if a = i then c * M j b else 0) := by
  rw [elemMat, add_mul, one_mul]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single]
  congr 1
  by_cases ha : a = i
  · subst ha
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk.symm])
      (fun hj => absurd (Finset.mem_univ j) hj)]
    simp
  · rw [Finset.sum_eq_zero (fun k _ => by simp [Ne.symm ha])]
    simp [ha]

lemma elemGL_joined {i j : Fin 3} (hij : i ≠ j) (c : ℝ) :
    JoinedIn (SL3 : Set (GL (Fin 3) ℝ)) 1 (elemGL hij c) := by
  let γ : ℝ → GL (Fin 3) ℝ := fun t => elemGL hij (t * c)
  have hcont_entry : ∀ (s : ℝ) (a b : Fin 3),
      Continuous (fun t : ℝ => elemMat i j (t * s) a b) := by
    intro s a b
    have hfn : (fun t : ℝ => elemMat i j (t * s) a b) =
        fun t => (1 : Mat3) a b + if i = a ∧ j = b then t * s else 0 := by
      ext t; simp [elemMat, Matrix.single]
    rw [hfn]
    by_cases h : i = a ∧ j = b
    · simp only [h, and_self, ↓reduceIte]
      exact continuous_const.add (continuous_id.mul continuous_const)
    · simp only [h, ↓reduceIte]; exact continuous_const
  have hcont_val : Continuous (fun t : ℝ => (γ t : Mat3)) :=
    continuous_pi fun a => continuous_pi fun b => hcont_entry c a b
  have hcont_inv : Continuous (fun t : ℝ => ((γ t)⁻¹ : GL (Fin 3) ℝ).1) := by
    have hfn : (fun t : ℝ => ((γ t)⁻¹ : GL (Fin 3) ℝ).1) = fun t => elemMat i j (t * (-c)) := by
      funext t; change elemMat i j (-(t * c)) = elemMat i j (t * (-c)); rw [mul_neg]
    rw [hfn]
    exact continuous_pi fun a => continuous_pi fun b => hcont_entry (-c) a b
  have hcont : Continuous γ := Units.continuous_iff.mpr ⟨hcont_val, hcont_inv⟩
  refine ⟨⟨⟨fun t => γ (t : ℝ), hcont.comp continuous_subtype_val⟩, ?_, ?_⟩, ?_⟩
  · apply Units.ext; change elemMat i j (0 * c) = 1
    ext a b; simp [elemMat, Matrix.single]
  · apply Units.ext; change elemMat i j (1 * c) = elemMat i j c; simp
  · intro t; exact elemGL_mem_SL3 hij _

private lemma elemGL_diag_mem (H : Subgroup (GL (Fin 3) ℝ))
    (helem : ∀ (i j : Fin 3) (hij : i ≠ j) (c : ℝ), elemGL hij c ∈ H)
    (u v w : ℝ) (huvw : u * v * w = 1) :
    ∃ d : GL (Fin 3) ℝ, (d : Mat3) = Matrix.diagonal ![u, v, w] ∧ d ∈ H := by
  have hu : u ≠ 0 := by intro h; rw [h, zero_mul, zero_mul] at huvw; norm_num at huvw
  have hv : v ≠ 0 := by intro h; rw [h, mul_zero, zero_mul] at huvw; norm_num at huvw
  have h12 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (1 : Fin 3) ≠ 0 := by decide
  have h23 : (1 : Fin 3) ≠ 2 := by decide
  have h32 : (2 : Fin 3) ≠ 1 := by decide
  let d1 : GL (Fin 3) ℝ :=
    elemGL h12 u * elemGL h21 (-u⁻¹) * elemGL h12 u *
      elemGL h12 (-1) * elemGL h21 1 * elemGL h12 (-1)
  have hd1_val : (d1 : Mat3) = Matrix.diagonal ![u, u⁻¹, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d1, coe_elemGL, elemMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.diagonal] <;> field_simp [hu] <;> ring
  have hd1_mem : d1 ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (helem _ _ h12 u)
      (helem _ _ h21 (-u⁻¹))) (helem _ _ h12 u)) (helem _ _ h12 (-1))) (helem _ _ h21 1))
      (helem _ _ h12 (-1))
  let d2 : GL (Fin 3) ℝ :=
    elemGL h23 (u * v) * elemGL h32 (-(u * v)⁻¹) * elemGL h23 (u * v) *
      elemGL h23 (-1) * elemGL h32 1 * elemGL h23 (-1)
  have hd2_val : (d2 : Mat3) = Matrix.diagonal ![1, u * v, (u * v)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d2, coe_elemGL, elemMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.diagonal] <;> field_simp [hu, hv] <;> ring
  have hd2_mem : d2 ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (helem _ _ h23 (u * v))
      (helem _ _ h32 (-(u * v)⁻¹))) (helem _ _ h23 (u * v))) (helem _ _ h23 (-1)))
      (helem _ _ h32 1)) (helem _ _ h23 (-1))
  refine ⟨d1 * d2, ?_, H.mul_mem hd1_mem hd2_mem⟩
  have hw : (u * v)⁻¹ = w := by
    have hmul : (u * v) * w = 1 := huvw
    calc (u * v)⁻¹ = (u * v)⁻¹ * ((u * v) * w) := by rw [hmul, mul_one]
      _ = ((u * v)⁻¹ * (u * v)) * w := (mul_assoc _ _ _).symm
      _ = w := by rw [inv_mul_cancel₀ (mul_ne_zero hu hv), one_mul]
  change (d1 : Mat3) * (d2 : Mat3) = Matrix.diagonal ![u, v, w]
  rw [hd1_val, hd2_val, hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Matrix.diagonal]; try field_simp [hu])

private lemma elemGL_upper_mem (H : Subgroup (GL (Fin 3) ℝ))
    (helem : ∀ (i j : Fin 3) (hij : i ≠ j) (c : ℝ), elemGL hij c ∈ H)
    (g : GL (Fin 3) ℝ) (hg : g ∈ SL3)
    (h10 : (g : Mat3) 1 0 = 0) (h20 : (g : Mat3) 2 0 = 0) (h21 : (g : Mat3) 2 1 = 0) :
    g ∈ H := by
  have hdet : (g : Mat3) 0 0 * (g : Mat3) 1 1 * (g : Mat3) 2 2 = 1 := by
    have := hg; change (g : Mat3).det = 1 at this
    rw [det3_eq, h10, h20, h21] at this; linarith
  have h00 : (g : Mat3) 0 0 ≠ 0 := by
    intro h; rw [h, zero_mul, zero_mul] at hdet; norm_num at hdet
  have h11 : (g : Mat3) 1 1 ≠ 0 := by
    intro h; rw [h, mul_zero, zero_mul] at hdet; norm_num at hdet
  rcases elemGL_diag_mem H helem ((g : Mat3) 0 0) ((g : Mat3) 1 1) ((g : Mat3) 2 2) hdet
    with ⟨d, hd_val, hd_mem⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let u1 := elemGL h01 (((g : Mat3) 0 0)⁻¹ * (g : Mat3) 0 1)
  let u2 := elemGL h02 (((g : Mat3) 0 0)⁻¹ * (g : Mat3) 0 2)
  let u3 := elemGL h12 (((g : Mat3) 1 1)⁻¹ * (g : Mat3) 1 2)
  have hfactor : g = d * u3 * u2 * u1 := by
    apply Units.ext
    change (g : Mat3) = (d : Mat3) * (u3 : Mat3) * (u2 : Mat3) * (u1 : Mat3)
    rw [hd_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u1, u2, u3, coe_elemGL, elemMat, Matrix.single, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.diagonal, h10, h20, h21] <;> field_simp [h00, h11]
  rw [hfactor]
  exact H.mul_mem (H.mul_mem (H.mul_mem hd_mem (helem _ _ h12 _))
    (helem _ _ h02 _)) (helem _ _ h01 _)

lemma eq_SL3_of_elemGL_mem (H : Subgroup (GL (Fin 3) ℝ)) (hH : H ≤ SL3)
    (helem : ∀ (i j : Fin 3) (hij : i ≠ j) (c : ℝ), elemGL hij c ∈ H) : H = SL3 := by
  apply le_antisymm hH
  intro g hg
  have hcol0 : (g : Mat3) 0 0 ≠ 0 ∨ (g : Mat3) 1 0 ≠ 0 ∨ (g : Mat3) 2 0 ≠ 0 := by
    by_contra hall; push Not at hall
    have := hg; change (g : Mat3).det = 1 at this
    rw [det3_eq, hall.1, hall.2.1, hall.2.2] at this; norm_num at this
  have hstep1 : ∃ a₁ ∈ H, ((a₁ * g : GL (Fin 3) ℝ) : Mat3) 0 0 ≠ 0 := by
    rcases hcol0 with h0 | h1 | h2
    · exact ⟨1, H.one_mem, by simpa using h0⟩
    · by_cases h0 : (g : Mat3) 0 0 = 0
      · refine ⟨elemGL (by decide : (0 : Fin 3) ≠ 1) 1, helem _ _ _ 1, ?_⟩
        change (elemMat 0 1 1 * (g : Mat3)) 0 0 ≠ 0
        rw [elemMat_mul_apply (by decide : (0 : Fin 3) ≠ 1)]
        simpa [h0] using h1
      · exact ⟨1, H.one_mem, by simpa using h0⟩
    · by_cases h0 : (g : Mat3) 0 0 = 0
      · refine ⟨elemGL (by decide : (0 : Fin 3) ≠ 2) 1, helem _ _ _ 1, ?_⟩
        change (elemMat 0 2 1 * (g : Mat3)) 0 0 ≠ 0
        rw [elemMat_mul_apply (by decide : (0 : Fin 3) ≠ 2)]
        simpa [h0] using h2
      · exact ⟨1, H.one_mem, by simpa using h0⟩
  rcases hstep1 with ⟨a₁, ha₁, hg1_00⟩
  let g₁ : GL (Fin 3) ℝ := a₁ * g
  have hg₁ : g₁ ∈ SL3 := SL3.mul_mem (hH ha₁) hg
  let a₂₁ := elemGL (by decide : (1 : Fin 3) ≠ 0) (-((g₁ : Mat3) 1 0 / (g₁ : Mat3) 0 0))
  let g₁' : GL (Fin 3) ℝ := a₂₁ * g₁
  have hg₁'_00 : (g₁' : Mat3) 0 0 = (g₁ : Mat3) 0 0 := by
    change (elemMat 1 0 _ * (g₁ : Mat3)) 0 0 = _
    rw [elemMat_mul_apply (by decide : (1 : Fin 3) ≠ 0)]; simp
  have hg₁'_10 : (g₁' : Mat3) 1 0 = 0 := by
    change (elemMat 1 0 _ * (g₁ : Mat3)) 1 0 = 0
    rw [elemMat_mul_apply (by decide : (1 : Fin 3) ≠ 0)]
    have h00 : (g₁ : Mat3) 0 0 ≠ 0 := hg1_00
    simp; field_simp [h00]; ring
  let a₂₂ := elemGL (by decide : (2 : Fin 3) ≠ 0) (-((g₁' : Mat3) 2 0 / (g₁' : Mat3) 0 0))
  let g₂ : GL (Fin 3) ℝ := a₂₂ * g₁'
  have ha₂₁ : a₂₁ ∈ H := helem _ _ _ _
  have ha₂₂ : a₂₂ ∈ H := helem _ _ _ _
  have hg₂ : g₂ ∈ SL3 := SL3.mul_mem (hH ha₂₂) (SL3.mul_mem (hH ha₂₁) hg₁)
  have hg₂_10 : (g₂ : Mat3) 1 0 = 0 := by
    change (elemMat 2 0 _ * (g₁' : Mat3)) 1 0 = 0
    rw [elemMat_mul_apply (by decide : (2 : Fin 3) ≠ 0)]; simp [hg₁'_10]
  have hg₂_20 : (g₂ : Mat3) 2 0 = 0 := by
    change (elemMat 2 0 _ * (g₁' : Mat3)) 2 0 = 0
    rw [elemMat_mul_apply (by decide : (2 : Fin 3) ≠ 0)]
    have h00' : (g₁' : Mat3) 0 0 ≠ 0 := by rw [hg₁'_00]; exact hg1_00
    simp; field_simp [h00']; ring
  have hcol1 : (g₂ : Mat3) 1 1 ≠ 0 ∨ (g₂ : Mat3) 2 1 ≠ 0 := by
    by_contra hall; push Not at hall
    have := hg₂; change (g₂ : Mat3).det = 1 at this
    rw [det3_eq, hg₂_10, hg₂_20, hall.1, hall.2] at this; norm_num at this
  have hstep3 : ∃ a₃ ∈ H, ((a₃ * g₂ : GL (Fin 3) ℝ) : Mat3) 1 0 = 0 ∧
      ((a₃ * g₂ : GL (Fin 3) ℝ) : Mat3) 2 0 = 0 ∧
      ((a₃ * g₂ : GL (Fin 3) ℝ) : Mat3) 1 1 ≠ 0 := by
    rcases hcol1 with h11 | h21
    · exact ⟨1, H.one_mem, by simpa using hg₂_10, by simpa using hg₂_20, by simpa using h11⟩
    · by_cases h11 : (g₂ : Mat3) 1 1 = 0
      · refine ⟨elemGL (by decide : (1 : Fin 3) ≠ 2) 1, helem _ _ _ 1, ?_, ?_, ?_⟩
        · change (elemMat 1 2 1 * (g₂ : Mat3)) 1 0 = 0
          rw [elemMat_mul_apply (by decide : (1 : Fin 3) ≠ 2)]; simp [hg₂_10, hg₂_20]
        · change (elemMat 1 2 1 * (g₂ : Mat3)) 2 0 = 0
          rw [elemMat_mul_apply (by decide : (1 : Fin 3) ≠ 2)]; simp [hg₂_20]
        · change (elemMat 1 2 1 * (g₂ : Mat3)) 1 1 ≠ 0
          rw [elemMat_mul_apply (by decide : (1 : Fin 3) ≠ 2)]; simpa [h11] using h21
      · exact ⟨1, H.one_mem, by simpa using hg₂_10, by simpa using hg₂_20, by simpa using h11⟩
  rcases hstep3 with ⟨a₃, ha₃, hg₃_10, hg₃_20, hg₃_11⟩
  let g₃ : GL (Fin 3) ℝ := a₃ * g₂
  have hg₃ : g₃ ∈ SL3 := SL3.mul_mem (hH ha₃) hg₂
  let a₄ := elemGL (by decide : (2 : Fin 3) ≠ 1) (-((g₃ : Mat3) 2 1 / (g₃ : Mat3) 1 1))
  have ha₄ : a₄ ∈ H := helem _ _ _ _
  let g₄ : GL (Fin 3) ℝ := a₄ * g₃
  have hg₄ : g₄ ∈ SL3 := SL3.mul_mem (hH ha₄) hg₃
  have hg₄_10 : (g₄ : Mat3) 1 0 = 0 := by
    change (elemMat 2 1 _ * (g₃ : Mat3)) 1 0 = 0
    rw [elemMat_mul_apply (by decide : (2 : Fin 3) ≠ 1)]; simp [g₃, hg₃_10]
  have hg₄_20 : (g₄ : Mat3) 2 0 = 0 := by
    change (elemMat 2 1 _ * (g₃ : Mat3)) 2 0 = 0
    rw [elemMat_mul_apply (by decide : (2 : Fin 3) ≠ 1)]; simp [g₃, hg₃_10, hg₃_20]
  have hg₄_21 : (g₄ : Mat3) 2 1 = 0 := by
    change (elemMat 2 1 _ * (g₃ : Mat3)) 2 1 = 0
    rw [elemMat_mul_apply (by decide : (2 : Fin 3) ≠ 1)]
    have h11 : (g₃ : Mat3) 1 1 ≠ 0 := hg₃_11
    simp; field_simp [h11]; ring
  have hg₄_mem : g₄ ∈ H := elemGL_upper_mem H helem g₄ hg₄ hg₄_10 hg₄_20 hg₄_21
  have hprod : a₄ * a₃ * a₂₂ * a₂₁ * a₁ ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ha₄ ha₃) ha₂₂) ha₂₁) ha₁
  have hg_eq : g = (a₄ * a₃ * a₂₂ * a₂₁ * a₁)⁻¹ * g₄ := by
    simp [g₄, g₃, g₂, g₁', g₁, mul_assoc]
  rw [hg_eq]
  exact H.mul_mem (H.inv_mem hprod) hg₄_mem

lemma isConnected_SL3 : IsConnected (SL3 : Set (GL (Fin 3) ℝ)) := by
  let H : Subgroup (GL (Fin 3) ℝ) :=
    { carrier := {g | JoinedIn (SL3 : Set (GL (Fin 3) ℝ)) 1 g}
      mul_mem' := fun {a b} ha hb => by
        rcases ha with ⟨p, hp⟩
        rcases hb with ⟨q, hq⟩
        have ha_mem : a ∈ SL3 := by simpa [p.target] using hp 1
        have hqa : JoinedIn (SL3 : Set (GL (Fin 3) ℝ)) a (a * b) := by
          refine ⟨⟨⟨fun t => a * q t, continuous_const.mul q.continuous⟩, ?_, ?_⟩, ?_⟩
          · simp [q.source]
          · simp [q.target]
          · intro t; exact SL3.mul_mem ha_mem (hq t)
        exact JoinedIn.trans ⟨p, hp⟩ hqa
      one_mem' := JoinedIn.refl SL3.one_mem
      inv_mem' := fun {a} ha => by
        rcases ha with ⟨p, hp⟩
        refine ⟨⟨⟨fun t => (p t)⁻¹, p.continuous.inv⟩, ?_, ?_⟩, ?_⟩
        · simp [p.source]
        · simp [p.target]
        · intro t; exact SL3.inv_mem (hp t) }
  have hH_le : H ≤ SL3 := by
    intro g ⟨p, hp⟩
    simpa [p.target] using hp 1
  have hH_eq : H = SL3 := eq_SL3_of_elemGL_mem H hH_le (fun _ _ hij c => elemGL_joined hij c)
  have hpath : IsPathConnected (SL3 : Set (GL (Fin 3) ℝ)) := by
    refine ⟨1, SL3.one_mem, fun g hg => ?_⟩
    rw [← hH_eq] at hg
    exact hg
  exact hpath.isConnected

/-! ### Section 4: `sl3 = lieAlgSet SL3` and `IsMaximalCompact SL3 SO3` -/

lemma sl3_eq_lieAlgSet_SL3 : (sl3 : Set Mat3) = lieAlgSet SL3 := by
  ext X
  constructor
  · intro hX t
    have hdet : (NormedSpace.exp (t • X)).det = 1 :=
      det_matExp_eq_one_of_trace_zero hX t
    refine ⟨⟨NormedSpace.exp (t • X), NormedSpace.exp (-(t • X)),
      matExp_mul_neg _, matExp_neg_mul _⟩, hdet, rfl⟩
  · intro hX
    have hdet1 : ∀ t : ℝ, (NormedSpace.exp (t • X)).det = 1 := by
      intro t
      rcases hX t with ⟨g, hg, hge⟩
      rw [← hge]
      exact hg
    have hd1 : HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • X)).det) 0 0 := by
      have : (fun u : ℝ => (NormedSpace.exp (u • X)).det) = fun _ => (1 : ℝ) := funext hdet1
      rw [this]
      exact hasDerivAt_const 0 1
    exact (hasDerivAt_det_matExp_zero X).unique hd1

lemma isCompact_SO3 : IsCompact (SO3 : Set (GL (Fin 3) ℝ)) := by
  let Kset : Set Mat3 := {M | M.det = 1 ∧ Mᵀ * M = 1}
  have htr_cont : Continuous (fun M : Mat3 => Mᵀ) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp (continuous_apply j)
  have hK_closed : IsClosed Kset :=
    (isClosed_singleton.preimage continuous_det3).inter
      (isClosed_singleton.preimage (htr_cont.mul continuous_id))
  let Box : Set Mat3 := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hBox_comp : IsCompact Box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hK_sub : Kset ⊆ Box := by
    intro M hM i _ j _
    have hcol : ∑ k : Fin 3, (M k j) ^ 2 = 1 := by
      have hjj := congrFun (congrFun hM.2 j) j
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hjj
    have hle : (M i j) ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (M k j)) (Finset.mem_univ i)
    constructor <;> nlinarith
  have hK_compact : IsCompact Kset := hBox_comp.of_isClosed_subset hK_closed hK_sub
  let toGL : Kset → GL (Fin 3) ℝ := fun M =>
    ⟨M.1, M.1ᵀ, mul_eq_one_symm M.2.2, M.2.2⟩
  have hcont : Continuous toGL :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, htr_cont.comp continuous_subtype_val⟩
  have hrange : (SO3 : Set (GL (Fin 3) ℝ)) = Set.range toGL := by
    ext g
    constructor
    · intro hg; exact ⟨⟨(g : Mat3), hg⟩, Units.ext rfl⟩
    · rintro ⟨M, rfl⟩; exact M.2
  rw [hrange]
  have : CompactSpace Kset := isCompact_iff_compactSpace.mp hK_compact
  exact isCompact_range hcont

lemma isMaximalCompact_SO3 : IsMaximalCompact SL3 SO3 sl3 cartanTheta := by
  refine ⟨fun g hg => hg.1, isCompact_SO3, ?_, ?_⟩
  · intro H hH_le hSO3_le hH_comp
    apply le_antisymm _ hSO3_le
    intro h hh
    have hdet : (h : Mat3).det = 1 := hH_le hh
    let P : Mat3 := (h : Mat3)ᵀ * (h : Mat3)
    have hP_herm : P.IsHermitian := by
      change Pᴴ = P
      simp [P, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    have hP_pos : P.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hP_herm, fun v hv => ?_⟩
      have hhv : (h : Mat3) *ᵥ v ≠ 0 := by
        intro h0
        have h1 : ((h⁻¹ : GL (Fin 3) ℝ) : Mat3) *ᵥ ((h : Mat3) *ᵥ v) = 0 := by
          rw [h0, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec] at h1
        exact hv h1
      have hdot : star v ⬝ᵥ (P *ᵥ v) = ∑ i : Fin 3, ((h : Mat3) *ᵥ v) i ^ 2 := by
        simp only [P, ← Matrix.mulVec_mulVec, star_trivial]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [hdot]
      have hex : ∃ i : Fin 3, ((h : Mat3) *ᵥ v) i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hhv; ext i; exact hall i
      rcases hex with ⟨i₀, hi₀⟩
      calc (0 : ℝ) < ((h : Mat3) *ᵥ v) i₀ ^ 2 := sq_pos_of_ne_zero hi₀
        _ ≤ ∑ i : Fin 3, ((h : Mat3) *ᵥ v) i ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    have heig_pos : ∀ i : Fin 3, 0 < hP_herm.eigenvalues i :=
      (hP_herm.posDef_iff_eigenvalues_pos).mp hP_pos
    let Uraw : Mat3 := (hP_herm.eigenvectorUnitary : Mat3)
    have hUraw_orth : Urawᵀ * Uraw = 1 := by
      have hmem := hP_herm.eigenvectorUnitary.2.1
      simpa [Uraw, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hmem
    have hspec : P = Uraw * Matrix.diagonal hP_herm.eigenvalues * Urawᵀ := by
      have hs := hP_herm.spectral_theorem
      simpa [Uraw, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    have hUraw_det_sq : Uraw.det ^ 2 = 1 := by
      have := congrArg Matrix.det hUraw_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      nlinarith
    have hUraw_det : Uraw.det = 1 ∨ Uraw.det = -1 := sq_eq_one_iff.mp hUraw_det_sq
    let flipMat : Mat3 := if Uraw.det = 1 then 1 else Matrix.diagonal ![-1, 1, 1]
    let U0 : Mat3 := Uraw * flipMat
    have hflip_orth : flipMatᵀ * flipMat = 1 := by
      unfold flipMat; split_ifs
      · simp
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply]
    have hflip_det : flipMat.det = Uraw.det := by
      unfold flipMat; split_ifs with hd
      · rw [Matrix.det_one, hd]
      · rcases hUraw_det with h1 | hm1
        · exact absurd h1 hd
        · rw [hm1, Matrix.det_diagonal, Fin.prod_univ_three]
          simp
    have hU0_det : U0.det = 1 := by
      rw [Matrix.det_mul, hflip_det, ← sq]; exact hUraw_det_sq
    have hU0_orth : U0ᵀ * U0 = 1 := by
      simp only [U0, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Urawᵀ Uraw, hUraw_orth, one_mul, hflip_orth]
    have hU0_spec : P = U0 * Matrix.diagonal hP_herm.eigenvalues * U0ᵀ := by
      have hcomm : flipMat * Matrix.diagonal hP_herm.eigenvalues * flipMatᵀ =
          Matrix.diagonal hP_herm.eigenvalues := by
        unfold flipMat; split_ifs
        · simp
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply]
      calc P = Uraw * Matrix.diagonal hP_herm.eigenvalues * Urawᵀ := hspec
        _ = Uraw * (flipMat * Matrix.diagonal hP_herm.eigenvalues * flipMatᵀ) * Urawᵀ := by
            rw [hcomm]
        _ = U0 * Matrix.diagonal hP_herm.eigenvalues * U0ᵀ := by
            simp only [U0, Matrix.transpose_mul, Matrix.mul_assoc]
    let U0_GL : GL (Fin 3) ℝ := ⟨U0, U0ᵀ, mul_eq_one_symm hU0_orth, hU0_orth⟩
    have hU0_mem : U0_GL ∈ H := hSO3_le ⟨hU0_det, hU0_orth⟩
    let s : Fin 3 → ℝ := fun i => Real.sqrt (hP_herm.eigenvalues i)
    have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (heig_pos i)
    have hs_prod : s 0 * s 1 * s 2 = 1 := by
      have hP_det : P.det = 1 := by simp [P, Matrix.det_mul, Matrix.det_transpose, hdet]
      have hlam_prod : hP_herm.eigenvalues 0 * hP_herm.eigenvalues 1 *
          hP_herm.eigenvalues 2 = 1 := by
        have := congrArg Matrix.det hU0_spec
        rw [hP_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU0_det,
          Matrix.det_diagonal, Fin.prod_univ_three] at this
        linarith
      have hsq : (s 0 * s 1 * s 2) ^ 2 = 1 := by
        have h0 := Real.sq_sqrt (le_of_lt (heig_pos 0))
        have h1 := Real.sq_sqrt (le_of_lt (heig_pos 1))
        have h2 := Real.sq_sqrt (le_of_lt (heig_pos 2))
        calc (s 0 * s 1 * s 2) ^ 2 = s 0 ^ 2 * s 1 ^ 2 * s 2 ^ 2 := by ring
          _ = hP_herm.eigenvalues 0 * hP_herm.eigenvalues 1 * hP_herm.eigenvalues 2 := by
              rw [h0, h1, h2]
          _ = 1 := hlam_prod
      have hpos : 0 < s 0 * s 1 * s 2 := mul_pos (mul_pos (hs_pos 0) (hs_pos 1)) (hs_pos 2)
      nlinarith
    let Dmat : Mat3 := Matrix.diagonal s
    let Dinv : Mat3 := Matrix.diagonal (fun i => (s i)⁻¹)
    have hD_det : Dmat.det = 1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact hs_prod
    have hD_mul_inv : Dmat * Dinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dmat, Dinv, Matrix.mul_apply, Matrix.diagonal, ne_of_gt (hs_pos _)]
    have hDinv_mul : Dinv * Dmat = 1 := mul_eq_one_symm hD_mul_inv
    let D_GL : GL (Fin 3) ℝ := ⟨Dmat, Dinv, hD_mul_inv, hDinv_mul⟩
    let Q_GL : GL (Fin 3) ℝ := h * U0_GL * D_GL⁻¹
    have hQ_SO3 : Q_GL ∈ SO3 := by
      refine ⟨?_, ?_⟩
      · change ((h : Mat3) * U0 * Dinv).det = 1
        rw [Matrix.det_mul, Matrix.det_mul, hdet, hU0_det]
        have : Dmat.det * Dinv.det = 1 := by rw [← Matrix.det_mul, hD_mul_inv, Matrix.det_one]
        rw [hD_det, one_mul] at this
        simpa using this
      · change ((h : Mat3) * U0 * Dinv)ᵀ * ((h : Mat3) * U0 * Dinv) = 1
        have hDinv_tr : Dinvᵀ = Dinv := by simp [Dinv]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hDinv_tr]
        have hstep : Dinv * (U0ᵀ * (h : Mat3)ᵀ) * ((h : Mat3) * U0 * Dinv) =
            Dinv * (U0ᵀ * P * U0) * Dinv := by
          simp only [P, Matrix.mul_assoc]
        rw [hstep, hU0_spec]
        have hmid : U0ᵀ * (U0 * Matrix.diagonal hP_herm.eigenvalues * U0ᵀ) * U0 =
            Matrix.diagonal hP_herm.eigenvalues := by
          simp only [← Matrix.mul_assoc, hU0_orth, one_mul]
          rw [Matrix.mul_assoc, hU0_orth, mul_one]
        rw [hmid]
        have hsq0 : s 0 ^ 2 = hP_herm.eigenvalues 0 := Real.sq_sqrt (le_of_lt (heig_pos 0))
        have hsq1 : s 1 ^ 2 = hP_herm.eigenvalues 1 := Real.sq_sqrt (le_of_lt (heig_pos 1))
        have hsq2 : s 2 ^ 2 = hP_herm.eigenvalues 2 := Real.sq_sqrt (le_of_lt (heig_pos 2))
        have hp0 : s 0 ≠ 0 := ne_of_gt (hs_pos 0)
        have hp1 : s 1 ≠ 0 := ne_of_gt (hs_pos 1)
        have hp2 : s 2 ≠ 0 := ne_of_gt (hs_pos 2)
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Dinv, Matrix.mul_apply, Matrix.diagonal]
        · field_simp [hp0]; nlinarith
        · field_simp [hp1]; nlinarith
        · field_simp [hp2]; nlinarith
    have hD_mem : D_GL ∈ H := by
      have heq : D_GL = Q_GL⁻¹ * h * U0_GL := by simp [Q_GL, mul_assoc]
      rw [heq]
      exact H.mul_mem (H.mul_mem (H.inv_mem (hSO3_le hQ_SO3)) hh) hU0_mem
    have hD_pow : ∀ m : ℕ, ((D_GL ^ m : GL (Fin 3) ℝ) : Mat3) =
        Matrix.diagonal (fun i => (s i) ^ m) := by
      intro m
      induction m with
      | zero => ext i j; simp [Matrix.diagonal, Matrix.one_apply]
      | succ m ih =>
        rw [pow_succ, Units.val_mul, ih]
        change Matrix.diagonal (fun i => s i ^ m) * Dmat = _
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Dmat, Matrix.mul_apply, Matrix.diagonal, pow_succ]
    have hDinv_pow : ∀ m : ℕ, (((D_GL⁻¹) ^ m : GL (Fin 3) ℝ) : Mat3) =
        Matrix.diagonal (fun i => ((s i)⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => ext i j; simp [Matrix.diagonal, Matrix.one_apply]
      | succ m ih =>
        rw [pow_succ, Units.val_mul, ih]
        change Matrix.diagonal (fun i => (s i)⁻¹ ^ m) * Dinv = _
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Dinv, Matrix.mul_apply, Matrix.diagonal, pow_succ]
    have hs_eq_one : ∀ i : Fin 3, s i = 1 := by
      intro i
      have hcont_ii : Continuous (fun g : GL (Fin 3) ℝ => (g : Mat3) i i) := by
        have h1 : Continuous (fun M : Mat3 => M i i) :=
          (continuous_apply i).comp (continuous_apply i)
        exact h1.comp Units.continuous_val
      have hbdd : BddAbove ((fun g : GL (Fin 3) ℝ => (g : Mat3) i i) '' (H : Set (GL (Fin 3) ℝ))) :=
        (hH_comp.image hcont_ii).bddAbove
      rcases hbdd with ⟨B, hB⟩
      have hle1 : s i ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hlim := tendsto_pow_atTop_atTop_of_one_lt hgt
        rw [Filter.tendsto_atTop_atTop] at hlim
        rcases hlim (B + 1) with ⟨m, hm⟩
        have h1 : B + 1 ≤ (s i) ^ m := hm m (le_refl m)
        have h2 : (s i) ^ m ≤ B := by
          have hmem := hB ⟨D_GL ^ m, H.pow_mem hD_mem m, rfl⟩
          dsimp only at hmem
          rw [hD_pow m] at hmem
          simpa [Matrix.diagonal] using hmem
        linarith
      have hge1 : 1 ≤ s i := by
        by_contra hlt; push Not at hlt
        have hgt : 1 < (s i)⁻¹ := (one_lt_inv₀ (hs_pos i)).mpr hlt
        have hlim := tendsto_pow_atTop_atTop_of_one_lt hgt
        rw [Filter.tendsto_atTop_atTop] at hlim
        rcases hlim (B + 1) with ⟨m, hm⟩
        have h1 : B + 1 ≤ ((s i)⁻¹) ^ m := hm m (le_refl m)
        have h2 : ((s i)⁻¹) ^ m ≤ B := by
          have hmem := hB ⟨(D_GL⁻¹) ^ m, H.pow_mem (H.inv_mem hD_mem) m, rfl⟩
          dsimp only at hmem
          rw [hDinv_pow m] at hmem
          simpa [Matrix.diagonal] using hmem
        linarith
      linarith
    have hD_one : D_GL = 1 := by
      apply Units.ext
      change Dmat = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dmat, Matrix.diagonal, hs_eq_one]
    have hh_eq : h = Q_GL * U0_GL⁻¹ := by
      have : Q_GL = h * U0_GL := by simp [Q_GL, hD_one]
      rw [this, mul_assoc, mul_inv_cancel, mul_one]
    rw [hh_eq]
    exact SO3.mul_mem hQ_SO3 (SO3.inv_mem ⟨hU0_det, hU0_orth⟩)
  · ext X
    constructor
    · intro hX
      have htr : X.trace = 0 := by
        have hSL : X ∈ lieAlgSet SL3 := fun t => by
          rcases hX t with ⟨g, hg, hge⟩
          exact ⟨g, hg.1, hge⟩
        rw [← sl3_eq_lieAlgSet_SL3] at hSL
        exact hSL
      refine ⟨htr, Subtype.ext ?_⟩
      change -Xᵀ = X
      have horth : ∀ t : ℝ, (NormedSpace.exp (t • X))ᵀ * NormedSpace.exp (t • X) = 1 := by
        intro t; rcases hX t with ⟨g, hg, hge⟩; rw [← hge]; exact hg.2
      have hskew : ∀ i j : Fin 3, X j i + X i j = 0 := by
        intro i j
        have hd_entry : ∀ a b : Fin 3,
            HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X) a b) (X a b) 0 := by
          intro a b
          have := hasDerivAt_matExp_entry X 0 a b
          simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using this
        have hd_sum : HasDerivAt
            (fun u : ℝ => ∑ k : Fin 3, NormedSpace.exp (u • X) k i * NormedSpace.exp (u • X) k j)
            (X j i + X i j) 0 := by
          have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
            (hd_entry k i).mul (hd_entry k j))
          simp only [zero_smul, NormedSpace.exp_zero] at hd
          exact hd.congr_deriv (by
            rw [Fin.sum_univ_three]
            fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring)
        have hconst : (fun u : ℝ =>
            ∑ k : Fin 3, NormedSpace.exp (u • X) k i * NormedSpace.exp (u • X) k j) =
            fun _ => (1 : Mat3) i j := by
          ext u
          have hu := congrFun (congrFun (horth u) i) j
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using hu
        rw [hconst] at hd_sum
        exact hd_sum.unique (hasDerivAt_const 0 ((1 : Mat3) i j))
      ext i j
      simp only [Matrix.neg_apply, Matrix.transpose_apply]
      linarith [hskew i j]
    · rintro ⟨hX, hth⟩ t
      have hskew : -Xᵀ = X := congrArg Subtype.val hth
      have hdet : (NormedSpace.exp (t • X)).det = 1 :=
        det_matExp_eq_one_of_trace_zero hX t
      have horth : (NormedSpace.exp (t • X))ᵀ * NormedSpace.exp (t • X) = 1 := by
        rw [← Matrix.exp_transpose, Matrix.transpose_smul, show Xᵀ = -X by
          have := congrArg Neg.neg hskew; simpa using this]
        rw [smul_neg, matExp_neg_mul]
      refine ⟨⟨NormedSpace.exp (t • X), NormedSpace.exp (-(t • X)),
        matExp_mul_neg _, matExp_neg_mul _⟩, ⟨hdet, horth⟩, rfl⟩

/-! ### Section 5: Simplicity of `SL3` (hence every lattice in `SL3` is irreducible) -/

def pCycMat : Mat3 := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
def pCycInvMat : Mat3 := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
def pSwapMat : Mat3 := ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
def pSwapInvMat : Mat3 := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]]

def pCycGL : GL (Fin 3) ℝ :=
  ⟨pCycMat, pCycInvMat,
    by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
        simp [pCycMat, pCycInvMat],
    by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
        simp [pCycMat, pCycInvMat]⟩

def pSwapGL : GL (Fin 3) ℝ :=
  ⟨pSwapMat, pSwapInvMat,
    by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
        simp [pSwapMat, pSwapInvMat],
    by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
        simp [pSwapMat, pSwapInvMat]⟩

lemma pCycGL_mem_SL3 : pCycGL ∈ SL3 := by
  change pCycMat.det = 1; rw [det3_eq]; simp [pCycMat]

lemma pSwapGL_mem_SL3 : pSwapGL ∈ SL3 := by
  change pSwapMat.det = 1; rw [det3_eq]; simp [pSwapMat]

lemma normal_eq_SL3_of_elem02 (N : Subgroup (GL (Fin 3) ℝ)) (hN_le : N ≤ SL3)
    (hN_norm : ∀ g ∈ SL3, ∀ h ∈ N, g * h * g⁻¹ ∈ N)
    (h02_one : elemGL (by decide : (0 : Fin 3) ≠ 2) 1 ∈ N) : N = SL3 := by
  have h02_any : ∀ c : ℝ, elemGL (by decide : (0 : Fin 3) ≠ 2) c ∈ N := by
    intro c
    by_cases hc : c = 0
    · subst hc
      have : elemGL (by decide : (0 : Fin 3) ≠ 2) 0 = 1 := by
        apply Units.ext; ext i j; simp [coe_elemGL, elemMat, Matrix.single]
      rw [this]; exact N.one_mem
    · let d : GL (Fin 3) ℝ :=
        ⟨Matrix.diagonal ![c, c⁻¹, 1], Matrix.diagonal ![c⁻¹, c, 1],
          by ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Matrix.diagonal, hc],
          by ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Matrix.diagonal, hc]⟩
      have hd_SL3 : d ∈ SL3 := by
        change (Matrix.diagonal ![c, c⁻¹, 1]).det = 1
        rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [hc]
      have hconj : d * elemGL (by decide : (0 : Fin 3) ≠ 2) 1 * d⁻¹ =
          elemGL (by decide : (0 : Fin 3) ≠ 2) c := by
        apply Units.ext
        change Matrix.diagonal ![c, c⁻¹, 1] * elemMat 0 2 1 * Matrix.diagonal ![c⁻¹, c, 1] =
          elemMat 0 2 c
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [elemMat, Matrix.single, Matrix.mul_apply, Matrix.diagonal, hc]
      rw [← hconj]
      exact hN_norm d hd_SL3 _ h02_one
  have h10_any : ∀ c : ℝ, elemGL (by decide : (1 : Fin 3) ≠ 0) c ∈ N := by
    intro c
    have hconj : pCycGL * elemGL (by decide : (0 : Fin 3) ≠ 2) c * pCycGL⁻¹ =
        elemGL (by decide : (1 : Fin 3) ≠ 0) c := by
      apply Units.ext
      change pCycMat * elemMat 0 2 c * pCycInvMat = elemMat 1 0 c
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [pCycMat, pCycInvMat, elemMat, Matrix.single]
    rw [← hconj]; exact hN_norm pCycGL pCycGL_mem_SL3 _ (h02_any c)
  have h21_any : ∀ c : ℝ, elemGL (by decide : (2 : Fin 3) ≠ 1) c ∈ N := by
    intro c
    have hconj : pCycGL * elemGL (by decide : (1 : Fin 3) ≠ 0) c * pCycGL⁻¹ =
        elemGL (by decide : (2 : Fin 3) ≠ 1) c := by
      apply Units.ext
      change pCycMat * elemMat 1 0 c * pCycInvMat = elemMat 2 1 c
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [pCycMat, pCycInvMat, elemMat, Matrix.single]
    rw [← hconj]; exact hN_norm pCycGL pCycGL_mem_SL3 _ (h10_any c)
  have h12_any : ∀ c : ℝ, elemGL (by decide : (1 : Fin 3) ≠ 2) c ∈ N := by
    intro c
    have hconj : pSwapGL * elemGL (by decide : (0 : Fin 3) ≠ 2) c * pSwapGL⁻¹ =
        elemGL (by decide : (1 : Fin 3) ≠ 2) c := by
      apply Units.ext
      change pSwapMat * elemMat 0 2 c * pSwapInvMat = elemMat 1 2 c
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [pSwapMat, pSwapInvMat, elemMat, Matrix.single]
    rw [← hconj]; exact hN_norm pSwapGL pSwapGL_mem_SL3 _ (h02_any c)
  have h20_any : ∀ c : ℝ, elemGL (by decide : (2 : Fin 3) ≠ 0) c ∈ N := by
    intro c
    have hconj : pCycGL * elemGL (by decide : (1 : Fin 3) ≠ 2) c * pCycGL⁻¹ =
        elemGL (by decide : (2 : Fin 3) ≠ 0) c := by
      apply Units.ext
      change pCycMat * elemMat 1 2 c * pCycInvMat = elemMat 2 0 c
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [pCycMat, pCycInvMat, elemMat, Matrix.single]
    rw [← hconj]; exact hN_norm pCycGL pCycGL_mem_SL3 _ (h12_any c)
  have h01_any : ∀ c : ℝ, elemGL (by decide : (0 : Fin 3) ≠ 1) c ∈ N := by
    intro c
    have hconj : pCycGL * elemGL (by decide : (2 : Fin 3) ≠ 0) c * pCycGL⁻¹ =
        elemGL (by decide : (0 : Fin 3) ≠ 1) c := by
      apply Units.ext
      change pCycMat * elemMat 2 0 c * pCycInvMat = elemMat 0 1 c
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [pCycMat, pCycInvMat, elemMat, Matrix.single]
    rw [← hconj]; exact hN_norm pCycGL pCycGL_mem_SL3 _ (h20_any c)
  apply eq_SL3_of_elemGL_mem N hN_le
  intro i j hij c
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01_any c
  · exact h02_any c
  · exact h10_any c
  · exact absurd rfl hij
  · exact h12_any c
  · exact h20_any c
  · exact h21_any c
  · exact absurd rfl hij

private lemma SL3_exists_nonscalar (g : GL (Fin 3) ℝ) (hgSL : g ∈ SL3) (hg1 : g ≠ 1) :
    ∃ v : Fin 3 → ℝ, ¬ ∃ c : ℝ, (g : Mat3) *ᵥ v = c • v := by
  by_contra hall; push Not at hall
  rcases hall ![1, 0, 0] with ⟨c0, hc0⟩
  rcases hall ![0, 1, 0] with ⟨c1, hc1⟩
  rcases hall ![0, 0, 1] with ⟨c2, hc2⟩
  rcases hall ![1, 1, 0] with ⟨c01, hc01⟩
  rcases hall ![1, 0, 1] with ⟨c02, hc02⟩
  have hm0 : ∀ i, (g : Mat3) i 0 = if i = 0 then c0 else 0 := by
    intro i; have := congrFun hc0 i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hm1 : ∀ i, (g : Mat3) i 1 = if i = 1 then c1 else 0 := by
    intro i; have := congrFun hc1 i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hm2 : ∀ i, (g : Mat3) i 2 = if i = 2 then c2 else 0 := by
    intro i; have := congrFun hc2 i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hc01_0 : c0 = c01 := by
    have := congrFun hc01 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hm0, hm1, hm2] using this
  have hc01_1 : c1 = c01 := by
    have := congrFun hc01 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hm0, hm1, hm2] using this
  have hc02_0 : c0 = c02 := by
    have := congrFun hc02 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hm0, hm1, hm2] using this
  have hc02_2 : c2 = c02 := by
    have := congrFun hc02 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hm0, hm1, hm2] using this
  have hdet : c0 ^ 3 = 1 := by
    have hd : (g : Mat3).det = 1 := hgSL
    rw [det3_eq] at hd
    simp only [hm0, hm1, hm2] at hd
    simp at hd
    have hc1 : c1 = c0 := by linarith
    have hc2 : c2 = c0 := by linarith
    rw [hc1, hc2] at hd
    nlinarith
  have hc0_eq : c0 = 1 := by nlinarith [sq_nonneg (c0 + 1 / 2)]
  apply hg1; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [hm0, hm1, hm2] <;> linarith

private lemma SL3_comm_with_transv (h : GL (Fin 3) ℝ)
    (hh_row2 : ∀ j : Fin 3, (h : Mat3) 2 j = if j = 2 then 1 else 0) (w0 w1 : ℝ) :
    h * (elemGL (by decide : (0 : Fin 3) ≠ 2) w0 * elemGL (by decide : (1 : Fin 3) ≠ 2) w1) *
      h⁻¹ *
      (elemGL (by decide : (0 : Fin 3) ≠ 2) w0 * elemGL (by decide : (1 : Fin 3) ≠ 2) w1)⁻¹ =
    elemGL (by decide : (0 : Fin 3) ≠ 2) (((h : Mat3) 0 0 - 1) * w0 + (h : Mat3) 0 1 * w1) *
    elemGL (by decide : (1 : Fin 3) ≠ 2) ((h : Mat3) 1 0 * w0 + ((h : Mat3) 1 1 - 1) * w1) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hhinv_row2 : ∀ j : Fin 3, ((h⁻¹ : GL (Fin 3) ℝ) : Mat3) 2 j = if j = 2 then 1 else 0 := by
    have hmul : (h : Mat3) * ((h⁻¹ : GL (Fin 3) ℝ) : Mat3) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    intro j
    have h2j := congrFun (congrFun hmul 2) j
    rw [Matrix.mul_apply, Fin.sum_univ_three, hh_row2 0, hh_row2 1, hh_row2 2] at h2j
    simpa [Matrix.one_apply, eq_comm] using h2j
  apply Units.ext
  have hstep : ((h * (elemGL h02 w0 * elemGL h12 w1) * h⁻¹ : GL (Fin 3) ℝ) : Mat3) =
      1 + Matrix.of (fun i j =>
        if j = 2 then ((h : Mat3) i 0 * w0 + (h : Mat3) i 1 * w1) else 0) := by
    have hm1 : (elemGL h02 w0 * elemGL h12 w1 : GL (Fin 3) ℝ).1 =
        1 + Matrix.of (fun i j =>
          if j = 2 then (if i = 0 then w0 else if i = 1 then w1 else 0) else 0) := by
      ext i j; simp only [Units.val_mul, coe_elemGL, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [elemMat, Matrix.single]
    change (h : Mat3) * (elemGL h02 w0 * elemGL h12 w1 : GL (Fin 3) ℝ).1 *
      ((h⁻¹ : GL (Fin 3) ℝ) : Mat3) = _
    rw [hm1, mul_add, add_mul, mul_one]
    have h1 : (h : Mat3) * ((h⁻¹ : GL (Fin 3) ℝ) : Mat3) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [h1]; congr 1; ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, hhinv_row2]
    fin_cases j <;> simp
  have hinv2 : ((elemGL h02 w0 * elemGL h12 w1)⁻¹ : GL (Fin 3) ℝ).1 =
      1 + Matrix.of (fun i j =>
        if j = 2 then (if i = 0 then -w0 else if i = 1 then -w1 else 0) else 0) := by
    rw [_root_.mul_inv_rev]
    ext i j; simp only [Units.val_mul, coe_elemGL_inv, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [elemMat, Matrix.single]
  change ((h * (elemGL h02 w0 * elemGL h12 w1) * h⁻¹ : GL (Fin 3) ℝ) : Mat3) *
    ((elemGL h02 w0 * elemGL h12 w1)⁻¹ : GL (Fin 3) ℝ).1 = _
  rw [hstep, hinv2]
  ext i j
  simp only [Units.val_mul, coe_elemGL, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [elemMat, Matrix.single, hh_row2] <;> ring

private lemma SL3_conj_transv_to_elem02 (N : Subgroup (GL (Fin 3) ℝ))
    (hN_norm : ∀ g ∈ SL3, ∀ h ∈ N, g * h * g⁻¹ ∈ N)
    (z0 z1 : ℝ) (hz : z0 ≠ 0 ∨ z1 ≠ 0)
    (hz_mem : elemGL (by decide : (0 : Fin 3) ≠ 2) z0 *
      elemGL (by decide : (1 : Fin 3) ≠ 2) z1 ∈ N) :
    elemGL (by decide : (0 : Fin 3) ≠ 2) 1 ∈ N := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hcase_z0 : z0 ≠ 0 → elemGL h02 1 ∈ N := by
    intro hz0
    let Qmat : Mat3 := ![![z0⁻¹, 0, 0], ![-z1, z0, 0], ![0, 0, 1]]
    let Qinv : Mat3 := ![![z0, 0, 0], ![z1, z0⁻¹, 0], ![0, 0, 1]]
    let Q : GL (Fin 3) ℝ :=
      ⟨Qmat, Qinv,
        by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
            (simp [Qmat, Qinv, hz0]; try ring),
        by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
            (simp [Qmat, Qinv, hz0]; try ring)⟩
    have hQ_SL : Q ∈ SL3 := by
      change Qmat.det = 1; rw [det3_eq]; simp [Qmat, hz0]
    have hconj : Q * (elemGL h02 z0 * elemGL h12 z1) * Q⁻¹ = elemGL h02 1 := by
      apply Units.ext
      change Qmat * (elemMat 0 2 z0 * elemMat 1 2 z1) * Qinv = elemMat 0 2 1
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        (simp [Qmat, Qinv, elemMat, Matrix.single, hz0]; try ring)
    rw [← hconj]; exact hN_norm Q hQ_SL _ hz_mem
  rcases hz with hz0 | hz1
  · exact hcase_z0 hz0
  · by_cases hz0 : z0 = 0
    · subst hz0
      let Qmat : Mat3 := ![![0, z1⁻¹, 0], ![-z1, 0, 0], ![0, 0, 1]]
      let Qinv : Mat3 := ![![0, -z1⁻¹, 0], ![z1, 0, 0], ![0, 0, 1]]
      let Q : GL (Fin 3) ℝ :=
        ⟨Qmat, Qinv,
          by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
              (simp [Qmat, Qinv, hz1]; try ring),
          by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
              (simp [Qmat, Qinv, hz1]; try ring)⟩
      have hQ_SL : Q ∈ SL3 := by
        change Qmat.det = 1; rw [det3_eq]; simp [Qmat, hz1]
      have hconj : Q * (elemGL h02 0 * elemGL h12 z1) * Q⁻¹ = elemGL h02 1 := by
        apply Units.ext
        change Qmat * (elemMat 0 2 0 * elemMat 1 2 z1) * Qinv = elemMat 0 2 1
        ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [Qmat, Qinv, elemMat, Matrix.single, hz1]
      rw [← hconj]; exact hN_norm Q hQ_SL _ hz_mem
    · exact hcase_z0 hz0

lemma normal_eq_SL3_of_nontrivial_helper (N : Subgroup (GL (Fin 3) ℝ)) (hN_le : N ≤ SL3)
    (hN_norm : ∀ g ∈ SL3, ∀ h ∈ N, g * h * g⁻¹ ∈ N)
    (g : GL (Fin 3) ℝ) (hgN : g ∈ N) (hg1 : g ≠ 1) :
    ∃ (z0 z1 : ℝ), (z0 ≠ 0 ∨ z1 ≠ 0) ∧
      elemGL (by decide : (0 : Fin 3) ≠ 2) z0 * elemGL (by decide : (1 : Fin 3) ≠ 2) z1 ∈ N := by
  have hgSL : g ∈ SL3 := hN_le hgN
  rcases SL3_exists_nonscalar g hgSL hg1 with ⟨v, hv⟩
  let w : Fin 3 → ℝ := (g : Mat3) *ᵥ v
  let u : Fin 3 → ℝ := fun i => match i with
    | 0 => v 1 * w 2 - v 2 * w 1
    | 1 => v 2 * w 0 - v 0 * w 2
    | 2 => v 0 * w 1 - v 1 * w 0
  have hu_nz : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 > 0 := by
    have hu_ne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra h0; push Not at h0
      have hu0 : v 1 * w 2 - v 2 * w 1 = 0 := h0.1
      have hu1 : v 2 * w 0 - v 0 * w 2 = 0 := h0.2.1
      have hu2 : v 0 * w 1 - v 1 * w 0 = 0 := h0.2.2
      have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hv0; push Not at hv0
        apply hv; refine ⟨0, ?_⟩
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0.1, hv0.2.1, hv0.2.2]
      rcases hv_ne with h0v | h1v | h2v
      · apply hv; refine ⟨w 0 / v 0, ?_⟩
        ext i; fin_cases i <;> simp [w] <;> field_simp [h0v] <;> linarith
      · apply hv; refine ⟨w 1 / v 1, ?_⟩
        ext i; fin_cases i <;> simp [w] <;> field_simp [h1v] <;> linarith
      · apply hv; refine ⟨w 2 / v 2, ?_⟩
        ext i; fin_cases i <;> simp [w] <;> field_simp [h2v] <;> linarith
    rcases hu_ne with h | h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  let d : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
  have hd_ne : d ≠ 0 := ne_of_gt hu_nz
  let Pmat : Mat3 :=
    Matrix.of fun i j => match j with
      | 0 => v i
      | 1 => w i
      | 2 => d⁻¹ * u i
  have hP_det : Pmat.det = 1 := by
    rw [det3_eq]
    simp only [Pmat, Matrix.of_apply]
    field_simp [hd_ne]
    dsimp only [d, u]
    ring
  let P : GL (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat (by rw [hP_det]; norm_num)
  have hP_SL : P ∈ SL3 := hP_det
  let g₁ : GL (Fin 3) ℝ := P⁻¹ * g * P
  have hg₁N : g₁ ∈ N := by
    have : P⁻¹ * g * P = P⁻¹ * g * (P⁻¹)⁻¹ := by simp
    dsimp only [g₁]; rw [this]; exact hN_norm P⁻¹ (SL3.inv_mem hP_SL) g hgN
  have hg₁_col0 : ∀ i : Fin 3, (g₁ : Mat3) i 0 = if i = 1 then 1 else 0 := by
    have hmul : (g : Mat3) *ᵥ (Pmat *ᵥ ![1, 0, 0]) = Pmat *ᵥ ![0, 1, 0] := by
      have h1 : Pmat *ᵥ ![1, 0, 0] = v := by
        ext i; simp [Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h2 : Pmat *ᵥ ![0, 1, 0] = w := by
        ext i; simp [Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [h1, h2]
    have hmul' : (g₁ : Mat3) *ᵥ ![1, 0, 0] = ![0, 1, 0] := by
      have hPval : (P : Mat3) = Pmat := rfl
      calc (g₁ : Mat3) *ᵥ ![1, 0, 0]
          = ((P⁻¹ : GL (Fin 3) ℝ) : Mat3) *ᵥ ((g : Mat3) *ᵥ (Pmat *ᵥ ![1, 0, 0])) := by
            simp [g₁, hPval, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((P⁻¹ : GL (Fin 3) ℝ) : Mat3) *ᵥ ((P : Mat3) *ᵥ ![0, 1, 0]) := by rw [hmul, hPval]
        _ = ![0, 1, 0] := by
            rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, Matrix.one_mulVec]
    intro i; have := congrFun hmul' i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  let h : GL (Fin 3) ℝ := g₁ * elemGL h01 1 * g₁⁻¹ * (elemGL h01 1)⁻¹
  have hhN : h ∈ N := by
    have hconj : g₁ * (elemGL h01 1 * g₁⁻¹ * (elemGL h01 1)⁻¹) = h := by simp [h, mul_assoc]
    rw [← hconj]
    exact N.mul_mem hg₁N (hN_norm (elemGL h01 1) (elemGL_mem_SL3 h01 1) g₁⁻¹ (N.inv_mem hg₁N))
  have hh_row2 : ∀ j : Fin 3, (h : Mat3) 2 j = if j = 2 then 1 else 0 := by
    have hmid : ((g₁ * elemGL h01 1 * g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) =
        1 + Matrix.of (fun i j => (g₁ : Mat3) i 0 * ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) 1 j) := by
      have h1 : (g₁ : Mat3) * elemMat 0 1 1 * ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) =
          (g₁ : Mat3) * ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) +
          (g₁ : Mat3) * Matrix.single 0 1 1 * ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) := by
        simp [elemMat, mul_add, add_mul]
      have h2 : (g₁ : Mat3) * ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      change (g₁ : Mat3) * elemMat 0 1 1 * ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) = _
      rw [h1, h2]
      congr 1; ext i j
      simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
    have hmid_row2 : ∀ k : Fin 3, ((g₁ * elemGL h01 1 * g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) 2 k =
        if k = 2 then 1 else 0 := by
      intro k; rw [hmid]; simp [hg₁_col0 2, Matrix.one_apply, eq_comm]
    intro j
    change (((g₁ * elemGL h01 1 * g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) * elemMat 0 1 (-1)) 2 j = _
    rw [Matrix.mul_apply, Fin.sum_univ_three, hmid_row2 0, hmid_row2 1, hmid_row2 2]
    fin_cases j <;> simp [elemMat, Matrix.single]
  have hh_ne1 : h ≠ 1 := by
    intro h1
    have hv1 : (h : Mat3) *ᵥ ![1, 1, 0] = ![1, 1, 0] := by rw [h1, Units.val_one, Matrix.one_mulVec]
    have hv2 : (h : Mat3) *ᵥ ![1, 1, 0] = ![0, 1, 0] := by
      have he1 : elemMat 0 1 (-1) *ᵥ ![1, 1, 0] = ![0, 1, 0] := by
        ext i; fin_cases i <;>
          simp [elemMat, Matrix.single, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hg1_inv : ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) *ᵥ ![0, 1, 0] = ![1, 0, 0] := by
        have hcol : (g₁ : Mat3) *ᵥ ![1, 0, 0] = ![0, 1, 0] := by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hg₁_col0]
        calc ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) *ᵥ ![0, 1, 0]
            = ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) *ᵥ ((g₁ : Mat3) *ᵥ ![1, 0, 0]) := by rw [hcol]
          _ = ![1, 0, 0] := by
              rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
                Units.val_one, Matrix.one_mulVec]
      have he2 : elemMat 0 1 1 *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
        ext i; fin_cases i <;>
          simp [elemMat, Matrix.single, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hcol : (g₁ : Mat3) *ᵥ ![1, 0, 0] = ![0, 1, 0] := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hg₁_col0]
      change ((g₁ : Mat3) * elemMat 0 1 1 * ((g₁⁻¹ : GL (Fin 3) ℝ) : Mat3) *
        elemMat 0 1 (-1)) *ᵥ ![1, 1, 0] = _
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, he1, hg1_inv, he2, hcol]
    have h0 := congrFun (hv1.symm.trans hv2) 0
    norm_num at h0
  have htransv : ∃ (z0 z1 : ℝ), (z0 ≠ 0 ∨ z1 ≠ 0) ∧
      elemGL (by decide : (0 : Fin 3) ≠ 2) z0 * elemGL (by decide : (1 : Fin 3) ≠ 2) z1 ∈ N := by
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    by_cases hA : (h : Mat3) 0 0 = 1 ∧ (h : Mat3) 0 1 = 0 ∧ (h : Mat3) 1 0 = 0 ∧ (h : Mat3) 1 1 = 1
    · rcases hA with ⟨h00, h01', h10', h11⟩
      have hz : (h : Mat3) 0 2 ≠ 0 ∨ (h : Mat3) 1 2 ≠ 0 := by
        by_contra hz0; push Not at hz0
        apply hh_ne1; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h01', h10', h11, hz0.1, hz0.2, hh_row2]
      refine ⟨(h : Mat3) 0 2, (h : Mat3) 1 2, hz, ?_⟩
      have heq : elemGL h02 ((h : Mat3) 0 2) * elemGL h12 ((h : Mat3) 1 2) = h := by
        apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [coe_elemGL, elemMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three,
            h00, h01', h10', h11, hh_row2]
      rw [heq]; exact hhN
    · have hcomm_mem : ∀ w0 w1 : ℝ,
          elemGL h02 (((h : Mat3) 0 0 - 1) * w0 + (h : Mat3) 0 1 * w1) *
          elemGL h12 ((h : Mat3) 1 0 * w0 + ((h : Mat3) 1 1 - 1) * w1) ∈ N := by
        intro w0 w1
        rw [← SL3_comm_with_transv h hh_row2 w0 w1]
        have huSL : elemGL h02 w0 * elemGL h12 w1 ∈ SL3 :=
          SL3.mul_mem (elemGL_mem_SL3 h02 w0) (elemGL_mem_SL3 h12 w1)
        have hrew : h * (elemGL h02 w0 * elemGL h12 w1) * h⁻¹ * (elemGL h02 w0 * elemGL h12 w1)⁻¹ =
            h * ((elemGL h02 w0 * elemGL h12 w1) * h⁻¹ * (elemGL h02 w0 * elemGL h12 w1)⁻¹) := by
          simp [mul_assoc]
        rw [hrew]
        exact N.mul_mem hhN (hN_norm _ huSL h⁻¹ (N.inv_mem hhN))
      by_cases h0 : (h : Mat3) 0 0 ≠ 1 ∨ (h : Mat3) 1 0 ≠ 0
      · refine ⟨(h : Mat3) 0 0 - 1, (h : Mat3) 1 0, ?_, ?_⟩
        · rcases h0 with ha | hb
          · left; exact sub_ne_zero.mpr ha
          · right; exact hb
        · simpa using hcomm_mem 1 0
      · push Not at h0
        have h1 : (h : Mat3) 0 1 ≠ 0 ∨ (h : Mat3) 1 1 ≠ 1 := by
          by_contra h1'; push Not at h1'
          exact hA ⟨h0.1, h1'.1, h0.2, h1'.2⟩
        refine ⟨(h : Mat3) 0 1, (h : Mat3) 1 1 - 1, ?_, ?_⟩
        · rcases h1 with ha | hb
          · left; exact ha
          · right; exact sub_ne_zero.mpr hb
        · simpa using hcomm_mem 0 1
  exact htransv

lemma normal_eq_SL3_of_nontrivial (N : Subgroup (GL (Fin 3) ℝ)) (hN_le : N ≤ SL3)
    (hN_norm : ∀ g ∈ SL3, ∀ h ∈ N, g * h * g⁻¹ ∈ N)
    (g : GL (Fin 3) ℝ) (hgN : g ∈ N) (hg1 : g ≠ 1) : N = SL3 := by
  rcases normal_eq_SL3_of_nontrivial_helper N hN_le hN_norm g hgN hg1 with ⟨z0, z1, hz, hz_mem⟩
  exact normal_eq_SL3_of_elem02 N hN_le hN_norm
    (SL3_conj_transv_to_elem02 N hN_norm z0 z1 hz hz_mem)

lemma SL3_no_proper_Lie_normal (N : Subgroup (GL (Fin 3) ℝ)) (hN_le : N ≤ SL3)
    (hN_norm : ∀ g ∈ SL3, ∀ h ∈ N, g * h * g⁻¹ ∈ N)
    (hX : ∃ X ∈ lieAlgSet N, X ≠ 0) (hY : ∃ Y ∈ lieAlgSet SL3, Y ∉ lieAlgSet N) : False := by
  rcases hX with ⟨X, hXN, hX0⟩
  have hex_ne1 : ∃ g ∈ N, g ≠ 1 := by
    by_contra hall; push Not at hall
    have hconst : ∀ t : ℝ, NormedSpace.exp (t • X) = 1 := by
      intro t; rcases hXN t with ⟨g, hgN, hge⟩
      rw [← hge, hall g hgN, Units.val_one]
    have hX_zero : X = 0 := by
      ext i j
      have hd := hasDerivAt_matExp_entry X 0 i j
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
      have hc : (fun u : ℝ => NormedSpace.exp (u • X) i j) = fun _ => (1 : Mat3) i j := by
        ext u; rw [hconst u]
      rw [hc] at hd
      exact hd.unique (hasDerivAt_const 0 ((1 : Mat3) i j))
    exact hX0 hX_zero
  rcases hex_ne1 with ⟨g, hgN, hg1⟩
  have hNeq : N = SL3 := normal_eq_SL3_of_nontrivial N hN_le hN_norm g hgN hg1
  rcases hY with ⟨Y, hYSL, hYN⟩
  rw [hNeq] at hYN
  exact hYN hYSL


abbrev Mat3Q := Matrix (Fin 3) (Fin 3) ℚ
abbrev Mat3Z := Matrix (Fin 3) (Fin 3) ℤ

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The mod-7 upper-triangular subgroup `H₇ ≤ SL₃(𝔽₇)` with diagonal `(t, t², t³)`. -/
def inH7 (M : Matrix (Fin 3) (Fin 3) (ZMod 7)) : Prop :=
  M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
  ∃ t : ZMod 7, t ≠ 0 ∧ M 0 0 = t ∧ M 1 1 = t ^ 2 ∧ M 2 2 = t ^ 3

/-- The integer congruence subgroup `Γ_ℤ ≤ SL₃(ℤ)`. -/
def inGammaZ (Z : Mat3Z) : Prop :=
  Z.det = 1 ∧
  Z.map (Int.castRingHom (ZMod 3)) = 1 ∧
  inH7 (Z.map (Int.castRingHom (ZMod 7)))

/-! ### 7-adic valuation `v7 : ℚ → WithTop ℤ` and mod-7 reduction `red7` -/

noncomputable def v7 (q : ℚ) : WithTop ℤ :=
  if q = 0 then ⊤ else (padicValRat 7 q : ℤ)

lemma v7_zero : v7 0 = ⊤ := if_pos rfl

lemma v7_ne_zero {q : ℚ} (hq : q ≠ 0) : v7 q = (padicValRat 7 q : ℤ) := if_neg hq

lemma v7_one : v7 1 = (0 : ℤ) := by
  rw [v7_ne_zero one_ne_zero, padicValRat.one]

lemma v7_neg (q : ℚ) : v7 (-q) = v7 q := by
  by_cases hq : q = 0
  · simp [hq, v7_zero]
  · rw [v7_ne_zero (neg_ne_zero.mpr hq), v7_ne_zero hq, padicValRat.neg]

lemma v7_mul (a b : ℚ) : v7 (a * b) = v7 a + v7 b := by
  by_cases ha : a = 0
  · simp [ha, v7_zero]
  · by_cases hb : b = 0
    · simp [hb, v7_zero]
    · rw [v7_ne_zero (mul_ne_zero ha hb), v7_ne_zero ha, v7_ne_zero hb,
        padicValRat.mul ha hb, WithTop.coe_add]

lemma v7_inv (a : ℚ) (ha : a ≠ 0) : v7 a⁻¹ = (-(padicValRat 7 a) : ℤ) := by
  rw [v7_ne_zero (inv_ne_zero ha), padicValRat.inv]

lemma v7_pow7 (n : ℕ) : v7 ((7 : ℚ) ^ n) = (n : WithTop ℤ) := by
  induction n with
  | zero => simp [v7_one]
  | succ k ih =>
    rw [pow_succ, v7_mul, ih, v7_ne_zero (by norm_num : (7 : ℚ) ≠ 0),
      show padicValRat 7 (7 : ℚ) = 1 from by
        simpa using padicValRat.self (p := 7) (by decide : 1 < 7)]
    norm_cast

lemma v7_zpow7 (k : ℤ) : v7 ((7 : ℚ) ^ k) = (k : WithTop ℤ) := by
  cases k with
  | ofNat n =>
    simpa [zpow_natCast] using v7_pow7 n
  | negSucc n =>
    rw [zpow_negSucc, v7_inv ((7 : ℚ) ^ (n + 1)) (pow_ne_zero _ (by norm_num))]
    have hp := v7_pow7 (n + 1)
    rw [v7_ne_zero (pow_ne_zero _ (by norm_num))] at hp
    have hpi : padicValRat 7 ((7 : ℚ) ^ (n + 1)) = ((n + 1 : ℕ) : ℤ) :=
      WithTop.coe_injective hp
    rw [hpi]
    norm_cast

lemma v7_add_ge {a b : ℚ} {k : ℤ}
    (ha : (k : WithTop ℤ) ≤ v7 a) (hb : (k : WithTop ℤ) ≤ v7 b) :
    (k : WithTop ℤ) ≤ v7 (a + b) := by
  by_cases hab : a + b = 0
  · rw [hab, v7_zero]; exact le_top
  · by_cases ha0 : a = 0
    · simpa [ha0] using hb
    · by_cases hb0 : b = 0
      · simpa [hb0] using ha
      · rw [v7_ne_zero ha0] at ha
        rw [v7_ne_zero hb0] at hb
        rw [v7_ne_zero hab]
        exact WithTop.coe_le_coe.mpr
          ((le_min (WithTop.coe_le_coe.mp ha) (WithTop.coe_le_coe.mp hb)).trans
            (padicValRat.min_le_padicValRat_add hab))

lemma v7_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℚ) {k : ℤ}
    (hf : ∀ i ∈ s, (k : WithTop ℤ) ≤ v7 (f i)) :
    (k : WithTop ℤ) ≤ v7 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v7_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact v7_add_ge (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma v7_int_nonneg (z : ℤ) : ((0 : ℤ) : WithTop ℤ) ≤ v7 (z : ℚ) := by
  by_cases hz : z = 0
  · simp [hz, v7_zero]
  · rw [v7_ne_zero (Int.cast_ne_zero.mpr hz), padicValRat.of_int]
    exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg _)

lemma v7_int_ge_one_of_dvd {z : ℤ} (h : (7 : ℤ) ∣ z) : ((1 : ℤ) : WithTop ℤ) ≤ v7 (z : ℚ) := by
  rcases h with ⟨k, rfl⟩
  rw [Int.cast_mul, Int.cast_ofNat, v7_mul]
  have h7 : v7 (7 : ℚ) = ((1 : ℤ) : WithTop ℤ) := by simpa using v7_zpow7 1
  rw [h7]
  calc ((1 : ℤ) : WithTop ℤ) = (1 : ℤ) + (0 : ℤ) := by norm_num
    _ ≤ (1 : ℤ) + v7 (k : ℚ) := add_le_add_right (v7_int_nonneg k) _

lemma v7_int_ge_two_of_dvd49 {z : ℤ} (h : (49 : ℤ) ∣ z) : ((2 : ℤ) : WithTop ℤ) ≤ v7 (z : ℚ) := by
  rcases h with ⟨k, rfl⟩
  rw [Int.cast_mul, Int.cast_ofNat, v7_mul]
  have h49 : v7 (49 : ℚ) = ((2 : ℤ) : WithTop ℤ) := by
    have : (49 : ℚ) = (7 : ℚ) ^ (2 : ℤ) := by norm_num
    rw [this, v7_zpow7 2]
  rw [h49]
  calc ((2 : ℤ) : WithTop ℤ) = (2 : ℤ) + (0 : ℤ) := by norm_num
    _ ≤ (2 : ℤ) + v7 (k : ℚ) := add_le_add_right (v7_int_nonneg k) _

lemma v7_three : v7 (3 : ℚ) = ((0 : ℤ) : WithTop ℤ) := by
  rw [v7_ne_zero (by norm_num)]
  have h : padicValRat 7 (3 : ℚ) = 0 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by decide), Nat.cast_zero]
  rw [h]

lemma v7_twentyone : v7 (21 : ℚ) = ((1 : ℤ) : WithTop ℤ) := by
  have : (21 : ℚ) = (7 : ℚ) * (3 : ℚ) := by norm_num
  rw [this, v7_mul, show v7 (7 : ℚ) = ((1 : ℤ) : WithTop ℤ) from by simpa using v7_zpow7 1,
    v7_three]
  norm_num

lemma padicValRat_eq_num_sub_den {q : ℚ} (hq : q ≠ 0) :
    padicValRat 7 q = (padicValNat 7 q.num.natAbs : ℤ) - (padicValNat 7 q.den : ℤ) := by
  have hnum : (q.num : ℚ) ≠ 0 := by
    intro h0; exact hq (Rat.num_eq_zero.mp (Int.cast_eq_zero.mp h0))
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  conv_lhs => rw [← Rat.num_div_den q]
  rw [padicValRat.div hnum hden, padicValRat.of_int, padicValRat.of_nat]
  rfl

lemma not_seven_dvd_den_of_v7_nonneg {q : ℚ} (hq : ((0 : ℤ) : WithTop ℤ) ≤ v7 q) :
    ¬ (7 ∣ q.den) := by
  by_cases h0 : q = 0
  · simp [h0]
  · rw [v7_ne_zero h0, WithTop.coe_le_coe] at hq
    intro hdvd
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hndvd_num : ¬ (7 ∣ q.num.natAbs) := by
      intro hn
      have h7 : 7 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hn hdvd
      rw [hcop.gcd_eq_one] at h7
      norm_num at h7
    have hnum_zero : padicValNat 7 q.num.natAbs = 0 :=
      padicValNat.eq_zero_of_not_dvd hndvd_num
    have hden_pos : 0 < padicValNat 7 q.den :=
      one_le_padicValNat_of_dvd q.den_nz hdvd
    have hval := padicValRat_eq_num_sub_den h0
    omega

lemma seven_dvd_num_iff_v7_ge_one {q : ℚ} (hq : ((0 : ℤ) : WithTop ℤ) ≤ v7 q) :
    ((7 : ℤ) ∣ q.num) ↔ ((1 : ℤ) : WithTop ℤ) ≤ v7 q := by
  by_cases h0 : q = 0
  · simp [h0, v7_zero]
  · have hndvd : ¬ (7 ∣ q.den) := not_seven_dvd_den_of_v7_nonneg hq
    have hden0 : padicValNat 7 q.den = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    have hval : padicValRat 7 q = (padicValNat 7 q.num.natAbs : ℤ) := by
      rw [padicValRat_eq_num_sub_den h0, hden0, Nat.cast_zero, sub_zero]
    rw [v7_ne_zero h0, hval, WithTop.coe_le_coe]
    constructor
    · intro hd
      have hnat : 7 ∣ q.num.natAbs := Int.natCast_dvd.mp hd
      have hne : q.num.natAbs ≠ 0 := by
        intro hz; exact h0 (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
      have h1 : 1 ≤ padicValNat 7 q.num.natAbs := one_le_padicValNat_of_dvd hne hnat
      omega
    · intro h1
      have hp : 1 ≤ padicValNat 7 q.num.natAbs := by omega
      have hd : 7 ∣ q.num.natAbs := by
        by_contra hnd
        rw [padicValNat.eq_zero_of_not_dvd hnd] at hp
        omega
      exact Int.natCast_dvd.mpr hd

/-- Reduction `ℤ_(7) → ZMod 7`. -/
noncomputable def red7 (q : ℚ) : ZMod 7 :=
  (q.num : ZMod 7) * ((q.den : ZMod 7))⁻¹

lemma den_cast_zmod7_ne_zero {q : ℚ} (hq : ((0 : ℤ) : WithTop ℤ) ≤ v7 q) :
    (q.den : ZMod 7) ≠ 0 := by
  intro h0
  have hd : 7 ∣ q.den := (ZMod.natCast_eq_zero_iff q.den 7).mp h0
  exact not_seven_dvd_den_of_v7_nonneg hq hd

lemma red7_int (z : ℤ) : red7 (z : ℚ) = (z : ZMod 7) := by
  simp [red7]

lemma red7_eq_zero_iff {q : ℚ} (hq : ((0 : ℤ) : WithTop ℤ) ≤ v7 q) :
    red7 q = 0 ↔ ((1 : ℤ) : WithTop ℤ) ≤ v7 q := by
  have hden := den_cast_zmod7_ne_zero hq
  rw [← seven_dvd_num_iff_v7_ge_one hq, red7, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 7).mp h
    · exact absurd (inv_eq_zero.mp h) hden
  · intro hd
    left
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 7).mpr hd

lemma red7_add {a b : ℚ} (ha : ((0 : ℤ) : WithTop ℤ) ≤ v7 a)
    (hb : ((0 : ℤ) : WithTop ℤ) ≤ v7 b) :
    red7 (a + b) = red7 a + red7 b := by
  have hab : ((0 : ℤ) : WithTop ℤ) ≤ v7 (a + b) := v7_add_ge ha hb
  have hda := den_cast_zmod7_ne_zero ha
  have hdb := den_cast_zmod7_ne_zero hb
  have hdab := den_cast_zmod7_ne_zero hab
  have hq : ((a + b).num : ℚ) * (a.den : ℚ) * (b.den : ℚ) =
      ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by
    have h1 := Rat.num_div_den (a + b)
    have h2 := Rat.num_div_den a
    have h3 := Rat.num_div_den b
    have hda' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hdb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hdab' : ((a + b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).den_nz
    have hsum : ((a + b).num : ℚ) / ((a + b).den : ℚ) =
        (a.num : ℚ) / (a.den : ℚ) + (b.num : ℚ) / (b.den : ℚ) := by
      rw [h1, h2, h3]
    field_simp [hda', hdb', hdab'] at hsum
    linarith
  have hz : (a + b).num * (a.den : ℤ) * (b.den : ℤ) =
      (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) * ((a + b).den : ℤ) := by
    exact_mod_cast hq
  have hmod : ((a + b).num : ZMod 7) * (a.den : ZMod 7) * (b.den : ZMod 7) =
      ((a.num : ZMod 7) * (b.den : ZMod 7) + (b.num : ZMod 7) * (a.den : ZMod 7)) *
        ((a + b).den : ZMod 7) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 7) hz
  unfold red7
  field_simp [hda, hdb, hdab]
  linear_combination hmod

lemma red7_mul {a b : ℚ} (ha : ((0 : ℤ) : WithTop ℤ) ≤ v7 a)
    (hb : ((0 : ℤ) : WithTop ℤ) ≤ v7 b) :
    red7 (a * b) = red7 a * red7 b := by
  have hab : ((0 : ℤ) : WithTop ℤ) ≤ v7 (a * b) := by
    rw [v7_mul]; exact add_nonneg ha hb
  have hda := den_cast_zmod7_ne_zero ha
  have hdb := den_cast_zmod7_ne_zero hb
  have hdab := den_cast_zmod7_ne_zero hab
  have hq : ((a * b).num : ℚ) * (a.den : ℚ) * (b.den : ℚ) =
      (a.num : ℚ) * (b.num : ℚ) * ((a * b).den : ℚ) := by
    have h1 := Rat.num_div_den (a * b)
    have h2 := Rat.num_div_den a
    have h3 := Rat.num_div_den b
    have hda' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hdb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hdab' : ((a * b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a * b).den_nz
    have hprod : ((a * b).num : ℚ) / ((a * b).den : ℚ) =
        ((a.num : ℚ) / (a.den : ℚ)) * ((b.num : ℚ) / (b.den : ℚ)) := by
      rw [h1, h2, h3]
    field_simp [hda', hdb', hdab'] at hprod
    linarith
  have hz : (a * b).num * (a.den : ℤ) * (b.den : ℤ) =
      a.num * b.num * ((a * b).den : ℤ) := by
    exact_mod_cast hq
  have hmod : ((a * b).num : ZMod 7) * (a.den : ZMod 7) * (b.den : ZMod 7) =
      (a.num : ZMod 7) * (b.num : ZMod 7) * ((a * b).den : ZMod 7) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 7) hz
  unfold red7
  field_simp [hda, hdb, hdab]
  linear_combination hmod

lemma red7_sub {a b : ℚ} (ha : ((0 : ℤ) : WithTop ℤ) ≤ v7 a)
    (hb : ((0 : ℤ) : WithTop ℤ) ≤ v7 b) :
    red7 (a - b) = red7 a - red7 b := by
  have hnb : ((0 : ℤ) : WithTop ℤ) ≤ v7 (-b) := by rwa [v7_neg]
  have hneg : red7 (-b) = -red7 b := by
    have h1 : (-1 : ℚ) = ((-1 : ℤ) : ℚ) := by norm_num
    have := red7_mul (a := (-1 : ℚ)) (b := b) (by rw [h1]; exact v7_int_nonneg (-1)) hb
    rw [neg_one_mul, h1, red7_int, Int.cast_neg, Int.cast_one, neg_one_mul] at this
    exact this
  rw [sub_eq_add_neg, red7_add ha hnb, hneg, sub_eq_add_neg]

lemma red7_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ((0 : ℤ) : WithTop ℤ) ≤ v7 (f i)) :
    red7 (∑ i ∈ s, f i) = ∑ i ∈ s, red7 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [red7]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hrest : ((0 : ℤ) : WithTop ℤ) ≤ v7 (∑ i ∈ s, f i) :=
      v7_sum_ge s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [red7_add (hf a (Finset.mem_insert_self a s)) hrest,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ### Explicit element `D0 ∈ Γ_ℤ` and its properties -/

def D0 : Mat3Z :=
  ![![2992, 397047, 21609], ![-1323, -175565, -9555], ![0, -147, -8]]

lemma D0_det : D0.det = 1 := by
  rw [Matrix.det_fin_three]; decide

lemma D0_inGammaZ : inGammaZ D0 := by
  refine ⟨D0_det, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · refine ⟨by decide, by decide, by decide, (3 : ZMod 7), by decide,
      by decide, by decide, by decide⟩

def N0 : Mat3Z := D0.adjugateᵀ

lemma N0_mul_D0T : D0ᵀ * N0 = 1 := by
  have h := Matrix.adjugate_mul D0
  rw [D0_det, one_smul] at h
  have ht := congrArg Matrix.transpose h
  simpa [N0, Matrix.transpose_mul] using ht

lemma N0_det : N0.det = 1 := by
  have h := congrArg Matrix.det N0_mul_D0T
  rw [Matrix.det_mul, Matrix.det_transpose, D0_det, one_mul, Matrix.det_one] at h
  exact h

lemma N0_mod7 : N0.map (Int.castRingHom (ZMod 7)) = Matrix.diagonal ![5, 4, 6] := by
  have h1 : (D0ᵀ).map (Int.castRingHom (ZMod 7)) * N0.map (Int.castRingHom (ZMod 7)) = 1 := by
    rw [← Matrix.map_mul, N0_mul_D0T]; simp
  have hD0T : (D0ᵀ).map (Int.castRingHom (ZMod 7)) = Matrix.diagonal ![3, 2, 6] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hD0T] at h1
  have hinv : Matrix.diagonal (![5, 4, 6] : Fin 3 → ZMod 7) * Matrix.diagonal ![3, 2, 6] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  calc N0.map (Int.castRingHom (ZMod 7))
      = 1 * N0.map (Int.castRingHom (ZMod 7)) := (one_mul _).symm
    _ = (Matrix.diagonal ![5, 4, 6] * Matrix.diagonal ![3, 2, 6]) *
          N0.map (Int.castRingHom (ZMod 7)) := by rw [hinv]
    _ = Matrix.diagonal ![5, 4, 6] *
          (Matrix.diagonal ![3, 2, 6] * N0.map (Int.castRingHom (ZMod 7))) := Matrix.mul_assoc _ _ _
    _ = Matrix.diagonal ![5, 4, 6] := by rw [h1, mul_one]

lemma N0_offdiag_dvd49 {i j : Fin 3} (hij : i ≠ j) : (49 : ℤ) ∣ N0 i j := by
  have h1 : (D0ᵀ).map (Int.castRingHom (ZMod 49)) * N0.map (Int.castRingHom (ZMod 49)) = 1 := by
    rw [← Matrix.map_mul, N0_mul_D0T]; simp
  have hD0T : (D0ᵀ).map (Int.castRingHom (ZMod 49)) = Matrix.diagonal ![3, 2, 41] := by
    ext a b; fin_cases a <;> fin_cases b <;> decide
  rw [hD0T] at h1
  have hinv : Matrix.diagonal (![33, 25, 6] : Fin 3 → ZMod 49) *
      Matrix.diagonal ![3, 2, 41] = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> decide
  have hN49 : N0.map (Int.castRingHom (ZMod 49)) = Matrix.diagonal ![33, 25, 6] := by
    calc N0.map (Int.castRingHom (ZMod 49))
        = (Matrix.diagonal ![33, 25, 6] * Matrix.diagonal ![3, 2, 41]) *
            N0.map (Int.castRingHom (ZMod 49)) := by rw [hinv, one_mul]
      _ = Matrix.diagonal ![33, 25, 6] := by rw [Matrix.mul_assoc, h1, mul_one]
  have h0 : (N0 i j : ZMod 49) = 0 := by
    have := congrFun (congrFun hN49 i) j
    simpa [Matrix.diagonal, hij] using this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (N0 i j) 49).mp h0

/-! ### Weight function and the main 7-adic contradiction -/

def wt (a b : Fin 3) : ℤ := if b < a then 1 else 0

def elemMatZ (i j : Fin 3) (c : ℤ) : Mat3Z :=
  1 + Matrix.single i j c

lemma elemMatZ_inGammaZ {i j : Fin 3} (hij : i ≠ j) {c : ℤ}
    (hc3 : (3 : ℤ) ∣ c) (hc7 : j < i → (7 : ℤ) ∣ c) : inGammaZ (elemMatZ i j c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    fin_cases i <;> fin_cases j <;> simp_all [elemMatZ, Matrix.single]
  · ext a b
    have h0 : (c : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mpr hc3
    simp [elemMatZ, Matrix.single, h0, Matrix.one_apply]
  · have hlow : ∀ a b : Fin 3, b < a → ((elemMatZ i j c) a b : ZMod 7) = 0 := by
      intro a b hba
      simp only [elemMatZ, Matrix.add_apply, Matrix.one_apply, Matrix.single,
        ne_of_gt hba, ↓reduceIte, zero_add]
      by_cases h : i = a ∧ j = b
      · rcases h with ⟨rfl, rfl⟩
        simp [(ZMod.intCast_zmod_eq_zero_iff_dvd c 7).mpr (hc7 hba)]
      · simp [h]
    refine ⟨hlow 1 0 (by decide), hlow 2 0 (by decide), hlow 2 1 (by decide),
      (1 : ZMod 7), by decide, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.map_apply, Int.coe_castRingHom, elemMatZ, Matrix.add_apply,
        Matrix.one_apply, Matrix.single]
      fin_cases i <;> fin_cases j <;> simp_all

lemma charpoly_upper3 {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R)
    (h10 : X 1 0 = 0) (h20 : X 2 0 = 0) (h21 : X 2 1 = 0) :
    X.charpoly = (Polynomial.X - Polynomial.C (X 0 0)) *
      (Polynomial.X - Polynomial.C (X 1 1)) * (Polynomial.X - Polynomial.C (X 2 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, Matrix.diagonal, h10, h20, h21]

lemma hbox_of_conj (A : Mat3Q) (hAdet : A.det ≠ 0)
    (hconj : ∀ Z : Mat3Z, inGammaZ Z →
      ∃ W : Mat3Z, inGammaZ W ∧
        A * (Z.adjugateᵀ.map (Int.cast : ℤ → ℚ)) = (W.map (Int.cast : ℤ → ℚ)) * A) :
    ∀ (i j a b : Fin 3), i ≠ j →
      ((wt a b - wt i j : ℤ) : WithTop ℤ) ≤ v7 (A a j) + v7 (A⁻¹ i b) := by
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet)
  intro i j a b hij
  let c : ℤ := if i < j then 3 else 21
  have hZ : inGammaZ (elemMatZ i j c) :=
    elemMatZ_inGammaZ hij
      (by dsimp [c]; split_ifs <;> decide)
      (fun hji => by dsimp [c]; rw [if_neg (not_lt.mpr (le_of_lt hji))]; decide)
  rcases hconj (elemMatZ i j c) hZ with ⟨W, hW, hAW⟩
  have hadj : (elemMatZ i j c).adjugateᵀ = elemMatZ j i (-c) := by
    have hmul2 : (elemMatZ i j c)ᵀ * (elemMatZ i j c).adjugateᵀ = 1 := by
      have h1 := Matrix.adjugate_mul (elemMatZ i j c)
      rw [hZ.1, one_smul] at h1
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h1
    have hleft : elemMatZ j i (-c) * (elemMatZ i j c)ᵀ = 1 := by
      ext x y
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      all_goals
        first | exact absurd rfl hij
              | (fin_cases x <;> fin_cases y <;>
                  (simp [elemMatZ, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three]; try ring))
    calc (elemMatZ i j c).adjugateᵀ
        = (elemMatZ j i (-c) * (elemMatZ i j c)ᵀ) * (elemMatZ i j c).adjugateᵀ := by
          rw [hleft, one_mul]
      _ = elemMatZ j i (-c) * ((elemMatZ i j c)ᵀ * (elemMatZ i j c).adjugateᵀ) :=
          Matrix.mul_assoc _ _ _
      _ = elemMatZ j i (-c) := by rw [hmul2, mul_one]
  rw [hadj] at hAW
  have hW_eq : W.map (Int.cast : ℤ → ℚ) =
      1 - (c : ℚ) • (A * Matrix.single j i (1 : ℚ) * A⁻¹) := by
    have h1 : A * (elemMatZ j i (-c)).map (Int.cast : ℤ → ℚ) * A⁻¹ =
        W.map (Int.cast : ℤ → ℚ) := by
      rw [hAW, Matrix.mul_assoc, hAAinv, mul_one]
    rw [← h1]
    have hmap : (elemMatZ j i (-c)).map (Int.cast : ℤ → ℚ) =
        1 - (c : ℚ) • Matrix.single j i (1 : ℚ) := by
      ext x y
      by_cases h : j = x ∧ i = y <;>
        simp [elemMatZ, Matrix.single, Matrix.one_apply, sub_eq_add_neg, h]
    rw [hmap, mul_sub, sub_mul, mul_one, hAAinv, Matrix.mul_smul, Matrix.smul_mul]
  have hentry : (c : ℚ) * (A a j * A⁻¹ i b) =
      ((1 : Mat3Z) a b - W a b : ℤ) := by
    have h := congrFun (congrFun hW_eq a) b
    have hsingle : (A * Matrix.single j i (1 : ℚ) * A⁻¹) a b = A a j * A⁻¹ i b := by
      simp only [Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk.symm])
        (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsingle] at h
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.one_apply_eq] at h ⊢
      push_cast
      linarith
    · simp only [Matrix.one_apply_ne hab] at h ⊢
      push_cast
      linarith
  have hv_rhs : ((wt a b : ℤ) : WithTop ℤ) ≤ v7 (((1 : Mat3Z) a b - W a b : ℤ) : ℚ) := by
    unfold wt
    split_ifs with hba
    · have h10 : (1 : Mat3Z) a b = 0 := by simp [ne_of_gt hba]
      rw [h10, zero_sub, Int.cast_neg, v7_neg]
      have hW7 : (W a b : ZMod 7) = 0 := by
        rcases hW.2.2 with ⟨h10, h20, h21, _⟩
        fin_cases a <;> fin_cases b <;> simp_all
      exact v7_int_ge_one_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (W a b) 7).mp hW7)
    · exact v7_int_nonneg _
  have hvc : v7 (c : ℚ) = ((wt i j : ℤ) : WithTop ℤ) := by
    unfold c wt
    by_cases h1 : i < j
    · have h2 : ¬ j < i := not_lt.mpr (le_of_lt h1)
      simp [h1, h2, v7_three]
    · have h2 : j < i := lt_of_le_of_ne (not_lt.mp h1) hij.symm
      simp [h1, h2, v7_twentyone]
  have hval := hv_rhs
  rw [← hentry, v7_mul, v7_mul, hvc] at hval
  cases hvA : v7 (A a j) with
  | top => simp
  | coe va =>
    cases hvI : v7 (A⁻¹ i b) with
    | top => simp
    | coe vi =>
      rw [hvA, hvI] at hval
      norm_cast at hval ⊢
      omega

lemma col_min_bounds (A : Mat3Q) (hAdet : A.det ≠ 0)
    (hbox : ∀ (i j a b : Fin 3), i ≠ j →
      ((wt a b - wt i j : ℤ) : WithTop ℤ) ≤ v7 (A a j) + v7 (A⁻¹ i b)) :
    ∃ c : Fin 3 → ℤ,
      (∀ j a : Fin 3, (c j : WithTop ℤ) ≤ v7 (A a j)) ∧
      (∀ j : Fin 3, ∃ a : Fin 3, v7 (A a j) = (c j : WithTop ℤ)) ∧
      c 0 ≤ c 1 ∧ c 1 ≤ c 2 ∧ c 2 ≤ c 0 + 1 := by
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet)
  have hcol_ne : ∀ j : Fin 3, ∃ a : Fin 3, A a j ≠ 0 := by
    intro j
    by_contra hall; push Not at hall
    have h1 := congrFun (congrFun hAinvA j) j
    simp [Matrix.mul_apply, hall] at h1
  have hrow_ne : ∀ i : Fin 3, ∃ b : Fin 3, A⁻¹ i b ≠ 0 := by
    intro i
    by_contra hall; push Not at hall
    have h1 := congrFun (congrFun hAinvA i) i
    simp [Matrix.mul_apply, hall] at h1
  have hc_ex : ∀ j : Fin 3, ∃ cj : ℤ, (∀ a : Fin 3, (cj : WithTop ℤ) ≤ v7 (A a j)) ∧
      ∃ a : Fin 3, v7 (A a j) = (cj : WithTop ℤ) := by
    intro j
    obtain ⟨a₀, ha₀⟩ := hcol_ne j
    obtain ⟨a, _, ha_min⟩ := Finset.exists_min_image Finset.univ (fun a => v7 (A a j))
      ⟨a₀, Finset.mem_univ a₀⟩
    have hne_top : v7 (A a j) ≠ ⊤ := by
      have hle : v7 (A a j) ≤ v7 (A a₀ j) := ha_min a₀ (Finset.mem_univ a₀)
      rw [v7_ne_zero ha₀] at hle
      intro htop; rw [htop] at hle; exact absurd hle (by simp)
    rcases WithTop.ne_top_iff_exists.mp hne_top with ⟨cj, hcj⟩
    exact ⟨cj, fun x => hcj ▸ ha_min x (Finset.mem_univ x), a, hcj.symm⟩
  have hr_ex : ∀ i : Fin 3, ∃ ri : ℤ, (∀ b : Fin 3, (ri : WithTop ℤ) ≤ v7 (A⁻¹ i b)) ∧
      ∃ b : Fin 3, v7 (A⁻¹ i b) = (ri : WithTop ℤ) := by
    intro i
    obtain ⟨b₀, hb₀⟩ := hrow_ne i
    obtain ⟨b, _, hb_min⟩ := Finset.exists_min_image Finset.univ (fun b => v7 (A⁻¹ i b))
      ⟨b₀, Finset.mem_univ b₀⟩
    have hne_top : v7 (A⁻¹ i b) ≠ ⊤ := by
      have hle : v7 (A⁻¹ i b) ≤ v7 (A⁻¹ i b₀) := hb_min b₀ (Finset.mem_univ b₀)
      rw [v7_ne_zero hb₀] at hle
      intro htop; rw [htop] at hle; exact absurd hle (by simp)
    rcases WithTop.ne_top_iff_exists.mp hne_top with ⟨ri, hri⟩
    exact ⟨ri, fun x => hri ▸ hb_min x (Finset.mem_univ x), b, hri.symm⟩
  choose c hc_le hc_att using hc_ex
  choose r hr_le hr_att using hr_ex
  have hrc : ∀ j : Fin 3, r j + c j ≤ 0 := by
    intro j
    have hsum : ((r j + c j : ℤ) : WithTop ℤ) ≤ v7 (1 : ℚ) := by
      have h1 : (1 : ℚ) = ∑ a : Fin 3, A⁻¹ j a * A a j := by
        have := congrFun (congrFun hAinvA j) j
        simpa [Matrix.mul_apply] using this.symm
      rw [h1]
      apply v7_sum_ge
      intro a _
      rw [v7_mul, WithTop.coe_add]
      exact add_le_add (hr_le j a) (hc_le j a)
    rw [v7_one] at hsum
    exact WithTop.coe_le_coe.mp hsum
  have hcdiff : ∀ i j : Fin 3, i ≠ j → c j - c i ≥ -wt i j := by
    intro i j hij
    rcases hc_att j with ⟨a, ha⟩
    rcases hr_att i with ⟨b, hb⟩
    have h := hbox i j a b hij
    rw [ha, hb] at h
    have hwt : 0 ≤ wt a b := by unfold wt; split_ifs <;> norm_num
    have h1 : wt a b - wt i j ≤ c j + r i := by norm_cast at h
    linarith [hrc i]
  have hc01 : c 0 ≤ c 1 := by
    have := hcdiff 0 1 (by decide); simp [wt] at this; linarith
  have hc12 : c 1 ≤ c 2 := by
    have := hcdiff 1 2 (by decide); simp [wt] at this; linarith
  have hc20 : c 2 ≤ c 0 + 1 := by
    have := hcdiff 2 0 (by decide); simp [wt] at this; linarith
  exact ⟨c, hc_le, hc_att, hc01, hc12, hc20⟩

lemma M_mod7_diag_eq_546 (A : Mat3Q) (hAdet : A.det ≠ 0) (M : Mat3Z) (hM : inGammaZ M)
    (hAM : A * (D0.adjugateᵀ.map (Int.cast : ℤ → ℚ)) = (M.map (Int.cast : ℤ → ℚ)) * A) :
    let M7 := M.map (Int.castRingHom (ZMod 7))
    M7 1 0 = 0 ∧ M7 2 0 = 0 ∧ M7 2 1 = 0 ∧ M7 0 0 = 5 ∧ M7 1 1 = 4 ∧ M7 2 2 = 6 := by
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet)
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet)
  have hchar_Q : (M.map (Int.cast : ℤ → ℚ)).charpoly = (N0.map (Int.cast : ℤ → ℚ)).charpoly := by
    have hMeq : M.map (Int.cast : ℤ → ℚ) = A * N0.map (Int.cast : ℤ → ℚ) * A⁻¹ := by
      change M.map (Int.cast : ℤ → ℚ) = A * D0.adjugateᵀ.map (Int.cast : ℤ → ℚ) * A⁻¹
      rw [hAM, Matrix.mul_assoc, hAAinv, mul_one]
    rw [hMeq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hAinvA, one_mul]
  have hchar_Z : M.charpoly = N0.charpoly := by
    have h1 := Matrix.charpoly_map M (Int.castRingHom ℚ)
    have h2 := Matrix.charpoly_map N0 (Int.castRingHom ℚ)
    have heq : Polynomial.map (Int.castRingHom ℚ) M.charpoly =
        Polynomial.map (Int.castRingHom ℚ) N0.charpoly := by
      rw [← h1, ← h2]; exact hchar_Q
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective heq
  have hchar_7 : (M.map (Int.castRingHom (ZMod 7))).charpoly =
      (N0.map (Int.castRingHom (ZMod 7))).charpoly := by
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hchar_Z]
  rcases hM.2.2 with ⟨hM10, hM20, hM21, t, ht0, hM00, hM11, hM22⟩
  have ht_eq5 : t = 5 := by
    have hMchar : (M.map (Int.castRingHom (ZMod 7))).charpoly =
        (Polynomial.X - Polynomial.C t) * (Polynomial.X - Polynomial.C (t ^ 2)) *
        (Polynomial.X - Polynomial.C (t ^ 3)) := by
      rw [charpoly_upper3 _ hM10 hM20 hM21, hM00, hM11, hM22]
    have hNchar : (N0.map (Int.castRingHom (ZMod 7))).charpoly =
        (Polynomial.X - Polynomial.C (5 : ZMod 7)) * (Polynomial.X - Polynomial.C (4 : ZMod 7)) *
        (Polynomial.X - Polynomial.C (6 : ZMod 7)) := by
      rw [N0_mod7, charpoly_upper3 _ (by decide) (by decide) (by decide)]
      simp
    rw [hMchar, hNchar] at hchar_7
    have heval := congrArg (Polynomial.eval (5 : ZMod 7)) hchar_7
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at heval
    have heval2 := congrArg (Polynomial.eval (4 : ZMod 7)) hchar_7
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at heval2
    fin_cases t
    all_goals first | rfl | (exfalso; revert heval heval2; decide)
  subst ht_eq5
  refine ⟨hM10, hM20, hM21, hM00, ?_, ?_⟩
  · rw [hM11]; decide
  · rw [hM22]; decide

lemma no_rational_conj (A : Mat3Q) (hAdet : A.det ≠ 0)
    (hconj : ∀ Z : Mat3Z, inGammaZ Z →
      ∃ W : Mat3Z, inGammaZ W ∧
        A * (Z.adjugateᵀ.map (Int.cast : ℤ → ℚ)) = (W.map (Int.cast : ℤ → ℚ)) * A) :
    False := by
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet)
  have hbox := hbox_of_conj A hAdet hconj
  rcases col_min_bounds A hAdet hbox with ⟨c, hc_le, hc_att, hc01, hc12, hc20⟩
  rcases hconj D0 D0_inGammaZ with ⟨M, hM, hAM⟩
  rcases M_mod7_diag_eq_546 A hAdet M hM hAM with ⟨hM10, hM20, hM21, hM00, hM11, hM22⟩
  -- Scaled matrix B_{a j} = 7^{-c j} * A_{a j} ∈ ℤ_(7)
  let B : Mat3Q := Matrix.of fun a j => (7 : ℚ) ^ (-c j) * A a j
  have hB_nonneg : ∀ a j : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ v7 (B a j) := by
    intro a j
    simp only [B, Matrix.of_apply, v7_mul, v7_zpow7]
    have hle := hc_le j a
    cases hv : v7 (A a j) with
    | top => simp
    | coe va =>
      rw [hv] at hle
      norm_cast at hle ⊢
      omega
  let B7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := Matrix.of fun a j => red7 (B a j)
  have hB7_col_ne : ∀ j : Fin 3, ∃ a : Fin 3, B7 a j ≠ 0 := by
    intro j
    rcases hc_att j with ⟨a, ha⟩
    refine ⟨a, fun h0 => ?_⟩
    have hv1 : ((1 : ℤ) : WithTop ℤ) ≤ v7 (B a j) := (red7_eq_zero_iff (hB_nonneg a j)).mp h0
    have hv0 : v7 (B a j) = ((0 : ℤ) : WithTop ℤ) := by
      simp only [B, Matrix.of_apply, v7_mul, v7_zpow7, ha]
      norm_cast; omega
    rw [hv0] at hv1
    norm_cast at hv1
  -- (M mod 7) * B7 = B7 * diag(5, 4, 6)
  have hMB7 : M.map (Int.castRingHom (ZMod 7)) * B7 = B7 * Matrix.diagonal ![5, 4, 6] := by
    ext a j
    have hLHS_Q : ∑ k : Fin 3, (M a k : ℚ) * B k j =
        ∑ k : Fin 3, B a k * ((7 : ℚ) ^ (c k - c j) * (N0 k j : ℚ)) := by
      have heq := congrFun (congrFun hAM a) j
      simp only [Matrix.mul_apply, Matrix.map_apply] at heq
      have hscale := congrArg (fun x => (7 : ℚ) ^ (-c j) * x) heq
      simp only [Finset.mul_sum] at hscale
      calc ∑ k : Fin 3, (M a k : ℚ) * B k j
          = ∑ k : Fin 3, (7 : ℚ) ^ (-c j) * ((M a k : ℚ) * A k j) := by
            apply Finset.sum_congr rfl; intro k _; simp only [B, Matrix.of_apply]; ring
        _ = ∑ k : Fin 3, (7 : ℚ) ^ (-c j) * (A a k * (N0 k j : ℚ)) := hscale.symm
        _ = ∑ k : Fin 3, B a k * ((7 : ℚ) ^ (c k - c j) * (N0 k j : ℚ)) := by
            apply Finset.sum_congr rfl; intro k _
            simp only [B, Matrix.of_apply]
            have hpow : (7 : ℚ) ^ (-c k) * (7 : ℚ) ^ (c k - c j) = (7 : ℚ) ^ (-c j) := by
              rw [← zpow_add₀ (by norm_num : (7 : ℚ) ≠ 0)]; congr 1; ring
            calc (7 : ℚ) ^ (-c j) * (A a k * (N0 k j : ℚ))
                = ((7 : ℚ) ^ (-c k) * (7 : ℚ) ^ (c k - c j)) * (A a k * (N0 k j : ℚ)) := by
                  rw [hpow]
              _ = ((7 : ℚ) ^ (-c k) * A a k) * ((7 : ℚ) ^ (c k - c j) * (N0 k j : ℚ)) := by ring
    have hterm_nonneg : ∀ k : Fin 3,
        ((0 : ℤ) : WithTop ℤ) ≤ v7 ((7 : ℚ) ^ (c k - c j) * (N0 k j : ℚ)) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp only [sub_self, zpow_zero, one_mul]; exact v7_int_nonneg _
      · rw [v7_mul, v7_zpow7]
        have h49 := v7_int_ge_two_of_dvd49 (N0_offdiag_dvd49 hkj)
        have hdiff : -1 ≤ c k - c j := by
          fin_cases k <;> fin_cases j <;> dsimp <;> omega
        cases hv : v7 (N0 k j : ℚ) with
        | top => simp
        | coe vn =>
          rw [hv] at h49; norm_cast at h49 ⊢; omega
    have hred_LHS : red7 (∑ k : Fin 3, (M a k : ℚ) * B k j) =
        (M.map (Int.castRingHom (ZMod 7)) * B7) a j := by
      rw [red7_sum _ _ (fun k _ => by
        rw [v7_mul]; exact add_nonneg (v7_int_nonneg _) (hB_nonneg k j))]
      simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, B7, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro k _
      rw [red7_mul (v7_int_nonneg _) (hB_nonneg k j), red7_int]
    have hred_RHS : red7 (∑ k : Fin 3, B a k * ((7 : ℚ) ^ (c k - c j) * (N0 k j : ℚ))) =
        (B7 * Matrix.diagonal (![5, 4, 6] : Fin 3 → ZMod 7)) a j := by
      rw [red7_sum _ _ (fun k _ => by
        rw [v7_mul]; exact add_nonneg (hB_nonneg a k) (hterm_nonneg k))]
      simp only [Matrix.mul_apply, B7, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro k _
      rw [red7_mul (hB_nonneg a k) (hterm_nonneg k)]
      congr 1
      by_cases hkj : k = j
      · subst hkj
        simp only [sub_self, zpow_zero, one_mul, red7_int]
        have := congrFun (congrFun N0_mod7 k) k
        simpa using this
      · have hv1 : ((1 : ℤ) : WithTop ℤ) ≤ v7 ((7 : ℚ) ^ (c k - c j) * (N0 k j : ℚ)) := by
          rw [v7_mul, v7_zpow7]
          have h49 := v7_int_ge_two_of_dvd49 (N0_offdiag_dvd49 hkj)
          have hdiff : -1 ≤ c k - c j := by fin_cases k <;> fin_cases j <;> dsimp <;> omega
          cases hv : v7 (N0 k j : ℚ) with
          | top => simp
          | coe vn => rw [hv] at h49; norm_cast at h49 ⊢; omega
        rw [(red7_eq_zero_iff (hterm_nonneg k)).mpr hv1]
        simp [Matrix.diagonal, hkj]
    rw [← hred_LHS, hLHS_Q, hred_RHS]
  -- Solve eigenvector equations in ZMod 7 to show B7 is upper-triangular with nonzero diagonal
  have hB7_eq : ∀ a j : Fin 3,
      (M.map (Int.castRingHom (ZMod 7)) * B7) a j = B7 a j * (![5, 4, 6] : Fin 3 → ZMod 7) j := by
    intro a j
    have h := congrFun (congrFun hMB7 a) j
    simpa [Matrix.mul_apply, Matrix.diagonal] using h
  have h20 : B7 2 0 = 0 := by
    have h := hB7_eq 2 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hM20, hM21, hM22, Matrix.cons_val_zero] at h
    have : ((6 : ZMod 7) - 5) * B7 2 0 = 0 := by linear_combination h
    have hne : ((6 : ZMod 7) - 5) ≠ 0 := by decide
    exact (mul_eq_zero.mp this).resolve_left hne
  have h10 : B7 1 0 = 0 := by
    have h := hB7_eq 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hM10, hM11, h20, Matrix.cons_val_zero] at h
    have : ((4 : ZMod 7) - 5) * B7 1 0 = 0 := by linear_combination h
    have hne : ((4 : ZMod 7) - 5) ≠ 0 := by decide
    exact (mul_eq_zero.mp this).resolve_left hne
  have h00 : B7 0 0 ≠ 0 := by
    rcases hB7_col_ne 0 with ⟨a, ha⟩
    fin_cases a
    · exact ha
    · exact absurd h10 ha
    · exact absurd h20 ha
  have h21 : B7 2 1 = 0 := by
    have h := hB7_eq 2 1
    rw [Matrix.mul_apply, Fin.sum_univ_three, hM20, hM21, hM22] at h
    simp at h
    have : ((6 : ZMod 7) - 4) * B7 2 1 = 0 := by linear_combination h
    have hne : ((6 : ZMod 7) - 4) ≠ 0 := by decide
    exact (mul_eq_zero.mp this).resolve_left hne
  have h11 : B7 1 1 ≠ 0 := by
    intro hb11
    have h01 : B7 0 1 = 0 := by
      have h := hB7_eq 0 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, hM00, hb11, h21] at h
      simp at h
      have : ((5 : ZMod 7) - 4) * B7 0 1 = 0 := by linear_combination h
      have hne : ((5 : ZMod 7) - 4) ≠ 0 := by decide
      exact (mul_eq_zero.mp this).resolve_left hne
    rcases hB7_col_ne 1 with ⟨a, ha⟩
    fin_cases a
    · exact absurd h01 ha
    · exact absurd hb11 ha
    · exact absurd h21 ha
  have h22 : B7 2 2 ≠ 0 := by
    intro hb22
    have h12 : B7 1 2 = 0 := by
      have h := hB7_eq 1 2
      rw [Matrix.mul_apply, Fin.sum_univ_three, hM10, hM11, hb22] at h
      simp at h
      have : ((4 : ZMod 7) - 6) * B7 1 2 = 0 := by linear_combination h
      have hne : ((4 : ZMod 7) - 6) ≠ 0 := by decide
      exact (mul_eq_zero.mp this).resolve_left hne
    have h02 : B7 0 2 = 0 := by
      have h := hB7_eq 0 2
      rw [Matrix.mul_apply, Fin.sum_univ_three, hM00, h12, hb22] at h
      simp at h
      have : ((5 : ZMod 7) - 6) * B7 0 2 = 0 := by linear_combination h
      have hne : ((5 : ZMod 7) - 6) ≠ 0 := by decide
      exact (mul_eq_zero.mp this).resolve_left hne
    rcases hB7_col_ne 2 with ⟨a, ha⟩
    fin_cases a
    · exact absurd h02 ha
    · exact absurd h12 ha
    · exact absurd hb22 ha
  -- v7 (A j j) = c j for all j, and v7 (A⁻¹ i i) = -c i for all i
  have hvB_diag : ∀ j : Fin 3, v7 (B j j) = ((0 : ℤ) : WithTop ℤ) := by
    intro j
    have hne : B7 j j ≠ 0 := by fin_cases j <;> assumption
    have hnot1 : ¬ (((1 : ℤ) : WithTop ℤ) ≤ v7 (B j j)) := fun h1 =>
      hne ((red7_eq_zero_iff (hB_nonneg j j)).mpr h1)
    have hge0 := hB_nonneg j j
    cases hv : v7 (B j j) with
    | top => exfalso; exact hnot1 (by rw [hv]; exact le_top)
    | coe vb =>
      rw [hv] at hge0 hnot1
      norm_cast at hge0 hnot1 ⊢
      omega
  have hvA_diag : ∀ j : Fin 3, v7 (A j j) = (c j : WithTop ℤ) := by
    intro j
    have hA_eq : A j j = (7 : ℚ) ^ (c j) * B j j := by
      simp only [B, Matrix.of_apply]
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (7 : ℚ) ≠ 0), add_neg_cancel, zpow_zero, one_mul]
    rw [hA_eq, v7_mul, v7_zpow7, hvB_diag j]
    norm_cast; omega
  -- Compute v7 (det B) = 0 and v7 (B⁻¹ i i) = 0
  have hvB_det0 : v7 B.det = ((0 : ℤ) : WithTop ℤ) := by
    have hm : ∀ x y z : ℚ, ((0 : ℤ) : WithTop ℤ) ≤ v7 x → ((0 : ℤ) : WithTop ℤ) ≤ v7 y →
        ((0 : ℤ) : WithTop ℤ) ≤ v7 z → ((0 : ℤ) : WithTop ℤ) ≤ v7 (x * y * z) := by
      intro x y z hx hy hz; rw [v7_mul, v7_mul]; exact add_nonneg (add_nonneg hx hy) hz
    have hsub : ∀ x y : ℚ, ((0 : ℤ) : WithTop ℤ) ≤ v7 x → ((0 : ℤ) : WithTop ℤ) ≤ v7 y →
        ((0 : ℤ) : WithTop ℤ) ≤ v7 (x - y) := fun x y hx hy => by
      rw [sub_eq_add_neg]; exact v7_add_ge hx (by rwa [v7_neg])
    have ht1 := hm _ _ _ (hB_nonneg 0 0) (hB_nonneg 1 1) (hB_nonneg 2 2)
    have ht2 := hm _ _ _ (hB_nonneg 0 0) (hB_nonneg 1 2) (hB_nonneg 2 1)
    have ht3 := hm _ _ _ (hB_nonneg 0 1) (hB_nonneg 1 0) (hB_nonneg 2 2)
    have ht4 := hm _ _ _ (hB_nonneg 0 1) (hB_nonneg 1 2) (hB_nonneg 2 0)
    have ht5 := hm _ _ _ (hB_nonneg 0 2) (hB_nonneg 1 0) (hB_nonneg 2 1)
    have ht6 := hm _ _ _ (hB_nonneg 0 2) (hB_nonneg 1 1) (hB_nonneg 2 0)
    have hs1 := hsub _ _ ht1 ht2
    have hs2 := hsub _ _ hs1 ht3
    have hs3 := v7_add_ge hs2 ht4
    have hs4 := v7_add_ge hs3 ht5
    have hdet_nonneg : ((0 : ℤ) : WithTop ℤ) ≤ v7 B.det := by
      rw [Matrix.det_fin_three]
      exact hsub _ _ hs4 ht6
    have hred_det : red7 B.det = B7.det := by
      have hrm : ∀ x y z : ℚ, ((0 : ℤ) : WithTop ℤ) ≤ v7 x → ((0 : ℤ) : WithTop ℤ) ≤ v7 y →
          ((0 : ℤ) : WithTop ℤ) ≤ v7 z → red7 (x * y * z) = red7 x * red7 y * red7 z := by
        intro x y z hx hy hz
        rw [red7_mul (by rw [v7_mul]; exact add_nonneg hx hy) hz, red7_mul hx hy]
      rw [Matrix.det_fin_three, Matrix.det_fin_three,
        red7_sub hs4 ht6, red7_add hs3 ht5, red7_add hs2 ht4, red7_sub hs1 ht3, red7_sub ht1 ht2,
        hrm _ _ _ (hB_nonneg 0 0) (hB_nonneg 1 1) (hB_nonneg 2 2),
        hrm _ _ _ (hB_nonneg 0 0) (hB_nonneg 1 2) (hB_nonneg 2 1),
        hrm _ _ _ (hB_nonneg 0 1) (hB_nonneg 1 0) (hB_nonneg 2 2),
        hrm _ _ _ (hB_nonneg 0 1) (hB_nonneg 1 2) (hB_nonneg 2 0),
        hrm _ _ _ (hB_nonneg 0 2) (hB_nonneg 1 0) (hB_nonneg 2 1),
        hrm _ _ _ (hB_nonneg 0 2) (hB_nonneg 1 1) (hB_nonneg 2 0)]
      rfl
    have hB7_det_ne : B7.det ≠ 0 := by
      rw [Matrix.det_fin_three, h10, h20, h21]
      simp [h00, h11, h22]
    have hnot1 : ¬ (((1 : ℤ) : WithTop ℤ) ≤ v7 B.det) := fun h1 =>
      hB7_det_ne (by rw [← hred_det]; exact (red7_eq_zero_iff hdet_nonneg).mpr h1)
    cases hv : v7 B.det with
    | top => exfalso; exact hnot1 (by rw [hv]; exact le_top)
    | coe vd => rw [hv] at hdet_nonneg hnot1; norm_cast at hdet_nonneg hnot1 ⊢; omega
  have hBdet_ne : B.det ≠ 0 := by
    intro h0; rw [h0, v7_zero] at hvB_det0; exact absurd hvB_det0 (by simp)
  have hAinv_eq : A⁻¹ = Matrix.diagonal (fun i => (7 : ℚ) ^ (-c i)) * B⁻¹ := by
    have hA_fac : A = B * Matrix.diagonal (fun j => (7 : ℚ) ^ (c j)) := by
      ext a j; simp only [B, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk])
        (fun hj => absurd (Finset.mem_univ j) hj)]
      simp only [↓reduceIte]
      rw [mul_comm, ← mul_assoc, ← zpow_add₀ (by norm_num : (7 : ℚ) ≠ 0),
        add_neg_cancel, zpow_zero, one_mul]
    have hmul : A * (Matrix.diagonal (fun i => (7 : ℚ) ^ (-c i)) * B⁻¹) = 1 := by
      rw [hA_fac, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal]
      have hd1 : Matrix.diagonal (fun i : Fin 3 => (7 : ℚ) ^ (c i) * (7 : ℚ) ^ (-c i)) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rw [← zpow_add₀ (by norm_num : (7 : ℚ) ≠ 0), add_neg_cancel, zpow_zero]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [hd1, one_mul, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet_ne)]
    calc A⁻¹ = A⁻¹ * 1 := (mul_one _).symm
      _ = A⁻¹ * (A * (Matrix.diagonal (fun i => (7 : ℚ) ^ (-c i)) * B⁻¹)) := by rw [hmul]
      _ = Matrix.diagonal (fun i => (7 : ℚ) ^ (-c i)) * B⁻¹ := by
          rw [← Matrix.mul_assoc, hAinvA, one_mul]
  have hvBinv_diag : ∀ i : Fin 3, v7 (B⁻¹ i i) = ((0 : ℤ) : WithTop ℤ) := by
    have hBinv_adj : B⁻¹ = (B.det)⁻¹ • B.adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    intro i
    rw [hBinv_adj, Matrix.smul_apply, smul_eq_mul, v7_mul]
    have hdetinv : v7 (B.det)⁻¹ = ((0 : ℤ) : WithTop ℤ) := by
      have := v7_mul B.det (B.det)⁻¹
      rw [mul_inv_cancel₀ hBdet_ne, v7_one, hvB_det0] at this
      cases hv : v7 (B.det)⁻¹ with
      | top => rw [hv] at this; exact absurd this (by simp)
      | coe v => rw [hv] at this; norm_cast at this ⊢; omega
    rw [hdetinv, show ((0 : ℤ) : WithTop ℤ) = 0 from rfl, zero_add]
    have hadj_eq : B.adjugate i i =
        match i with
        | 0 => B 1 1 * B 2 2 - B 1 2 * B 2 1
        | 1 => B 0 0 * B 2 2 - B 0 2 * B 2 0
        | 2 => B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
      fin_cases i <;>
        simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
    rw [hadj_eq]
    have hcase : ∀ (x y z w : ℚ),
        ((0 : ℤ) : WithTop ℤ) ≤ v7 x → ((0 : ℤ) : WithTop ℤ) ≤ v7 y →
        ((0 : ℤ) : WithTop ℤ) ≤ v7 z → ((0 : ℤ) : WithTop ℤ) ≤ v7 w →
        red7 x ≠ 0 → red7 y ≠ 0 → red7 w = 0 →
        v7 (x * y - z * w) = ((0 : ℤ) : WithTop ℤ) := by
      intro x y z w hx hy hz hw hrx hry hrw
      have hge : ((0 : ℤ) : WithTop ℤ) ≤ v7 (x * y - z * w) := by
        rw [sub_eq_add_neg]
        exact v7_add_ge (by rw [v7_mul]; exact add_nonneg hx hy)
          (by rw [v7_neg, v7_mul]; exact add_nonneg hz hw)
      have hred : red7 (x * y - z * w) = red7 x * red7 y := by
        rw [red7_sub (by rw [v7_mul]; exact add_nonneg hx hy)
          (by rw [v7_mul]; exact add_nonneg hz hw),
          red7_mul hx hy, red7_mul hz hw, hrw, mul_zero, sub_zero]
      have hne : red7 (x * y - z * w) ≠ 0 := by rw [hred]; exact mul_ne_zero hrx hry
      have hnot1 : ¬ (((1 : ℤ) : WithTop ℤ) ≤ v7 (x * y - z * w)) := fun h1 =>
        hne ((red7_eq_zero_iff hge).mpr h1)
      cases hv : v7 (x * y - z * w) with
      | top => exfalso; exact hnot1 (by rw [hv]; exact le_top)
      | coe v => rw [hv] at hge hnot1; norm_cast at hge hnot1 ⊢; omega
    fin_cases i
    · exact hcase _ _ _ _ (hB_nonneg 1 1) (hB_nonneg 2 2)
        (hB_nonneg 1 2) (hB_nonneg 2 1) h11 h22 h21
    · exact hcase _ _ _ _ (hB_nonneg 0 0) (hB_nonneg 2 2)
        (hB_nonneg 0 2) (hB_nonneg 2 0) h00 h22 h20
    · exact hcase _ _ _ _ (hB_nonneg 0 0) (hB_nonneg 1 1)
        (hB_nonneg 0 1) (hB_nonneg 1 0) h00 h11 h10
  have hvAinv_diag : ∀ i : Fin 3, v7 (A⁻¹ i i) = ((-c i : ℤ) : WithTop ℤ) := by
    intro i
    rw [hAinv_eq, Matrix.mul_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Matrix.diagonal, hk.symm])
      (fun hi => absurd (Finset.mem_univ i) hi)]
    rw [Matrix.diagonal_apply_eq, v7_mul, v7_zpow7, hvBinv_diag i]
    norm_cast
    omega
  -- Final contradiction: c 1 - c 0 ≥ 1, c 2 - c 1 ≥ 1, yet c 2 ≤ c 0 + 1
  have hstep1 : c 1 - c 0 ≥ 1 := by
    have h := hbox 0 1 1 0 (by decide)
    rw [hvA_diag 1, hvAinv_diag 0] at h
    have hw : wt 1 0 - wt 0 1 = 1 := by decide
    rw [hw] at h
    have h' : (1 : ℤ) ≤ c 1 + -c 0 := by exact_mod_cast h
    omega
  have hstep2 : c 2 - c 1 ≥ 1 := by
    have h := hbox 1 2 2 1 (by decide)
    rw [hvA_diag 2, hvAinv_diag 1] at h
    have hw : wt 2 1 - wt 1 2 = 1 := by decide
    rw [hw] at h
    have h' : (1 : ℤ) ≤ c 2 + -c 1 := by exact_mod_cast h
    omega
  omega


abbrev R9 := Fin 3 → Fin 3 → ℝ

lemma inGammaZ_one : inGammaZ 1 := by
  refine ⟨Matrix.det_one, by ext i j; simp [Matrix.one_apply], ?_⟩
  refine ⟨by decide, by decide, by decide, (1 : ZMod 7), by decide,
    by decide, by decide, by decide⟩

lemma inGammaZ_mul {Z₁ Z₂ : Mat3Z} (h₁ : inGammaZ Z₁) (h₂ : inGammaZ Z₂) :
    inGammaZ (Z₁ * Z₂) := by
  refine ⟨by rw [Matrix.det_mul, h₁.1, h₂.1, mul_one], ?_, ?_⟩
  · rw [Matrix.map_mul, h₁.2.1, h₂.2.1, mul_one]
  · rw [Matrix.map_mul]
    rcases h₁.2.2 with ⟨a10, a20, a21, t₁, ht₁, a00, a11, a22⟩
    rcases h₂.2.2 with ⟨b10, b20, b21, t₂, ht₂, b00, b11, b22⟩
    refine ⟨?_, ?_, ?_, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_three, a10, b20, b10]; simp
    · rw [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, b20]; simp
    · rw [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, b21]; simp
    · rw [Matrix.mul_apply, Fin.sum_univ_three, a00, b00, b10, b20]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, a10, a11, b11, b21]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22, b22]; ring

lemma inGammaZ_adjugate {Z : Mat3Z} (hZ : inGammaZ Z) : inGammaZ Z.adjugate := by
  have hmul : Z * Z.adjugate = 1 := by rw [Matrix.mul_adjugate, hZ.1, one_smul]
  have hdet : Z.adjugate.det = 1 := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hZ.1, one_mul, Matrix.det_one] at this; exact this
  have hmod3 : Z.adjugate.map (Int.castRingHom (ZMod 3)) = 1 := by
    have h1 : (Z * Z.adjugate).map (Int.castRingHom (ZMod 3)) = 1 := by
      rw [hmul]; ext i j; simp [Matrix.one_apply]
    rw [Matrix.map_mul, hZ.2.1, one_mul] at h1; exact h1
  have hmod7 : inH7 (Z.adjugate.map (Int.castRingHom (ZMod 7))) := by
    have h1 : Z.map (Int.castRingHom (ZMod 7)) * Z.adjugate.map (Int.castRingHom (ZMod 7)) = 1 := by
      rw [← Matrix.map_mul, hmul]; ext i j; simp [Matrix.one_apply]
    rcases hZ.2.2 with ⟨a10, a20, a21, t, ht, a00, a11, a22⟩
    let W := Z.adjugate.map (Int.castRingHom (ZMod 7))
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    have h20 : W 2 0 = 0 := by
      have h := congrFun (congrFun h1 2) 0
      rw [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22] at h
      simp only [zero_mul, zero_add, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0)] at h
      exact (mul_eq_zero.mp h).resolve_left ht3
    have h21 : W 2 1 = 0 := by
      have h := congrFun (congrFun h1 2) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22] at h
      simp only [zero_mul, zero_add, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1)] at h
      exact (mul_eq_zero.mp h).resolve_left ht3
    have h22 : W 2 2 = (t⁻¹) ^ 3 := by
      have h := congrFun (congrFun h1 2) 2
      rw [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22] at h
      simp only [zero_mul, zero_add, Matrix.one_apply_eq] at h
      calc W 2 2 = (t⁻¹) ^ 3 * (t ^ 3 * W 2 2) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, one_mul]
        _ = (t⁻¹) ^ 3 := by rw [h, mul_one]
    have h10 : W 1 0 = 0 := by
      have h := congrFun (congrFun h1 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_three, a10, a11] at h
      change 0 * W 0 0 + t ^ 2 * W 1 0 + Z.map (Int.castRingHom (ZMod 7)) 1 2 * W 2 0 = 0 at h
      rw [h20] at h; simp only [zero_mul, mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left ht2
    have h11 : W 1 1 = (t⁻¹) ^ 2 := by
      have h := congrFun (congrFun h1 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, a10, a11] at h
      change 0 * W 0 1 + t ^ 2 * W 1 1 + Z.map (Int.castRingHom (ZMod 7)) 1 2 * W 2 1 = 1 at h
      rw [h21] at h; simp only [zero_mul, mul_zero, zero_add, add_zero] at h
      calc W 1 1 = (t⁻¹) ^ 2 * (t ^ 2 * W 1 1) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, one_mul]
        _ = (t⁻¹) ^ 2 := by rw [h, mul_one]
    have h00 : W 0 0 = t⁻¹ := by
      have h := congrFun (congrFun h1 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_three, a00] at h
      change t * W 0 0 + Z.map (Int.castRingHom (ZMod 7)) 0 1 * W 1 0 +
        Z.map (Int.castRingHom (ZMod 7)) 0 2 * W 2 0 = 1 at h
      rw [h10, h20] at h; simp only [mul_zero, add_zero] at h
      calc W 0 0 = t⁻¹ * (t * W 0 0) := by rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
        _ = t⁻¹ := by rw [h, mul_one]
    exact ⟨h10, h20, h21, t⁻¹, inv_ne_zero ht, h00, h11, h22⟩
  exact ⟨hdet, hmod3, hmod7⟩

def Gamma : Subgroup (GL (Fin 3) ℝ) where
  carrier := {g | ∃ Z : Mat3Z, inGammaZ Z ∧ (g : Mat3) = Z.map (Int.castRingHom ℝ)}
  one_mem' := ⟨1, inGammaZ_one, by ext i j; simp [Matrix.one_apply]⟩
  mul_mem' := by
    rintro a b ⟨Z₁, h₁, ha⟩ ⟨Z₂, h₂, hb⟩
    exact ⟨Z₁ * Z₂, inGammaZ_mul h₁ h₂, by rw [Units.val_mul, ha, hb, Matrix.map_mul]⟩
  inv_mem' := by
    rintro a ⟨Z, hZ, ha⟩
    refine ⟨Z.adjugate, inGammaZ_adjugate hZ, ?_⟩
    have hmul : (a : Mat3) * Z.adjugate.map (Int.castRingHom ℝ) = 1 := by
      rw [ha, ← Matrix.map_mul, Matrix.mul_adjugate, hZ.1, one_smul]
      ext i j; simp [Matrix.one_apply]
    calc ((a⁻¹ : GL (Fin 3) ℝ) : Mat3)
        = ((a⁻¹ : GL (Fin 3) ℝ) : Mat3) * ((a : Mat3) * Z.adjugate.map (Int.castRingHom ℝ)) := by
          rw [hmul, mul_one]
      _ = (((a⁻¹ : GL (Fin 3) ℝ) : Mat3) * (a : Mat3)) * Z.adjugate.map (Int.castRingHom ℝ) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = Z.adjugate.map (Int.castRingHom ℝ) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

lemma Gamma_le_SL3 : Gamma ≤ SL3 := by
  rintro g ⟨Z, hZ, hg⟩
  change (g : Mat3).det = 1
  rw [hg]
  have h1 := (RingHom.map_det (Int.castRingHom ℝ) Z).symm
  simp only [RingHom.mapMatrix_apply, hZ.1, map_one] at h1
  exact h1

/-! ### Discreteness of `Gamma` -/

lemma discreteTopology_Gamma : DiscreteTopology ↥Gamma := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro γ
  let U : Set (GL (Fin 3) ℝ) :=
    ⋂ p : Fin 3 × Fin 3, {g | |(g : Mat3) p.1 p.2 - (γ.1 : Mat3) p.1 p.2| < (1 / 2 : ℝ)}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun p => ?_
    have hcont : Continuous (fun g : GL (Fin 3) ℝ => (g : Mat3) p.1 p.2) := by
      have h1 : Continuous (fun M : Mat3 => M p.1 p.2) :=
        (continuous_apply p.2).comp (continuous_apply p.1)
      exact h1.comp Units.continuous_val
    exact isOpen_lt ((hcont.sub continuous_const).abs) continuous_const
  have hpre : (Subtype.val : ↥Gamma → GL (Fin 3) ℝ) ⁻¹' U = {γ} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, U, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases g.2 with ⟨Zg, _, hZg⟩
      rcases γ.2 with ⟨Zγ, _, hZγ⟩
      apply Subtype.ext; apply Units.ext; rw [hZg, hZγ]; ext i j
      have hij := h (i, j)
      rw [hZg, hZγ] at hij
      simp only [Matrix.map_apply, Int.coe_castRingHom] at hij ⊢
      have hdiff : |((Zg i j - Zγ i j : ℤ) : ℝ)| < 1 / 2 := by push_cast; exact hij
      have hbounds := abs_lt.mp hdiff
      have hlt1 : (Zg i j - Zγ i j : ℤ) < 1 := by
        have hr : ((Zg i j - Zγ i j : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
          rw [Int.cast_one]; linarith
        exact_mod_cast hr
      have hgt1 : (-1 : ℤ) < Zg i j - Zγ i j := by
        have hr : ((-1 : ℤ) : ℝ) < ((Zg i j - Zγ i j : ℤ) : ℝ) := by
          rw [Int.cast_neg, Int.cast_one]; linarith
        exact_mod_cast hr
      have heq : Zg i j = Zγ i j := by omega
      rw [heq]
    · rintro rfl p
      simp
  rw [← hpre]
  exact hU_open.preimage continuous_subtype_val

/-! ### Minkowski Torsion-Freeness of `Gamma` (via `Γ(3)`) -/

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma mod3_prime_order_eq_one (Z : Mat3Z) (hmod3 : Z.map (Int.castRingHom (ZMod 3)) = 1)
    (p : ℕ) (hp : p.Prime) (hpow : Z ^ p = 1) : Z = 1 := by
  by_contra hZ1
  let B : Mat3Z := Z - 1
  have hB_ne : B ≠ 0 := sub_ne_zero.mpr hZ1
  have hB_dvd3 : ∀ i j : Fin 3, (3 : ℤ) ∣ B i j := by
    intro i j
    have h := congrFun (congrFun hmod3 i) j
    simp only [Matrix.map_apply, Int.coe_castRingHom] at h
    have h0 : ((B i j : ℤ) : ZMod 3) = 0 := by
      simp only [B, Matrix.sub_apply, Int.cast_sub, h]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (B i j) 3).mp h0
  let S : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun x => B x.1 x.2 ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hB_ne; ext i j
    by_contra hij
    have : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    rw [h] at this; exact Finset.notMem_empty _ this
  let valFn : Fin 3 × Fin 3 → ℕ := fun x => padicValNat 3 (B x.1 x.2).natAbs
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_min_image S valFn hS_ne
  let k : ℕ := valFn x₀
  have hBx₀_ne : B x₀.1 x₀.2 ≠ 0 := (Finset.mem_filter.mp hx₀_mem).2
  have hk_ge1 : 1 ≤ k := by
    have hd : 3 ∣ (B x₀.1 x₀.2).natAbs := Int.natCast_dvd.mp (hB_dvd3 x₀.1 x₀.2)
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hBx₀_ne) hd
  have hB_dvd_pow : ∀ i j : Fin 3, (3 : ℤ) ^ k ∣ B i j := by
    intro i j
    by_cases hij : B i j = 0
    · rw [hij]; exact dvd_zero _
    · have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle : k ≤ padicValNat 3 (B i j).natAbs := hx₀_min (i, j) hmem
      have hd1 : 3 ^ k ∣ 3 ^ padicValNat 3 (B i j).natAbs := Nat.pow_dvd_pow 3 hle
      have hd2 : 3 ^ padicValNat 3 (B i j).natAbs ∣ (B i j).natAbs := pow_padicValNat_dvd
      have hnat : 3 ^ k ∣ (B i j).natAbs := dvd_trans hd1 hd2
      exact_mod_cast Int.natCast_dvd.mpr hnat
  let C : Mat3Z := Matrix.of fun i j => B i j / (3 : ℤ) ^ k
  have hB_eq : B = (3 : ℤ) ^ k • C := by
    ext i j
    simp only [C, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hB_dvd_pow i j)).symm
  have hC_ndvd3 : ¬ ((3 : ℤ) ∣ C x₀.1 x₀.2) := by
    intro h3
    have hd : (3 : ℤ) ^ (k + 1) ∣ B x₀.1 x₀.2 := by
      rcases h3 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 := congrFun (congrFun hB_eq x₀.1) x₀.2
      simp only [Matrix.smul_apply, smul_eq_mul] at h1
      rw [h1, hm, pow_succ]; ring
    have hnat : 3 ^ (k + 1) ∣ (B x₀.1 x₀.2).natAbs := Int.natCast_dvd.mp (by exact_mod_cast hd)
    have hle : k + 1 ≤ padicValNat 3 (B x₀.1 x₀.2).natAbs :=
      (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hBx₀_ne)).mp hnat
    dsimp only [k, valFn] at hle
    omega
  have hZ_eq : Z = 1 + (3 : ℤ) ^ k • C := by
    have : Z = 1 + B := by simp [B]
    rw [this, hB_eq]
  by_cases hp3 : p = 3
  · subst hp3
    rw [hZ_eq] at hpow
    have hexp : (1 + (3 : ℤ) ^ k • C) ^ 3 =
        1 + ((3 : ℤ) ^ (k + 1)) • C + ((3 : ℤ) ^ (2 * k + 1)) • C ^ 2 +
          ((3 : ℤ) ^ (3 * k)) • C ^ 3 := by
      have h2 : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by rw [pow_succ, mul_comm]
      have h3 : (3 : ℤ) ^ (2 * k + 1) = 3 * ((3 : ℤ) ^ k * (3 : ℤ) ^ k) := by
        rw [pow_succ, two_mul, pow_add]; ring
      have h4 : (3 : ℤ) ^ (3 * k) = (3 : ℤ) ^ k * (3 : ℤ) ^ k * (3 : ℤ) ^ k := by
        rw [show 3 * k = k + k + k by omega, pow_add, pow_add]
      have hL3 : (1 + (3 : ℤ) ^ k • C) ^ 3 =
          (1 + (3 : ℤ) ^ k • C) * (1 + (3 : ℤ) ^ k • C) * (1 + (3 : ℤ) ^ k • C) := by
        rw [pow_succ, pow_succ, pow_one]
      have hC2 : C ^ 2 = C * C := sq C
      have hC3 : C ^ 3 = C * C * C := by rw [pow_succ, pow_succ, pow_one]
      rw [hL3, hC2, hC3, h2, h3, h4]
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp] at hpow
    have hzero : ((3 : ℤ) ^ (k + 1)) • C + ((3 : ℤ) ^ (2 * k + 1)) • C ^ 2 +
        ((3 : ℤ) ^ (3 * k)) • C ^ 3 = 0 := by
      have := congrArg (fun M : Mat3Z => M - 1) hpow
      simpa [add_assoc] using this
    have hent := congrFun (congrFun hzero x₀.1) x₀.2
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hent
    have hd2 : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (2 * k + 1) := pow_dvd_pow 3 (by omega)
    have hd3 : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (3 * k) := pow_dvd_pow 3 (by omega)
    have hd_sum : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (k + 1) * C x₀.1 x₀.2 := by
      have heq : (3 : ℤ) ^ (k + 1) * C x₀.1 x₀.2 =
          -((3 : ℤ) ^ (2 * k + 1) * (C ^ 2) x₀.1 x₀.2 + (3 : ℤ) ^ (3 * k) * (C ^ 3) x₀.1 x₀.2) := by
        linarith
      rw [heq]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hd2 _) (dvd_mul_of_dvd_left hd3 _))
    rcases hd_sum with ⟨m, hm⟩
    have h3 : (3 : ℤ) ∣ C x₀.1 x₀.2 := by
      refine ⟨m, ?_⟩
      have hne : (3 : ℤ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      apply mul_left_cancel₀ hne
      calc (3 : ℤ) ^ (k + 1) * C x₀.1 x₀.2 = (3 : ℤ) ^ (k + 2) * m := hm
        _ = (3 : ℤ) ^ (k + 1) * (3 * m) := by rw [pow_succ]; ring
    exact hC_ndvd3 h3
  · rw [hZ_eq] at hpow
    have hcomm : Commute ((3 : ℤ) ^ k • C) (1 : Mat3Z) := Commute.one_right _
    rw [add_comm, hcomm.add_pow] at hpow
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hsplit : ∑ r ∈ Finset.range (p + 1),
        (((3 : ℤ) ^ k • C) ^ r * (1 : Mat3Z) ^ (p - r) * (p.choose r : Mat3Z)) =
        1 + ((p : ℤ) * (3 : ℤ) ^ k) • C +
        ∑ r ∈ Finset.Ico 2 (p + 1),
          (((3 : ℤ) ^ k • C) ^ r * (1 : Mat3Z) ^ (p - r) * (p.choose r : Mat3Z)) := by
      have hr : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        pow_one, Nat.choose_one_right, add_assoc]
      congr 1; congr 1
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.natCast_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j (fun m _ hm => by simp [hm])
        (fun hj => absurd (Finset.mem_univ j) hj)]
      simp; ring
    rw [hsplit] at hpow
    have hzero : ((p : ℤ) * (3 : ℤ) ^ k) • C +
        ∑ r ∈ Finset.Ico 2 (p + 1),
          (((3 : ℤ) ^ k • C) ^ r * (1 : Mat3Z) ^ (p - r) * (p.choose r : Mat3Z)) = 0 := by
      have := congrArg (fun M : Mat3Z => M - 1) hpow
      simpa [add_assoc] using this
    have hent := congrFun (congrFun hzero x₀.1) x₀.2
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Matrix.sum_apply] at hent
    have hd_tail : (3 : ℤ) ^ (k + 1) ∣
        ∑ r ∈ Finset.Ico 2 (p + 1),
          (((3 : ℤ) ^ k • C) ^ r * (1 : Mat3Z) ^ (p - r) * (p.choose r : Mat3Z)) x₀.1 x₀.2 := by
      apply Finset.dvd_sum
      intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      have hpow_smul : ((3 : ℤ) ^ k • C) ^ r = ((3 : ℤ) ^ (k * r)) • C ^ r := by
        rw [smul_pow, ← pow_mul]
      rw [hpow_smul, one_pow, mul_one, Matrix.smul_mul]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hkr : k + 1 ≤ k * r := by nlinarith
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hkr) _
    have hd_lead : (3 : ℤ) ^ (k + 1) ∣ ((p : ℤ) * (3 : ℤ) ^ k) * C x₀.1 x₀.2 := by
      have heq : ((p : ℤ) * (3 : ℤ) ^ k) * C x₀.1 x₀.2 =
          -(∑ r ∈ Finset.Ico 2 (p + 1),
            (((3 : ℤ) ^ k • C) ^ r * (1 : Mat3Z) ^ (p - r) * (p.choose r : Mat3Z)) x₀.1 x₀.2) := by
        linarith
      rw [heq]; exact dvd_neg.mpr hd_tail
    rcases hd_lead with ⟨m, hm⟩
    have h3pC : (3 : ℤ) ∣ (p : ℤ) * C x₀.1 x₀.2 := by
      refine ⟨m, ?_⟩
      have hne : (3 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      apply mul_left_cancel₀ hne
      calc (3 : ℤ) ^ k * ((p : ℤ) * C x₀.1 x₀.2)
          = ((p : ℤ) * (3 : ℤ) ^ k) * C x₀.1 x₀.2 := by ring
        _ = (3 : ℤ) ^ (k + 1) * m := hm
        _ = (3 : ℤ) ^ k * (3 * m) := by rw [pow_succ]; ring
    have h3prime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    rcases h3prime.dvd_or_dvd h3pC with h3p | h3C
    · have hnat : 3 ∣ p := Int.natCast_dvd_natCast.mp h3p
      exact hp3 ((hp.dvd_iff_eq (by decide)).mp hnat)
    · exact hC_ndvd3 h3C

lemma Gamma_torsion_free : ∀ γ ∈ Gamma, ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro γ hγ m hm hpow
  induction m using Nat.strong_induction_on generalizing γ with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simpa using hpow
    · rcases Nat.exists_prime_and_dvd hm1 with ⟨p, hp, hpm⟩
      rcases hpm with ⟨k, rfl⟩
      have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun hk0 => by simp [hk0] at hm)
      have hk_lt : k < p * k := by nlinarith [hp.two_le]
      have hγk_mem : γ ^ k ∈ Gamma := Gamma.pow_mem hγ k
      have hγk_pow : (γ ^ k) ^ p = 1 := by rw [← pow_mul, mul_comm, hpow]
      rcases hγk_mem with ⟨Z, hZ, hZeq⟩
      have hZpow : Z ^ p = 1 := by
        have hR : (Z ^ p).map (Int.castRingHom ℝ) = (1 : Mat3Z).map (Int.castRingHom ℝ) := by
          rw [Matrix.map_pow, ← hZeq, ← Units.val_pow_eq_pow_val, hγk_pow, Units.val_one]
          ext i j; simp [Matrix.one_apply]
        ext i j
        have hij := congrFun (congrFun hR i) j
        simp only [Matrix.map_apply, Int.coe_castRingHom] at hij
        exact Int.cast_injective hij
      have hZ1 : Z = 1 := mod3_prime_order_eq_one Z hZ.2.1 p hp hZpow
      have hγk1 : γ ^ k = 1 := by
        apply Units.ext; rw [hZeq, hZ1]; ext i j; simp [Matrix.one_apply]
      exact ih k hk_lt γ hγ hk_pos hγk1

/-! ### Construction of Haar measure `haarSL3` on `↥SL3` -/

def toR9 (M : Mat3) : R9 := fun i j => M i j

lemma of_toR9 (M : Mat3) : Matrix.of (toR9 M) = M := rfl

lemma toR9_of (M : R9) : toR9 (Matrix.of M) = M := rfl

lemma continuous_det3_R9 : Continuous (fun M : R9 => (Matrix.of M).det) :=
  continuous_det3.comp (continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp (continuous_apply i))

def Cone : Set R9 := {M : R9 | 0 < (Matrix.of M).det ∧ (Matrix.of M).det ≤ 1}

noncomputable def coneMap (M : R9) : ↥SL3 :=
  if h : 0 < (Matrix.of M).det then
    let α : ℝ := (Matrix.of M).det ^ (-(1 / 3 : ℝ))
    have hα3 : α ^ 3 * (Matrix.of M).det = 1 := by
      have h1 : α ^ 3 = (Matrix.of M).det ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast α 3]
        dsimp only [α]
        rw [← Real.rpow_mul (le_of_lt h)]
        norm_num
      rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt h)]
    have hdet : (α • Matrix.of M).det = 1 := by rw [Matrix.det_smul, Fintype.card_fin, hα3]
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (α • Matrix.of M) (by rw [hdet]; norm_num), hdet⟩
  else
    1

lemma coneMap_val {M : R9} (h : 0 < (Matrix.of M).det) :
    ((coneMap M).1 : Mat3) = ((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M) := by
  simp [coneMap, h]

lemma coneMap_mul_left (h : ↥SL3) {M : R9} (hM : 0 < (Matrix.of M).det) :
    coneMap (toR9 ((h.1 : Mat3) * Matrix.of M)) = h * coneMap M := by
  have hdet : ((h.1 : Mat3) * Matrix.of M).det = (Matrix.of M).det := by
    rw [Matrix.det_mul, (h.2 : (h.1 : Mat3).det = 1), one_mul]
  have hpos : 0 < (Matrix.of (toR9 ((h.1 : Mat3) * Matrix.of M))).det := by
    rw [of_toR9, hdet]; exact hM
  apply Subtype.ext; apply Units.ext
  rw [coneMap_val hpos, of_toR9, hdet, Subgroup.coe_mul, Units.val_mul, coneMap_val hM,
    Matrix.mul_smul]

lemma continuous_adjugate3 : Continuous (fun M : Mat3 => M.adjugate) := by
  have he : ∀ i j : Fin 3, Continuous (fun M : Mat3 => M i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hform : ∀ M : Mat3, M.adjugate i j =
      match i, j with
      | 0, 0 => M 1 1 * M 2 2 - M 1 2 * M 2 1
      | 0, 1 => -(M 0 1 * M 2 2 - M 0 2 * M 2 1)
      | 0, 2 => M 0 1 * M 1 2 - M 0 2 * M 1 1
      | 1, 0 => -(M 1 0 * M 2 2 - M 1 2 * M 2 0)
      | 1, 1 => M 0 0 * M 2 2 - M 0 2 * M 2 0
      | 1, 2 => -(M 0 0 * M 1 2 - M 0 2 * M 1 0)
      | 2, 0 => M 1 0 * M 2 1 - M 1 1 * M 2 0
      | 2, 1 => -(M 0 0 * M 2 1 - M 0 1 * M 2 0)
      | 2, 2 => M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    intro M
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] <;> ring
  have hfn : (fun M : Mat3 => M.adjugate i j) = _ := funext hform
  rw [hfn]
  fin_cases i <;> fin_cases j <;> dsimp only <;> fun_prop

lemma continuousOn_coneMap : ContinuousOn coneMap {M : R9 | 0 < (Matrix.of M).det} := by
  have hΩ_open : IsOpen {M : R9 | 0 < (Matrix.of M).det} :=
    isOpen_lt continuous_const continuous_det3_R9
  have h_emb : Topology.IsInducing
      (fun g : ↥SL3 => ((g.1 : Mat3), ((g.1⁻¹ : GL (Fin 3) ℝ) : Mat3))) := by
    let unopH : Mat3 × Mat3ᵐᵒᵖ ≃ₜ Mat3 × Mat3 :=
      (Homeomorph.refl Mat3).prodCongr MulOpposite.opHomeomorph.symm
    exact (unopH.isInducing.comp (Units.isInducing_embedProduct (M := Mat3))).comp
      Topology.IsInducing.subtypeVal
  intro M₀ hM₀
  have hα_cont : ContinuousAt (fun M : R9 => (Matrix.of M).det ^ (-(1 / 3 : ℝ))) M₀ :=
    continuous_det3_R9.continuousAt.rpow_const (Or.inl (ne_of_gt hM₀))
  have hval_cont : ContinuousAt
      (fun M : R9 => ((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M)) M₀ :=
    hα_cont.smul continuousAt_id
  have hinv_cont : ContinuousAt
      (fun M : R9 => (((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M)).adjugate) M₀ :=
    continuous_adjugate3.continuousAt.comp hval_cont
  have hval_eq : (fun M : R9 => ((coneMap M).1 : Mat3)) =ᶠ[nhds M₀]
      fun M => ((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M) :=
    Filter.eventually_of_mem (hΩ_open.mem_nhds hM₀) (fun M hM => coneMap_val hM)
  have hinv_eq : (fun M : R9 => (((coneMap M).1⁻¹ : GL (Fin 3) ℝ) : Mat3)) =ᶠ[nhds M₀]
      fun M => (((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M)).adjugate := by
    refine Filter.eventually_of_mem (hΩ_open.mem_nhds hM₀) fun M hM => ?_
    have hdet1 : (((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M)).det = 1 := by
      rw [← coneMap_val hM]; exact (coneMap M).2
    have hmul : ((coneMap M).1 : Mat3) *
        (((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M)).adjugate = 1 := by
      rw [coneMap_val hM, Matrix.mul_adjugate, hdet1, one_smul]
    calc (((coneMap M).1⁻¹ : GL (Fin 3) ℝ) : Mat3)
        = (((coneMap M).1⁻¹ : GL (Fin 3) ℝ) : Mat3) *
            (((coneMap M).1 : Mat3) *
              (((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M)).adjugate) := by
          rw [hmul, mul_one]
      _ = ((((coneMap M).1⁻¹ : GL (Fin 3) ℝ) : Mat3) * ((coneMap M).1 : Mat3)) *
            (((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M)).adjugate :=
          (Matrix.mul_assoc _ _ _).symm
      _ = (((Matrix.of M).det ^ (-(1 / 3 : ℝ))) • (Matrix.of M)).adjugate := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hprod : ContinuousAt
      (fun M : R9 => (((coneMap M).1 : Mat3), (((coneMap M).1⁻¹ : GL (Fin 3) ℝ) : Mat3))) M₀ :=
    (hval_cont.congr hval_eq.symm).prodMk (hinv_cont.congr hinv_eq.symm)
  exact (h_emb.continuousAt_iff.mpr hprod).continuousWithinAt

lemma measurable_coneMap : @Measurable R9 ↥SL3 _ (borel ↥SL3) coneMap := by
  let _ : MeasurableSpace ↥SL3 := borel ↥SL3
  have _ : BorelSpace ↥SL3 := ⟨rfl⟩
  have hΩ_open : IsOpen {M : R9 | 0 < (Matrix.of M).det} :=
    isOpen_lt continuous_const continuous_det3_R9
  refine measurable_of_isOpen fun U hU => ?_
  have hsplit : coneMap ⁻¹' U =
      (coneMap ⁻¹' U ∩ {M : R9 | 0 < (Matrix.of M).det}) ∪
      (coneMap ⁻¹' U ∩ {M : R9 | 0 < (Matrix.of M).det}ᶜ) := by
    ext M; by_cases h : 0 < (Matrix.of M).det <;> simp
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hopen : IsOpen (coneMap ⁻¹' U ∩ {M : R9 | 0 < (Matrix.of M).det}) := by
      rw [Set.inter_comm]
      exact continuousOn_coneMap.isOpen_inter_preimage hΩ_open hU
    exact hopen.measurableSet
  · by_cases h1 : (1 : ↥SL3) ∈ U
    · have heq : coneMap ⁻¹' U ∩ {M : R9 | 0 < (Matrix.of M).det}ᶜ =
          {M : R9 | 0 < (Matrix.of M).det}ᶜ := by
        ext M; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => h.2, fun h => ⟨by simp [coneMap, h, h1], h⟩⟩
      rw [heq]; exact hΩ_open.measurableSet.compl
    · have heq : coneMap ⁻¹' U ∩ {M : R9 | 0 < (Matrix.of M).det}ᶜ = ∅ := by
        ext M; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        intro h; exact h1 (by simpa [coneMap, h.2] using h.1)
      rw [heq]; exact MeasurableSet.empty

lemma measurableSet_Cone : MeasurableSet Cone :=
  (isOpen_lt continuous_const continuous_det3_R9).measurableSet.inter
    (isClosed_le continuous_det3_R9 continuous_const).measurableSet

noncomputable def haarSL3 : @Measure ↥SL3 (borel ↥SL3) :=
  @Measure.map R9 ↥SL3 _ (borel ↥SL3) coneMap ((volume : Measure R9).restrict Cone)

/-- Left multiplication by `h ∈ SL₃(ℝ)` on `R9` has determinant `1`, hence preserves `volume`. -/
lemma volume_preimage_leftMul_SL3 (h : ↥SL3) (s : Set R9) :
    (volume : Measure R9) ((fun M : R9 => toR9 ((h.1 : Mat3) * Matrix.of M)) ⁻¹' s) =
      (volume : Measure R9) s := by
  let L : R9 ≃ₗ[ℝ] R9 :=
    { toFun := fun M => toR9 ((h.1 : Mat3) * Matrix.of M)
      invFun := fun M => toR9 (((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * Matrix.of M)
      left_inv := fun M => by
        change toR9 (((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * ((h.1 : Mat3) * Matrix.of M)) = M
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, toR9_of]
      right_inv := fun M => by
        change toR9 ((h.1 : Mat3) * (((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * Matrix.of M)) = M
        rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, toR9_of]
      map_add' := fun M₁ M₂ => by
        change toR9 ((h.1 : Mat3) * (Matrix.of M₁ + Matrix.of M₂)) =
          toR9 ((h.1 : Mat3) * Matrix.of M₁) + toR9 ((h.1 : Mat3) * Matrix.of M₂)
        rw [mul_add]; rfl
      map_smul' := fun c M => by
        change toR9 ((h.1 : Mat3) * (c • Matrix.of M)) = c • toR9 ((h.1 : Mat3) * Matrix.of M)
        rw [Matrix.mul_smul]; rfl }
  have hdet : LinearMap.det L.toLinearMap = 1 := by
    let e : R9 ≃ₗ[ℝ] (Fin 3 × Fin 3 → ℝ) :=
      { toFun := fun M p => M p.1 p.2
        invFun := fun v i j => v (i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hconj : e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap) =
        Matrix.toLin' (Matrix.blockDiagonal (fun _ : Fin 3 => (h.1 : Mat3))) := by
      apply LinearMap.ext; intro v
      ext q
      change ((h.1 : Mat3) * Matrix.of (fun i j => v (i, j))) q.1 q.2 =
        (Matrix.blockDiagonal (fun _ : Fin 3 => (h.1 : Mat3)) *ᵥ v) q
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp only [Matrix.of_apply, Matrix.blockDiagonal_apply]
      symm
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single q.2 (fun b _ hb => by
        apply Finset.sum_eq_zero; intro a _; simp [hb.symm])
        (fun hq => absurd (Finset.mem_univ q.2) hq)]
      simp
    have hdet1 : LinearMap.det (e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap)) =
        LinearMap.det L.toLinearMap := by
      rw [LinearMap.det_conj]
    rw [← hdet1, hconj, LinearMap.det_toLin', Matrix.det_blockDiagonal, Fin.prod_univ_three]
    have hd : (h.1 : Mat3).det = 1 := h.2
    rw [hd]; ring
  have hdet_symm : LinearMap.det L.symm.toLinearMap = 1 := by
    have h1 : LinearMap.det L.toLinearMap * LinearMap.det L.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro M; exact L.apply_symm_apply M
      rw [hcomp, LinearMap.det_id]
    rw [hdet, one_mul] at h1
    exact h1
  have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure R9)) L s
  change (volume : Measure R9) (L ⁻¹' s) = (volume : Measure R9) s
  rw [hpre, hdet_symm, abs_one, ENNReal.ofReal_one, one_mul]

lemma locallyCompact_secondCountable_SL3 :
    LocallyCompactSpace ↥SL3 ∧ SecondCountableTopology ↥SL3 ∧ T2Space ↥SL3 := by
  let emb : ↥SL3 → R9 × R9 := fun g => (toR9 (g.1 : Mat3), toR9 ((g.1⁻¹ : GL (Fin 3) ℝ) : Mat3))
  have hemb : Topology.IsClosedEmbedding emb := by
    have hind : Topology.IsInducing emb := by
      let toR9H : Mat3 ≃ₜ R9 :=
        { toFun := toR9
          invFun := Matrix.of
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_pi fun i => continuous_pi fun j =>
            (continuous_apply j).comp (continuous_apply i)
          continuous_invFun := continuous_pi fun i => continuous_pi fun j =>
            (continuous_apply j).comp (continuous_apply i) }
      let h0 : Mat3 × Mat3ᵐᵒᵖ ≃ₜ R9 × R9 :=
        toR9H.prodCongr (MulOpposite.opHomeomorph.symm.trans toR9H)
      exact (h0.isInducing.comp (Units.isInducing_embedProduct (M := Mat3))).comp
        Topology.IsInducing.subtypeVal
    refine ⟨⟨hind, fun a b hab =>
      Subtype.ext (Units.ext (congrArg (fun p : R9 × R9 => Matrix.of p.1) hab))⟩, ?_⟩
    have hrange : Set.range emb =
        {p : R9 × R9 | (Matrix.of p.1).det = 1 ∧
          Matrix.of p.1 * Matrix.of p.2 = 1 ∧ Matrix.of p.2 * Matrix.of p.1 = 1} := by
      ext ⟨A, B⟩
      simp only [Set.mem_range, Set.mem_ofPred_eq, emb]
      constructor
      · rintro ⟨g, hAB⟩
        have hA : toR9 (g.1 : Mat3) = A := congrArg Prod.fst hAB
        have hB : toR9 ((g.1⁻¹ : GL (Fin 3) ℝ) : Mat3) = B := congrArg Prod.snd hAB
        rw [← hA, ← hB, of_toR9, of_toR9]
        exact ⟨g.2, by rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
          by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
      · rintro ⟨hd, h1, h2⟩
        exact ⟨⟨⟨Matrix.of A, Matrix.of B, h1, h2⟩, hd⟩, rfl⟩
    rw [hrange]
    have hof : Continuous (Matrix.of : R9 → Mat3) :=
      continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)
    have hmul1 : Continuous (fun p : R9 × R9 => Matrix.of p.1 * Matrix.of p.2) :=
      (hof.comp continuous_fst).mul (hof.comp continuous_snd)
    have hmul2 : Continuous (fun p : R9 × R9 => Matrix.of p.2 * Matrix.of p.1) :=
      (hof.comp continuous_snd).mul (hof.comp continuous_fst)
    exact (isClosed_singleton.preimage (continuous_det3_R9.comp continuous_fst)).inter
      ((isClosed_singleton.preimage hmul1).inter
        (isClosed_singleton.preimage hmul2))
  exact ⟨hemb.locallyCompactSpace, hemb.isInducing.secondCountableTopology, hemb.t2Space⟩

lemma isHaarMeasure_haarSL3 : @Measure.IsHaarMeasure ↥SL3 _ _ (borel ↥SL3) haarSL3 := by
  let _ : MeasurableSpace ↥SL3 := borel ↥SL3
  have _ : BorelSpace ↥SL3 := ⟨rfl⟩
  have htop := locallyCompact_secondCountable_SL3
  have _ : LocallyCompactSpace ↥SL3 := htop.1
  have _ : SecondCountableTopology ↥SL3 := htop.2.1
  have _ : T2Space ↥SL3 := htop.2.2
  have hleft : Measure.IsMulLeftInvariant haarSL3 := by
    refine ⟨fun h => ?_⟩
    ext s hs
    rw [Measure.map_apply (continuous_const_mul h).measurable hs]
    unfold haarSL3
    rw [Measure.map_apply measurable_coneMap ((continuous_const_mul h).measurable hs),
      Measure.map_apply measurable_coneMap hs,
      Measure.restrict_apply (measurable_coneMap ((continuous_const_mul h).measurable hs)),
      Measure.restrict_apply (measurable_coneMap hs)]
    have hpre_eq : coneMap ⁻¹' ((h * ·) ⁻¹' s) ∩ Cone =
        (fun M : R9 => toR9 ((h.1 : Mat3) * Matrix.of M)) ⁻¹' (coneMap ⁻¹' s ∩ Cone) := by
      ext M
      simp only [Set.mem_inter_iff, Set.mem_preimage, Cone, Set.mem_ofPred_eq, of_toR9]
      have hdet : ((h.1 : Mat3) * Matrix.of M).det = (Matrix.of M).det := by
        rw [Matrix.det_mul, (h.2 : (h.1 : Mat3).det = 1), one_mul]
      constructor
      · rintro ⟨hsM, hpos, hle⟩
        refine ⟨?_, by rw [hdet]; exact hpos, by rw [hdet]; exact hle⟩
        rw [coneMap_mul_left h hpos]; exact hsM
      · rintro ⟨hsM, hpos, hle⟩
        rw [hdet] at hpos hle
        refine ⟨?_, hpos, hle⟩
        rw [coneMap_mul_left h hpos] at hsM; exact hsM
    rw [hpre_eq, volume_preimage_leftMul_SL3 h]
  have hfin : IsFiniteMeasureOnCompacts haarSL3 := by
    refine ⟨fun K hK => ?_⟩
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    unfold haarSL3
    rw [Measure.map_apply measurable_coneMap hK_meas,
      Measure.restrict_apply (measurable_coneMap hK_meas)]
    have hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ g ∈ K, ∀ i j : Fin 3, |(g.1 : Mat3) i j| ≤ R := by
      have hent : ∀ i j : Fin 3, ∃ R : ℝ, 0 ≤ R ∧ ∀ g ∈ K, |(g.1 : Mat3) i j| ≤ R := by
        intro i j
        have hc : Continuous (fun g : ↥SL3 => |(g.1 : Mat3) i j|) := by
          have h1 : Continuous (fun M : Mat3 => M i j) :=
            (continuous_apply j).comp (continuous_apply i)
          exact ((h1.comp Units.continuous_val).comp continuous_subtype_val).abs
        rcases (hK.image hc).bddAbove with ⟨B, hB⟩
        exact ⟨max B 0, le_max_right _ _, fun g hg =>
          le_trans (hB ⟨g, hg, rfl⟩) (le_max_left _ _)⟩
      choose Rf hRf0 hRf using hent
      let R : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, Rf i j
      refine ⟨R, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hRf0 i j,
        fun g hg i j => ?_⟩
      calc |(g.1 : Mat3) i j| ≤ Rf i j := hRf i j g hg
        _ ≤ ∑ j' : Fin 3, Rf i j' :=
            Finset.single_le_sum (fun j' _ => hRf0 i j') (Finset.mem_univ j)
        _ ≤ R :=
            Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hRf0 i' j')
              (Finset.mem_univ i)
    rcases hbdd with ⟨R, hR0, hR⟩
    let Box : Set R9 := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-R) R
    have hsub : coneMap ⁻¹' K ∩ Cone ⊆ Box := by
      rintro M ⟨hMK, hpos, hle⟩ i _ j _
      have hM_eq : Matrix.of M = ((Matrix.of M).det ^ (1 / 3 : ℝ)) • ((coneMap M).1 : Mat3) := by
        rw [coneMap_val hpos, smul_smul, ← Real.rpow_add hpos]
        norm_num
      have hsc_pos : 0 ≤ (Matrix.of M).det ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hpos) _
      have hsc_le : (Matrix.of M).det ^ (1 / 3 : ℝ) ≤ 1 :=
        Real.rpow_le_one (le_of_lt hpos) hle (by norm_num)
      have habs : |M i j| ≤ R := by
        have hij := congrFun (congrFun hM_eq i) j
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at hij
        rw [hij, abs_mul, abs_of_nonneg hsc_pos]
        calc (Matrix.of M).det ^ (1 / 3 : ℝ) * |((coneMap M).1 : Mat3) i j|
            ≤ 1 * R := mul_le_mul hsc_le (hR _ hMK i j) (abs_nonneg _) zero_le_one
          _ = R := one_mul R
      exact abs_le.mp habs
    have hBox_comp : IsCompact Box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    exact lt_of_le_of_lt (measure_mono hsub) hBox_comp.measure_lt_top
  have hopen : Measure.IsOpenPosMeasure haarSL3 := by
    refine ⟨fun U hU hUne => ?_⟩
    rcases hUne with ⟨g₀, hg₀⟩
    unfold haarSL3
    rw [Measure.map_apply measurable_coneMap hU.measurableSet,
      Measure.restrict_apply (measurable_coneMap hU.measurableSet)]
    let Ω1 : Set R9 := {M : R9 | 0 < (Matrix.of M).det ∧ (Matrix.of M).det < 1}
    have hΩ1_open : IsOpen Ω1 :=
      (isOpen_lt continuous_const continuous_det3_R9).inter
        (isOpen_lt continuous_det3_R9 continuous_const)
    let V : Set R9 := Ω1 ∩ coneMap ⁻¹' U
    have hV_open : IsOpen V :=
      (continuousOn_coneMap.mono (fun _ h => h.1)).isOpen_inter_preimage hΩ1_open hU
    let M₀ : R9 := fun i j => ((1 / 2 : ℝ) • (g₀.1 : Mat3)) i j
    have hM₀_det : (Matrix.of M₀).det = 1 / 8 := by
      change ((1 / 2 : ℝ) • (g₀.1 : Mat3)).det = 1 / 8
      rw [Matrix.det_smul, Fintype.card_fin, (g₀.2 : (g₀.1 : Mat3).det = 1)]; norm_num
    have hM₀_cone : coneMap M₀ = g₀ := by
      have hpos : 0 < (Matrix.of M₀).det := by rw [hM₀_det]; norm_num
      apply Subtype.ext; apply Units.ext
      rw [coneMap_val hpos, hM₀_det]
      have hpow : ((1 / 8 : ℝ) ^ (-(1 / 3 : ℝ))) * (1 / 2 : ℝ) = 1 := by
        have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
        rw [h8, ← Real.rpow_mul (by norm_num)]
        norm_num
      change (1 / 8 : ℝ) ^ (-(1 / 3 : ℝ)) • ((1 / 2 : ℝ) • (g₀.1 : Mat3)) = (g₀.1 : Mat3)
      simp only [smul_smul, hpow, one_smul]
    have hM₀_V : M₀ ∈ V := ⟨⟨by rw [hM₀_det]; norm_num, by rw [hM₀_det]; norm_num⟩,
      by simp [hM₀_cone, hg₀]⟩
    have hV_sub : V ⊆ coneMap ⁻¹' U ∩ Cone := fun M hM => ⟨hM.2, hM.1.1, le_of_lt hM.1.2⟩
    exact ne_of_gt (lt_of_lt_of_le (hV_open.measure_pos (volume : Measure R9) ⟨M₀, hM₀_V⟩)
      (measure_mono hV_sub))
  exact Measure.IsHaarMeasure.mk

/-! ### Finite-index extension from `SL₃(ℤ)` to `Gamma` -/

def SL3Z : Subgroup (GL (Fin 3) ℝ) where
  carrier := {g | ∃ Z : Mat3Z, Z.det = 1 ∧ (g : Mat3) = Z.map (Int.castRingHom ℝ)}
  one_mem' := ⟨1, Matrix.det_one, by ext i j; simp [Matrix.one_apply]⟩
  mul_mem' := by
    rintro a b ⟨Z₁, h₁, ha⟩ ⟨Z₂, h₂, hb⟩
    exact ⟨Z₁ * Z₂, by rw [Matrix.det_mul, h₁, h₂, mul_one],
      by rw [Units.val_mul, ha, hb, Matrix.map_mul]⟩
  inv_mem' := by
    rintro a ⟨Z, hZ, ha⟩
    have hmul : Z * Z.adjugate = 1 := by rw [Matrix.mul_adjugate, hZ, one_smul]
    have hdet : Z.adjugate.det = 1 := by
      have := congrArg Matrix.det hmul
      rw [Matrix.det_mul, hZ, one_mul, Matrix.det_one] at this; exact this
    refine ⟨Z.adjugate, hdet, ?_⟩
    have hmulR : (a : Mat3) * Z.adjugate.map (Int.castRingHom ℝ) = 1 := by
      rw [ha, ← Matrix.map_mul, hmul]; ext i j; simp [Matrix.one_apply]
    calc ((a⁻¹ : GL (Fin 3) ℝ) : Mat3)
        = ((a⁻¹ : GL (Fin 3) ℝ) : Mat3) * ((a : Mat3) * Z.adjugate.map (Int.castRingHom ℝ)) := by
          rw [hmulR, mul_one]
      _ = (((a⁻¹ : GL (Fin 3) ℝ) : Mat3) * (a : Mat3)) * Z.adjugate.map (Int.castRingHom ℝ) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = Z.adjugate.map (Int.castRingHom ℝ) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

lemma SL3Z_le_SL3 : SL3Z ≤ SL3 := by
  rintro g ⟨Z, hZ, hg⟩; change (g : Mat3).det = 1; rw [hg]
  have h1 := (RingHom.map_det (Int.castRingHom ℝ) Z).symm
  simp only [RingHom.mapMatrix_apply, hZ, map_one] at h1
  exact h1

lemma finite_index_SL3Z_Gamma :
    ∃ R : Finset ↥SL3, ∀ Z : Mat3Z, Z.det = 1 →
      ∃ r ∈ R, ∃ γ ∈ Gamma, Z.map (Int.castRingHom ℝ) = (r.1 : Mat3) * (γ : Mat3) := by
  classical
  let φ : ↥SL3Z → (Fin 3 → Fin 3 → ZMod 21) := fun z i j =>
    (z.2.choose i j : ZMod 21)
  have hfin_range : (Set.range φ).Finite := Set.toFinite (Set.range φ)
  let Im : Finset (Fin 3 → Fin 3 → ZMod 21) := hfin_range.toFinset
  let rep : (Fin 3 → Fin 3 → ZMod 21) → ↥SL3 := fun M =>
    if h : ∃ z : ↥SL3Z, φ z = M then ⟨h.choose.1, SL3Z_le_SL3 h.choose.2⟩ else 1
  refine ⟨Im.image rep, fun Z hZ => ?_⟩
  have hmul : Z * Z.adjugate = 1 := by rw [Matrix.mul_adjugate, hZ, one_smul]
  have hmul' : Z.adjugate * Z = 1 := by rw [Matrix.adjugate_mul, hZ, one_smul]
  let zGL : GL (Fin 3) ℝ :=
    ⟨Z.map (Int.castRingHom ℝ), Z.adjugate.map (Int.castRingHom ℝ),
      by rw [← Matrix.map_mul, hmul]; ext i j; simp [Matrix.one_apply],
      by rw [← Matrix.map_mul, hmul']; ext i j; simp [Matrix.one_apply]⟩
  let z : ↥SL3Z := ⟨zGL, ⟨Z, hZ, rfl⟩⟩
  have hM_mem : φ z ∈ Im := hfin_range.mem_toFinset.mpr ⟨z, rfl⟩
  refine ⟨rep (φ z), Finset.mem_image_of_mem rep hM_mem, ?_⟩
  have hex_z : ∃ w : ↥SL3Z, φ w = φ z := ⟨z, rfl⟩
  let r0 : ↥SL3Z := hex_z.choose
  have hr0_eq : rep (φ z) = ⟨r0.1, SL3Z_le_SL3 r0.2⟩ := dif_pos hex_z
  have hφ_eq : φ r0 = φ z := hex_z.choose_spec
  let Zr : Mat3Z := r0.2.choose
  have hZr_det : Zr.det = 1 := r0.2.choose_spec.1
  have hZr_val : (r0.1 : Mat3) = Zr.map (Int.castRingHom ℝ) := r0.2.choose_spec.2
  have hz_choose : z.2.choose = Z := by
    have h1 := z.2.choose_spec.2
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [z, zGL, Matrix.map_apply, Int.coe_castRingHom] at hij
    exact Int.cast_injective hij.symm
  have hmod21 : Zr.map (Int.castRingHom (ZMod 21)) = Z.map (Int.castRingHom (ZMod 21)) := by
    ext i j
    have hij := congrFun (congrFun hφ_eq i) j
    simpa [φ, Zr, hz_choose] using hij
  let W : Mat3Z := Zr.adjugate * Z
  have hW_det : W.det = 1 := by
    have h1 : Zr.adjugate.det = 1 := by
      have := congrArg Matrix.det (Matrix.mul_adjugate Zr)
      rw [Matrix.det_mul, hZr_det, one_smul, Matrix.det_one, one_mul] at this; exact this
    rw [Matrix.det_mul, h1, hZ, mul_one]
  have hW_mod21 : W.map (Int.castRingHom (ZMod 21)) = 1 := by
    rw [Matrix.map_mul, ← hmod21, ← Matrix.map_mul, Matrix.adjugate_mul, hZr_det, one_smul]
    ext i j; simp [Matrix.one_apply]
  have hW_inGamma : inGammaZ W := by
    have hdvd21 : ∀ i j : Fin 3, (21 : ℤ) ∣ (W i j - (1 : Mat3Z) i j) := by
      intro i j
      have h := congrFun (congrFun hW_mod21 i) j
      simp only [Matrix.map_apply, Int.coe_castRingHom] at h
      have h0 : ((W i j - (1 : Mat3Z) i j : ℤ) : ZMod 21) = 0 := by
        rw [Int.cast_sub, h]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 21).mp h0
    have hmod3 : W.map (Int.castRingHom (ZMod 3)) = 1 := by
      ext i j
      have h3 : (3 : ℤ) ∣ (W i j - (1 : Mat3Z) i j) :=
        dvd_trans (by decide : (3 : ℤ) ∣ 21) (hdvd21 i j)
      have h0 : ((W i j - (1 : Mat3Z) i j : ℤ) : ZMod 3) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3
      rw [Int.cast_sub] at h0
      have heq := sub_eq_zero.mp h0
      by_cases hij : i = j <;> simp_all [Matrix.one_apply]
    have hmod7 : W.map (Int.castRingHom (ZMod 7)) = 1 := by
      ext i j
      have h7 : (7 : ℤ) ∣ (W i j - (1 : Mat3Z) i j) :=
        dvd_trans (by decide : (7 : ℤ) ∣ 21) (hdvd21 i j)
      have h0 : ((W i j - (1 : Mat3Z) i j : ℤ) : ZMod 7) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr h7
      rw [Int.cast_sub] at h0
      have heq := sub_eq_zero.mp h0
      by_cases hij : i = j <;> simp_all [Matrix.one_apply]
    refine ⟨hW_det, hmod3, ?_⟩
    rw [hmod7]
    exact ⟨by decide, by decide, by decide, (1 : ZMod 7), by decide,
      by decide, by decide, by decide⟩
  refine ⟨r0.1⁻¹ * zGL, ?_, ?_⟩
  · refine ⟨W, hW_inGamma, ?_⟩
    have hrinv : ((r0.1⁻¹ : GL (Fin 3) ℝ) : Mat3) = Zr.adjugate.map (Int.castRingHom ℝ) := by
      have hm : (r0.1 : Mat3) * Zr.adjugate.map (Int.castRingHom ℝ) = 1 := by
        rw [hZr_val, ← Matrix.map_mul, Matrix.mul_adjugate, hZr_det, one_smul]
        ext i j; simp [Matrix.one_apply]
      calc ((r0.1⁻¹ : GL (Fin 3) ℝ) : Mat3)
          = ((r0.1⁻¹ : GL (Fin 3) ℝ) : Mat3) *
              ((r0.1 : Mat3) * Zr.adjugate.map (Int.castRingHom ℝ)) := by
            rw [hm, mul_one]
        _ = (((r0.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (r0.1 : Mat3)) *
              Zr.adjugate.map (Int.castRingHom ℝ) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = Zr.adjugate.map (Int.castRingHom ℝ) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [Units.val_mul, hrinv]
    change Zr.adjugate.map (Int.castRingHom ℝ) * Z.map (Int.castRingHom ℝ) = _
    rw [← Matrix.map_mul]
  · rw [hr0_eq]
    change Z.map (Int.castRingHom ℝ) = (r0.1 : Mat3) * ((r0.1⁻¹ * zGL : GL (Fin 3) ℝ) : Mat3)
    rw [← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]


abbrev Vec3 := Fin 3 → ℝ

def normSq3 (v : Vec3) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

lemma normSq3_eq_dot (v : Vec3) : normSq3 v = v ⬝ᵥ v := by
  simp [normSq3, dotProduct, Fin.sum_univ_three, sq]

lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3; positivity

lemma normSq3_eq_zero_iff (v : Vec3) : normSq3 v = 0 ↔ v = 0 := by
  constructor
  · intro h; ext i
    have h0 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := h
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · rintro rfl; simp [normSq3]

lemma normSq3_pos_iff (v : Vec3) : 0 < normSq3 v ↔ v ≠ 0 := by
  constructor
  · intro h h0; rw [h0, (normSq3_eq_zero_iff 0).mpr rfl] at h; exact lt_irrefl _ h
  · intro h; exact lt_of_le_of_ne (normSq3_nonneg v) (Ne.symm (mt (normSq3_eq_zero_iff v).mp h))

lemma normSq3_smul (c : ℝ) (v : Vec3) : normSq3 (c • v) = c ^ 2 * normSq3 v := by
  simp [normSq3]; ring

lemma normSq3_add_of_dot_zero {u v : Vec3} (h : u ⬝ᵥ v = 0) :
    normSq3 (u + v) = normSq3 u + normSq3 v := by
  simp only [normSq3_eq_dot, add_dotProduct, dotProduct_add,
    h, dotProduct_comm v u, add_zero, zero_add]

lemma abs_entry_le_sqrt_normSq3 (v : Vec3) (j : Fin 3) :
    |v j| ≤ Real.sqrt (normSq3 v) := by
  have hsq : (v j) ^ 2 ≤ normSq3 v := by
    unfold normSq3
    fin_cases j <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

def a0Sq (M : Mat3) : ℝ := normSq3 (M 0)
noncomputable def c10 (M : Mat3) : ℝ := (M 1 ⬝ᵥ M 0) / a0Sq M
noncomputable def v1Vec (M : Mat3) : Vec3 := M 1 - c10 M • M 0
noncomputable def a1Sq (M : Mat3) : ℝ := normSq3 (v1Vec M)
noncomputable def c20 (M : Mat3) : ℝ := (M 2 ⬝ᵥ M 0) / a0Sq M
noncomputable def c21 (M : Mat3) : ℝ := (M 2 ⬝ᵥ v1Vec M) / a1Sq M
noncomputable def v2Vec (M : Mat3) : Vec3 := M 2 - c20 M • M 0 - c21 M • v1Vec M
noncomputable def a2Sq (M : Mat3) : ℝ := normSq3 (v2Vec M)

lemma v1Vec_dot_row0 {M : Mat3} (h0 : a0Sq M ≠ 0) : v1Vec M ⬝ᵥ M 0 = 0 := by
  simp only [v1Vec, sub_dotProduct, smul_dotProduct, smul_eq_mul, c10, ← normSq3_eq_dot]
  change M 1 ⬝ᵥ M 0 - (M 1 ⬝ᵥ M 0) / a0Sq M * a0Sq M = 0
  rw [div_mul_cancel₀ _ h0, sub_self]

lemma v2Vec_dot_row0 {M : Mat3} (h0 : a0Sq M ≠ 0) : v2Vec M ⬝ᵥ M 0 = 0 := by
  simp only [v2Vec, sub_dotProduct, smul_dotProduct, smul_eq_mul, c20,
    v1Vec_dot_row0 h0, mul_zero, sub_zero, ← normSq3_eq_dot]
  change M 2 ⬝ᵥ M 0 - (M 2 ⬝ᵥ M 0) / a0Sq M * a0Sq M = 0
  rw [div_mul_cancel₀ _ h0, sub_self]

lemma v2Vec_dot_v1Vec {M : Mat3} (h0 : a0Sq M ≠ 0) (h1 : a1Sq M ≠ 0) :
    v2Vec M ⬝ᵥ v1Vec M = 0 := by
  have hv0 : M 0 ⬝ᵥ v1Vec M = 0 := by rw [dotProduct_comm]; exact v1Vec_dot_row0 h0
  simp only [v2Vec, sub_dotProduct, smul_dotProduct, smul_eq_mul, c21, hv0, mul_zero, sub_zero,
    ← normSq3_eq_dot]
  change M 2 ⬝ᵥ v1Vec M - (M 2 ⬝ᵥ v1Vec M) / a1Sq M * a1Sq M = 0
  rw [div_mul_cancel₀ _ h1, sub_self]

lemma a0Sq_pos_of_det_ne_zero {M : Mat3} (hdet : M.det ≠ 0) : 0 < a0Sq M := by
  rw [a0Sq, normSq3_pos_iff]
  intro h0; apply hdet; rw [det3_eq]
  have r0 : M 0 0 = 0 := congrFun h0 0
  have r1 : M 0 1 = 0 := congrFun h0 1
  have r2 : M 0 2 = 0 := congrFun h0 2
  rw [r0, r1, r2]; ring

lemma a1Sq_pos_of_det_ne_zero {M : Mat3} (hdet : M.det ≠ 0) : 0 < a1Sq M := by
  rw [a1Sq, normSq3_pos_iff]
  intro h1; apply hdet
  have hrow1 : M 1 = c10 M • M 0 := sub_eq_zero.mp h1
  rw [det3_eq]
  have r0 : M 1 0 = c10 M * M 0 0 := congrFun hrow1 0
  have r1 : M 1 1 = c10 M * M 0 1 := congrFun hrow1 1
  have r2 : M 1 2 = c10 M * M 0 2 := congrFun hrow1 2
  rw [r0, r1, r2]; ring

lemma a2Sq_pos_of_det_ne_zero {M : Mat3} (hdet : M.det ≠ 0) : 0 < a2Sq M := by
  rw [a2Sq, normSq3_pos_iff]
  intro h2; apply hdet
  have hrow2 : M 2 = c20 M • M 0 + c21 M • v1Vec M := by
    have h := sub_eq_zero.mp h2
    calc M 2 = (M 2 - c20 M • M 0) + c20 M • M 0 := by abel
      _ = c21 M • v1Vec M + c20 M • M 0 := by rw [h]
      _ = c20 M • M 0 + c21 M • v1Vec M := add_comm _ _
  have hrow2' : M 2 = (c20 M - c21 M * c10 M) • M 0 + c21 M • M 1 := by
    rw [hrow2]; unfold v1Vec; ext j; simp; ring
  rw [det3_eq]
  have r0 : M 2 0 = (c20 M - c21 M * c10 M) * M 0 0 + c21 M * M 1 0 := congrFun hrow2' 0
  have r1 : M 2 1 = (c20 M - c21 M * c10 M) * M 0 1 + c21 M * M 1 1 := congrFun hrow2' 1
  have r2 : M 2 2 = (c20 M - c21 M * c10 M) * M 0 2 + c21 M * M 1 2 := congrFun hrow2' 2
  rw [r0, r1, r2]; ring

lemma det_sq_eq_prod_aSq {M : Mat3} (hdet : M.det ≠ 0) :
    a0Sq M * a1Sq M * a2Sq M = M.det ^ 2 := by
  have h0 : a0Sq M ≠ 0 := ne_of_gt (a0Sq_pos_of_det_ne_zero hdet)
  have h1 : a1Sq M ≠ 0 := ne_of_gt (a1Sq_pos_of_det_ne_zero hdet)
  let N : Mat3 := Matrix.of fun i => match i with
    | 0 => M 0
    | 1 => v1Vec M
    | 2 => v2Vec M
  have hN_det : N.det = M.det := by
    let L : Mat3 := ![![1, 0, 0], ![c10 M, 1, 0], ![c20 M, c21 M, 1]]
    have hL : M = L * N := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [L, N, v1Vec, v2Vec]
    rw [hL, Matrix.det_mul]
    have hLdet : L.det = 1 := by rw [det3_eq]; simp [L]
    rw [hLdet, one_mul]
  have hNNT : N * Nᵀ = Matrix.diagonal ![a0Sq M, a1Sq M, a2Sq M] := by
    have hd10 := v1Vec_dot_row0 h0
    have hd20 := v2Vec_dot_row0 h0
    have hd21 := v2Vec_dot_v1Vec h0 h1
    have hN0 : N 0 = M 0 := rfl
    have hN1 : N 1 = v1Vec M := rfl
    have hN2 : N 2 = v2Vec M := rfl
    ext i j; rw [Matrix.mul_apply]
    change N i ⬝ᵥ N j = _
    fin_cases i <;> fin_cases j <;>
      simp [hN0, hN1, hN2, Matrix.diagonal, a0Sq, a1Sq, a2Sq, normSq3_eq_dot, hd10, hd20, hd21,
        dotProduct_comm (M 0) (v1Vec M), dotProduct_comm (M 0) (v2Vec M),
        dotProduct_comm (v1Vec M) (v2Vec M)]
  have hdet2 := congrArg Matrix.det hNNT
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Fin.prod_univ_three, hN_det, ← sq] at hdet2
  exact hdet2.symm

lemma prod_sqrt_aSq_eq_det {M : Mat3} (hpos : 0 < M.det) :
    Real.sqrt (a0Sq M) * Real.sqrt (a1Sq M) * Real.sqrt (a2Sq M) = M.det := by
  have hne : M.det ≠ 0 := ne_of_gt hpos
  have hsq : (Real.sqrt (a0Sq M) * Real.sqrt (a1Sq M) * Real.sqrt (a2Sq M)) ^ 2 = M.det ^ 2 := by
    calc (Real.sqrt (a0Sq M) * Real.sqrt (a1Sq M) * Real.sqrt (a2Sq M)) ^ 2
        = Real.sqrt (a0Sq M) ^ 2 * Real.sqrt (a1Sq M) ^ 2 * Real.sqrt (a2Sq M) ^ 2 := by ring
      _ = a0Sq M * a1Sq M * a2Sq M := by
          rw [Real.sq_sqrt (le_of_lt (a0Sq_pos_of_det_ne_zero hne)),
            Real.sq_sqrt (le_of_lt (a1Sq_pos_of_det_ne_zero hne)),
            Real.sq_sqrt (le_of_lt (a2Sq_pos_of_det_ne_zero hne))]
      _ = M.det ^ 2 := det_sq_eq_prod_aSq hne
  have hnn : 0 ≤ Real.sqrt (a0Sq M) * Real.sqrt (a1Sq M) * Real.sqrt (a2Sq M) := by positivity
  nlinarith

/-! ### Scale invariance and definition of `siegelSL3` and `SiegelCone` -/

lemma a0Sq_smul {t : ℝ} (M : Mat3) : a0Sq (t • M) = t ^ 2 * a0Sq M := normSq3_smul t (M 0)

lemma c10_smul {t : ℝ} (ht : t ≠ 0) (M : Mat3) : c10 (t • M) = c10 M := by
  unfold c10; rw [a0Sq_smul]
  have hdot : (t • M) 1 ⬝ᵥ (t • M) 0 = t ^ 2 * (M 1 ⬝ᵥ M 0) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hdot, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

lemma v1Vec_smul {t : ℝ} (ht : t ≠ 0) (M : Mat3) : v1Vec (t • M) = t • v1Vec M := by
  unfold v1Vec; rw [c10_smul ht]; ext j; simp; ring

lemma a1Sq_smul {t : ℝ} (ht : t ≠ 0) (M : Mat3) : a1Sq (t • M) = t ^ 2 * a1Sq M := by
  unfold a1Sq; rw [v1Vec_smul ht, normSq3_smul]

lemma c20_smul {t : ℝ} (ht : t ≠ 0) (M : Mat3) : c20 (t • M) = c20 M := by
  unfold c20; rw [a0Sq_smul]
  have hdot : (t • M) 2 ⬝ᵥ (t • M) 0 = t ^ 2 * (M 2 ⬝ᵥ M 0) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hdot, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

lemma c21_smul {t : ℝ} (ht : t ≠ 0) (M : Mat3) : c21 (t • M) = c21 M := by
  unfold c21; rw [v1Vec_smul ht, a1Sq_smul ht]
  have hdot : (t • M) 2 ⬝ᵥ (t • v1Vec M) = t ^ 2 * (M 2 ⬝ᵥ v1Vec M) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hdot, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

lemma v2Vec_smul {t : ℝ} (ht : t ≠ 0) (M : Mat3) : v2Vec (t • M) = t • v2Vec M := by
  unfold v2Vec; rw [c20_smul ht, c21_smul ht, v1Vec_smul ht]; ext j; simp; ring

lemma a2Sq_smul {t : ℝ} (ht : t ≠ 0) (M : Mat3) : a2Sq (t • M) = t ^ 2 * a2Sq M := by
  unfold a2Sq; rw [v2Vec_smul ht, normSq3_smul]

def isSiegelMat (M : Mat3) : Prop :=
  |c10 M| ≤ 1 / 2 ∧ |c20 M| ≤ 1 / 2 ∧ |c21 M| ≤ 1 / 2 ∧
  a0Sq M ≤ 4 * a1Sq M ∧ a1Sq M ≤ 4 * a2Sq M

lemma isSiegelMat_smul {t : ℝ} (ht : t ≠ 0) (M : Mat3) :
    isSiegelMat (t • M) ↔ isSiegelMat M := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  simp only [isSiegelMat, c10_smul ht, c20_smul ht, c21_smul ht,
    a0Sq_smul, a1Sq_smul ht, a2Sq_smul ht]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨h1, h2, h3, ?_, ?_⟩ <;> nlinarith

def siegelSL3 : Set ↥SL3 := {g : ↥SL3 | isSiegelMat (g.1 : Mat3)}
def SiegelCone : Set R9 :=
  {M : R9 | 0 < (Matrix.of M).det ∧ (Matrix.of M).det ≤ 1 ∧ isSiegelMat (Matrix.of M)}

lemma isClosed_siegelSL3 : IsClosed siegelSL3 := by
  have hrow : ∀ i j : Fin 3, Continuous (fun g : ↥SL3 => (g.1 : Mat3) i j) := fun i j => by
    have h1 : Continuous (fun M : Mat3 => M i j) := (continuous_apply j).comp (continuous_apply i)
    exact (h1.comp Units.continuous_val).comp continuous_subtype_val
  have hdot : ∀ (f₁ f₂ : ↥SL3 → Vec3), (∀ j, Continuous (fun g => f₁ g j)) →
      (∀ j, Continuous (fun g => f₂ g j)) → Continuous (fun g => f₁ g ⬝ᵥ f₂ g) := by
    intro f₁ f₂ h₁ h₂
    have : (fun g => f₁ g ⬝ᵥ f₂ g) = fun g => ∑ j : Fin 3, f₁ g j * f₂ g j := rfl
    rw [this]; exact continuous_finsetSum _ fun j _ => (h₁ j).mul (h₂ j)
  have ha0 : Continuous (fun g : ↥SL3 => a0Sq (g.1 : Mat3)) := by
    have : (fun g : ↥SL3 => a0Sq (g.1 : Mat3)) =
        fun g => (g.1 : Mat3) 0 0 ^ 2 + (g.1 : Mat3) 0 1 ^ 2 + (g.1 : Mat3) 0 2 ^ 2 := rfl
    rw [this]; exact (((hrow 0 0).pow 2).add ((hrow 0 1).pow 2)).add ((hrow 0 2).pow 2)
  have ha0_ne : ∀ g : ↥SL3, a0Sq (g.1 : Mat3) ≠ 0 := fun g =>
    ne_of_gt (a0Sq_pos_of_det_ne_zero (by rw [(g.2 : (g.1 : Mat3).det = 1)]; norm_num))
  have hc10 : Continuous (fun g : ↥SL3 => c10 (g.1 : Mat3)) :=
    (hdot _ _ (hrow 1) (hrow 0)).div ha0 ha0_ne
  have hv1 : ∀ j : Fin 3, Continuous (fun g : ↥SL3 => v1Vec (g.1 : Mat3) j) := fun j =>
    (hrow 1 j).sub (hc10.mul (hrow 0 j))
  have ha1 : Continuous (fun g : ↥SL3 => a1Sq (g.1 : Mat3)) := by
    have : (fun g : ↥SL3 => a1Sq (g.1 : Mat3)) =
        fun g => v1Vec (g.1 : Mat3) 0 ^ 2 + v1Vec (g.1 : Mat3) 1 ^ 2 +
          v1Vec (g.1 : Mat3) 2 ^ 2 := rfl
    rw [this]; exact (((hv1 0).pow 2).add ((hv1 1).pow 2)).add ((hv1 2).pow 2)
  have ha1_ne : ∀ g : ↥SL3, a1Sq (g.1 : Mat3) ≠ 0 := fun g =>
    ne_of_gt (a1Sq_pos_of_det_ne_zero (by rw [(g.2 : (g.1 : Mat3).det = 1)]; norm_num))
  have hc20 : Continuous (fun g : ↥SL3 => c20 (g.1 : Mat3)) :=
    (hdot _ _ (hrow 2) (hrow 0)).div ha0 ha0_ne
  have hc21 : Continuous (fun g : ↥SL3 => c21 (g.1 : Mat3)) :=
    (hdot _ _ (hrow 2) hv1).div ha1 ha1_ne
  have hv2 : ∀ j : Fin 3, Continuous (fun g : ↥SL3 => v2Vec (g.1 : Mat3) j) := fun j =>
    ((hrow 2 j).sub (hc20.mul (hrow 0 j))).sub (hc21.mul (hv1 j))
  have ha2 : Continuous (fun g : ↥SL3 => a2Sq (g.1 : Mat3)) := by
    have : (fun g : ↥SL3 => a2Sq (g.1 : Mat3)) =
        fun g => v2Vec (g.1 : Mat3) 0 ^ 2 + v2Vec (g.1 : Mat3) 1 ^ 2 +
          v2Vec (g.1 : Mat3) 2 ^ 2 := rfl
    rw [this]; exact (((hv2 0).pow 2).add ((hv2 1).pow 2)).add ((hv2 2).pow 2)
  exact (isClosed_le hc10.abs continuous_const).inter
    ((isClosed_le hc20.abs continuous_const).inter
      ((isClosed_le hc21.abs continuous_const).inter
        ((isClosed_le ha0 (continuous_const.mul ha1)).inter
          (isClosed_le ha1 (continuous_const.mul ha2)))))

/-! ### Elementary `SL₃(ℤ)` Bezout extension and Hermite reduction -/

lemma exists_SL3Z_with_row0 (v : Fin 3 → ℤ)
    (hprim : ∀ d : ℕ, 1 < d → ¬ (∀ j : Fin 3, (d : ℤ) ∣ v j)) :
    v ≠ 0 → ∃ Z : Mat3Z, Z.det = 1 ∧ Z 0 = v := by
  intro hv
  let x := v 0; let y := v 1; let z := v 2
  let g12 : ℕ := Int.gcd x y
  by_cases hg0 : g12 = 0
  · have hgcd0 : x.natAbs.gcd y.natAbs = 0 := hg0
    have hx0 : x = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hgcd0).1
    have hy0 : y = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hgcd0).2
    have hz_ne : z ≠ 0 := by intro hz0; apply hv; ext j; fin_cases j <;> assumption
    have hz_abs : z.natAbs = 1 := by
      by_contra h1
      have hgt : 1 < z.natAbs := by have := Int.natAbs_pos.mpr hz_ne; omega
      apply hprim z.natAbs hgt
      intro j; fin_cases j
      · change (z.natAbs : ℤ) ∣ x; rw [hx0]; exact dvd_zero _
      · change (z.natAbs : ℤ) ∣ y; rw [hy0]; exact dvd_zero _
      · change (z.natAbs : ℤ) ∣ z; exact Int.natAbs_dvd_self
    have hz_sq : z * z = 1 := by
      rcases Int.natAbs_eq_iff.mp hz_abs with h | h <;> simp [h]
    let Z0 : Mat3Z := ![![0, 0, z], ![z, 0, 0], ![0, 1, 0]]
    refine ⟨Z0, ?_, ?_⟩
    · rw [Matrix.det_fin_three]; simp [Z0, hz_sq]
    · ext j; fin_cases j <;> simp [Z0, hx0, hy0, x, y, z]
  · have hgx : (g12 : ℤ) ∣ x := Int.gcd_dvd_left x y
    have hgy : (g12 : ℤ) ∣ y := Int.gcd_dvd_right x y
    let x' : ℤ := x / (g12 : ℤ); let y' : ℤ := y / (g12 : ℤ)
    have hx_eq : (g12 : ℤ) * x' = x := Int.mul_ediv_cancel' hgx
    have hy_eq : (g12 : ℤ) * y' = y := Int.mul_ediv_cancel' hgy
    have hbez1 : Int.gcdA x y * x + Int.gcdB x y * y = (g12 : ℤ) := by
      have h := Int.gcd_eq_gcd_ab x y; linarith
    have hbez1' : Int.gcdA x y * x' + Int.gcdB x y * y' = 1 := by
      have hne : (g12 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg0
      apply mul_left_cancel₀ hne
      calc (g12 : ℤ) * (Int.gcdA x y * x' + Int.gcdB x y * y')
          = Int.gcdA x y * ((g12 : ℤ) * x') + Int.gcdB x y * ((g12 : ℤ) * y') := by ring
        _ = Int.gcdA x y * x + Int.gcdB x y * y := by rw [hx_eq, hy_eq]
        _ = (g12 : ℤ) * 1 := by rw [hbez1, mul_one]
    have hgcd3 : Int.gcd (g12 : ℤ) z = 1 := by
      by_contra hne1
      have hpos3 : 0 < Int.gcd (g12 : ℤ) z := by
        apply Nat.pos_of_ne_zero; intro h0
        have h0' : g12.gcd z.natAbs = 0 := h0
        exact hg0 (Nat.gcd_eq_zero_iff.mp h0').1
      have hgt : 1 < Int.gcd (g12 : ℤ) z := by omega
      apply hprim (Int.gcd (g12 : ℤ) z) hgt
      intro j; fin_cases j
      · exact dvd_trans (Int.gcd_dvd_left (g12 : ℤ) z) hgx
      · exact dvd_trans (Int.gcd_dvd_left (g12 : ℤ) z) hgy
      · exact Int.gcd_dvd_right (g12 : ℤ) z
    have hbez2 : Int.gcdA (g12 : ℤ) z * (g12 : ℤ) + Int.gcdB (g12 : ℤ) z * z = 1 := by
      have h := Int.gcd_eq_gcd_ab (g12 : ℤ) z; rw [hgcd3, Nat.cast_one] at h; linarith
    let a := Int.gcdA x y; let b := Int.gcdB x y
    let u := Int.gcdA (g12 : ℤ) z; let w := Int.gcdB (g12 : ℤ) z
    let Z : Mat3Z := ![![x, y, z], ![-b, a, 0], ![-w * x', -w * y', u]]
    refine ⟨Z, ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      simp only [Z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← hx_eq, ← hy_eq]
      have hdet_alg :
          (g12 : ℤ) * x' * (a * u - 0 * (-w * y')) - (g12 : ℤ) * y' * (-b * u - 0 * (-w * x')) +
            z * (-b * (-w * y') - a * (-w * x')) =
          (u * (g12 : ℤ) + w * z) * (a * x' + b * y') := by ring
      have huw : u * (g12 : ℤ) + w * z = 1 := hbez2
      have hab : a * x' + b * y' = 1 := hbez1'
      linarith [hdet_alg,
        show (u * (g12 : ℤ) + w * z) * (a * x' + b * y') = 1 by rw [huw, hab, mul_one]]
    · ext j; fin_cases j <;> simp [Z, x, y, z]

lemma exists_SL2Z_block (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hprim : ∀ d : ℕ, 1 < d → ¬ ((d : ℤ) ∣ p ∧ (d : ℤ) ∣ q)) :
    ∃ Z : Mat3Z, Z.det = 1 ∧ Z 0 = ![1, 0, 0] ∧ Z 1 = ![0, p, q] := by
  have hgcd : Int.gcd p q = 1 := by
    by_contra hne1
    have hpos : 0 < Int.gcd p q := by
      apply Nat.pos_of_ne_zero; intro h0
      have hp0 : p = 0 :=
        Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (h0 ▸ Nat.gcd_dvd_left p.natAbs q.natAbs))
      have hq0 : q = 0 :=
        Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (h0 ▸ Nat.gcd_dvd_right p.natAbs q.natAbs))
      rcases hpq with h | h <;> exact h (by assumption)
    have hgt : 1 < Int.gcd p q := by omega
    exact hprim (Int.gcd p q) hgt ⟨Int.gcd_dvd_left p q, Int.gcd_dvd_right p q⟩
  have hbez : Int.gcdA p q * p + Int.gcdB p q * q = 1 := by
    have h := Int.gcd_eq_gcd_ab p q; rw [hgcd, Nat.cast_one] at h; linarith
  let Z : Mat3Z := ![![1, 0, 0], ![0, p, q], ![0, -Int.gcdB p q, Int.gcdA p q]]
  refine ⟨Z, ?_, by ext j; fin_cases j <;> simp [Z], by ext j; fin_cases j <;> simp [Z]⟩
  rw [Matrix.det_fin_three]; simp [Z]; linarith

lemma vecMul_real_eq_zero_iff (g : ↥SL3) (w : Vec3) :
    (fun j => ∑ i : Fin 3, w i * (g.1 : Mat3) i j) = 0 ↔ w = 0 := by
  constructor
  · intro h0
    let ginv : Mat3 := ((g.1⁻¹ : GL (Fin 3) ℝ) : Mat3)
    have hmul : (g.1 : Mat3) * ginv = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext i
    calc w i = ∑ k : Fin 3, w k * ((g.1 : Mat3) * ginv) k i := by
          rw [hmul, Finset.sum_eq_single i (fun k _ hk => by simp [hk])
            (fun hi => absurd (Finset.mem_univ i) hi)]; simp
      _ = ∑ k : Fin 3, ∑ j : Fin 3, w k * (g.1 : Mat3) k j * ginv j i := by
          apply Finset.sum_congr rfl; intro k _
          simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin 3, (∑ k : Fin 3, w k * (g.1 : Mat3) k j) * ginv j i := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          simp only [Finset.sum_mul]
      _ = 0 := by
          apply Finset.sum_eq_zero; intro j _
          have hj := congrFun h0 j; simp [hj]
  · rintro rfl; ext j; simp

lemma vecMul_int_bound (g : ↥SL3) (C : ℝ) :
    ∃ B : ℕ, ∀ v : Fin 3 → ℤ, normSq3 (fun j => ∑ i : Fin 3, (v i : ℝ) * (g.1 : Mat3) i j) ≤ C →
      ∀ i : Fin 3, |v i| ≤ (B : ℤ) := by
  let ginv : Mat3 := ((g.1⁻¹ : GL (Fin 3) ℝ) : Mat3)
  let M : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |ginv j i|
  let B : ℕ := ⌈Real.sqrt (max C 0) * M⌉₊ + 1
  refine ⟨B, fun v hv i => ?_⟩
  let w : Vec3 := fun j => ∑ k : Fin 3, (v k : ℝ) * (g.1 : Mat3) k j
  have hv_rec : (v i : ℝ) = ∑ j : Fin 3, w j * ginv j i := by
    have hmul : (g.1 : Mat3) * ginv = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc (v i : ℝ) = ∑ k : Fin 3, (v k : ℝ) * ((g.1 : Mat3) * ginv) k i := by
          rw [hmul, Finset.sum_eq_single i (fun k _ hk => by simp [hk])
            (fun hi => absurd (Finset.mem_univ i) hi)]; simp
      _ = ∑ k : Fin 3, ∑ j : Fin 3, (v k : ℝ) * (g.1 : Mat3) k j * ginv j i := by
          apply Finset.sum_congr rfl; intro k _
          simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin 3, w j * ginv j i := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          simp only [w, Finset.sum_mul]
  have hw_bound : ∀ j : Fin 3, |w j| ≤ Real.sqrt (max C 0) := fun j =>
    le_trans (abs_entry_le_sqrt_normSq3 w j) (Real.sqrt_le_sqrt (le_trans hv (le_max_left C 0)))
  have habs_R : |(v i : ℝ)| ≤ (B : ℝ) := by
    rw [hv_rec]
    calc |∑ j : Fin 3, w j * ginv j i|
        ≤ ∑ j : Fin 3, |w j * ginv j i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 3, |w j| * |ginv j i| := by simp [abs_mul]
      _ ≤ ∑ j : Fin 3, Real.sqrt (max C 0) * |ginv j i| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw_bound j) (abs_nonneg _)
      _ = Real.sqrt (max C 0) * ∑ j : Fin 3, |ginv j i| := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt (max C 0) * M := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          dsimp only [M]
          exact Finset.single_le_sum (f := fun i' => ∑ j : Fin 3, |ginv j i'|)
            (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg (ginv j i'))
            (Finset.mem_univ i)
      _ ≤ (B : ℝ) := by
          have h1 : Real.sqrt (max C 0) * M ≤ (⌈Real.sqrt (max C 0) * M⌉₊ : ℝ) := Nat.le_ceil _
          dsimp only [B]; push_cast; linarith
  exact_mod_cast (by simpa [Int.cast_abs] using habs_R : ((|v i| : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ))

def mkSL3OfInt (Z : Mat3Z) (hZ : Z.det = 1) : ↥SL3 :=
  have hmul : Z * Z.adjugate = 1 := by rw [Matrix.mul_adjugate, hZ, one_smul]
  have hmul' : Z.adjugate * Z = 1 := by rw [Matrix.adjugate_mul, hZ, one_smul]
  ⟨⟨Z.map (Int.castRingHom ℝ), Z.adjugate.map (Int.castRingHom ℝ),
      by rw [← Matrix.map_mul, hmul]; ext i j; simp [Matrix.one_apply],
      by rw [← Matrix.map_mul, hmul']; ext i j; simp [Matrix.one_apply]⟩,
    by
      change (Z.map (Int.castRingHom ℝ)).det = 1
      have h1 := (RingHom.map_det (Int.castRingHom ℝ) Z).symm
      simp only [RingHom.mapMatrix_apply, hZ, map_one] at h1; exact h1⟩

lemma hermite_step1 (g : ↥SL3) :
    ∃ (Z₁ : Mat3Z) (hZ₁ : Z₁.det = 1),
      let g₁ : ↥SL3 := mkSL3OfInt Z₁ hZ₁ * g
      ∀ v : Fin 3 → ℤ, v ≠ 0 →
        a0Sq (g₁.1 : Mat3) ≤ normSq3 (fun j => ∑ i : Fin 3, (v i : ℝ) * (g₁.1 : Mat3) i j) := by
  classical
  let f1 : (Fin 3 → ℤ) → ℝ := fun v => normSq3 (fun j => ∑ i : Fin 3, (v i : ℝ) * (g.1 : Mat3) i j)
  let e0 : Fin 3 → ℤ := ![1, 0, 0]
  have he0_ne : e0 ≠ 0 := by intro h; have := congrFun h 0; simp [e0] at this
  rcases vecMul_int_bound g (f1 e0) with ⟨B1, hB1⟩
  let Box1 : Finset (Fin 3 → ℤ) :=
    (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(B1 : ℤ)) (B1 : ℤ))).filter (fun v => v ≠ 0)
  have he0_mem : e0 ∈ Box1 :=
    Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr (abs_le.mp (hB1 e0 (le_refl _) i)), he0_ne⟩
  obtain ⟨v₀, hv₀_mem, hv₀_min_box⟩ := Finset.exists_min_image Box1 f1 ⟨e0, he0_mem⟩
  have hv₀_ne : v₀ ≠ 0 := (Finset.mem_filter.mp hv₀_mem).2
  have hv₀_min : ∀ v : Fin 3 → ℤ, v ≠ 0 → f1 v₀ ≤ f1 v := by
    intro v hv
    by_cases hle : f1 v ≤ f1 e0
    · exact hv₀_min_box v (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_Icc.mpr (abs_le.mp (hB1 v hle i)), hv⟩)
    · exact le_trans (hv₀_min_box e0 he0_mem) (le_of_not_ge hle)
  have hv₀_prim : ∀ d : ℕ, 1 < d → ¬ (∀ j : Fin 3, (d : ℤ) ∣ v₀ j) := by
    intro d hd hdvd
    let v' : Fin 3 → ℤ := fun j => v₀ j / (d : ℤ)
    have hv₀_eq : ∀ j, (v₀ j : ℝ) = (d : ℝ) * (v' j : ℝ) := fun j => by
      exact_mod_cast (Int.mul_ediv_cancel' (hdvd j)).symm
    have hv'_ne : v' ≠ 0 := by
      intro h0; apply hv₀_ne; ext j
      have h := Int.mul_ediv_cancel' (hdvd j)
      have hj : v' j = 0 := congrFun h0 j
      change (d : ℤ) * v' j = v₀ j at h; rw [hj, mul_zero] at h; exact h.symm
    have hf_scale : f1 v₀ = (d : ℝ) ^ 2 * f1 v' := by
      have hvec : (fun j => ∑ i : Fin 3, (v₀ i : ℝ) * (g.1 : Mat3) i j) =
          (d : ℝ) • (fun j => ∑ i : Fin 3, (v' i : ℝ) * (g.1 : Mat3) i j) := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; rw [hv₀_eq i]; ring
      dsimp only [f1]; rw [hvec, normSq3_smul]
    have hf'_pos : 0 < f1 v' := by
      rw [normSq3_pos_iff]
      intro h0
      have hw0 := (vecMul_real_eq_zero_iff g (fun i => (v' i : ℝ))).mp h0
      apply hv'_ne; ext i
      have hi : (v' i : ℝ) = ((0 : ℤ) : ℝ) := by simpa using congrFun hw0 i
      exact Int.cast_injective hi
    have hd2 : (1 : ℝ) < (d : ℝ) ^ 2 := by
      have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hmin := hv₀_min v' hv'_ne
    nlinarith
  rcases exists_SL3Z_with_row0 v₀ hv₀_prim hv₀_ne with ⟨Z₁, hZ₁, hZ₁_row0⟩
  refine ⟨Z₁, hZ₁, fun v hv => ?_⟩
  let g₁ : ↥SL3 := mkSL3OfInt Z₁ hZ₁ * g
  have hrow0 : (g₁.1 : Mat3) 0 = fun j => ∑ i : Fin 3, (v₀ i : ℝ) * (g.1 : Mat3) i j := by
    ext j
    change (Z₁.map (Int.castRingHom ℝ) * (g.1 : Mat3)) 0 j = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro i _
    simp only [Matrix.map_apply, Int.coe_castRingHom]
    rw [congrFun hZ₁_row0 i]
  have ha0_eq : a0Sq (g₁.1 : Mat3) = f1 v₀ := by unfold a0Sq f1; rw [hrow0]
  let w : Fin 3 → ℤ := fun k => ∑ i : Fin 3, v i * Z₁ i k
  have hw_ne : w ≠ 0 := by
    intro hw0; apply hv; ext i
    have hmul : Z₁ * Z₁.adjugate = 1 := by rw [Matrix.mul_adjugate, hZ₁, one_smul]
    calc v i = ∑ j : Fin 3, v j * (Z₁ * Z₁.adjugate) j i := by
          rw [hmul, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
            (fun hi => absurd (Finset.mem_univ i) hi)]; simp
      _ = ∑ k : Fin 3, w k * Z₁.adjugate k i := by
          simp only [w, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = 0 := by apply Finset.sum_eq_zero; intro k _; rw [hw0]; simp
  have hvec_eq : (fun j => ∑ i : Fin 3, (v i : ℝ) * (g₁.1 : Mat3) i j) =
      (fun j => ∑ k : Fin 3, (w k : ℝ) * (g.1 : Mat3) k j) := by
    ext j
    change ∑ i : Fin 3, (v i : ℝ) * (Z₁.map (Int.castRingHom ℝ) * (g.1 : Mat3)) i j = _
    simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    simp only [w, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
  rw [ha0_eq, hvec_eq]
  exact hv₀_min w hw_ne

lemma hermite_step2 (g₁ : ↥SL3) :
    ∃ (Z₂ : Mat3Z) (hZ₂ : Z₂.det = 1), Z₂ 0 = ![1, 0, 0] ∧
      let g₂ : ↥SL3 := mkSL3OfInt Z₂ hZ₂ * g₁
      ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) →
        a1Sq (g₂.1 : Mat3) ≤
          normSq3 ((p : ℝ) • v1Vec (g₂.1 : Mat3) +
            (q : ℝ) • ((g₂.1 : Mat3) 2 - c20 (g₂.1 : Mat3) • (g₂.1 : Mat3) 0)) := by
  classical
  let r0 : Vec3 := (g₁.1 : Mat3) 0
  have ha0_pos : 0 < a0Sq (g₁.1 : Mat3) :=
    a0Sq_pos_of_det_ne_zero (by rw [(g₁.2 : (g₁.1 : Mat3).det = 1)]; norm_num)
  have ha0_ne : a0Sq (g₁.1 : Mat3) ≠ 0 := ne_of_gt ha0_pos
  let proj0 : Vec3 → Vec3 := fun w => w - ((w ⬝ᵥ r0) / a0Sq (g₁.1 : Mat3)) • r0
  have hproj0_lin : ∀ (a b : ℝ) (w₁ w₂ : Vec3),
      proj0 (a • w₁ + b • w₂) = a • proj0 w₁ + b • proj0 w₂ := by
    intro a b w₁ w₂; ext j
    simp only [proj0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_dotProduct, smul_dotProduct]
    ring
  have hproj0_orth : ∀ w : Vec3, proj0 w ⬝ᵥ r0 = 0 := by
    intro w
    simp only [proj0, sub_dotProduct, smul_dotProduct, smul_eq_mul, ← normSq3_eq_dot]
    change w ⬝ᵥ r0 - (w ⬝ᵥ r0) / a0Sq (g₁.1 : Mat3) * a0Sq (g₁.1 : Mat3) = 0
    rw [div_mul_cancel₀ _ ha0_ne, sub_self]
  let P1 : Vec3 := proj0 ((g₁.1 : Mat3) 1)
  let P2 : Vec3 := proj0 ((g₁.1 : Mat3) 2)
  let f2 : ℤ × ℤ → ℝ := fun pq => normSq3 ((pq.1 : ℝ) • P1 + (pq.2 : ℝ) • P2)
  -- Bound (p, q) using vecMul_int_bound on rounded r0-coordinate!
  let C2 : ℝ := f2 (1, 0) + (1 / 4 : ℝ) * a0Sq (g₁.1 : Mat3)
  rcases vecMul_int_bound g₁ C2 with ⟨B2, hB2⟩
  have hbound_pq : ∀ p q : ℤ, f2 (p, q) ≤ f2 (1, 0) → |p| ≤ (B2 : ℤ) ∧ |q| ≤ (B2 : ℤ) := by
    intro p q hpq
    let w : Vec3 := (p : ℝ) • (g₁.1 : Mat3) 1 + (q : ℝ) • (g₁.1 : Mat3) 2
    let t : ℝ := (w ⬝ᵥ r0) / a0Sq (g₁.1 : Mat3)
    let m : ℤ := ⌊t + 1 / 2⌋
    have htm : |t - (m : ℝ)| ≤ 1 / 2 := by
      have h1 : (m : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
      have h2 : t + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let v : Fin 3 → ℤ := ![-m, p, q]
    have hvg : (fun j => ∑ i : Fin 3, (v i : ℝ) * (g₁.1 : Mat3) i j) =
        proj0 w + (t - (m : ℝ)) • r0 := by
      ext j
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_neg,
        proj0, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w, t, r0]
      ring
    have hnorm : normSq3 (fun j => ∑ i : Fin 3, (v i : ℝ) * (g₁.1 : Mat3) i j) ≤ C2 := by
      rw [hvg, normSq3_add_of_dot_zero (by rw [dotProduct_smul, hproj0_orth w, smul_zero])]
      have hpw : proj0 w = (p : ℝ) • P1 + (q : ℝ) • P2 := hproj0_lin _ _ _ _
      rw [hpw, normSq3_smul]
      have hsq : (t - (m : ℝ)) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp htm; nlinarith
      have hle : (t - (m : ℝ)) ^ 2 * a0Sq (g₁.1 : Mat3) ≤ (1 / 4 : ℝ) * a0Sq (g₁.1 : Mat3) :=
        mul_le_mul_of_nonneg_right hsq (le_of_lt ha0_pos)
      exact add_le_add hpq hle
    exact ⟨by simpa [v] using hB2 v hnorm 1, by simpa [v] using hB2 v hnorm 2⟩
  let Box2 : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(B2 : ℤ)) (B2 : ℤ)) ×ˢ (Finset.Icc (-(B2 : ℤ)) (B2 : ℤ))).filter
      (fun pq => pq.1 ≠ 0 ∨ pq.2 ≠ 0)
  have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ Box2 := by
    have hb := hbound_pq 1 0 (le_refl _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hb.1),
      Finset.mem_Icc.mpr (abs_le.mp hb.2)⟩, Or.inl one_ne_zero⟩
  obtain ⟨pq₀, hpq₀_mem, hpq₀_min_box⟩ := Finset.exists_min_image Box2 f2 ⟨(1, 0), h10_mem⟩
  have hpq₀_ne : pq₀.1 ≠ 0 ∨ pq₀.2 ≠ 0 := (Finset.mem_filter.mp hpq₀_mem).2
  have hpq₀_min : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → f2 pq₀ ≤ f2 (p, q) := by
    intro p q hpq
    by_cases hle : f2 (p, q) ≤ f2 (1, 0)
    · have hb := hbound_pq p q hle
      exact hpq₀_min_box (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (abs_le.mp hb.1), Finset.mem_Icc.mpr (abs_le.mp hb.2)⟩, hpq⟩)
    · exact le_trans (hpq₀_min_box (1, 0) h10_mem) (le_of_not_ge hle)
  have hpq₀_prim : ∀ d : ℕ, 1 < d → ¬ ((d : ℤ) ∣ pq₀.1 ∧ (d : ℤ) ∣ pq₀.2) := by
    intro d hd ⟨hd1, hd2⟩
    let p' := pq₀.1 / (d : ℤ); let q' := pq₀.2 / (d : ℤ)
    have hp_eq : (pq₀.1 : ℝ) = (d : ℝ) * (p' : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hd1).symm
    have hq_eq : (pq₀.2 : ℝ) = (d : ℝ) * (q' : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hd2).symm
    have hpq'_ne : p' ≠ 0 ∨ q' ≠ 0 := by
      rcases hpq₀_ne with h | h
      · left; intro hp0; apply h
        have := Int.mul_ediv_cancel' hd1; change (d : ℤ) * p' = pq₀.1 at this
        rw [hp0, mul_zero] at this; exact this.symm
      · right; intro hq0; apply h
        have := Int.mul_ediv_cancel' hd2; change (d : ℤ) * q' = pq₀.2 at this
        rw [hq0, mul_zero] at this; exact this.symm
    have hf_scale : f2 pq₀ = (d : ℝ) ^ 2 * f2 (p', q') := by
      have hvec : (pq₀.1 : ℝ) • P1 + (pq₀.2 : ℝ) • P2 =
          (d : ℝ) • ((p' : ℝ) • P1 + (q' : ℝ) • P2) := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp_eq, hq_eq]; ring
      dsimp only [f2]; rw [hvec, normSq3_smul]
    have hf'_pos : 0 < f2 (p', q') := by
      rw [normSq3_pos_iff]; intro h0
      let w : Vec3 := (p' : ℝ) • (g₁.1 : Mat3) 1 + (q' : ℝ) • (g₁.1 : Mat3) 2
      have hpw0 : proj0 w = 0 := by rw [hproj0_lin]; exact h0
      let c0 : ℝ := -((w ⬝ᵥ r0) / a0Sq (g₁.1 : Mat3))
      have hlin0 : (fun j => ∑ i : Fin 3,
          (![c0, (p' : ℝ), (q' : ℝ)] i) * (g₁.1 : Mat3) i j) = 0 := by
        ext j
        have hj := congrFun hpw0 j
        simp only [proj0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          w, r0] at hj
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, c0, w, r0]
        linarith
      have hzero := (vecMul_real_eq_zero_iff g₁ ![c0, (p' : ℝ), (q' : ℝ)]).mp hlin0
      rcases hpq'_ne with hp0 | hq0
      · exact hp0 (by simpa using congrFun hzero 1)
      · exact hq0 (by simpa using congrFun hzero 2)
    have hd2 : (1 : ℝ) < (d : ℝ) ^ 2 := by
      have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hmin := hpq₀_min p' q' hpq'_ne
    nlinarith
  rcases exists_SL2Z_block pq₀.1 pq₀.2 hpq₀_ne hpq₀_prim with ⟨Z₂, hZ₂, hZ₂_r0, hZ₂_r1⟩
  refine ⟨Z₂, hZ₂, hZ₂_r0, fun p q hpq => ?_⟩
  let g₂ : ↥SL3 := mkSL3OfInt Z₂ hZ₂ * g₁
  have hr0_eq : (g₂.1 : Mat3) 0 = r0 := by
    ext j; change (Z₂.map (Int.castRingHom ℝ) * (g₁.1 : Mat3)) 0 j = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [Matrix.map_apply, congrFun hZ₂_r0 0, congrFun hZ₂_r0 1, congrFun hZ₂_r0 2, r0]
  have hr1_eq : (g₂.1 : Mat3) 1 =
      (pq₀.1 : ℝ) • (g₁.1 : Mat3) 1 + (pq₀.2 : ℝ) • (g₁.1 : Mat3) 2 := by
    ext j; change (Z₂.map (Int.castRingHom ℝ) * (g₁.1 : Mat3)) 1 j = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [Matrix.map_apply, congrFun hZ₂_r1 0, congrFun hZ₂_r1 1, congrFun hZ₂_r1 2]
  have hv1_eq : v1Vec (g₂.1 : Mat3) = (pq₀.1 : ℝ) • P1 + (pq₀.2 : ℝ) • P2 := by
    unfold v1Vec c10 a0Sq; rw [hr0_eq, hr1_eq]
    exact hproj0_lin _ _ _ _
  have hproj_r2 : (g₂.1 : Mat3) 2 - c20 (g₂.1 : Mat3) • (g₂.1 : Mat3) 0 =
      (Z₂ 2 1 : ℝ) • P1 + (Z₂ 2 2 : ℝ) • P2 := by
    have hr2 : (g₂.1 : Mat3) 2 = (Z₂ 2 0 : ℝ) • r0 + (Z₂ 2 1 : ℝ) • (g₁.1 : Mat3) 1 +
        (Z₂ 2 2 : ℝ) • (g₁.1 : Mat3) 2 := by
      ext j; change (Z₂.map (Int.castRingHom ℝ) * (g₁.1 : Mat3)) 2 j = _
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [r0, add_assoc]
    have hpr0 : proj0 r0 = 0 := by
      ext j; simp only [proj0, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        ← normSq3_eq_dot]
      change r0 j - a0Sq (g₁.1 : Mat3) / a0Sq (g₁.1 : Mat3) * r0 j = 0
      rw [div_self ha0_ne, one_mul, sub_self]
    have h1 : (g₂.1 : Mat3) 2 - c20 (g₂.1 : Mat3) • (g₂.1 : Mat3) 0 = proj0 ((g₂.1 : Mat3) 2) := by
      unfold c20 proj0 a0Sq; rw [hr0_eq]
    have hlin3 : proj0 ((Z₂ 2 0 : ℝ) • r0 + (Z₂ 2 1 : ℝ) • (g₁.1 : Mat3) 1 +
        (Z₂ 2 2 : ℝ) • (g₁.1 : Mat3) 2) =
        (Z₂ 2 0 : ℝ) • proj0 r0 + (Z₂ 2 1 : ℝ) • P1 + (Z₂ 2 2 : ℝ) • P2 := by
      have ha : (Z₂ 2 0 : ℝ) • r0 + (Z₂ 2 1 : ℝ) • (g₁.1 : Mat3) 1 +
          (Z₂ 2 2 : ℝ) • (g₁.1 : Mat3) 2 =
          (1 : ℝ) • ((Z₂ 2 0 : ℝ) • r0 + (Z₂ 2 1 : ℝ) • (g₁.1 : Mat3) 1) +
          (Z₂ 2 2 : ℝ) • (g₁.1 : Mat3) 2 := by rw [one_smul]
      rw [ha, hproj0_lin, one_smul, hproj0_lin]
    rw [h1, hr2, hlin3, hpr0, smul_zero, zero_add]
  have hcomb : (p : ℝ) • v1Vec (g₂.1 : Mat3) +
      (q : ℝ) • ((g₂.1 : Mat3) 2 - c20 (g₂.1 : Mat3) • (g₂.1 : Mat3) 0) =
      ((p * pq₀.1 + q * Z₂ 2 1 : ℤ) : ℝ) • P1 + ((p * pq₀.2 + q * Z₂ 2 2 : ℤ) : ℝ) • P2 := by
    rw [hv1_eq, hproj_r2]; ext j; simp; ring
  have hdet2 : pq₀.1 * Z₂ 2 2 - pq₀.2 * Z₂ 2 1 = 1 := by
    have hd := hZ₂; rw [Matrix.det_fin_three] at hd
    rw [congrFun hZ₂_r0 0, congrFun hZ₂_r0 1, congrFun hZ₂_r0 2,
      congrFun hZ₂_r1 0, congrFun hZ₂_r1 1, congrFun hZ₂_r1 2] at hd
    simp at hd; linarith
  have hne_comb : (p * pq₀.1 + q * Z₂ 2 1) ≠ 0 ∨ (p * pq₀.2 + q * Z₂ 2 2) ≠ 0 := by
    by_contra h0; push Not at h0
    have hp0 : p = 0 := by
      have := congrArg (fun x => x * Z₂ 2 2) h0.1
      have := congrArg (fun x => x * Z₂ 2 1) h0.2
      nlinarith
    have hq0 : q = 0 := by
      rw [hp0, zero_mul, zero_add] at h0
      have := congrArg (fun x => x * pq₀.1) h0.2
      have := congrArg (fun x => x * pq₀.2) h0.1
      nlinarith
    rcases hpq with h | h <;> exact h (by assumption)
  have ha1_eq : a1Sq (g₂.1 : Mat3) = f2 pq₀ := by unfold a1Sq f2; rw [hv1_eq]
  rw [ha1_eq, hcomb]
  exact hpq₀_min _ _ hne_comb

lemma hermite_reduction (g : ↥SL3) :
    ∃ Z : Mat3Z, Z.det = 1 ∧ ∃ h : ↥SL3,
      (h.1 : Mat3) = Z.map (Int.castRingHom ℝ) * (g.1 : Mat3) ∧ h ∈ siegelSL3 := by
  rcases hermite_step1 g with ⟨Z₁, hZ₁, hmin1⟩
  let g₁ : ↥SL3 := mkSL3OfInt Z₁ hZ₁ * g
  rcases hermite_step2 g₁ with ⟨Z₂, hZ₂, hZ₂_r0, hmin2⟩
  let g₂ : ↥SL3 := mkSL3OfInt Z₂ hZ₂ * g₁
  -- Rounding integers m10, m21, m20
  let m10 : ℤ := ⌊c10 (g₂.1 : Mat3) + 1 / 2⌋
  let m21 : ℤ := ⌊c21 (g₂.1 : Mat3) + 1 / 2⌋
  let L1 : Mat3Z := ![![1, 0, 0], ![-m10, 1, 0], ![0, 0, 1]]
  let L2 : Mat3Z := ![![1, 0, 0], ![0, 1, 0], ![0, -m21, 1]]
  have hL1 : L1.det = 1 := by rw [Matrix.det_fin_three]; simp [L1]
  have hL2 : L2.det = 1 := by rw [Matrix.det_fin_three]; simp [L2]
  let g₄ : ↥SL3 := mkSL3OfInt L2 hL2 * (mkSL3OfInt L1 hL1 * g₂)
  let m20 : ℤ := ⌊c20 (g₄.1 : Mat3) + 1 / 2⌋
  let L3 : Mat3Z := ![![1, 0, 0], ![0, 1, 0], ![-m20, 0, 1]]
  have hL3 : L3.det = 1 := by rw [Matrix.det_fin_three]; simp [L3]
  let Z : Mat3Z := L3 * L2 * L1 * Z₂ * Z₁
  have hZ : Z.det = 1 := by
    simp only [Z, Matrix.det_mul, hL3, hL2, hL1, hZ₂, hZ₁, mul_one]
  let h : ↥SL3 := mkSL3OfInt L3 hL3 * g₄
  refine ⟨Z, hZ, h, ?_, ?_⟩
  · change ((L3.map (Int.castRingHom ℝ)) * ((L2.map (Int.castRingHom ℝ)) *
      ((L1.map (Int.castRingHom ℝ)) * ((Z₂.map (Int.castRingHom ℝ)) *
        ((Z₁.map (Int.castRingHom ℝ)) * (g.1 : Mat3)))))) = _
    simp only [Z, Matrix.map_mul, Matrix.mul_assoc]
  · -- Compute rows of h in terms of rows of g₂
    have hr0_h : (h.1 : Mat3) 0 = (g₂.1 : Mat3) 0 := by
      ext j
      change (L3.map (Int.castRingHom ℝ) * (L2.map (Int.castRingHom ℝ) *
        (L1.map (Int.castRingHom ℝ) * (g₂.1 : Mat3)))) 0 j = _
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
      simp [L3, L2, L1]
    have hr1_h : (h.1 : Mat3) 1 = (g₂.1 : Mat3) 1 - (m10 : ℝ) • (g₂.1 : Mat3) 0 := by
      ext j
      change (L3.map (Int.castRingHom ℝ) * (L2.map (Int.castRingHom ℝ) *
        (L1.map (Int.castRingHom ℝ) * (g₂.1 : Mat3)))) 1 j = _
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
      simp [L3, L2, L1]; ring
    have hr0_g4 : (g₄.1 : Mat3) 0 = (g₂.1 : Mat3) 0 := by
      ext j
      change (L2.map (Int.castRingHom ℝ) * (L1.map (Int.castRingHom ℝ) * (g₂.1 : Mat3))) 0 j = _
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
      simp [L2, L1]
    have hr2_g4 : (g₄.1 : Mat3) 2 =
        (g₂.1 : Mat3) 2 - (m21 : ℝ) • ((g₂.1 : Mat3) 1 - (m10 : ℝ) • (g₂.1 : Mat3) 0) := by
      ext j
      change (L2.map (Int.castRingHom ℝ) * (L1.map (Int.castRingHom ℝ) * (g₂.1 : Mat3))) 2 j = _
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
      simp [L2, L1]; ring
    have hr2_h : (h.1 : Mat3) 2 = (g₄.1 : Mat3) 2 - (m20 : ℝ) • (g₂.1 : Mat3) 0 := by
      ext j
      change (L3.map (Int.castRingHom ℝ) * (g₄.1 : Mat3)) 2 j = _
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
      simp [L3, hr0_g4]; ring
    have ha0_pos : 0 < a0Sq (g₂.1 : Mat3) :=
      a0Sq_pos_of_det_ne_zero (by rw [(g₂.2 : (g₂.1 : Mat3).det = 1)]; norm_num)
    have ha0_ne : a0Sq (g₂.1 : Mat3) ≠ 0 := ne_of_gt ha0_pos
    have ha1_pos : 0 < a1Sq (g₂.1 : Mat3) :=
      a1Sq_pos_of_det_ne_zero (by rw [(g₂.2 : (g₂.1 : Mat3).det = 1)]; norm_num)
    have ha1_ne : a1Sq (g₂.1 : Mat3) ≠ 0 := ne_of_gt ha1_pos
    have ha0_h : a0Sq (h.1 : Mat3) = a0Sq (g₂.1 : Mat3) := by unfold a0Sq; rw [hr0_h]
    have hc10_h : c10 (h.1 : Mat3) = c10 (g₂.1 : Mat3) - (m10 : ℝ) := by
      unfold c10; rw [ha0_h, hr0_h, hr1_h, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        ← normSq3_eq_dot, sub_div]
      change _ - (m10 : ℝ) * a0Sq (g₂.1 : Mat3) / a0Sq (g₂.1 : Mat3) = _
      rw [mul_div_cancel_right₀ _ ha0_ne]
    have hv1_h : v1Vec (h.1 : Mat3) = v1Vec (g₂.1 : Mat3) := by
      unfold v1Vec; rw [hr0_h, hr1_h, hc10_h]; ext j; simp; ring
    have ha1_h : a1Sq (h.1 : Mat3) = a1Sq (g₂.1 : Mat3) := by unfold a1Sq; rw [hv1_h]
    have hc20_h : c20 (h.1 : Mat3) = c20 (g₄.1 : Mat3) - (m20 : ℝ) := by
      have ha0_g4 : a0Sq (g₄.1 : Mat3) = a0Sq (g₂.1 : Mat3) := by unfold a0Sq; rw [hr0_g4]
      unfold c20; rw [ha0_h, ha0_g4, hr0_h, hr0_g4, hr2_h, sub_dotProduct, smul_dotProduct,
        smul_eq_mul, ← normSq3_eq_dot, sub_div]
      change _ - (m20 : ℝ) * a0Sq (g₂.1 : Mat3) / a0Sq (g₂.1 : Mat3) = _
      rw [mul_div_cancel_right₀ _ ha0_ne]
    have hc21_h : c21 (h.1 : Mat3) = c21 (g₂.1 : Mat3) - (m21 : ℝ) := by
      have h01 : (g₂.1 : Mat3) 0 ⬝ᵥ v1Vec (g₂.1 : Mat3) = 0 := by
        rw [dotProduct_comm]; exact v1Vec_dot_row0 ha0_ne
      have h11 : (g₂.1 : Mat3) 1 ⬝ᵥ v1Vec (g₂.1 : Mat3) = a1Sq (g₂.1 : Mat3) := by
        have hdecomp : (g₂.1 : Mat3) 1 =
            v1Vec (g₂.1 : Mat3) + c10 (g₂.1 : Mat3) • (g₂.1 : Mat3) 0 := by
          unfold v1Vec; abel
        rw [hdecomp, add_dotProduct, smul_dotProduct, h01, smul_zero, add_zero, ← normSq3_eq_dot]
        rfl
      unfold c21; rw [ha1_h, hv1_h, hr2_h, hr2_g4]
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, h01, h11, mul_zero, sub_zero]
      rw [sub_div, mul_div_cancel_right₀ _ ha1_ne]
    have hround : ∀ x : ℝ, |x - (⌊x + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := fun x => by
      have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
      have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc10_le : |c10 (h.1 : Mat3)| ≤ 1 / 2 := by rw [hc10_h]; exact hround _
    have hc20_le : |c20 (h.1 : Mat3)| ≤ 1 / 2 := by rw [hc20_h]; exact hround _
    have hc21_le : |c21 (h.1 : Mat3)| ≤ 1 / 2 := by rw [hc21_h]; exact hround _
    -- Prove a0Sq h ≤ 4 * a1Sq h from hmin1
    have ha01 : a0Sq (h.1 : Mat3) ≤ 4 * a1Sq (h.1 : Mat3) := by
      -- (h.1) 1 is a nonzero integer combination of rows of g₁
      let M_int : Mat3Z := L3 * L2 * L1 * Z₂
      have hM_det : M_int.det = 1 := by simp [M_int, Matrix.det_mul, hL3, hL2, hL1, hZ₂]
      let v : Fin 3 → ℤ := M_int 1
      have hv_ne : v ≠ 0 := by
        intro hv0
        have h0 := hM_det; rw [Matrix.det_fin_three] at h0
        have r0 : M_int 1 0 = 0 := congrFun hv0 0
        have r1 : M_int 1 1 = 0 := congrFun hv0 1
        have r2 : M_int 1 2 = 0 := congrFun hv0 2
        rw [r0, r1, r2] at h0; norm_num at h0
      have hr1_eq : (h.1 : Mat3) 1 = fun j => ∑ i : Fin 3, (v i : ℝ) * (g₁.1 : Mat3) i j := by
        ext j
        have hh_eq : (h.1 : Mat3) = M_int.map (Int.castRingHom ℝ) * (g₁.1 : Mat3) := by
          change L3.map (Int.castRingHom ℝ) * (L2.map (Int.castRingHom ℝ) *
            (L1.map (Int.castRingHom ℝ) * (Z₂.map (Int.castRingHom ℝ) * (g₁.1 : Mat3)))) = _
          simp only [M_int, Matrix.map_mul, Matrix.mul_assoc]
        rw [hh_eq, Matrix.mul_apply]
        simp [v]
      have ha0_g1 : a0Sq (h.1 : Mat3) = a0Sq (g₁.1 : Mat3) := by
        rw [ha0_h]; unfold a0Sq
        have hr0_g2 : (g₂.1 : Mat3) 0 = (g₁.1 : Mat3) 0 := by
          ext j; change (Z₂.map (Int.castRingHom ℝ) * (g₁.1 : Mat3)) 0 j = _
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          simp [Matrix.map_apply, congrFun hZ₂_r0 0, congrFun hZ₂_r0 1, congrFun hZ₂_r0 2]
        rw [hr0_g2]
      have hmin_r1 : a0Sq (h.1 : Mat3) ≤ normSq3 ((h.1 : Mat3) 1) := by
        rw [ha0_g1, hr1_eq]; exact hmin1 v hv_ne
      have hdecomp : normSq3 ((h.1 : Mat3) 1) =
          c10 (h.1 : Mat3) ^ 2 * a0Sq (h.1 : Mat3) + a1Sq (h.1 : Mat3) := by
        have h1 : (h.1 : Mat3) 1 = c10 (h.1 : Mat3) • (h.1 : Mat3) 0 + v1Vec (h.1 : Mat3) := by
          unfold v1Vec; abel
        have hd0 : (c10 (h.1 : Mat3) • (h.1 : Mat3) 0) ⬝ᵥ v1Vec (h.1 : Mat3) = 0 := by
          rw [smul_dotProduct, dotProduct_comm,
            v1Vec_dot_row0 (by rw [ha0_h]; exact ha0_ne), smul_zero]
        rw [h1, normSq3_add_of_dot_zero hd0, normSq3_smul]; rfl
      have hcsq : c10 (h.1 : Mat3) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hc10_le; nlinarith
      rw [hdecomp] at hmin_r1
      nlinarith
    -- Prove a1Sq h ≤ 4 * a2Sq h from hmin2
    have ha12 : a1Sq (h.1 : Mat3) ≤ 4 * a2Sq (h.1 : Mat3) := by
      have hproj_eq : (h.1 : Mat3) 2 - c20 (h.1 : Mat3) • (h.1 : Mat3) 0 =
          ((-m21 : ℤ) : ℝ) • v1Vec (g₂.1 : Mat3) +
            ((1 : ℤ) : ℝ) • ((g₂.1 : Mat3) 2 - c20 (g₂.1 : Mat3) • (g₂.1 : Mat3) 0) := by
        -- Both sides are orthogonal to (g₂.1) 0 and differ by a multiple of (g₂.1) 0!
        have hdiff_mul : ∃ α : ℝ,
            ((h.1 : Mat3) 2 - c20 (h.1 : Mat3) • (h.1 : Mat3) 0) -
            (((-m21 : ℤ) : ℝ) • v1Vec (g₂.1 : Mat3) +
              ((1 : ℤ) : ℝ) • ((g₂.1 : Mat3) 2 - c20 (g₂.1 : Mat3) • (g₂.1 : Mat3) 0)) =
            α • (g₂.1 : Mat3) 0 := by
          refine ⟨-(c20 (h.1 : Mat3)) + (m21 : ℝ) * (m10 : ℝ) - (m20 : ℝ) -
            (m21 : ℝ) * c10 (g₂.1 : Mat3) + c20 (g₂.1 : Mat3), ?_⟩
          rw [hr0_h, hr2_h, hr2_g4]; unfold v1Vec
          ext j; simp; ring
        rcases hdiff_mul with ⟨α, hα⟩
        have hdot0 : (((h.1 : Mat3) 2 - c20 (h.1 : Mat3) • (h.1 : Mat3) 0) -
            (((-m21 : ℤ) : ℝ) • v1Vec (g₂.1 : Mat3) +
              ((1 : ℤ) : ℝ) • ((g₂.1 : Mat3) 2 - c20 (g₂.1 : Mat3) • (g₂.1 : Mat3) 0))) ⬝ᵥ
            (g₂.1 : Mat3) 0 = 0 := by
          have hd_h : ((h.1 : Mat3) 2 - c20 (h.1 : Mat3) • (h.1 : Mat3) 0) ⬝ᵥ
              (g₂.1 : Mat3) 0 = 0 := by
            rw [← hr0_h, sub_dotProduct, smul_dotProduct, smul_eq_mul, c20, ← normSq3_eq_dot]
            change (h.1 : Mat3) 2 ⬝ᵥ (h.1 : Mat3) 0 -
              ((h.1 : Mat3) 2 ⬝ᵥ (h.1 : Mat3) 0) / a0Sq (h.1 : Mat3) * a0Sq (h.1 : Mat3) = 0
            rw [div_mul_cancel₀ _ (by rw [ha0_h]; exact ha0_ne), sub_self]
          have hd_g : ((g₂.1 : Mat3) 2 - c20 (g₂.1 : Mat3) • (g₂.1 : Mat3) 0) ⬝ᵥ
              (g₂.1 : Mat3) 0 = 0 := by
            rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, c20, ← normSq3_eq_dot]
            change (g₂.1 : Mat3) 2 ⬝ᵥ (g₂.1 : Mat3) 0 -
              ((g₂.1 : Mat3) 2 ⬝ᵥ (g₂.1 : Mat3) 0) / a0Sq (g₂.1 : Mat3) * a0Sq (g₂.1 : Mat3) = 0
            rw [div_mul_cancel₀ _ ha0_ne, sub_self]
          simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, hd_h, hd_g,
            v1Vec_dot_row0 ha0_ne, smul_zero, add_zero, sub_zero]
        rw [hα, smul_dotProduct, smul_eq_mul, ← normSq3_eq_dot] at hdot0
        have hα0 : α = 0 := (mul_eq_zero.mp hdot0).resolve_right ha0_ne
        rw [hα0, zero_smul] at hα
        exact sub_eq_zero.mp hα
      have hmin_v2 : a1Sq (h.1 : Mat3) ≤
          normSq3 ((h.1 : Mat3) 2 - c20 (h.1 : Mat3) • (h.1 : Mat3) 0) := by
        rw [ha1_h, hproj_eq]
        exact hmin2 (-m21) 1 (Or.inr one_ne_zero)
      have hdecomp : normSq3 ((h.1 : Mat3) 2 - c20 (h.1 : Mat3) • (h.1 : Mat3) 0) =
          c21 (h.1 : Mat3) ^ 2 * a1Sq (h.1 : Mat3) + a2Sq (h.1 : Mat3) := by
        have h1 : (h.1 : Mat3) 2 - c20 (h.1 : Mat3) • (h.1 : Mat3) 0 =
            c21 (h.1 : Mat3) • v1Vec (h.1 : Mat3) + v2Vec (h.1 : Mat3) := by
          unfold v2Vec; abel
        have hd0 : (c21 (h.1 : Mat3) • v1Vec (h.1 : Mat3)) ⬝ᵥ v2Vec (h.1 : Mat3) = 0 := by
          rw [smul_dotProduct, dotProduct_comm,
            v2Vec_dot_v1Vec (by rw [ha0_h]; exact ha0_ne) (by rw [ha1_h]; exact ha1_ne), smul_zero]
        rw [h1, normSq3_add_of_dot_zero hd0, normSq3_smul]; rfl
      have hcsq : c21 (h.1 : Mat3) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hc21_le; nlinarith
      rw [hdecomp] at hmin_v2
      nlinarith
    exact ⟨hc10_le, hc20_le, hc21_le, ha01, ha12⟩

/-! ### Finite Volume of `SiegelCone` via 3-row Fubini and `O(3)` invariance -/

def cross3 (u v : Vec3) : Vec3 :=
  fun i => match i with
    | 0 => u 1 * v 2 - u 2 * v 1
    | 1 => u 2 * v 0 - u 0 * v 2
    | 2 => u 0 * v 1 - u 1 * v 0

lemma exists_orth_row0 (u0 : Vec3) (hu0 : normSq3 u0 = 1) :
    ∃ U : Mat3, U 0 = u0 ∧ U * Uᵀ = 1 := by
  have hex : ∃ k : Fin 3, u0 k ^ 2 ≤ 1 / 2 := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    unfold normSq3 at hu0; linarith
  rcases hex with ⟨k, hk⟩
  let ek : Vec3 := Pi.single k 1
  have hek_norm : normSq3 ek = 1 := by
    fin_cases k <;> simp [ek, normSq3]
  have hek_dot : ek ⬝ᵥ u0 = u0 k := by
    fin_cases k <;> simp [ek, dotProduct, Fin.sum_univ_three]
  let w : Vec3 := ek - (u0 k) • u0
  have hw_dot : w ⬝ᵥ u0 = 0 := by
    simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      hek_dot, ← normSq3_eq_dot, hu0, mul_one, sub_self]
  have hw_norm : normSq3 w = 1 - u0 k ^ 2 := by
    have h1 : ek = w + (u0 k) • u0 := by unfold w; abel
    have hd : w ⬝ᵥ ((u0 k) • u0) = 0 := by rw [dotProduct_smul, hw_dot, smul_zero]
    have hn := congrArg normSq3 h1
    rw [hek_norm, normSq3_add_of_dot_zero hd, normSq3_smul, hu0, mul_one] at hn
    linarith
  have hw_pos : 0 < normSq3 w := by rw [hw_norm]; linarith
  let nw : ℝ := Real.sqrt (normSq3 w)
  have hnw_pos : 0 < nw := Real.sqrt_pos.mpr hw_pos
  have hnw_sq : nw ^ 2 = normSq3 w := Real.sq_sqrt (le_of_lt hw_pos)
  let u1 : Vec3 := nw⁻¹ • w
  have hu1_norm : normSq3 u1 = 1 := by
    rw [normSq3_smul, inv_pow, hnw_sq, inv_mul_cancel₀ (ne_of_gt hw_pos)]
  have hu01 : u0 ⬝ᵥ u1 = 0 := by
    rw [dotProduct_smul, dotProduct_comm, hw_dot, smul_zero]
  let u2 : Vec3 := cross3 u0 u1
  have hu02 : u0 ⬝ᵥ u2 = 0 := by
    simp only [u2, cross3, dotProduct, Fin.sum_univ_three]; ring
  have hu12 : u1 ⬝ᵥ u2 = 0 := by
    simp only [u2, cross3, dotProduct, Fin.sum_univ_three]; ring
  have hu2_norm : normSq3 u2 = 1 := by
    have hlag : normSq3 u2 + (u0 ⬝ᵥ u1) ^ 2 = normSq3 u0 * normSq3 u1 := by
      simp only [u2, cross3, normSq3, dotProduct, Fin.sum_univ_three]; ring
    rw [hu01, hu0, hu1_norm] at hlag; linarith
  let U : Mat3 := Matrix.of fun i => match i with | 0 => u0 | 1 => u1 | 2 => u2
  have hU0 : U 0 = u0 := rfl
  have hU1 : U 1 = u1 := rfl
  have hU2 : U 2 = u2 := rfl
  refine ⟨U, rfl, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  change U i ⬝ᵥ U j = _
  fin_cases i <;> fin_cases j <;>
    simp [hU0, hU1, hU2, ← normSq3_eq_dot, hu0, hu1_norm, hu2_norm, hu01, hu02, hu12,
      dotProduct_comm u1 u0, dotProduct_comm u2 u0, dotProduct_comm u2 u1]

lemma exists_orth_row01 (u0 u1 : Vec3) (hu0 : normSq3 u0 = 1) (hu1 : normSq3 u1 = 1)
    (hu01 : u0 ⬝ᵥ u1 = 0) :
    ∃ U : Mat3, U 0 = u0 ∧ U 1 = u1 ∧ U * Uᵀ = 1 := by
  let u2 : Vec3 := cross3 u0 u1
  have hu02 : u0 ⬝ᵥ u2 = 0 := by simp only [u2, cross3, dotProduct, Fin.sum_univ_three]; ring
  have hu12 : u1 ⬝ᵥ u2 = 0 := by simp only [u2, cross3, dotProduct, Fin.sum_univ_three]; ring
  have hu2_norm : normSq3 u2 = 1 := by
    have hlag : normSq3 u2 + (u0 ⬝ᵥ u1) ^ 2 = normSq3 u0 * normSq3 u1 := by
      simp only [u2, cross3, normSq3, dotProduct, Fin.sum_univ_three]; ring
    rw [hu01, hu0, hu1] at hlag; linarith
  let U : Mat3 := Matrix.of fun i => match i with | 0 => u0 | 1 => u1 | 2 => u2
  have hU0 : U 0 = u0 := rfl
  have hU1 : U 1 = u1 := rfl
  have hU2 : U 2 = u2 := rfl
  refine ⟨U, rfl, rfl, ?_⟩
  ext i j; rw [Matrix.mul_apply]; change U i ⬝ᵥ U j = _
  fin_cases i <;> fin_cases j <;>
    simp [hU0, hU1, hU2, ← normSq3_eq_dot, hu0, hu1, hu2_norm, hu01, hu02, hu12,
      dotProduct_comm u1 u0, dotProduct_comm u2 u0, dotProduct_comm u2 u1]

lemma volume_preimage_orth_mulVec (U : Mat3) (hU : U * Uᵀ = 1) (s : Set Vec3) :
    (volume : Measure Vec3) ((fun v : Vec3 => U *ᵥ v) ⁻¹' s) = (volume : Measure Vec3) s := by
  have hUT : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  let L : Vec3 ≃ₗ[ℝ] Vec3 :=
    { toFun := fun v => U *ᵥ v
      invFun := fun v => Uᵀ *ᵥ v
      left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hUT, Matrix.one_mulVec]
      right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      map_add' := Matrix.mulVec_add U
      map_smul' := fun c v => Matrix.mulVec_smul U c v }
  have hdet_sq : LinearMap.det L.symm.toLinearMap ^ 2 = 1 := by
    have hlin : L.symm.toLinearMap = Matrix.toLin' Uᵀ := rfl
    rw [hlin, LinearMap.det_toLin', Matrix.det_transpose]
    have := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    nlinarith
  have habs : |LinearMap.det L.symm.toLinearMap| = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure Vec3)) L s
  change (volume : Measure Vec3) (L ⁻¹' s) = _
  rw [hpre, habs, ENNReal.ofReal_one, one_mul]

lemma volume_box3 (R0 R1 R2 : ℝ) (h0 : 0 ≤ R0) (h1 : 0 ≤ R1) (_h2 : 0 ≤ R2) :
    (volume : Measure Vec3)
      {v : Vec3 | |v 0| ≤ R0 ∧ |v 1| ≤ R1 ∧ |v 2| ≤ R2} =
      ENNReal.ofReal (8 * R0 * R1 * R2) := by
  let S : Set Vec3 := Set.univ.pi fun i : Fin 3 => match i with
    | 0 => Set.Icc (-R0) R0
    | 1 => Set.Icc (-R1) R1
    | 2 => Set.Icc (-R2) R2
  have heq : {v : Vec3 | |v 0| ≤ R0 ∧ |v 1| ≤ R1 ∧ |v 2| ≤ R2} = S := by
    ext v
    simp only [S, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv0, hv1, hv2⟩ i
      fin_cases i
      · exact abs_le.mp hv0
      · exact abs_le.mp hv1
      · exact abs_le.mp hv2
    · intro hv
      exact ⟨abs_le.mpr (hv 0), abs_le.mpr (hv 1), abs_le.mpr (hv 2)⟩
  rw [heq]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) S = _
  rw [Measure.pi_pi, Fin.prod_univ_three]
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1; ring

/-- Volume of a single dyadic bin of `SiegelCone`. -/
lemma volume_siegel_bin (r0 r1 r2 : ℤ) :
    (volume : Measure R9)
      {M : R9 | M ∈ SiegelCone ∧
        Real.sqrt (a0Sq (Matrix.of M)) < (2 : ℝ) ^ (r0 + 1) ∧
        Real.sqrt (a1Sq (Matrix.of M)) < (2 : ℝ) ^ (r1 + 1) ∧
        Real.sqrt (a2Sq (Matrix.of M)) < (2 : ℝ) ^ (r2 + 1)} ≤
      ENNReal.ofReal (512 * ((2 : ℝ) ^ (r0 + 1)) ^ 5 * ((2 : ℝ) ^ (r1 + 1)) ^ 3 *
        (2 : ℝ) ^ (r2 + 1)) := by
  let R0 : ℝ := (2 : ℝ) ^ (r0 + 1)
  let R1 : ℝ := (2 : ℝ) ^ (r1 + 1)
  let R2 : ℝ := (2 : ℝ) ^ (r2 + 1)
  have hR0 : 0 ≤ R0 := by positivity
  have hR1 : 0 ≤ R1 := by positivity
  have hR2 : 0 ≤ R2 := by positivity
  let S : Set R9 := {M : R9 | M ∈ SiegelCone ∧
    Real.sqrt (a0Sq (Matrix.of M)) < R0 ∧
    Real.sqrt (a1Sq (Matrix.of M)) < R1 ∧
    Real.sqrt (a2Sq (Matrix.of M)) < R2}
  -- Measure-preserving equivalence R9 ≃ᵐ Vec3 × (Vec3 × Vec3)
  let e1 : R9 ≃ᵐ Vec3 × (Fin 2 → Vec3) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Vec3) 0
  let e2 : (Fin 2 → Vec3) ≃ᵐ Vec3 × Vec3 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Vec3) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Vec3)
        (MeasurableEquiv.funUnique (Fin 1) Vec3))
  let e : R9 ≃ᵐ Vec3 × (Vec3 × Vec3) :=
    e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Vec3) e2)
  have he_mp : MeasurePreserving e (volume : Measure R9)
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) := by
    have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Vec3) 0
    have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => Vec3) 0
    have h3 := volume_preserving_funUnique (Fin 1) Vec3
    exact (h1.trans ((MeasurePreserving.id _).prod (h2.trans ((MeasurePreserving.id _).prod h3))))
  -- Explicit formula for e.symm (x, (y, z))
  let mkM : Vec3 → Vec3 → Vec3 → R9 := fun x y z i => match i with | 0 => x | 1 => y | 2 => z
  have he_symm : ∀ (x y z : Vec3), e.symm (x, (y, z)) = mkM x y z := by
    intro x y z; ext i j
    fin_cases i <;> rfl
  -- Slice predicate T ⊆ Vec3 × (Vec3 × Vec3)
  let T : Set (Vec3 × (Vec3 × Vec3)) := e '' S
  have hvol_eq : (volume : Measure R9) S =
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) T := by
    rw [← he_mp.measure_preimage_equiv T]
    congr 1; ext M; simp [T]
  -- Bound via Tonelli (lintegral of indicator) — using MeasurableSet upper bound!
  -- Actually define an explicit measurable superset T' ⊇ T!
  let slice2 : Vec3 → Vec3 → Set Vec3 := fun x y =>
    if hx : normSq3 x = 0 then ∅
    else
      let v1 : Vec3 := y - ((y ⬝ᵥ x) / normSq3 x) • x
      if hv1 : normSq3 v1 = 0 then ∅
      else
        {z : Vec3 |
          |z ⬝ᵥ ((Real.sqrt (normSq3 x))⁻¹ • x)| ≤ R0 ∧
          |z ⬝ᵥ ((Real.sqrt (normSq3 v1))⁻¹ • v1)| ≤ R1 ∧
          normSq3 (z - ((z ⬝ᵥ x) / normSq3 x) • x - ((z ⬝ᵥ v1) / normSq3 v1) • v1) ≤ R2 ^ 2}
  let slice1 : Vec3 → Set Vec3 := fun x =>
    if hx : normSq3 x = 0 then ∅
    else
      {y : Vec3 |
        |y ⬝ᵥ ((Real.sqrt (normSq3 x))⁻¹ • x)| ≤ R0 ∧
        normSq3 (y - ((y ⬝ᵥ x) / normSq3 x) • x) ≤ R1 ^ 2}
  let slice0 : Set Vec3 := {x : Vec3 | |x 0| ≤ R0 ∧ |x 1| ≤ R0 ∧ |x 2| ≤ R0}
  let T' : Set (Vec3 × (Vec3 × Vec3)) :=
    {p | p.1 ∈ slice0 ∧ p.2.1 ∈ slice1 p.1 ∧ p.2.2 ∈ slice2 p.1 p.2.1}
  have hT_sub : T ⊆ T' := by
    rintro ⟨x, y, z⟩ hmem
    have hS : mkM x y z ∈ S := by
      rcases hmem with ⟨M, hMS, hMe⟩
      have : M = mkM x y z := by rw [← he_symm x y z, ← hMe, e.symm_apply_apply]
      rwa [← this]
    rcases hS with ⟨⟨hdet_pos, _, hc10, hc20, hc21, _, _⟩, ha0_lt, ha1_lt, ha2_lt⟩
    let M : Mat3 := Matrix.of (mkM x y z)
    have hM0 : M 0 = x := rfl
    have hM1 : M 1 = y := rfl
    have hM2 : M 2 = z := rfl
    have ha0_pos : 0 < normSq3 x := by
      have := a0Sq_pos_of_det_ne_zero (ne_of_gt hdet_pos); exact this
    have hx_ne : normSq3 x ≠ 0 := ne_of_gt ha0_pos
    have ha1_pos : 0 < a1Sq M := a1Sq_pos_of_det_ne_zero (ne_of_gt hdet_pos)
    have hv1_ne : normSq3 (y - ((y ⬝ᵥ x) / normSq3 x) • x) ≠ 0 := ne_of_gt ha1_pos
    refine ⟨?_, ?_, ?_⟩
    · -- x ∈ slice0
      refine ⟨le_trans (abs_entry_le_sqrt_normSq3 x 0) (le_of_lt ha0_lt),
        le_trans (abs_entry_le_sqrt_normSq3 x 1) (le_of_lt ha0_lt),
        le_trans (abs_entry_le_sqrt_normSq3 x 2) (le_of_lt ha0_lt)⟩
    · -- y ∈ slice1 x
      simp only [slice1, hx_ne, ↓reduceDIte, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · have hdot : y ⬝ᵥ ((Real.sqrt (normSq3 x))⁻¹ • x) = c10 M * Real.sqrt (a0Sq M) := by
          rw [dotProduct_smul, smul_eq_mul]
          have hsp : Real.sqrt (normSq3 x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha0_pos)
          change (Real.sqrt (normSq3 x))⁻¹ * (y ⬝ᵥ x) = (y ⬝ᵥ x) / normSq3 x * Real.sqrt (normSq3 x)
          rw [inv_mul_eq_div, div_mul_eq_mul_div, div_eq_div_iff hsp hx_ne,
            mul_assoc, Real.mul_self_sqrt (le_of_lt ha0_pos)]
        rw [hdot, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sqrt_nonneg (a0Sq M)]
      · have h1 : Real.sqrt (a1Sq M) ^ 2 ≤ R1 ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt ha1_lt) 2
        rwa [Real.sq_sqrt (le_of_lt ha1_pos)] at h1
    · -- z ∈ slice2 x y
      simp only [slice2, hx_ne, hv1_ne, ↓reduceDIte, Set.mem_ofPred_eq]
      refine ⟨?_, ?_, ?_⟩
      · have hdot : z ⬝ᵥ ((Real.sqrt (normSq3 x))⁻¹ • x) = c20 M * Real.sqrt (a0Sq M) := by
          rw [dotProduct_smul, smul_eq_mul]
          have hsp : Real.sqrt (normSq3 x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha0_pos)
          change (Real.sqrt (normSq3 x))⁻¹ * (z ⬝ᵥ x) = (z ⬝ᵥ x) / normSq3 x * Real.sqrt (normSq3 x)
          rw [inv_mul_eq_div, div_mul_eq_mul_div, div_eq_div_iff hsp hx_ne,
            mul_assoc, Real.mul_self_sqrt (le_of_lt ha0_pos)]
        rw [hdot, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sqrt_nonneg (a0Sq M)]
      · have hdot : z ⬝ᵥ ((Real.sqrt (a1Sq M))⁻¹ • v1Vec M) = c21 M * Real.sqrt (a1Sq M) := by
          rw [dotProduct_smul, smul_eq_mul]
          have hsp : Real.sqrt (a1Sq M) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha1_pos)
          have ha1_ne : a1Sq M ≠ 0 := ne_of_gt ha1_pos
          change (Real.sqrt (a1Sq M))⁻¹ * (z ⬝ᵥ v1Vec M) =
            (z ⬝ᵥ v1Vec M) / a1Sq M * Real.sqrt (a1Sq M)
          rw [inv_mul_eq_div, div_mul_eq_mul_div, div_eq_div_iff hsp ha1_ne,
            mul_assoc, Real.mul_self_sqrt (le_of_lt ha1_pos)]
        change |z ⬝ᵥ ((Real.sqrt (a1Sq M))⁻¹ • v1Vec M)| ≤ R1
        rw [hdot, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sqrt_nonneg (a1Sq M)]
      · have h1 : Real.sqrt (a2Sq M) ^ 2 ≤ R2 ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt ha2_lt) 2
        unfold a2Sq at h1
        rw [Real.sq_sqrt (normSq3_nonneg _)] at h1
        exact h1
  -- Measure bounds on each slice via O(3) invariance!
  have hvol_slice2 : ∀ x y : Vec3, (volume : Measure Vec3) (slice2 x y) ≤
      ENNReal.ofReal (8 * R0 * R1 * R2) := by
    intro x y
    dsimp only [slice2]
    split_ifs with hx hv1
    · simp
    · simp
    · have hx_pos : 0 < normSq3 x := (normSq3_pos_iff x).mpr (mt (normSq3_eq_zero_iff x).mpr hx)
      let v1 : Vec3 := y - ((y ⬝ᵥ x) / normSq3 x) • x
      have hv1_pos : 0 < normSq3 v1 :=
        (normSq3_pos_iff v1).mpr (mt (normSq3_eq_zero_iff v1).mpr hv1)
      let u0 : Vec3 := (Real.sqrt (normSq3 x))⁻¹ • x
      let u1 : Vec3 := (Real.sqrt (normSq3 v1))⁻¹ • v1
      have hu0 : normSq3 u0 = 1 := by
        rw [normSq3_smul, inv_pow, Real.sq_sqrt (le_of_lt hx_pos), inv_mul_cancel₀ hx]
      have hu1 : normSq3 u1 = 1 := by
        rw [normSq3_smul, inv_pow, Real.sq_sqrt (le_of_lt hv1_pos), inv_mul_cancel₀ hv1]
      have hu01 : u0 ⬝ᵥ u1 = 0 := by
        have hv1x : v1 ⬝ᵥ x = 0 := by
          simp only [v1, sub_dotProduct, smul_dotProduct, smul_eq_mul, ← normSq3_eq_dot,
            div_mul_cancel₀ _ hx, sub_self]
        rw [smul_dotProduct, dotProduct_smul, dotProduct_comm x v1, hv1x, smul_zero, smul_zero]
      rcases exists_orth_row01 u0 u1 hu0 hu1 hu01 with ⟨U, hU0, hU1, hUU⟩
      have hsub : {z : Vec3 | |z ⬝ᵥ u0| ≤ R0 ∧ |z ⬝ᵥ u1| ≤ R1 ∧
          normSq3 (z - ((z ⬝ᵥ x) / normSq3 x) • x - ((z ⬝ᵥ v1) / normSq3 v1) • v1) ≤ R2 ^ 2} ⊆
          (fun z : Vec3 => U *ᵥ z) ⁻¹' {w : Vec3 | |w 0| ≤ R0 ∧ |w 1| ≤ R1 ∧ |w 2| ≤ R2} := by
        rintro z ⟨hz0, hz1, hz2⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hw0 : (U *ᵥ z) 0 = z ⬝ᵥ u0 := by rw [Matrix.mulVec, hU0, dotProduct_comm]
        have hw1 : (U *ᵥ z) 1 = z ⬝ᵥ u1 := by rw [Matrix.mulVec, hU1, dotProduct_comm]
        refine ⟨by rwa [hw0], by rwa [hw1], ?_⟩
        -- (U *ᵥ z) 2 ^ 2 = normSq3 (U *ᵥ z) - (z ⬝ᵥ u0)^2 - (z ⬝ᵥ u1)^2 = normSq3 v2 ≤ R2^2!
        have hnormU : normSq3 (U *ᵥ z) = normSq3 z := by
          have hUTU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
          rw [normSq3_eq_dot, normSq3_eq_dot, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec]
        have hv2_norm : normSq3 (z - ((z ⬝ᵥ x) / normSq3 x) • x - ((z ⬝ᵥ v1) / normSq3 v1) • v1) =
            normSq3 z - (z ⬝ᵥ u0) ^ 2 - (z ⬝ᵥ u1) ^ 2 := by
          let v2 := z - ((z ⬝ᵥ x) / normSq3 x) • x - ((z ⬝ᵥ v1) / normSq3 v1) • v1
          have hz_eq : z = v2 + (z ⬝ᵥ u0) • u0 + (z ⬝ᵥ u1) • u1 := by
            have hx_eq : (z ⬝ᵥ u0) • u0 = ((z ⬝ᵥ x) / normSq3 x) • x := by
              simp only [u0, dotProduct_smul, smul_eq_mul, smul_smul]
              congr 1
              rw [mul_comm _ (z ⬝ᵥ x), mul_assoc, ← mul_inv,
                Real.mul_self_sqrt (le_of_lt hx_pos), div_eq_mul_inv]
            have hv1_eq : (z ⬝ᵥ u1) • u1 = ((z ⬝ᵥ v1) / normSq3 v1) • v1 := by
              simp only [u1, dotProduct_smul, smul_eq_mul, smul_smul]
              congr 1
              rw [mul_comm _ (z ⬝ᵥ v1), mul_assoc, ← mul_inv,
                Real.mul_self_sqrt (le_of_lt hv1_pos), div_eq_mul_inv]
            rw [hx_eq, hv1_eq]; dsimp only [v2]; abel
          have hv2u0 : v2 ⬝ᵥ u0 = 0 := by
            have hv1x : v1 ⬝ᵥ x = 0 := by
              simp only [v1, sub_dotProduct, smul_dotProduct, smul_eq_mul, ← normSq3_eq_dot,
                div_mul_cancel₀ _ hx, sub_self]
            have hv2x : v2 ⬝ᵥ x = 0 := by
              simp only [v2, sub_dotProduct, smul_dotProduct, smul_eq_mul, hv1x, mul_zero,
                ← normSq3_eq_dot, div_mul_cancel₀ _ hx, sub_self]
            rw [dotProduct_smul, hv2x, smul_zero]
          have hv2u1 : v2 ⬝ᵥ u1 = 0 := by
            have hxv1 : x ⬝ᵥ v1 = 0 := by
              rw [dotProduct_comm]
              simp only [v1, sub_dotProduct, smul_dotProduct, smul_eq_mul, ← normSq3_eq_dot,
                div_mul_cancel₀ _ hx, sub_self]
            have hv1' : normSq3 v1 ≠ 0 := hv1
            have hv2v1 : v2 ⬝ᵥ v1 = 0 := by
              simp only [v2, sub_dotProduct, smul_dotProduct, smul_eq_mul, hxv1, mul_zero,
                sub_zero, ← normSq3_eq_dot, div_mul_cancel₀ _ hv1', sub_self]
            rw [dotProduct_smul, hv2v1, smul_zero]
          have hnz := congrArg normSq3 hz_eq
          have hd1 : (v2 + (z ⬝ᵥ u0) • u0) ⬝ᵥ ((z ⬝ᵥ u1) • u1) = 0 := by
            rw [add_dotProduct, dotProduct_smul, hv2u1, smul_zero, zero_add,
              smul_dotProduct, dotProduct_smul (z ⬝ᵥ u1) u0 u1, hu01, smul_zero, smul_zero]
          have hd2 : v2 ⬝ᵥ ((z ⬝ᵥ u0) • u0) = 0 := by rw [dotProduct_smul, hv2u0, smul_zero]
          rw [normSq3_add_of_dot_zero hd1, normSq3_add_of_dot_zero hd2,
            normSq3_smul (z ⬝ᵥ u0) u0, normSq3_smul (z ⬝ᵥ u1) u1,
            hu0, hu1, mul_one, mul_one] at hnz
          linarith
        have hw2_sq : ((U *ᵥ z) 2) ^ 2 ≤ R2 ^ 2 := by
          have hns : ((U *ᵥ z) 0) ^ 2 + ((U *ᵥ z) 1) ^ 2 + ((U *ᵥ z) 2) ^ 2 = normSq3 z := hnormU
          rw [hw0, hw1] at hns
          linarith
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR2]
        exact Real.sqrt_le_sqrt hw2_sq
      calc (volume : Measure Vec3) _
          ≤ (volume : Measure Vec3) ((fun z : Vec3 => U *ᵥ z) ⁻¹'
              {w : Vec3 | |w 0| ≤ R0 ∧ |w 1| ≤ R1 ∧ |w 2| ≤ R2}) := measure_mono hsub
        _ = (volume : Measure Vec3) {w : Vec3 | |w 0| ≤ R0 ∧ |w 1| ≤ R1 ∧ |w 2| ≤ R2} :=
            volume_preimage_orth_mulVec U hUU _
        _ = ENNReal.ofReal (8 * R0 * R1 * R2) := volume_box3 R0 R1 R2 hR0 hR1 hR2
  have hvol_slice1 : ∀ x : Vec3, (volume : Measure Vec3) (slice1 x) ≤
      ENNReal.ofReal (8 * R0 * R1 * R1) := by
    intro x
    dsimp only [slice1]
    split_ifs with hx
    · simp
    · have hx_pos : 0 < normSq3 x := (normSq3_pos_iff x).mpr (mt (normSq3_eq_zero_iff x).mpr hx)
      let u0 : Vec3 := (Real.sqrt (normSq3 x))⁻¹ • x
      have hu0 : normSq3 u0 = 1 := by
        rw [normSq3_smul, inv_pow, Real.sq_sqrt (le_of_lt hx_pos), inv_mul_cancel₀ hx]
      rcases exists_orth_row0 u0 hu0 with ⟨U, hU0, hUU⟩
      have hsub : {y : Vec3 | |y ⬝ᵥ u0| ≤ R0 ∧ normSq3 (y - ((y ⬝ᵥ x) / normSq3 x) • x) ≤ R1 ^ 2} ⊆
          (fun y : Vec3 => U *ᵥ y) ⁻¹' {w : Vec3 | |w 0| ≤ R0 ∧ |w 1| ≤ R1 ∧ |w 2| ≤ R1} := by
        rintro y ⟨hy0, hy1⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hw0 : (U *ᵥ y) 0 = y ⬝ᵥ u0 := by rw [Matrix.mulVec, hU0, dotProduct_comm]
        have hnormU : normSq3 (U *ᵥ y) = normSq3 y := by
          have hUTU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
          rw [normSq3_eq_dot, normSq3_eq_dot, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec]
        have hv1_norm : normSq3 (y - ((y ⬝ᵥ x) / normSq3 x) • x) = normSq3 y - (y ⬝ᵥ u0) ^ 2 := by
          let v1 := y - ((y ⬝ᵥ x) / normSq3 x) • x
          have hy_eq : y = v1 + (y ⬝ᵥ u0) • u0 := by
            have hx_eq : (y ⬝ᵥ u0) • u0 = ((y ⬝ᵥ x) / normSq3 x) • x := by
              simp only [u0, dotProduct_smul, smul_eq_mul, smul_smul]; congr 1
              rw [mul_comm _ (y ⬝ᵥ x), mul_assoc, ← mul_inv,
                Real.mul_self_sqrt (le_of_lt hx_pos), div_eq_mul_inv]
            rw [hx_eq]; dsimp only [v1]; abel
          have hv1u0 : v1 ⬝ᵥ u0 = 0 := by
            have hv1x : v1 ⬝ᵥ x = 0 := by
              simp only [v1, sub_dotProduct, smul_dotProduct, smul_eq_mul, ← normSq3_eq_dot,
                div_mul_cancel₀ _ hx, sub_self]
            rw [dotProduct_smul, hv1x, smul_zero]
          have hny := congrArg normSq3 hy_eq
          rw [normSq3_add_of_dot_zero (by rw [dotProduct_smul, hv1u0, smul_zero]),
            normSq3_smul, hu0, mul_one] at hny
          linarith
        have h12 : ((U *ᵥ y) 1) ^ 2 + ((U *ᵥ y) 2) ^ 2 ≤ R1 ^ 2 := by
          have hns : ((U *ᵥ y) 0) ^ 2 + ((U *ᵥ y) 1) ^ 2 + ((U *ᵥ y) 2) ^ 2 = normSq3 y := hnormU
          rw [hw0] at hns; linarith
        refine ⟨by rwa [hw0], ?_, ?_⟩
        · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR1]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((U *ᵥ y) 2)])
        · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR1]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((U *ᵥ y) 1)])
      calc (volume : Measure Vec3) _
          ≤ (volume : Measure Vec3) ((fun y : Vec3 => U *ᵥ y) ⁻¹'
              {w : Vec3 | |w 0| ≤ R0 ∧ |w 1| ≤ R1 ∧ |w 2| ≤ R1}) := measure_mono hsub
        _ = (volume : Measure Vec3) {w : Vec3 | |w 0| ≤ R0 ∧ |w 1| ≤ R1 ∧ |w 2| ≤ R1} :=
            volume_preimage_orth_mulVec U hUU _
        _ = ENNReal.ofReal (8 * R0 * R1 * R1) := volume_box3 R0 R1 R1 hR0 hR1 hR1
  have hvol_slice0 : (volume : Measure Vec3) slice0 = ENNReal.ofReal (8 * R0 * R0 * R0) :=
    volume_box3 R0 R0 R0 hR0 hR0 hR0
  -- Measurability of T' (all coordinates are measurable!)
  have hT'_meas : MeasurableSet T' := by
    have hx_meas : ∀ j : Fin 3, Measurable (fun p : Vec3 × (Vec3 × Vec3) => p.1 j) := fun j =>
      (measurable_pi_apply j).comp measurable_fst
    have hy_meas : ∀ j : Fin 3, Measurable (fun p : Vec3 × (Vec3 × Vec3) => p.2.1 j) := fun j =>
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    have hz_meas : ∀ j : Fin 3, Measurable (fun p : Vec3 × (Vec3 × Vec3) => p.2.2 j) := fun j =>
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    have hdot_m : ∀ (f g : Vec3 × (Vec3 × Vec3) → Vec3),
        (∀ j, Measurable (fun p => f p j)) → (∀ j, Measurable (fun p => g p j)) →
        Measurable (fun p => f p ⬝ᵥ g p) := fun f g hf hg =>
      Finset.measurable_sum Finset.univ fun j _ => (hf j).mul (hg j)
    have hns_m : ∀ (f : Vec3 × (Vec3 × Vec3) → Vec3),
        (∀ j, Measurable (fun p => f p j)) → Measurable (fun p => normSq3 (f p)) := fun f hf =>
      (((hf 0).pow_const 2).add ((hf 1).pow_const 2)).add ((hf 2).pow_const 2)
    have hnsx : Measurable (fun p : Vec3 × (Vec3 × Vec3) => normSq3 p.1) := hns_m _ hx_meas
    have hv1_m : ∀ j : Fin 3, Measurable (fun p : Vec3 × (Vec3 × Vec3) =>
        (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1) j) := fun j =>
      (hy_meas j).sub (((hdot_m _ _ hy_meas hx_meas).div hnsx).mul (hx_meas j))
    have hnsv1 : Measurable (fun p : Vec3 × (Vec3 × Vec3) =>
        normSq3 (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)) := hns_m _ hv1_m
    have h0m : MeasurableSet {p : Vec3 × (Vec3 × Vec3) | p.1 ∈ slice0} :=
      (measurableSet_le (hx_meas 0).abs measurable_const).inter
        ((measurableSet_le (hx_meas 1).abs measurable_const).inter
          (measurableSet_le (hx_meas 2).abs measurable_const))
    have hu0_m : ∀ j : Fin 3, Measurable (fun p : Vec3 × (Vec3 × Vec3) =>
        ((Real.sqrt (normSq3 p.1))⁻¹ • p.1) j) := fun j =>
      ((Real.continuous_sqrt.measurable.comp hnsx).inv).mul (hx_meas j)
    have hu1_m : ∀ j : Fin 3, Measurable (fun p : Vec3 × (Vec3 × Vec3) =>
        ((Real.sqrt (normSq3 (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)))⁻¹ •
          (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)) j) := fun j =>
      ((Real.continuous_sqrt.measurable.comp hnsv1).inv).mul (hv1_m j)
    have hv2_m : ∀ j : Fin 3, Measurable (fun p : Vec3 × (Vec3 × Vec3) =>
        (p.2.2 - ((p.2.2 ⬝ᵥ p.1) / normSq3 p.1) • p.1 -
          ((p.2.2 ⬝ᵥ (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)) /
            normSq3 (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)) •
          (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)) j) := fun j =>
      ((hz_meas j).sub (((hdot_m _ _ hz_meas hx_meas).div hnsx).mul (hx_meas j))).sub
        (((hdot_m _ _ hz_meas hv1_m).div hnsv1).mul (hv1_m j))
    have h1m : MeasurableSet {p : Vec3 × (Vec3 × Vec3) | p.2.1 ∈ slice1 p.1} := by
      have heq : {p : Vec3 × (Vec3 × Vec3) | p.2.1 ∈ slice1 p.1} =
          {p | normSq3 p.1 ≠ 0} ∩
          ({p | |p.2.1 ⬝ᵥ ((Real.sqrt (normSq3 p.1))⁻¹ • p.1)| ≤ R0} ∩
            {p | normSq3 (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1) ≤ R1 ^ 2}) := by
        ext p; simp only [slice1, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases h : normSq3 p.1 = 0 <;> simp [h]
      rw [heq]
      exact (measurableSet_eq_fun hnsx measurable_const).compl.inter
        ((measurableSet_le (hdot_m _ _ hy_meas hu0_m).abs measurable_const).inter
          (measurableSet_le hnsv1 measurable_const))
    have h2m : MeasurableSet {p : Vec3 × (Vec3 × Vec3) | p.2.2 ∈ slice2 p.1 p.2.1} := by
      have heq : {p : Vec3 × (Vec3 × Vec3) | p.2.2 ∈ slice2 p.1 p.2.1} =
          {p | normSq3 p.1 ≠ 0} ∩
            ({p | normSq3 (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1) ≠ 0} ∩
          ({p | |p.2.2 ⬝ᵥ ((Real.sqrt (normSq3 p.1))⁻¹ • p.1)| ≤ R0} ∩
            ({p | |p.2.2 ⬝ᵥ
              ((Real.sqrt (normSq3 (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)))⁻¹ •
              (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1))| ≤ R1} ∩
              {p | normSq3 (p.2.2 - ((p.2.2 ⬝ᵥ p.1) / normSq3 p.1) • p.1 -
                ((p.2.2 ⬝ᵥ (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)) /
                  normSq3 (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)) •
                (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1)) ≤ R2 ^ 2}))) := by
        ext p; simp only [slice2, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases h1 : normSq3 p.1 = 0
        · simp [h1]
        · by_cases h2 : normSq3 (p.2.1 - ((p.2.1 ⬝ᵥ p.1) / normSq3 p.1) • p.1) = 0 <;> simp [h1, h2]
      rw [heq]
      exact (measurableSet_eq_fun hnsx measurable_const).compl.inter
        ((measurableSet_eq_fun hnsv1 measurable_const).compl.inter
          ((measurableSet_le (hdot_m _ _ hz_meas hu0_m).abs measurable_const).inter
            ((measurableSet_le (hdot_m _ _ hz_meas hu1_m).abs measurable_const).inter
              (measurableSet_le (hns_m _ hv2_m) measurable_const))))
    exact h0m.inter (h1m.inter h2m)
  -- Apply Tonelli twice via Measure.prod_apply
  calc (volume : Measure R9) S
      = ((volume : Measure Vec3).prod
          ((volume : Measure Vec3).prod (volume : Measure Vec3))) T := hvol_eq
    _ ≤ ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) T' :=
        measure_mono hT_sub
    _ = ∫⁻ x : Vec3,
          ((volume : Measure Vec3).prod (volume : Measure Vec3)) (Prod.mk x ⁻¹' T') ∂volume :=
        Measure.prod_apply hT'_meas
    _ ≤ ∫⁻ x : Vec3, Set.indicator slice0 (fun _ =>
          ENNReal.ofReal (8 * R0 * R1 * R1) * ENNReal.ofReal (8 * R0 * R1 * R2)) x ∂volume := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ slice0
        · simp only [Set.indicator_of_mem hx]
          have hT'x_meas : MeasurableSet (Prod.mk x ⁻¹' T') :=
            hT'_meas.preimage measurable_prodMk_left
          rw [Measure.prod_apply hT'x_meas]
          calc ∫⁻ y : Vec3, (volume : Measure Vec3) (Prod.mk y ⁻¹' (Prod.mk x ⁻¹' T')) ∂volume
              ≤ ∫⁻ y : Vec3, Set.indicator (slice1 x) (fun _ =>
                  ENNReal.ofReal (8 * R0 * R1 * R2)) y ∂volume := by
                refine lintegral_mono fun y => ?_
                by_cases hy : y ∈ slice1 x
                · simp only [Set.indicator_of_mem hy]
                  have heq : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' T') = slice2 x y := by
                    ext z; simp [T', hx, hy]
                  rw [heq]; exact hvol_slice2 x y
                · simp only [Set.indicator_of_notMem hy]
                  have heq : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' T') = ∅ := by
                    ext z; simp [T', hy]
                  rw [heq, measure_empty]
            _ = ENNReal.ofReal (8 * R0 * R1 * R2) * (volume : Measure Vec3) (slice1 x) := by
                have hs1_meas : MeasurableSet (slice1 x) := by
                  have := hT'_meas.preimage (measurable_prodMk_left (x := x))
                  -- directly measurable
                  dsimp only [slice1]
                  split_ifs
                  · exact MeasurableSet.empty
                  · have hy_m : ∀ j : Fin 3, Measurable (fun y : Vec3 => y j) := measurable_pi_apply
                    have hdot_y : Measurable
                        (fun y : Vec3 => y ⬝ᵥ ((Real.sqrt (normSq3 x))⁻¹ • x)) :=
                      Finset.measurable_sum Finset.univ fun j _ => (hy_m j).mul measurable_const
                    have hv1_y : ∀ j : Fin 3, Measurable (fun y : Vec3 =>
                        (y - ((y ⬝ᵥ x) / normSq3 x) • x) j) := fun j =>
                      (hy_m j).sub (((Finset.measurable_sum Finset.univ fun k _ =>
                        (hy_m k).mul measurable_const).div measurable_const).mul measurable_const)
                    exact (measurableSet_le hdot_y.abs measurable_const).inter
                      (measurableSet_le ((((hv1_y 0).pow_const 2).add ((hv1_y 1).pow_const 2)).add
                        ((hv1_y 2).pow_const 2)) measurable_const)
                rw [lintegral_indicator_const hs1_meas]
            _ ≤ ENNReal.ofReal (8 * R0 * R1 * R2) * ENNReal.ofReal (8 * R0 * R1 * R1) := by
                gcongr; exact hvol_slice1 x
            _ = ENNReal.ofReal (8 * R0 * R1 * R1) *
                  ENNReal.ofReal (8 * R0 * R1 * R2) := mul_comm _ _
        · simp only [Set.indicator_of_notMem hx]
          have heq : Prod.mk x ⁻¹' T' = ∅ := by ext ⟨y, z⟩; simp [T', hx]
          rw [heq, measure_empty]
    _ = ENNReal.ofReal (8 * R0 * R1 * R1) * ENNReal.ofReal (8 * R0 * R1 * R2) *
          (volume : Measure Vec3) slice0 := by
        have hs0_meas : MeasurableSet slice0 :=
          (measurableSet_le (measurable_pi_apply 0).abs measurable_const).inter
            ((measurableSet_le (measurable_pi_apply 1).abs measurable_const).inter
              (measurableSet_le (measurable_pi_apply 2).abs measurable_const))
        rw [lintegral_indicator_const hs0_meas]
    _ = ENNReal.ofReal (512 * R0 ^ 5 * R1 ^ 3 * R2) := by
        rw [hvol_slice0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma volume_SiegelCone_lt_top : (volume : Measure R9) SiegelCone < ⊤ := by
  let Idx := {r : ℤ × ℤ × ℤ | r.1 ≤ r.2.1 + 1 ∧ r.2.1 ≤ r.2.2 + 1 ∧ r.1 + r.2.1 + r.2.2 ≤ 0}
  let Bin : ℤ × ℤ × ℤ → Set R9 := fun r =>
    {M : R9 | M ∈ SiegelCone ∧
      Real.sqrt (a0Sq (Matrix.of M)) < (2 : ℝ) ^ (r.1 + 1) ∧
      Real.sqrt (a1Sq (Matrix.of M)) < (2 : ℝ) ^ (r.2.1 + 1) ∧
      Real.sqrt (a2Sq (Matrix.of M)) < (2 : ℝ) ^ (r.2.2 + 1)}
  have hcov : SiegelCone ⊆ ⋃ r : Idx, Bin r.1 := by
    intro M hM
    rcases hM with ⟨hdet_pos, hdet_le, _, _, _, ha01, ha12⟩
    have ha0_pos : 0 < Real.sqrt (a0Sq (Matrix.of M)) :=
      Real.sqrt_pos.mpr (a0Sq_pos_of_det_ne_zero (ne_of_gt hdet_pos))
    have ha1_pos : 0 < Real.sqrt (a1Sq (Matrix.of M)) :=
      Real.sqrt_pos.mpr (a1Sq_pos_of_det_ne_zero (ne_of_gt hdet_pos))
    have ha2_pos : 0 < Real.sqrt (a2Sq (Matrix.of M)) :=
      Real.sqrt_pos.mpr (a2Sq_pos_of_det_ne_zero (ne_of_gt hdet_pos))
    let r0 : ℤ := ⌊Real.logb 2 (Real.sqrt (a0Sq (Matrix.of M)))⌋
    let r1 : ℤ := ⌊Real.logb 2 (Real.sqrt (a1Sq (Matrix.of M)))⌋
    let r2 : ℤ := ⌊Real.logb 2 (Real.sqrt (a2Sq (Matrix.of M)))⌋
    have hlog_bounds : ∀ (x : ℝ), 0 < x →
        (2 : ℝ) ^ (⌊Real.logb 2 x⌋ : ℤ) ≤ x ∧ x < (2 : ℝ) ^ (⌊Real.logb 2 x⌋ + 1 : ℤ) := by
      intro x hx
      have h2gt : (1 : ℝ) < 2 := by norm_num
      have h1 : (⌊Real.logb 2 x⌋ : ℝ) ≤ Real.logb 2 x := Int.floor_le _
      have h2 : Real.logb 2 x < (⌊Real.logb 2 x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hpow_eq : (2 : ℝ) ^ (Real.logb 2 x) = x := Real.rpow_logb (by norm_num) (by norm_num) hx
      constructor
      · rw [← Real.rpow_intCast]; conv_rhs => rw [← hpow_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      · rw [← Real.rpow_intCast]; conv_lhs => rw [← hpow_eq]
        push_cast
        exact Real.rpow_lt_rpow_of_exponent_lt h2gt h2
    rcases hlog_bounds _ ha0_pos with ⟨h0_lo, h0_hi⟩
    rcases hlog_bounds _ ha1_pos with ⟨h1_lo, h1_hi⟩
    rcases hlog_bounds _ ha2_pos with ⟨h2_lo, h2_hi⟩
    have hr01 : r0 ≤ r1 + 1 := by
      have ha0_le : Real.sqrt (a0Sq (Matrix.of M)) ≤ 2 * Real.sqrt (a1Sq (Matrix.of M)) := by
        calc Real.sqrt (a0Sq (Matrix.of M))
            ≤ Real.sqrt (4 * a1Sq (Matrix.of M)) := Real.sqrt_le_sqrt ha01
          _ = 2 * Real.sqrt (a1Sq (Matrix.of M)) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hlt : (2 : ℝ) ^ r0 < (2 : ℝ) ^ (r1 + 2 : ℤ) := by
        calc (2 : ℝ) ^ r0 ≤ Real.sqrt (a0Sq (Matrix.of M)) := h0_lo
          _ ≤ 2 * Real.sqrt (a1Sq (Matrix.of M)) := ha0_le
          _ < 2 * (2 : ℝ) ^ (r1 + 1 : ℤ) := by linarith
          _ = (2 : ℝ) ^ (r1 + 2 : ℤ) := by
              rw [show (r1 + 2 : ℤ) = 1 + (r1 + 1) by ring,
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) 1 (r1 + 1), zpow_one]
      have hlt' : (r0 : ℝ) < ((r1 + 2 : ℤ) : ℝ) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast] at hlt
        exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hlt
      have : r0 < r1 + 2 := by exact_mod_cast hlt'
      omega
    have hr12 : r1 ≤ r2 + 1 := by
      have ha1_le : Real.sqrt (a1Sq (Matrix.of M)) ≤ 2 * Real.sqrt (a2Sq (Matrix.of M)) := by
        calc Real.sqrt (a1Sq (Matrix.of M))
            ≤ Real.sqrt (4 * a2Sq (Matrix.of M)) := Real.sqrt_le_sqrt ha12
          _ = 2 * Real.sqrt (a2Sq (Matrix.of M)) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hlt : (2 : ℝ) ^ r1 < (2 : ℝ) ^ (r2 + 2 : ℤ) := by
        calc (2 : ℝ) ^ r1 ≤ Real.sqrt (a1Sq (Matrix.of M)) := h1_lo
          _ ≤ 2 * Real.sqrt (a2Sq (Matrix.of M)) := ha1_le
          _ < 2 * (2 : ℝ) ^ (r2 + 1 : ℤ) := by linarith
          _ = (2 : ℝ) ^ (r2 + 2 : ℤ) := by
              rw [show (r2 + 2 : ℤ) = 1 + (r2 + 1) by ring,
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) 1 (r2 + 1), zpow_one]
      have hlt' : (r1 : ℝ) < ((r2 + 2 : ℤ) : ℝ) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast] at hlt
        exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hlt
      have : r1 < r2 + 2 := by exact_mod_cast hlt'
      omega
    have hrsum : r0 + r1 + r2 ≤ 0 := by
      have hle : (2 : ℝ) ^ (r0 + r1 + r2 : ℤ) ≤ (2 : ℝ) ^ (0 : ℤ) := by
        rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_zero]
        calc (2 : ℝ) ^ r0 * (2 : ℝ) ^ r1 * (2 : ℝ) ^ r2
            ≤ Real.sqrt (a0Sq (Matrix.of M)) * Real.sqrt (a1Sq (Matrix.of M)) *
                Real.sqrt (a2Sq (Matrix.of M)) := by
              exact mul_le_mul (mul_le_mul h0_lo h1_lo (by positivity) (by positivity))
                h2_lo (by positivity) (by positivity)
          _ = (Matrix.of M).det := prod_sqrt_aSq_eq_det hdet_pos
          _ ≤ 1 := hdet_le
      have hle' : ((r0 + r1 + r2 : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast] at hle
        exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle
      exact_mod_cast hle'
    exact Set.mem_iUnion.mpr ⟨⟨(r0, r1, r2), hr01, hr12, hrsum⟩,
      ⟨⟨hdet_pos, hdet_le, ‹_›, ‹_›, ‹_›, ha01, ha12⟩, h0_hi, h1_hi, h2_hi⟩⟩
  -- Inject Idx into ℕ × ℕ × ℕ via (s, d1, d2) = (-(r0+r1+r2), r1+1-r0, r2+1-r1)
  let emb : Idx → ℕ × ℕ × ℕ := fun r =>
    ((-(r.1.1 + r.1.2.1 + r.1.2.2)).toNat,
      (r.1.2.1 + 1 - r.1.1).toNat,
      (r.1.2.2 + 1 - r.1.2.1).toNat)
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have hs : (-(a.1.1 + a.1.2.1 + a.1.2.2)).toNat = (-(b.1.1 + b.1.2.1 + b.1.2.2)).toNat :=
      congrArg Prod.fst hab
    have hd1 : (a.1.2.1 + 1 - a.1.1).toNat = (b.1.2.1 + 1 - b.1.1).toNat :=
      congrArg (fun x => x.2.1) hab
    have hd2 : (a.1.2.2 + 1 - a.1.2.1).toNat = (b.1.2.2 + 1 - b.1.2.1).toNat :=
      congrArg (fun x => x.2.2) hab
    rcases a.2 with ⟨ha1, ha2, ha3⟩
    rcases b.2 with ⟨hb1, hb2, hb3⟩
    have h1 : a.1.1 + a.1.2.1 + a.1.2.2 = b.1.1 + b.1.2.1 + b.1.2.2 := by omega
    have h2 : a.1.2.1 - a.1.1 = b.1.2.1 - b.1.1 := by omega
    have h3 : a.1.2.2 - a.1.2.1 = b.1.2.2 - b.1.2.1 := by omega
    apply Subtype.ext
    apply Prod.ext
    · omega
    · apply Prod.ext <;> omega
  have hterm_bound : ∀ r : Idx,
      (volume : Measure R9) (Bin r.1) ≤
        (2 : ℝ≥0∞) ^ 22 *
          ((2 : ℝ≥0∞)⁻¹ ^ (3 * (emb r).1) * ((2 : ℝ≥0∞)⁻¹ ^ (2 * (emb r).2.1) *
            (2 : ℝ≥0∞)⁻¹ ^ (2 * (emb r).2.2))) := by
    intro r
    refine le_trans (volume_siegel_bin r.1.1 r.1.2.1 r.1.2.2) ?_
    rcases r.2 with ⟨hr1, hr2, hr3⟩
    have hexp_eq :
        5 * (r.1.1 + 1) + 3 * (r.1.2.1 + 1) + (r.1.2.2 + 1) =
        (13 : ℤ) - (3 * ((emb r).1 : ℤ) + 2 * ((emb r).2.1 : ℤ) + 2 * ((emb r).2.2 : ℤ)) := by
      dsimp only [emb]; omega
    have hreal :
        512 * ((2 : ℝ) ^ (r.1.1 + 1)) ^ 5 * ((2 : ℝ) ^ (r.1.2.1 + 1)) ^ 3 *
          (2 : ℝ) ^ (r.1.2.2 + 1) =
        (2 ^ 22 : ℝ) * (((2 : ℝ)⁻¹) ^ (3 * (emb r).1) *
          (((2 : ℝ)⁻¹) ^ (2 * (emb r).2.1) * ((2 : ℝ)⁻¹) ^ (2 * (emb r).2.2))) := by
      have h512 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℤ) := by norm_num
      have h22 : (2 ^ 22 : ℝ) = (2 : ℝ) ^ (22 : ℤ) := by norm_num
      rw [h512, h22, ← zpow_natCast ((2 : ℝ) ^ (r.1.1 + 1)) 5, ← _root_.zpow_mul,
        ← zpow_natCast ((2 : ℝ) ^ (r.1.2.1 + 1)) 3, ← _root_.zpow_mul,
        ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      have hpow_inv : ∀ n : ℕ, ((2 : ℝ)⁻¹) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := fun n => by
        rw [_root_.zpow_neg, zpow_natCast, inv_pow]
      rw [hpow_inv, hpow_inv, hpow_inv, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num)]
      congr 1; push_cast; linarith
    rw [hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat,
      show ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
  -- Sum over Idx ≤ sum over ℕ × ℕ × ℕ < ⊤
  have hsum_nat :
      ∑' p : ℕ × ℕ × ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (3 * p.1) *
        ((2 : ℝ≥0∞)⁻¹ ^ (2 * p.2.1) * (2 : ℝ≥0∞)⁻¹ ^ (2 * p.2.2))) < ⊤ := by
    have hgeom : ∀ k : ℕ, 0 < k → ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k * n) < ⊤ := by
      intro k hk
      have hrew : (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (k * n)) = fun n => (((2 : ℝ≥0∞)⁻¹) ^ k) ^ n := by
        ext n; rw [pow_mul]
      rw [hrew, ENNReal.tsum_geometric]
      have hlt : ((2 : ℝ≥0∞)⁻¹) ^ k < 1 := by
        have h1 : (2 : ℝ≥0∞)⁻¹ < 1 := by
          rw [ENNReal.inv_lt_one]; norm_num
        exact pow_lt_one₀ zero_le h1 (Nat.pos_iff_ne_zero.mp hk)
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt)
    rw [ENNReal.tsum_prod']
    have hinner : ∀ s : ℕ,
        (∑' b : ℕ × ℕ, (2 : ℝ≥0∞)⁻¹ ^ (3 * s) *
          ((2 : ℝ≥0∞)⁻¹ ^ (2 * b.1) * (2 : ℝ≥0∞)⁻¹ ^ (2 * b.2))) =
        (2 : ℝ≥0∞)⁻¹ ^ (3 * s) *
          ((∑' d1 : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * d1)) *
           (∑' d2 : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (2 * d2))) := by
      intro s
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (hgeom 3 (by decide))
      (ENNReal.mul_lt_top (hgeom 2 (by decide)) (hgeom 2 (by decide)))
  calc (volume : Measure R9) SiegelCone
      ≤ (volume : Measure R9) (⋃ r : Idx, Bin r.1) := measure_mono hcov
    _ ≤ ∑' r : Idx, (volume : Measure R9) (Bin r.1) := measure_iUnion_le _
    _ ≤ ∑' r : Idx, (2 : ℝ≥0∞) ^ 22 *
          ((2 : ℝ≥0∞)⁻¹ ^ (3 * (emb r).1) * ((2 : ℝ≥0∞)⁻¹ ^ (2 * (emb r).2.1) *
            (2 : ℝ≥0∞)⁻¹ ^ (2 * (emb r).2.2))) := ENNReal.tsum_le_tsum hterm_bound
    _ = (2 : ℝ≥0∞) ^ 22 * ∑' r : Idx,
          ((2 : ℝ≥0∞)⁻¹ ^ (3 * (emb r).1) * ((2 : ℝ≥0∞)⁻¹ ^ (2 * (emb r).2.1) *
            (2 : ℝ≥0∞)⁻¹ ^ (2 * (emb r).2.2))) := ENNReal.tsum_mul_left
    _ ≤ (2 : ℝ≥0∞) ^ 22 * ∑' p : ℕ × ℕ × ℕ,
          ((2 : ℝ≥0∞)⁻¹ ^ (3 * p.1) * ((2 : ℝ≥0∞)⁻¹ ^ (2 * p.2.1) *
            (2 : ℝ≥0∞)⁻¹ ^ (2 * p.2.2))) := by
        gcongr
        exact ENNReal.tsum_comp_le_tsum_of_injective hemb_inj _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) hsum_nat


/-! ### Assembling `IsTorsionFreeIrreducibleLattice SL3 Gamma` -/

lemma haarSL3_siegelSL3_lt_top : haarSL3 siegelSL3 < ⊤ := by
  let _ : MeasurableSpace ↥SL3 := borel ↥SL3
  have _ : BorelSpace ↥SL3 := ⟨rfl⟩
  have hmeas : MeasurableSet siegelSL3 := isClosed_siegelSL3.measurableSet
  rw [haarSL3, Measure.map_apply measurable_coneMap hmeas,
    Measure.restrict_apply (measurable_coneMap hmeas)]
  have hsub : coneMap ⁻¹' siegelSL3 ∩ Cone ⊆ SiegelCone := by
    rintro M ⟨hS, hdet_pos, hdet_le⟩
    refine ⟨hdet_pos, hdet_le, ?_⟩
    have hSM : isSiegelMat ((coneMap M).1 : Mat3) := hS
    rw [coneMap_val hdet_pos] at hSM
    have hne : (Matrix.of M).det ^ (-(1 / 3 : ℝ)) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hdet_pos _)
    exact (isSiegelMat_smul hne (Matrix.of M)).mp hSM
  exact lt_of_le_of_lt (measure_mono hsub) volume_SiegelCone_lt_top

lemma isTorsionFreeIrreducibleLattice_Gamma :
    IsTorsionFreeIrreducibleLattice SL3 Gamma := by
  refine ⟨Gamma_le_SL3, discreteTopology_Gamma, Gamma_torsion_free, ?_, ?_⟩
  · let _ : MeasurableSpace ↥SL3 := borel ↥SL3
    have _ : BorelSpace ↥SL3 := ⟨rfl⟩
    have hhaar : Measure.IsHaarMeasure haarSL3 := isHaarMeasure_haarSL3
    rcases finite_index_SL3Z_Gamma with ⟨R, hR⟩
    let F : Set ↥SL3 := ⋃ r ∈ R, (fun x : ↥SL3 => r * x) ⁻¹' siegelSL3
    refine ⟨haarSL3, hhaar, F, ?_, ?_, ?_⟩
    · exact Finset.measurableSet_biUnion R fun r _ =>
        (isClosed_siegelSL3.preimage (continuous_const_mul r)).measurableSet
    · intro g
      rcases hermite_reduction g with ⟨Z, hZ, h_rep, h_eq, h_siegel⟩
      rcases hR Z hZ with ⟨r, hrR, γ, hγ, hZeq⟩
      let h : ↥SL3 := ⟨γ, Gamma_le_SL3 hγ⟩ * g
      refine ⟨γ, hγ, h, rfl, Set.mem_iUnion₂.mpr ⟨r, hrR, ?_⟩⟩
      change isSiegelMat (((r * h).1 : GL (Fin 3) ℝ) : Mat3)
      have hrh : ((r * h).1 : Mat3) = (h_rep.1 : Mat3) := by
        change (r.1 : Mat3) * ((γ : Mat3) * (g.1 : Mat3)) = (h_rep.1 : Mat3)
        rw [← Matrix.mul_assoc, ← hZeq, h_eq]
      rw [hrh]; exact h_siegel
    · calc haarSL3 F
          ≤ ∑ r ∈ R, haarSL3 ((fun x : ↥SL3 => r * x) ⁻¹' siegelSL3) :=
            measure_biUnion_finset_le R _
        _ = ∑ _r ∈ R, haarSL3 siegelSL3 := by
            apply Finset.sum_congr rfl; intro r _
            rw [← Measure.map_apply (continuous_const_mul r).measurable
              isClosed_siegelSL3.measurableSet, hhaar.map_mul_left_eq_self r]
        _ < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ => haarSL3_siegelSL3_lt_top
  · intro N hN_le hN_norm _ _ hN_nt hN_prop
    exact False.elim (SL3_no_proper_Lie_normal N hN_le hN_norm hN_nt hN_prop)

lemma countable_Gamma : Countable ↥Gamma := by
  let toFun : ↥Gamma → (Fin 3 → Fin 3 → ℤ) := fun γ i j => γ.2.choose i j
  have hinj : Function.Injective toFun := by
    intro γ₁ γ₂ h
    have hZ : γ₁.2.choose = γ₂.2.choose := by ext i j; exact congrFun (congrFun h i) j
    have h1 : (γ₁.1 : Mat3) = γ₁.2.choose.map (Int.castRingHom ℝ) := γ₁.2.choose_spec.2
    have h2 : (γ₂.1 : Mat3) = γ₂.2.choose.map (Int.castRingHom ℝ) := γ₂.2.choose_spec.2
    apply Subtype.ext; apply Units.ext; rw [h1, h2, hZ]
  exact Function.Injective.countable hinj

lemma matExp_diagonal (d : Fin 3 → ℝ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.exp (d i)) := by
  have hconst : ∀ i j : Fin 3,
      NormedSpace.exp (Matrix.diagonal d) i j * Real.exp (-d j) = (1 : Mat3) i j := by
    intro i j
    let f : ℝ → ℝ := fun u => NormedSpace.exp (u • Matrix.diagonal d) i j * Real.exp (-u * d j)
    have hderiv : ∀ u : ℝ, HasDerivAt f 0 u := by
      intro u
      have h1 := hasDerivAt_matExp_entry (Matrix.diagonal d) u i j
      have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v * d j)) (Real.exp (-u * d j) * (-d j)) u := by
        have hlin : HasDerivAt (fun v : ℝ => -v * d j) (-d j) u := by
          simpa using ((hasDerivAt_id u).neg.mul_const (d j))
        exact (Real.hasDerivAt_exp (-u * d j)).comp u hlin
      have hmul := h1.mul h2
      refine hmul.congr_deriv ?_
      have hmd : (NormedSpace.exp (u • Matrix.diagonal d) * Matrix.diagonal d) i j =
          NormedSpace.exp (u • Matrix.diagonal d) i j * d j := by
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [Matrix.diagonal, hk])
          (fun hj => absurd (Finset.mem_univ j) hj)]
        simp [Matrix.diagonal]
      rw [hmd]; ring
    have heq := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
      (fun u => (hderiv u).deriv) 1 0
    simpa [f, NormedSpace.exp_zero] using heq
  ext i j
  have h := congrArg (fun x => x * Real.exp (d j)) (hconst i j)
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  rw [h]
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hij]

lemma exists_symm_traceless_exp_two (h : GL (Fin 3) ℝ) (hh : h ∈ SL3) :
    ∃ Y : sl3, cartanTheta Y = -Y ∧
      NormedSpace.exp ((2 : ℝ) • Y.1) = (h : Mat3) * (h : Mat3)ᵀ := by
  have hdet : (h : Mat3).det = 1 := hh
  let Q : Mat3 := (h : Mat3) * (h : Mat3)ᵀ
  have hQ_herm : Q.IsHermitian := by
    change Qᴴ = Q
    simp [Q, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hQ_pos : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun v hv => ?_⟩
    have hhv : (h : Mat3)ᵀ *ᵥ v ≠ 0 := by
      intro h0
      have h1 : (((h⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ) *ᵥ ((h : Mat3)ᵀ *ᵥ v) = 0 := by
        rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.transpose_one, Matrix.one_mulVec] at h1
      exact hv h1
    have hdot : star v ⬝ᵥ (Q *ᵥ v) = ∑ i : Fin 3, ((h : Mat3)ᵀ *ᵥ v) i ^ 2 := by
      simp only [Q, ← Matrix.mulVec_mulVec, star_trivial]
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      simp [dotProduct, sq]
    rw [hdot]
    have hex : ∃ i : Fin 3, ((h : Mat3)ᵀ *ᵥ v) i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hhv; ext i; exact hall i
    rcases hex with ⟨i₀, hi₀⟩
    calc (0 : ℝ) < ((h : Mat3)ᵀ *ᵥ v) i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      _ ≤ ∑ i : Fin 3, ((h : Mat3)ᵀ *ᵥ v) i ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (((h : Mat3)ᵀ *ᵥ v) i)) (Finset.mem_univ i₀)
  have heig_pos : ∀ i : Fin 3, 0 < hQ_herm.eigenvalues i :=
    (hQ_herm.posDef_iff_eigenvalues_pos).mp hQ_pos
  let U : Mat3 := (hQ_herm.eigenvectorUnitary : Mat3)
  have hU_orth : Uᵀ * U = 1 := by
    have hmem := hQ_herm.eigenvectorUnitary.2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hU_orth' : U * Uᵀ = 1 := mul_eq_one_symm hU_orth
  have hspec : Q = U * Matrix.diagonal hQ_herm.eigenvalues * Uᵀ := by
    have hs := hQ_herm.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hlam_prod : hQ_herm.eigenvalues 0 * hQ_herm.eigenvalues 1 * hQ_herm.eigenvalues 2 = 1 := by
    have hQdet : Q.det = 1 := by simp [Q, Matrix.det_mul, Matrix.det_transpose, hdet]
    have hUdet_sq : U.det * Uᵀ.det = 1 := by
      rw [← Matrix.det_mul, hU_orth', Matrix.det_one]
    have hd := congrArg Matrix.det hspec
    rw [hQdet, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three] at hd
    have hcomm : U.det * (hQ_herm.eigenvalues 0 * hQ_herm.eigenvalues 1 * hQ_herm.eigenvalues 2) *
        Uᵀ.det = (U.det * Uᵀ.det) *
          (hQ_herm.eigenvalues 0 * hQ_herm.eigenvalues 1 * hQ_herm.eigenvalues 2) := by ring
    rw [hcomm, hUdet_sq, one_mul] at hd
    exact hd.symm
  let d : Fin 3 → ℝ := fun i => (1 / 2 : ℝ) * Real.log (hQ_herm.eigenvalues i)
  let Ymat : Mat3 := U * Matrix.diagonal d * Uᵀ
  have hY_tr : Ymat.trace = 0 := by
    have h1 : Ymat.trace = (Matrix.diagonal d).trace := by
      calc (U * Matrix.diagonal d * Uᵀ).trace
          = (Uᵀ * (U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᵀ * U) * Matrix.diagonal d).trace := by rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal d).trace := by rw [hU_orth, one_mul]
    rw [h1, Matrix.trace_diagonal, Fin.sum_univ_three]
    dsimp only [d]
    have hlog : Real.log (hQ_herm.eigenvalues 0) + Real.log (hQ_herm.eigenvalues 1) +
        Real.log (hQ_herm.eigenvalues 2) = 0 := by
      rw [← Real.log_mul (ne_of_gt (heig_pos 0)) (ne_of_gt (heig_pos 1)),
          ← Real.log_mul (ne_of_gt (mul_pos (heig_pos 0) (heig_pos 1))) (ne_of_gt (heig_pos 2)),
          hlam_prod, Real.log_one]
    linarith
  have hY_sym : Ymatᵀ = Ymat := by
    simp [Ymat, Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨⟨Ymat, hY_tr⟩, Subtype.ext (by change -Ymatᵀ = -Ymat; rw [hY_sym]), ?_⟩
  let U_unit : Mat3ˣ := ⟨U, Uᵀ, hU_orth', hU_orth⟩
  have h2Y : (2 : ℝ) • Ymat = (U_unit : Mat3) *
      Matrix.diagonal (fun i => Real.log (hQ_herm.eigenvalues i)) * (U_unit⁻¹ : Mat3ˣ) := by
    change (2 : ℝ) • (U * Matrix.diagonal d * Uᵀ) =
      U * Matrix.diagonal (fun i => Real.log (hQ_herm.eigenvalues i)) * Uᵀ
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, d]
  rw [h2Y, matExp_units_conj, matExp_diagonal]
  have hexp : (fun i => Real.exp (Real.log (hQ_herm.eigenvalues i))) = hQ_herm.eigenvalues := by
    ext i; exact Real.exp_log (heig_pos i)
  rw [hexp]
  exact hspec.symm

lemma coset_eq_iff_mul_transpose (h₁ h₂ : ↥SL3) :
    h₁ • basePt SL3 SO3 = h₂ • basePt SL3 SO3 ↔
      (h₁.1 : Mat3) * (h₁.1 : Mat3)ᵀ = (h₂.1 : Mat3) * (h₂.1 : Mat3)ᵀ := by
  have hmk : ∀ h : ↥SL3, h • basePt SL3 SO3 = QuotientGroup.mk h := fun h => by
    change QuotientGroup.mk (h * 1) = QuotientGroup.mk h
    rw [mul_one]
  rw [hmk, hmk, QuotientGroup.eq]
  change (h₁⁻¹ * h₂).1 ∈ SO3 ↔ _
  constructor
  · rintro ⟨_, horth⟩
    have hmul : ((h₁⁻¹ * h₂).1 : Mat3) * ((h₁⁻¹ * h₂).1 : Mat3)ᵀ = 1 := mul_eq_one_symm horth
    have h1 : (h₁.1 : Mat3) * (((h₁⁻¹ * h₂).1 : Mat3) * ((h₁⁻¹ * h₂).1 : Mat3)ᵀ) * (h₁.1 : Mat3)ᵀ =
        (h₁.1 : Mat3) * 1 * (h₁.1 : Mat3)ᵀ := by rw [hmul]
    have hL : (h₁.1 : Mat3) * ((h₁⁻¹ * h₂).1 : Mat3) = (h₂.1 : Mat3) := by
      simp [← mul_assoc]
    have hR : ((h₁⁻¹ * h₂).1 : Mat3)ᵀ * (h₁.1 : Mat3)ᵀ = (h₂.1 : Mat3)ᵀ := by
      rw [← Matrix.transpose_mul, hL]
    calc (h₁.1 : Mat3) * (h₁.1 : Mat3)ᵀ
        = (h₁.1 : Mat3) * 1 * (h₁.1 : Mat3)ᵀ := by rw [mul_one]
      _ = (h₁.1 : Mat3) * (((h₁⁻¹ * h₂).1 : Mat3) * ((h₁⁻¹ * h₂).1 : Mat3)ᵀ) *
            (h₁.1 : Mat3)ᵀ := h1.symm
      _ = ((h₁.1 : Mat3) * ((h₁⁻¹ * h₂).1 : Mat3)) *
            (((h₁⁻¹ * h₂).1 : Mat3)ᵀ * (h₁.1 : Mat3)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = (h₂.1 : Mat3) * (h₂.1 : Mat3)ᵀ := by rw [hL, hR]
  · intro heq
    refine ⟨(h₁⁻¹ * h₂).2, ?_⟩
    apply mul_eq_one_symm
    have hL : ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (h₁.1 : Mat3) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hR : (h₁.1 : Mat3)ᵀ * ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    have hval : ((h₁⁻¹ * h₂).1 : Mat3) = ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (h₂.1 : Mat3) := rfl
    rw [hval, Matrix.transpose_mul]
    calc ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (h₂.1 : Mat3) *
            ((h₂.1 : Mat3)ᵀ * ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ)
        = ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * ((h₂.1 : Mat3) * (h₂.1 : Mat3)ᵀ) *
            ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ := by simp only [Matrix.mul_assoc]
      _ = ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * ((h₁.1 : Mat3) * (h₁.1 : Mat3)ᵀ) *
            ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ := by rw [← heq]
      _ = (((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (h₁.1 : Mat3)) *
            ((h₁.1 : Mat3)ᵀ * ((h₁.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL, hR, one_mul]

lemma proj_eq_iff_Gamma_mul_transpose (h₁ h₂ : ↥SL3) :
    proj SL3 SO3 Gamma (h₁ • basePt SL3 SO3) = proj SL3 SO3 Gamma (h₂ • basePt SL3 SO3) ↔
      ∃ γ ∈ Gamma,
        (γ : Mat3) * ((h₁.1 : Mat3) * (h₁.1 : Mat3)ᵀ) * (γ : Mat3)ᵀ =
          (h₂.1 : Mat3) * (h₂.1 : Mat3)ᵀ := by
  rw [proj, Quotient.eq]
  change (∃ γ : ↥(Gamma.subgroupOf SL3), γ • (h₂ • basePt SL3 SO3) = h₁ • basePt SL3 SO3) ↔ _
  constructor
  · rintro ⟨γ, hγ⟩
    change γ.1 • (h₂ • basePt SL3 SO3) = h₁ • basePt SL3 SO3 at hγ
    have hγ' : (γ.1⁻¹ * h₁) • basePt SL3 SO3 = h₂ • basePt SL3 SO3 := by
      have hact : (γ.1 * h₂) • basePt SL3 SO3 = h₁ • basePt SL3 SO3 := by
        simpa [mul_smul] using hγ
      have := congrArg (fun p => (γ.1⁻¹ : ↥SL3) • p) hact
      simpa [mul_smul] using this.symm
    rw [coset_eq_iff_mul_transpose] at hγ'
    refine ⟨γ.1.1⁻¹, Gamma.inv_mem γ.2, ?_⟩
    simpa [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc] using hγ'
  · rintro ⟨γ, hγ, heq⟩
    let γSL : ↥SL3 := ⟨γ⁻¹, SL3.inv_mem (Gamma_le_SL3 hγ)⟩
    refine ⟨⟨γSL, Gamma.inv_mem hγ⟩, ?_⟩
    have hact : (γSL * h₂) • basePt SL3 SO3 = h₁ • basePt SL3 SO3 := by
      rw [coset_eq_iff_mul_transpose]
      have hL : ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3) * (γ : Mat3) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hR : (γ : Mat3)ᵀ * ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
      calc (γSL.1 : Mat3) * (h₂.1 : Mat3) * ((γSL.1 : Mat3) * (h₂.1 : Mat3))ᵀ
          = ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3) * ((h₂.1 : Mat3) * (h₂.1 : Mat3)ᵀ) *
              ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ := by
            simp only [γSL, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3) *
              ((γ : Mat3) * ((h₁.1 : Mat3) * (h₁.1 : Mat3)ᵀ) * (γ : Mat3)ᵀ) *
              ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ := by rw [← heq]
        _ = (((γ⁻¹ : GL (Fin 3) ℝ) : Mat3) * (γ : Mat3)) *
              ((h₁.1 : Mat3) * (h₁.1 : Mat3)ᵀ) *
              ((γ : Mat3)ᵀ * ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (h₁.1 : Mat3) * (h₁.1 : Mat3)ᵀ := by rw [hL, hR, one_mul, mul_one]
    change γSL • (h₂ • basePt SL3 SO3) = h₁ • basePt SL3 SO3
    rwa [← mul_smul]

lemma mat_eq_one_of_conj_all_mul_transpose (g : GL (Fin 3) ℝ) (hg : g ∈ SL3)
    (hfix : ∀ X : Mat3, (g : Mat3) * (X * Xᵀ) * (g : Mat3)ᵀ = X * Xᵀ) : g = 1 := by
  have hsingle_prod : ∀ i : Fin 3,
      Matrix.single i (0 : Fin 3) (1 : ℝ) * (Matrix.single i (0 : Fin 3) (1 : ℝ))ᵀ =
        Matrix.single i i (1 : ℝ) := by
    intro i; ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Matrix.single]
  have hdiag_entry : ∀ i a b : Fin 3,
      (g : Mat3) a i * (g : Mat3) b i = if a = i ∧ b = i then 1 else 0 := by
    intro i a b
    have h := congrFun (congrFun (hfix (Matrix.single i 0 1)) a) b
    rw [hsingle_prod i] at h
    have hL : ((g : Mat3) * Matrix.single i i (1 : ℝ) * (g : Mat3)ᵀ) a b =
        (g : Mat3) a i * (g : Mat3) b i := by
      simp only [Matrix.mul_apply, Matrix.single, Matrix.transpose_apply]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      simp
    rw [hL] at h
    simpa [Matrix.single, eq_comm] using h
  have hoff : ∀ a i : Fin 3, a ≠ i → (g : Mat3) a i = 0 := by
    intro a i hai
    have h := hdiag_entry i a a
    simp [hai] at h
    exact h
  have hsq : ∀ i : Fin 3, (g : Mat3) i i * (g : Mat3) i i = 1 := by
    intro i; simpa using hdiag_entry i i i
  have hsign_eq : ∀ i j : Fin 3, i ≠ j → (g : Mat3) i i * (g : Mat3) j j = 1 := by
    intro i j hij
    let X : Mat3 := Matrix.single i 0 1 + Matrix.single j 0 1
    have h := congrFun (congrFun (hfix X) i) j
    have hXXij : (X * Xᵀ) i j = 1 := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (0 : Fin 3)
        (fun k _ hk => by simp [X, Matrix.single, hk.symm])
        (fun h0 => absurd (Finset.mem_univ 0) h0)]
      simp [X, Matrix.single, hij, hij.symm]
    have hL : ((g : Mat3) * (X * Xᵀ) * (g : Mat3)ᵀ) i j = (g : Mat3) i i * (g : Mat3) j j := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single j (fun k _ hk => by
        simp only [Matrix.transpose_apply]; rw [hoff j k (Ne.symm hk), mul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj)]
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [hoff i k (Ne.symm hk), zero_mul])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      simp only [Matrix.transpose_apply, hXXij, mul_one]
    rw [hL, hXXij] at h
    exact h
  have h01 : (g : Mat3) 0 0 = (g : Mat3) 1 1 := by
    have h1 := hsign_eq 0 1 (by decide)
    have h0 := hsq 0
    calc (g : Mat3) 0 0 = (g : Mat3) 0 0 * ((g : Mat3) 0 0 * (g : Mat3) 1 1) := by rw [h1, mul_one]
      _ = ((g : Mat3) 0 0 * (g : Mat3) 0 0) * (g : Mat3) 1 1 := (mul_assoc _ _ _).symm
      _ = (g : Mat3) 1 1 := by rw [h0, one_mul]
  have h02 : (g : Mat3) 0 0 = (g : Mat3) 2 2 := by
    have h1 := hsign_eq 0 2 (by decide)
    have h0 := hsq 0
    calc (g : Mat3) 0 0 = (g : Mat3) 0 0 * ((g : Mat3) 0 0 * (g : Mat3) 2 2) := by rw [h1, mul_one]
      _ = ((g : Mat3) 0 0 * (g : Mat3) 0 0) * (g : Mat3) 2 2 := (mul_assoc _ _ _).symm
      _ = (g : Mat3) 2 2 := by rw [h0, one_mul]
  have hdet : (g : Mat3) 0 0 ^ 3 = 1 := by
    have hd : (g : Mat3).det = 1 := hg
    rw [det3_eq] at hd
    rw [hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide),
      hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide), ← h01, ← h02] at hd
    ring_nf at hd ⊢; linarith
  have hg00 : (g : Mat3) 0 0 = 1 := by nlinarith [sq_nonneg ((g : Mat3) 0 0 + 1 / 2)]
  apply Units.ext
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hoff] <;> linarith

lemma rigidity_of_geodesic_symm
    (x : LocSymSpace SL3 SO3 Gamma)
    (f : LocSymSpace SL3 SO3 Gamma ≃ LocSymSpace SL3 SO3 Gamma)
    (hrev : ∀ g : ↥SL3, proj SL3 SO3 Gamma (g • basePt SL3 SO3) = x →
      ∀ Y : sl3, cartanTheta Y = -Y → ∀ (t : ℝ) (h₁ h₂ : ↥SL3),
        (h₁.1 : Mat3) = (g.1 : Mat3) * NormedSpace.exp (t • Y.1) →
        (h₂.1 : Mat3) = (g.1 : Mat3) * NormedSpace.exp ((-t) • Y.1) →
        f (proj SL3 SO3 Gamma (h₁ • basePt SL3 SO3)) = proj SL3 SO3 Gamma (h₂ • basePt SL3 SO3)) :
    ∃ Smat Sinv : Mat3, Smat.det = 1 ∧ Smat * Sinv = 1 ∧ Sinv * Smat = 1 ∧
      ∀ Z : Mat3Z, inGammaZ Z →
        ∃ W : Mat3Z, inGammaZ W ∧
          Smat * (Z.adjugateᵀ.map (Int.castRingHom ℝ)) * Sinv = W.map (Int.castRingHom ℝ) := by
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep x
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective p₀
  have hg₀_eq : proj SL3 SO3 Gamma (g₀ • basePt SL3 SO3) = x := by
    have : g₀ • basePt SL3 SO3 = QuotientGroup.mk g₀ := by
      change QuotientGroup.mk (g₀ * 1) = QuotientGroup.mk g₀
      rw [mul_one]
    rw [this]; exact hp₀
  let Smat : Mat3 := (g₀.1 : Mat3) * (g₀.1 : Mat3)ᵀ
  let Sinv : Mat3 := ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ * ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3)
  have hSdet : Smat.det = 1 := by
    dsimp only [Smat]
    rw [Matrix.det_mul, Matrix.det_transpose, (g₀.2 : (g₀.1 : Mat3).det = 1), one_mul]
  have hS_mul : Smat * Sinv = 1 := by
    have hL : (g₀.1 : Mat3)ᵀ * ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.transpose_one]
    have hR : (g₀.1 : Mat3) * ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc Smat * Sinv
        = (g₀.1 : Mat3) * ((g₀.1 : Mat3)ᵀ * ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ) *
            ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3) := by simp only [Smat, Sinv, Matrix.mul_assoc]
      _ = 1 := by rw [hL, mul_one, hR]
  have hS_mul' : Sinv * Smat = 1 := mul_eq_one_symm hS_mul
  have hS_sym : Smatᵀ = Smat := by simp [Smat, Matrix.transpose_mul]
  let S_GL : GL (Fin 3) ℝ := ⟨Smat, Sinv, hS_mul, hS_mul'⟩
  have hS_SL : S_GL ∈ SL3 := hSdet
  let invT_GL : GL (Fin 3) ℝ → GL (Fin 3) ℝ := fun h =>
    ⟨((h⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ, (h : Mat3)ᵀ,
      by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.transpose_one]⟩
  have hinvT_SL : ∀ h ∈ SL3, invT_GL h ∈ SL3 := by
    intro h hh
    change (((h⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ).det = 1
    rw [Matrix.det_transpose]
    exact SL3.inv_mem hh
  let tau : ↥SL3 → ↥SL3 := fun h => ⟨S_GL * invT_GL h.1, SL3.mul_mem hS_SL (hinvT_SL h.1 h.2)⟩
  have hf_tau : ∀ h : ↥SL3,
      f (proj SL3 SO3 Gamma (h • basePt SL3 SO3)) =
        proj SL3 SO3 Gamma (tau h • basePt SL3 SO3) := by
    intro h
    rcases exists_symm_traceless_exp_two (g₀.1⁻¹ * h.1) (SL3.mul_mem (SL3.inv_mem g₀.2) h.2)
      with ⟨Y, hY_th, hY_exp⟩
    have hY_sym : Y.1ᵀ = Y.1 := by
      have h1 := congrArg Subtype.val hY_th
      change -Y.1ᵀ = -Y.1 at h1
      exact neg_injective h1
    let expY_GL : GL (Fin 3) ℝ :=
      ⟨NormedSpace.exp Y.1, NormedSpace.exp (-Y.1), matExp_mul_neg _, matExp_neg_mul _⟩
    have hexpY_SL : expY_GL ∈ SL3 := by
      change (NormedSpace.exp Y.1).det = 1
      simpa using det_matExp_eq_one_of_trace_zero Y.2 1
    let h₁ : ↥SL3 := ⟨g₀.1 * expY_GL, SL3.mul_mem g₀.2 hexpY_SL⟩
    let h₂ : ↥SL3 := ⟨g₀.1 * expY_GL⁻¹, SL3.mul_mem g₀.2 (SL3.inv_mem hexpY_SL)⟩
    have hh₁_eq : h₁ • basePt SL3 SO3 = h • basePt SL3 SO3 := by
      rw [coset_eq_iff_mul_transpose]
      have hexpT : (NormedSpace.exp Y.1)ᵀ = NormedSpace.exp Y.1 := by
        rw [← Matrix.exp_transpose, hY_sym]
      have h2exp : NormedSpace.exp Y.1 * NormedSpace.exp Y.1 = NormedSpace.exp ((2 : ℝ) • Y.1) := by
        rw [← matExp_add_of_commute (Commute.refl Y.1), two_smul]
      have hL : (g₀.1 : Mat3) * ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hR : ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ * (g₀.1 : Mat3)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
      calc (h₁.1 : Mat3) * (h₁.1 : Mat3)ᵀ
          = (g₀.1 : Mat3) * (NormedSpace.exp Y.1 * (NormedSpace.exp Y.1)ᵀ) * (g₀.1 : Mat3)ᵀ := by
            simp only [h₁, expY_GL, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (g₀.1 : Mat3) * NormedSpace.exp ((2 : ℝ) • Y.1) * (g₀.1 : Mat3)ᵀ := by
            rw [hexpT, h2exp]
        _ = (g₀.1 : Mat3) * ((((g₀.1⁻¹ * h.1 : GL (Fin 3) ℝ) : Mat3)) *
              (((g₀.1⁻¹ * h.1 : GL (Fin 3) ℝ) : Mat3))ᵀ) * (g₀.1 : Mat3)ᵀ := by rw [hY_exp]
        _ = ((g₀.1 : Mat3) * ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3)) * ((h.1 : Mat3) * (h.1 : Mat3)ᵀ) *
              (((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ * (g₀.1 : Mat3)ᵀ) := by
            simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (h.1 : Mat3) * (h.1 : Mat3)ᵀ := by rw [hL, hR, one_mul, mul_one]
    have hh₂_eq : h₂ • basePt SL3 SO3 = tau h • basePt SL3 SO3 := by
      rw [coset_eq_iff_mul_transpose]
      have hexpT : (NormedSpace.exp (-Y.1))ᵀ = NormedSpace.exp (-Y.1) := by
        rw [← Matrix.exp_transpose, Matrix.transpose_neg, hY_sym]
      have h2exp : NormedSpace.exp (-Y.1) * NormedSpace.exp (-Y.1) =
          NormedSpace.exp (-((2 : ℝ) • Y.1)) := by
        rw [← matExp_add_of_commute (Commute.refl (-Y.1)), two_smul, neg_add]
      have hQ_inv : NormedSpace.exp (-((2 : ℝ) • Y.1)) =
          (g₀.1 : Mat3)ᵀ * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ *
            ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (g₀.1 : Mat3) := by
        have hmul1 : NormedSpace.exp ((2 : ℝ) • Y.1) *
            ((g₀.1 : Mat3)ᵀ * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ *
              ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (g₀.1 : Mat3)) = 1 := by
          rw [hY_exp]
          have h1 : (h.1 : Mat3)ᵀ * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              Matrix.transpose_one]
          have h2 : ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ * (g₀.1 : Mat3)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
              Matrix.transpose_one]
          have h3 : (h.1 : Mat3) * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          have h4 : ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (g₀.1 : Mat3) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          calc ((g₀.1⁻¹ * h.1 : GL (Fin 3) ℝ) : Mat3) * ((g₀.1⁻¹ * h.1 : GL (Fin 3) ℝ) : Mat3)ᵀ *
                ((g₀.1 : Mat3)ᵀ * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ *
                  ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (g₀.1 : Mat3))
              = ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (h.1 : Mat3) * (h.1 : Mat3)ᵀ *
                  (((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ * (g₀.1 : Mat3)ᵀ) *
                  ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ *
                  ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (g₀.1 : Mat3) := by
                simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (h.1 : Mat3) *
                  ((h.1 : Mat3)ᵀ * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ) *
                  ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (g₀.1 : Mat3) := by
                rw [h2, mul_one]; simp only [Matrix.mul_assoc]
            _ = ((g₀.1⁻¹ : GL (Fin 3) ℝ) : Mat3) *
                  ((h.1 : Mat3) * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)) * (g₀.1 : Mat3) := by
                rw [h1, mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [h3, mul_one, h4]
        calc NormedSpace.exp (-((2 : ℝ) • Y.1))
            = NormedSpace.exp (-((2 : ℝ) • Y.1)) * 1 := (mul_one _).symm
          _ = NormedSpace.exp (-((2 : ℝ) • Y.1)) * (NormedSpace.exp ((2 : ℝ) • Y.1) *
                ((g₀.1 : Mat3)ᵀ * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ *
                  ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (g₀.1 : Mat3))) := by rw [hmul1]
          _ = (NormedSpace.exp (-((2 : ℝ) • Y.1)) * NormedSpace.exp ((2 : ℝ) • Y.1)) *
                ((g₀.1 : Mat3)ᵀ * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ *
                  ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (g₀.1 : Mat3)) := (Matrix.mul_assoc _ _ _).symm
          _ = (g₀.1 : Mat3)ᵀ * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ *
                ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * (g₀.1 : Mat3) := by rw [matExp_neg_mul, one_mul]
      calc (h₂.1 : Mat3) * (h₂.1 : Mat3)ᵀ
          = (g₀.1 : Mat3) * (NormedSpace.exp (-Y.1) * (NormedSpace.exp (-Y.1))ᵀ) *
              (g₀.1 : Mat3)ᵀ := by
            simp only [h₂, expY_GL, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]; rfl
        _ = (g₀.1 : Mat3) * NormedSpace.exp (-((2 : ℝ) • Y.1)) * (g₀.1 : Mat3)ᵀ := by
            rw [hexpT, h2exp]
        _ = Smat * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3) * Smat := by
            rw [hQ_inv]; simp only [Smat, Matrix.mul_assoc]
        _ = (tau h).1 * ((tau h).1 : Mat3)ᵀ := by
            simp only [tau, S_GL, invT_GL, Units.val_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, hS_sym, Matrix.mul_assoc]
    rw [← hh₁_eq, ← hh₂_eq]
    exact hrev g₀ hg₀_eq Y hY_th 1 h₁ h₂ (by simp [h₁, expY_GL]) (by simp [h₂, expY_GL])
  -- Now prove S_GL * invT_GL γ * S_GL⁻¹ ∈ Gamma for every γ ∈ Gamma
  have hnorm : ∀ γ ∈ Gamma, S_GL * invT_GL γ * S_GL⁻¹ ∈ Gamma := by
    intro γ hγ
    let c : GL (Fin 3) ℝ := S_GL * invT_GL γ * S_GL⁻¹
    have hc_SL : c ∈ SL3 :=
      SL3.mul_mem (SL3.mul_mem hS_SL (hinvT_SL γ (Gamma_le_SL3 hγ))) (SL3.inv_mem hS_SL)
    -- Step A: for every q : ↥SL3, proj ((c * q) • o) = proj (q • o)
    have hproj_c : ∀ q : ↥SL3,
        proj SL3 SO3 Gamma ((⟨c, hc_SL⟩ * q) • basePt SL3 SO3) =
          proj SL3 SO3 Gamma (q • basePt SL3 SO3) := by
      intro q
      have htau_inv : tau (tau q) = q := by
        apply Subtype.ext; apply Units.ext
        change Smat * (((S_GL * invT_GL q.1)⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ = (q.1 : Mat3)
        rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
        have h1 : (((invT_GL q.1)⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ = (q.1 : Mat3) := by
          simp [invT_GL]
        have h2 : ((S_GL⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ = Sinv := by
          change Sinvᵀ = Sinv; simp [Sinv, Matrix.transpose_mul]
        rw [h1, h2, ← Matrix.mul_assoc, hS_mul, one_mul]
      let h : ↥SL3 := tau q
      have hsame : proj SL3 SO3 Gamma ((⟨γ, Gamma_le_SL3 hγ⟩ * h) • basePt SL3 SO3) =
          proj SL3 SO3 Gamma (h • basePt SL3 SO3) := by
        rw [proj_eq_iff_Gamma_mul_transpose]
        refine ⟨γ⁻¹, Gamma.inv_mem hγ, ?_⟩
        have hL : ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3) * (γ : Mat3) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hR : (γ : Mat3)ᵀ * ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
        calc ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3) * (((γ : Mat3) * (h.1 : Mat3)) *
              ((γ : Mat3) * (h.1 : Mat3))ᵀ) * ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ
            = (((γ⁻¹ : GL (Fin 3) ℝ) : Mat3) * (γ : Mat3)) * ((h.1 : Mat3) * (h.1 : Mat3)ᵀ) *
                ((γ : Mat3)ᵀ * ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (h.1 : Mat3) * (h.1 : Mat3)ᵀ := by rw [hL, hR, one_mul, mul_one]
      have hf_eq := congrArg f hsame
      rw [hf_tau, hf_tau] at hf_eq
      have htau_mul : tau (⟨γ, Gamma_le_SL3 hγ⟩ * h) = ⟨c, hc_SL⟩ * q := by
        have hmul_eq : tau (⟨γ, Gamma_le_SL3 hγ⟩ * h) = ⟨c, hc_SL⟩ * tau h := by
          apply Subtype.ext; apply Units.ext
          change Smat * ((((γ * h.1)⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ) =
            (c : Mat3) * (Smat * ((h.1⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ)
          rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
          have h1 : (c : Mat3) * Smat = Smat * ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ := by
            change (Smat * ((γ⁻¹ : GL (Fin 3) ℝ) : Mat3)ᵀ * Sinv) * Smat = _
            rw [Matrix.mul_assoc, hS_mul', mul_one]
          rw [← Matrix.mul_assoc (c : Mat3), h1]
          simp only [Smat, Matrix.mul_assoc]
        rw [hmul_eq, htau_inv]
      rw [htau_mul, htau_inv] at hf_eq
      exact hf_eq
    -- Step B: Baire category on Mat3 with open Ω = {M | 0 < M.det}
    let E : ↥Gamma → Set Mat3 := fun γ' =>
      {M | ((γ'.1⁻¹ * c : GL (Fin 3) ℝ) : Mat3) * (M * Mᵀ) *
        ((γ'.1⁻¹ * c : GL (Fin 3) ℝ) : Mat3)ᵀ = M * Mᵀ}
    have hE_closed : ∀ γ' : ↥Gamma, IsClosed (E γ') := by
      intro γ'
      have htr : Continuous (fun M : Mat3 => Mᵀ) :=
        continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)
      have hMM : Continuous (fun M : Mat3 => M * Mᵀ) := continuous_id.mul htr
      exact isClosed_eq ((continuous_const.mul hMM).mul continuous_const) hMM
    let Ω : Set Mat3 := {M | 0 < M.det}
    have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_det3
    have hΩ_ne : Ω.Nonempty := ⟨1, by simp [Ω]⟩
    have hcov : Ω ⊆ ⋃ γ' : ↥Gamma, E γ' := by
      intro M hM
      have hdet_pos : 0 < M.det := hM
      let α : ℝ := M.det ^ (-(1 / 3 : ℝ))
      have hα_pos : 0 < α := Real.rpow_pos_of_pos hdet_pos _
      have hα_cubed : α ^ 3 * M.det = 1 := by
        have h1 : α ^ 3 = M.det ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast α 3]
          dsimp only [α]
          rw [← Real.rpow_mul (le_of_lt hdet_pos)]
          norm_num
        rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt hdet_pos)]
      have hq_det : (α • M).det = 1 := by
        rw [Matrix.det_smul, Fintype.card_fin, hα_cubed]
      let q_GL : GL (Fin 3) ℝ :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero (α • M) (by rw [hq_det]; norm_num)
      let q : ↥SL3 := ⟨q_GL, hq_det⟩
      have hp := hproj_c q
      rw [proj_eq_iff_Gamma_mul_transpose] at hp
      rcases hp with ⟨γ', hγ', heq⟩
      refine Set.mem_iUnion.mpr ⟨⟨γ'⁻¹, Gamma.inv_mem hγ'⟩, ?_⟩
      change (((γ'⁻¹)⁻¹ * c : GL (Fin 3) ℝ) : Mat3) * (M * Mᵀ) *
        (((γ'⁻¹)⁻¹ * c : GL (Fin 3) ℝ) : Mat3)ᵀ = M * Mᵀ
      rw [inv_inv]
      have hscale : (α ^ 2) • (((γ' * c : GL (Fin 3) ℝ) : Mat3) * (M * Mᵀ) *
          ((γ' * c : GL (Fin 3) ℝ) : Mat3)ᵀ) = (α ^ 2) • (M * Mᵀ) := by
        have hq_val : (q.1 : Mat3) = α • M := rfl
        have heq' : (γ' : Mat3) * (((c : Mat3) * (α • M)) * ((c : Mat3) * (α • M))ᵀ) *
            (γ' : Mat3)ᵀ = (α • M) * (α • M)ᵀ := by
          simpa [hq_val, Units.val_mul] using heq
        have hL : (γ' : Mat3) * (((c : Mat3) * (α • M)) * ((c : Mat3) * (α • M))ᵀ) *
            (γ' : Mat3)ᵀ = (α ^ 2) • (((γ' * c : GL (Fin 3) ℝ) : Mat3) * (M * Mᵀ) *
              ((γ' * c : GL (Fin 3) ℝ) : Mat3)ᵀ) := by
          simp only [Units.val_mul, Matrix.transpose_mul, Matrix.transpose_smul,
            Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq, Matrix.mul_assoc]
        have hR : (α • M) * (α • M)ᵀ = (α ^ 2) • (M * Mᵀ) := by
          simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]
        rw [← hL, ← hR, heq']
      have hα2_ne : α ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hα_pos)
      exact smul_right_injective Mat3 hα2_ne hscale
    have hex_int : ∃ γ' : ↥Gamma, (interior (E γ')).Nonempty := by
      by_contra hall; push Not at hall
      have hdense : ∀ γ' : ↥Gamma, Dense (E γ')ᶜ := by
        intro γ'
        rw [dense_iff_closure_eq, closure_compl, hall γ', Set.compl_empty]
      have hcount : Countable ↥Gamma := countable_Gamma
      have hInter : Dense (⋂ γ' : ↥Gamma, ((E γ')ᶜ : Set (Fin 3 → Fin 3 → ℝ))) :=
        dense_iInter_of_isOpen (fun γ' => (hE_closed γ').isOpen_compl) hdense
      rcases hInter.inter_open_nonempty Ω hΩ_open hΩ_ne with ⟨M, hM_Ω, hM_inter⟩
      rcases Set.mem_iUnion.mp (hcov hM_Ω) with ⟨γ', hM_E⟩
      exact (Set.mem_iInter.mp hM_inter γ') hM_E
    rcases hex_int with ⟨γ', M₀, hM₀_int⟩
    have hnhds : E γ' ∈ nhds M₀ := mem_interior_iff_mem_nhds.mp hM₀_int
    let g : GL (Fin 3) ℝ := γ'.1⁻¹ * c
    have hg_SL : g ∈ SL3 := SL3.mul_mem (SL3.inv_mem (Gamma_le_SL3 γ'.2)) hc_SL
    have hfix_all : ∀ X : Mat3, (g : Mat3) * (X * Xᵀ) * (g : Mat3)ᵀ = X * Xᵀ := by
      intro X
      have hcont_line : Continuous (fun t : ℝ => M₀ + t • X) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpre : (fun t : ℝ => M₀ + t • X) ⁻¹' E γ' ∈ nhds (0 : ℝ) :=
        hcont_line.continuousAt.preimage_mem_nhds (by simpa using hnhds)
      rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ_pos, hball⟩
      let t : ℝ := δ / 2
      have ht_pos : 0 < t := half_pos hδ_pos
      have h0 : M₀ ∈ E γ' := mem_of_mem_nhds hnhds
      have hplus : M₀ + t • X ∈ E γ' := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith)
      have hminus : M₀ + (-t) • X ∈ E γ' := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
        dsimp only [t]; linarith)
      have hquad : ∀ A B : Mat3,
          (A + B) * (A + B)ᵀ + (A + -B) * (A + -B)ᵀ - (2 : ℝ) • (A * Aᵀ) = (2 : ℝ) • (B * Bᵀ) := by
        intro A B
        simp only [Matrix.transpose_add, Matrix.transpose_neg, add_mul, mul_add, neg_mul, mul_neg,
          two_smul]
        abel
      have hcomb := congrArg₂ HSub.hSub (congrArg₂ HAdd.hAdd hplus hminus)
        (congrArg (fun Z : Mat3 => (2 : ℝ) • Z) h0)
      have hL : (g : Mat3) * ((M₀ + t • X) * (M₀ + t • X)ᵀ) * (g : Mat3)ᵀ +
          (g : Mat3) * ((M₀ + (-t) • X) * (M₀ + (-t) • X)ᵀ) * (g : Mat3)ᵀ -
          (2 : ℝ) • ((g : Mat3) * (M₀ * M₀ᵀ) * (g : Mat3)ᵀ) =
          (2 * t ^ 2) • ((g : Mat3) * (X * Xᵀ) * (g : Mat3)ᵀ) := by
        have h1 : (g : Mat3) * ((M₀ + t • X) * (M₀ + t • X)ᵀ) * (g : Mat3)ᵀ +
            (g : Mat3) * ((M₀ + (-t) • X) * (M₀ + (-t) • X)ᵀ) * (g : Mat3)ᵀ -
            (2 : ℝ) • ((g : Mat3) * (M₀ * M₀ᵀ) * (g : Mat3)ᵀ) =
            (g : Mat3) * ((M₀ + t • X) * (M₀ + t • X)ᵀ +
              (M₀ + -(t • X)) * (M₀ + -(t • X))ᵀ - (2 : ℝ) • (M₀ * M₀ᵀ)) * (g : Mat3)ᵀ := by
          simp only [neg_smul, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [h1, hquad M₀ (t • X)]
        simp only [Matrix.transpose_smul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, sq, mul_assoc]
      have hR : (M₀ + t • X) * (M₀ + t • X)ᵀ + (M₀ + (-t) • X) * (M₀ + (-t) • X)ᵀ -
          (2 : ℝ) • (M₀ * M₀ᵀ) = (2 * t ^ 2) • (X * Xᵀ) := by
        have h1 : (-t) • X = -(t • X) := neg_smul t X
        rw [h1, hquad M₀ (t • X)]
        simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]
      rw [hL, hR] at hcomb
      exact smul_right_injective Mat3 (by positivity) hcomb
    have hg1 : g = 1 := mat_eq_one_of_conj_all_mul_transpose g hg_SL hfix_all
    have hc_eq : c = γ'.1 := by
      calc c = γ'.1 * (γ'.1⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = γ'.1 := by change γ'.1 * g = γ'.1; rw [hg1, mul_one]
    change c ∈ Gamma
    rw [hc_eq]; exact γ'.2
  refine ⟨Smat, Sinv, hSdet, hS_mul, hS_mul', fun Z hZ => ?_⟩
  have hZ_mul : Z * Z.adjugate = 1 := by rw [Matrix.mul_adjugate, hZ.1, one_smul]
  have hZ_mul' : Z.adjugate * Z = 1 := by rw [Matrix.adjugate_mul, hZ.1, one_smul]
  let γ : GL (Fin 3) ℝ :=
    ⟨Z.map (Int.castRingHom ℝ), Z.adjugate.map (Int.castRingHom ℝ),
      by rw [← Matrix.map_mul, hZ_mul]; ext i j; simp [Matrix.one_apply],
      by rw [← Matrix.map_mul, hZ_mul']; ext i j; simp [Matrix.one_apply]⟩
  have hγ : γ ∈ Gamma := ⟨Z, hZ, rfl⟩
  rcases hnorm γ hγ with ⟨W, hW, hWeq⟩
  refine ⟨W, hW, ?_⟩
  change Smat * (Z.adjugate.map (Int.castRingHom ℝ))ᵀ * Sinv = W.map (Int.castRingHom ℝ) at hWeq
  rwa [← Matrix.transpose_map] at hWeq

/-- Rationality step: any `Smat ∈ SL₃(ℝ)` conjugating `(Γ_ℤᵀ)⁻¹` into `Γ_ℤ` is a real scalar
multiple of a nonsingular rational matrix `A ∈ GL₃(ℚ)` satisfying the same conjugation property. -/
lemma exists_rational_conj_of_real_conj (Smat Sinv : Mat3)
    (hSdet : Smat.det = 1) (hS_mul : Smat * Sinv = 1) (hS_mul' : Sinv * Smat = 1)
    (helem21 : ∀ i j : Fin 3, i ≠ j → inGammaZ (elemMatZ i j 21))
    (hconj : ∀ Z : Mat3Z, inGammaZ Z →
      ∃ W : Mat3Z, inGammaZ W ∧
        Smat * (Z.adjugateᵀ.map (Int.castRingHom ℝ)) * Sinv = W.map (Int.castRingHom ℝ)) :
    ∃ A : Mat3Q, A.det ≠ 0 ∧
      ∀ Z : Mat3Z, inGammaZ Z →
        ∃ W : Mat3Z, inGammaZ W ∧
          A * (Z.adjugateᵀ.map (Int.cast : ℤ → ℚ)) = (W.map (Int.cast : ℤ → ℚ)) * A := by
  -- Every product Smat a j * Sinv i b (for i ≠ j) is rational
  have hprod_rat : ∀ (i j a b : Fin 3), i ≠ j → ∃ q : ℚ, (q : ℝ) = Smat a j * Sinv i b := by
    intro i j a b hij
    rcases hconj (elemMatZ i j 21) (helem21 i j hij) with ⟨W, _, hW⟩
    have hadj : (elemMatZ i j 21).adjugateᵀ = elemMatZ j i (-21) := by
      have hZ := helem21 i j hij
      have hmul2 : (elemMatZ i j 21)ᵀ * (elemMatZ i j 21).adjugateᵀ = 1 := by
        have h1 := Matrix.adjugate_mul (elemMatZ i j 21)
        rw [hZ.1, one_smul] at h1
        simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h1
      have hleft : elemMatZ j i (-21) * (elemMatZ i j 21)ᵀ = 1 := by
        ext x y
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        all_goals
          first | exact absurd rfl hij
                | (fin_cases x <;> fin_cases y <;>
                    (simp [elemMatZ, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three]))
      calc (elemMatZ i j 21).adjugateᵀ
          = (elemMatZ j i (-21) * (elemMatZ i j 21)ᵀ) * (elemMatZ i j 21).adjugateᵀ := by
            rw [hleft, one_mul]
        _ = elemMatZ j i (-21) * ((elemMatZ i j 21)ᵀ * (elemMatZ i j 21).adjugateᵀ) :=
            Matrix.mul_assoc _ _ _
        _ = elemMatZ j i (-21) := by rw [hmul2, mul_one]
    rw [hadj] at hW
    have hmap : (elemMatZ j i (-21)).map (Int.castRingHom ℝ) =
        1 - (21 : ℝ) • Matrix.single j i (1 : ℝ) := by
      ext x y
      by_cases h : j = x ∧ i = y <;>
        simp [elemMatZ, Matrix.single, Matrix.one_apply, sub_eq_add_neg, h]
    rw [hmap, mul_sub, sub_mul, mul_one, hS_mul, Matrix.mul_smul, Matrix.smul_mul] at hW
    have hsingle : (Smat * Matrix.single j i (1 : ℝ) * Sinv) a b = Smat a j * Sinv i b := by
      simp only [Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk.symm])
        (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    have hentry := congrFun (congrFun hW a) b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsingle, Matrix.map_apply,
      Int.coe_castRingHom] at hentry
    refine ⟨(((1 : Mat3Z) a b - W a b : ℤ) : ℚ) / 21, ?_⟩
    push_cast
    by_cases hab : a = b
    · subst hab; simp only [Matrix.one_apply_eq] at hentry ⊢; push_cast; linarith
    · simp only [Matrix.one_apply_ne hab] at hentry ⊢; push_cast; linarith
  -- Nonzero row of Sinv and nonzero column of Smat
  have hSinv_row : ∀ i : Fin 3, ∃ b : Fin 3, Sinv i b ≠ 0 := by
    intro i; by_contra hall; push Not at hall
    have h1 := congrFun (congrFun hS_mul' i) i
    simp [Matrix.mul_apply, hall] at h1
  have hSmat_col : ∀ j : Fin 3, ∃ a : Fin 3, Smat a j ≠ 0 := by
    intro j; by_contra hall; push Not at hall
    have h1 := congrFun (congrFun hS_mul' j) j
    simp [Matrix.mul_apply, hall] at h1
  rcases hSinv_row 0 with ⟨b0, hb0⟩
  rcases hSinv_row 1 with ⟨b1, hb1⟩
  rcases hSmat_col 2 with ⟨a2, ha2⟩
  let r : ℝ := Sinv 0 b0
  have hr : r ≠ 0 := hb0
  let s : ℝ := Sinv 1 b1
  have hs : s ≠ 0 := hb1
  -- Show ∀ a j, ∃ q : ℚ, (q : ℝ) = r * Smat a j
  have hrat_all : ∀ a j : Fin 3, ∃ q : ℚ, (q : ℝ) = r * Smat a j := by
    intro a j
    by_cases hj0 : j = 0
    · subst hj0
      rcases hprod_rat 0 2 a2 b0 (by decide) with ⟨q0, hq0⟩
      rcases hprod_rat 1 2 a2 b1 (by decide) with ⟨q1, hq1⟩
      rcases hprod_rat 1 0 a b1 (by decide) with ⟨q2, hq2⟩
      have hq1_ne : (q1 : ℝ) ≠ 0 := by rw [hq1]; exact mul_ne_zero ha2 hs
      refine ⟨q2 * q0 / q1, ?_⟩
      push_cast
      rw [hq0, hq1, hq2]
      have hden : Smat a2 2 * s ≠ 0 := mul_ne_zero ha2 hs
      field_simp [hden]
      ring
    · rcases hprod_rat 0 j a b0 (Ne.symm hj0) with ⟨q, hq⟩
      exact ⟨q, by rw [hq, mul_comm]⟩
  choose Afn hAfn using hrat_all
  let A : Mat3Q := Matrix.of Afn
  have hA_map : A.map (Rat.castHom ℝ) = r • Smat := by
    ext a j
    simp only [A, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Rat.coe_castHom]
    exact hAfn a j
  have hAdet : A.det ≠ 0 := by
    intro h0
    have h1 : (A.map (Rat.castHom ℝ)).det = 0 := by
      have hm := (RingHom.map_det (Rat.castHom ℝ) A).symm
      simp only [RingHom.mapMatrix_apply, h0, map_zero] at hm
      exact hm
    rw [hA_map, Matrix.det_smul, Fintype.card_fin, hSdet, mul_one] at h1
    exact pow_ne_zero 3 hr h1
  refine ⟨A, hAdet, fun Z hZ => ?_⟩
  rcases hconj Z hZ with ⟨W, hW, hWeq⟩
  refine ⟨W, hW, ?_⟩
  have hR : (A * (Z.adjugateᵀ.map (Int.cast : ℤ → ℚ))).map (Rat.castHom ℝ) =
      ((W.map (Int.cast : ℤ → ℚ)) * A).map (Rat.castHom ℝ) := by
    rw [Matrix.map_mul, Matrix.map_mul, hA_map]
    have hZmap : (Z.adjugateᵀ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) =
        Z.adjugateᵀ.map (Int.castRingHom ℝ) := by
      ext i j; simp
    have hWmap : (W.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) =
        W.map (Int.castRingHom ℝ) := by
      ext i j; simp
    rw [hZmap, hWmap, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc Smat * Z.adjugateᵀ.map (Int.castRingHom ℝ)
        = (Smat * Z.adjugateᵀ.map (Int.castRingHom ℝ) * Sinv) * Smat := by
          rw [Matrix.mul_assoc, hS_mul', mul_one]
      _ = W.map (Int.castRingHom ℝ) * Smat := by rw [hWeq]
  ext i j
  have hij := congrFun (congrFun hR i) j
  simp only [Matrix.map_apply, Rat.coe_castHom] at hij
  exact Rat.cast_injective hij


end MO258916Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258916.main) := by
  intro hmain
  have hsymm := hmain 3 MO258916Proof.SL3 MO258916Proof.SO3 MO258916Proof.Gamma
    MO258916Proof.sl3 MO258916Proof.sl3_lie MO258916Proof.cartanTheta
    MO258916Proof.isClosed_SL3 MO258916Proof.isConnected_SL3
    MO258916Proof.sl3_eq_lieAlgSet_SL3 MO258916Proof.isCartanInvolution_sl3
    MO258916Proof.hasRealRankGeTwo_sl3 MO258916Proof.isMaximalCompact_SO3
    MO258916Proof.isTorsionFreeIrreducibleLattice_Gamma
  rcases hsymm with ⟨x, f, _, _, hrev⟩
  rcases MO258916Proof.rigidity_of_geodesic_symm x f hrev with
    ⟨Smat, Sinv, hSdet, hS1, hS2, hconjR⟩
  have helem21 : ∀ i j : Fin 3, i ≠ j →
      MO258916Proof.inGammaZ (MO258916Proof.elemMatZ i j 21) :=
    fun i j hij => MO258916Proof.elemMatZ_inGammaZ hij (by decide) (fun _ => by decide)
  rcases MO258916Proof.exists_rational_conj_of_real_conj
    Smat Sinv hSdet hS1 hS2 helem21 hconjR with ⟨A, hAdet, hconjQ⟩
  exact MO258916Proof.no_rational_conj A hAdet hconjQ
