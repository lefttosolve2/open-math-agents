import OMAStatements.S_mo_509933

namespace OMA_mo_509933_Proof

open OMA.S_mo_509933
open scoped TensorProduct

noncomputable section

abbrev G₂ : Type := Multiplicative (ZMod 2)
abbrev A₂ : Type := MvPolynomial (Fin 2) ℂ

instance instSmoothA₂ : Algebra.Smooth ℂ A₂ where
  formallySmooth := inferInstance
  finitePresentation := inferInstance

private def negAut : A₂ ≃ₐ[ℂ] A₂ :=
  let f : A₂ →ₐ[ℂ] A₂ := MvPolynomial.aeval fun i => -MvPolynomial.X i
  AlgEquiv.ofAlgHom f f
    (MvPolynomial.algHom_ext fun i => by simp [f])
    (MvPolynomial.algHom_ext fun i => by simp [f])

private lemma negAut_apply (p : A₂) :
    negAut p = MvPolynomial.aeval (fun i => -MvPolynomial.X i) p := rfl

private lemma negAut_invol (p : A₂) : negAut (negAut p) = p :=
  negAut.symm_apply_apply p

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def smulG₂ (g : G₂) (p : A₂) : A₂ :=
  if Multiplicative.toAdd g = 0 then p else negAut p

instance instMulSemiringActionG₂ : MulSemiringAction G₂ A₂ where
  smul := smulG₂
  one_smul p := by change smulG₂ 1 p = p; simp [smulG₂]
  mul_smul g₁ g₂ p := by
    change smulG₂ (g₁ * g₂) p = smulG₂ g₁ (smulG₂ g₂ p)
    simp only [smulG₂, toAdd_mul]
    rcases zmod2_cases (Multiplicative.toAdd g₁) with h1 | h1 <;>
      rcases zmod2_cases (Multiplicative.toAdd g₂) with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [h1, h2, h11, ↓reduceIte, one_ne_zero]
      exact (negAut_invol p).symm
  smul_zero g := by change smulG₂ g 0 = 0; simp only [smulG₂]; split_ifs <;> simp
  smul_add g p q := by
    change smulG₂ g (p + q) = smulG₂ g p + smulG₂ g q
    simp only [smulG₂]; split_ifs <;> simp [map_add]
  smul_one g := by change smulG₂ g 1 = 1; simp only [smulG₂]; split_ifs <;> simp
  smul_mul g p q := by
    change smulG₂ g (p * q) = smulG₂ g p * smulG₂ g q
    simp only [smulG₂]; split_ifs <;> simp [map_mul]

instance instSMulCommClassG₂ : SMulCommClass G₂ ℂ A₂ where
  smul_comm g c p := by
    change smulG₂ g (c • p) = c • smulG₂ g p
    dsimp [smulG₂]
    split_ifs <;> simp [map_smul]

abbrev B₂ : Type := invariantSubalgebra G₂ A₂

private lemma invariantForms_subsingleton : Subsingleton (invariantForms G₂ A₂ 3) := by
  have hEmpty : IsEmpty (Set.powersetCard (Fin 2) 3) :=
    ⟨fun ⟨s, hs⟩ => by
      have hs3 : s.card = 3 := hs
      have hcard : s.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ s
      simp at hcard
      omega⟩
  have b : Module.Basis (Set.powersetCard (Fin 2) 3) A₂ (⋀[A₂]^3 Ω[A₂⁄ℂ]) :=
    Module.Basis.exteriorPower 3 (KaehlerDifferential.mvPolynomialBasis ℂ (Fin 2))
  have _ : Subsingleton (⋀[A₂]^3 Ω[A₂⁄ℂ]) := ⟨fun x y => by
    apply b.repr.injective
    ext s
    exact (hEmpty.false s).elim⟩
  have _ : Subsingleton (RestrictScalars ℂ A₂ (⋀[A₂]^3 Ω[A₂⁄ℂ])) :=
    ⟨fun x y => (RestrictScalars.addEquiv ℂ A₂ _).injective (Subsingleton.elim _ _)⟩
  exact ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩

private def ε : B₂ →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval (0 : Fin 2 → ℂ)).comp (invariantSubalgebra G₂ A₂).val

private lemma ε_apply (a : B₂) : ε a = MvPolynomial.coeff 0 a.1 := by
  rw [ε, AlgHom.comp_apply, Subalgebra.val_apply]
  induction a.1 using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq]
  | mul_X p j _ =>
    rw [map_mul, MvPolynomial.aeval_X, Pi.zero_apply, mul_zero,
      MvPolynomial.coeff_mul_X', if_neg (by simp)]

private lemma coeff_negAut_zero (p : A₂) :
    MvPolynomial.coeff 0 (negAut p) = MvPolynomial.coeff 0 p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [negAut]
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | mul_X p j _ =>
    have hx : negAut (MvPolynomial.X j) = -MvPolynomial.X j := by simp [negAut]
    rw [map_mul, hx, mul_neg, MvPolynomial.coeff_neg,
      MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
    simp

private lemma coeff_negAut_single (i : Fin 2) (p : A₂) :
    MvPolynomial.coeff (Finsupp.single i 1) (negAut p) =
      -MvPolynomial.coeff (Finsupp.single i 1) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 := by simp [eq_comm]
    simp [negAut_apply, MvPolynomial.coeff_C, h0]
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq]
    ring
  | mul_X p j _ =>
    have hx : negAut (MvPolynomial.X j) = -MvPolynomial.X j := by simp [negAut]
    rw [map_mul, hx, mul_neg, MvPolynomial.coeff_neg]
    by_cases hji : j = i
    · subst hji
      rw [← zero_add (Finsupp.single j 1), MvPolynomial.coeff_mul_X, MvPolynomial.coeff_mul_X,
        coeff_negAut_zero]
    · have hnot : j ∉ (Finsupp.single i 1).support := by
        rw [Finsupp.mem_support_iff]
        simp [Ne.symm hji]
      rw [MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X', if_neg hnot, if_neg hnot, neg_zero]

private lemma coeff_deg1_zero (a : B₂) (i : Fin 2) :
    MvPolynomial.coeff (Finsupp.single i 1) a.1 = 0 := by
  have hinv := a.2 (Multiplicative.ofAdd (1 : ZMod 2))
  have hneg : negAut a.1 = a.1 := by
    change smulG₂ (Multiplicative.ofAdd (1 : ZMod 2)) a.1 = a.1 at hinv
    dsimp [smulG₂] at hinv
    simpa [negAut_apply] using hinv
  have h1 : MvPolynomial.coeff (Finsupp.single i 1) (negAut a.1) =
      MvPolynomial.coeff (Finsupp.single i 1) a.1 := congrArg _ hneg
  rw [coeff_negAut_single] at h1
  have h2 : MvPolynomial.coeff (Finsupp.single i 1) a.1 +
      MvPolynomial.coeff (Finsupp.single i 1) a.1 = 0 := by
    calc MvPolynomial.coeff (Finsupp.single i 1) a.1 + MvPolynomial.coeff (Finsupp.single i 1) a.1
        = -MvPolynomial.coeff (Finsupp.single i 1) a.1 +
            MvPolynomial.coeff (Finsupp.single i 1) a.1 := by nth_rw 1 [← h1]
      _ = 0 := neg_add_cancel _
  rw [← two_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private def m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2
private def m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private def m₂ : Fin 2 →₀ ℕ := Finsupp.single 1 2

private lemma m₀_sum : m₀ 0 + m₀ 1 = 2 := by simp [m₀]
private lemma m₁_sum : m₁ 0 + m₁ 1 = 2 := by simp [m₁]
private lemma m₂_sum : m₂ 0 + m₂ 1 = 2 := by simp [m₂]

private lemma coeff_deg2_mul (a b : B₂) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2) :
    MvPolynomial.coeff m (a.1 * b.1) =
      MvPolynomial.coeff 0 a.1 * MvPolynomial.coeff m b.1 +
        MvPolynomial.coeff m a.1 * MvPolynomial.coeff 0 b.1 := by
  rw [MvPolynomial.coeff_mul]
  have hmne : m ≠ 0 := by intro h; rw [h] at hm; simp at hm
  let s : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) := {(0, m), (m, 0)}
  have hs_sub : s ⊆ Finset.HasAntidiagonal.antidiagonal m := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Finset.HasAntidiagonal.mem_antidiagonal]
  have hzero : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal m, x ∉ s →
      MvPolynomial.coeff x.1 a.1 * MvPolynomial.coeff x.2 b.1 = 0 := by
    intro x hx hxn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h0le : x.1 0 ≤ m 0 := by rw [← hx]; exact Nat.le_add_right _ _
    have h1le : x.1 1 ≤ m 1 := by rw [← hx]; exact Nat.le_add_right _ _
    have hsum : x.1 0 + x.1 1 ≤ 2 := by omega
    by_cases hs0 : x.1 0 + x.1 1 = 0
    · have hx1 : x.1 = 0 := by
        ext i; fin_cases i
        · change x.1 0 = 0; omega
        · change x.1 1 = 0; omega
      have hx2 : x.2 = m := by rw [hx1, zero_add] at hx; exact hx
      exact absurd (by simp [s, Prod.ext_iff, hx1, hx2]) hxn
    · by_cases hs2 : x.1 0 + x.1 1 = 2
      · have hx1 : x.1 = m := by
          ext i; fin_cases i
          · change x.1 0 = m 0; omega
          · change x.1 1 = m 1; omega
        have hx2 : x.2 = 0 := by
          rw [hx1] at hx
          exact add_left_cancel (hx.trans (add_zero m).symm)
        exact absurd (by simp [s, Prod.ext_iff, hx1, hx2]) hxn
      · have hs1 : x.1 0 + x.1 1 = 1 := by omega
        by_cases ha0 : x.1 0 = 1
        · have hx1 : x.1 = Finsupp.single 0 1 := by
            ext i; fin_cases i
            · change x.1 0 = _; simp [ha0]
            · change x.1 1 = _; simp; omega
          rw [hx1, coeff_deg1_zero a 0, zero_mul]
        · have hx1 : x.1 = Finsupp.single 1 1 := by
            ext i; fin_cases i
            · change x.1 0 = _; simp; omega
            · change x.1 1 = _; simp; omega
          rw [hx1, coeff_deg1_zero a 1, zero_mul]
  rw [← Finset.sum_subset hs_sub hzero]
  have hpair : (0, m) ≠ (m, 0) := fun h => hmne (congrArg Prod.fst h).symm
  rw [Finset.sum_pair hpair]

private def Q : B₂ →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun a := ![MvPolynomial.coeff m₀ a.1, MvPolynomial.coeff m₁ a.1, MvPolynomial.coeff m₂ a.1]
  map_add' a b := by
    ext i; fin_cases i <;> simp [Subalgebra.coe_add, MvPolynomial.coeff_add]
  map_smul' c a := by
    ext i; fin_cases i <;> simp [MvPolynomial.coeff_smul]

private lemma Q_mul (a b : B₂) : Q (a * b) = ε a • Q b + ε b • Q a := by
  ext i
  rw [ε_apply, ε_apply]
  fin_cases i
  · change MvPolynomial.coeff m₀ (a.1 * b.1) = _
    rw [coeff_deg2_mul a b m₀ m₀_sum]
    simp [Q, smul_eq_mul]; ring
  · change MvPolynomial.coeff m₁ (a.1 * b.1) = _
    rw [coeff_deg2_mul a b m₁ m₁_sum]
    simp [Q, smul_eq_mul]; ring
  · change MvPolynomial.coeff m₂ (a.1 * b.1) = _
    rw [coeff_deg2_mul a b m₂ m₂_sum]
    simp [Q, smul_eq_mul]; ring

private def det3 (M : Fin 3 → Fin 3 → ℂ) : ℂ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private def φ_multi : MultilinearMap ℂ (fun _ : Fin 4 => B₂) ℂ where
  toFun v := ε (v 0) * det3 (fun i => Q (v i.succ))
  map_update_add' := by
    intro _ v k y₁ y₂
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    dsimp only [det3]
    rw [hs0, hs1, hs2]
    match k with
    | 0 =>
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by omega : (3 : Fin 4) ≠ 0), map_add]
      ring
    | 1 =>
      simp only [Function.update_of_ne (by omega : (0 : Fin 4) ≠ 1),
        Function.update_self,
        Function.update_of_ne (by omega : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by omega : (3 : Fin 4) ≠ 1),
        Q.map_add, Pi.add_apply]
      ring
    | 2 =>
      simp only [Function.update_of_ne (by omega : (0 : Fin 4) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 4) ≠ 2),
        Function.update_self,
        Function.update_of_ne (by omega : (3 : Fin 4) ≠ 2),
        Q.map_add, Pi.add_apply]
      ring
    | 3 =>
      simp only [Function.update_of_ne (by omega : (0 : Fin 4) ≠ 3),
        Function.update_of_ne (by omega : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by omega : (2 : Fin 4) ≠ 3),
        Function.update_self,
        Q.map_add, Pi.add_apply]
      ring
  map_update_smul' := by
    intro _ v k r y
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    dsimp only [det3]
    rw [hs0, hs1, hs2]
    match k with
    | 0 =>
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by omega : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by omega : (3 : Fin 4) ≠ 0),
        map_smul, smul_eq_mul]
      ring
    | 1 =>
      simp only [Function.update_of_ne (by omega : (0 : Fin 4) ≠ 1),
        Function.update_self,
        Function.update_of_ne (by omega : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by omega : (3 : Fin 4) ≠ 1),
        Q.map_smul, Pi.smul_apply, smul_eq_mul]
      ring
    | 2 =>
      simp only [Function.update_of_ne (by omega : (0 : Fin 4) ≠ 2),
        Function.update_of_ne (by omega : (1 : Fin 4) ≠ 2),
        Function.update_self,
        Function.update_of_ne (by omega : (3 : Fin 4) ≠ 2),
        Q.map_smul, Pi.smul_apply, smul_eq_mul]
      ring
    | 3 =>
      simp only [Function.update_of_ne (by omega : (0 : Fin 4) ≠ 3),
        Function.update_of_ne (by omega : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by omega : (2 : Fin 4) ≠ 3),
        Function.update_self,
        Q.map_smul, Pi.smul_apply, smul_eq_mul]
      ring

private lemma φ_multi_apply (v : Fin (3 + 1) → B₂) :
    φ_multi v = ε (v 0) * det3 (fun i => Q (v i.succ)) := rfl

private def φ : hochschildChain B₂ 3 →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift φ_multi

private lemma hφ_b4 : φ.comp (hochschildBoundary B₂ 3) = 0 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  dsimp only [hochschildBoundary]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, PiTensorProduct.lift.tprod]
  rw [Fin.sum_univ_four]
  dsimp only [hochschildFace, hochschildLastFace]
  simp only [MultilinearMap.coe_mk]
  have hf0 : PiTensorProduct.tprod ℂ (fun j : Fin (3 + 1) =>
      if j.val < (0 : Fin (3 + 1)).val then v j.castSucc
      else if j.val = (0 : Fin (3 + 1)).val then v j.castSucc * v j.succ
      else v j.succ) =
      PiTensorProduct.tprod ℂ ![v 0 * v 1, v 2, v 3, v 4] := by
    congr 1; funext j; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have hf1 : PiTensorProduct.tprod ℂ (fun j : Fin (3 + 1) =>
      if j.val < (1 : Fin (3 + 1)).val then v j.castSucc
      else if j.val = (1 : Fin (3 + 1)).val then v j.castSucc * v j.succ
      else v j.succ) =
      PiTensorProduct.tprod ℂ ![v 0, v 1 * v 2, v 3, v 4] := by
    congr 1; funext j; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have hf2 : PiTensorProduct.tprod ℂ (fun j : Fin (3 + 1) =>
      if j.val < (2 : Fin (3 + 1)).val then v j.castSucc
      else if j.val = (2 : Fin (3 + 1)).val then v j.castSucc * v j.succ
      else v j.succ) =
      PiTensorProduct.tprod ℂ ![v 0, v 1, v 2 * v 3, v 4] := by
    congr 1; funext j; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have hf3 : PiTensorProduct.tprod ℂ (fun j : Fin (3 + 1) =>
      if j.val < (3 : Fin (3 + 1)).val then v j.castSucc
      else if j.val = (3 : Fin (3 + 1)).val then v j.castSucc * v j.succ
      else v j.succ) =
      PiTensorProduct.tprod ℂ ![v 0, v 1, v 2, v 3 * v 4] := by
    congr 1; funext j; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have hf4 : PiTensorProduct.tprod ℂ (fun j : Fin (3 + 1) =>
      if j.val = 0 then v (Fin.last (3 + 1)) * v 0 else v j.castSucc) =
      PiTensorProduct.tprod ℂ ![v 4 * v 0, v 1, v 2, v 3] := by
    congr 1; funext j; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  rw [hf0, hf1, hf2, hf3, hf4]
  simp only [map_add, map_smul, φ, PiTensorProduct.lift.tprod]
  rw [φ_multi_apply, φ_multi_apply, φ_multi_apply, φ_multi_apply, φ_multi_apply]
  dsimp only [det3]
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  have hv0 : ((0 : Fin (3 + 1)) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin (3 + 1)) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin (3 + 1)) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin (3 + 1)) : ℕ) = 3 := rfl
  simp only [hs0, hs1, hs2, hv0, hv1, hv2, hv3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,
    pow_zero, pow_one,
    show (-1 : ℂ) ^ 2 = 1 by norm_num,
    show (-1 : ℂ) ^ 3 = -1 by norm_num,
    show (-1 : ℂ) ^ (3 + 1) = 1 by norm_num,
    smul_eq_mul]
  rw [map_mul ε, map_mul ε, Q_mul, Q_mul, Q_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def u_el : B₂ :=
  ⟨MvPolynomial.X 0 ^ 2, fun g => by
    change smulG₂ g _ = _
    dsimp [smulG₂]; split_ifs <;> simp [negAut_apply]⟩

private def v_el : B₂ :=
  ⟨MvPolynomial.X 0 * MvPolynomial.X 1, fun g => by
    change smulG₂ g _ = _
    dsimp [smulG₂]; split_ifs <;> simp [negAut_apply]⟩

private def w_el : B₂ :=
  ⟨MvPolynomial.X 1 ^ 2, fun g => by
    change smulG₂ g _ = _
    dsimp [smulG₂]; split_ifs <;> simp [negAut_apply]⟩

private def basis3 : Fin 3 → B₂ := ![u_el, v_el, w_el]

private def cycle_z : hochschildChain B₂ 3 :=
  ∑ σ : Equiv.Perm (Fin 3),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![1, basis3 (σ 0), basis3 (σ 1), basis3 (σ 2)]

private lemma abstract_hterm {B : Type} [CommRing B] [Algebra ℂ B] (b : Fin 3 → B)
    (σ : Equiv.Perm (Fin 3)) :
    hochschildBoundary B 2
      (((Equiv.Perm.sign σ : ℤ) : ℂ) •
        PiTensorProduct.tprod ℂ ![1, b (σ 0), b (σ 1), b (σ 2)]) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![b (σ 0), b (σ 1), b (σ 2)] -
    ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![1, b (σ 0) * b (σ 1), b (σ 2)] +
    ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![1, b (σ 0), b (σ 1) * b (σ 2)] -
    ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![b (σ 2), b (σ 0), b (σ 1)] := by
  rw [LinearMap.map_smul]
  dsimp only [hochschildBoundary]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, PiTensorProduct.lift.tprod]
  rw [Fin.sum_univ_three]
  dsimp only [hochschildFace, hochschildLastFace]
  simp only [MultilinearMap.coe_mk]
  have h0 : PiTensorProduct.tprod ℂ (fun j : Fin 3 =>
      if j.val < 0 then ![1, b (σ 0), b (σ 1), b (σ 2)] j.castSucc
      else if j.val = 0 then ![1, b (σ 0), b (σ 1), b (σ 2)] j.castSucc *
          ![1, b (σ 0), b (σ 1), b (σ 2)] j.succ
      else ![1, b (σ 0), b (σ 1), b (σ 2)] j.succ) =
      PiTensorProduct.tprod ℂ ![b (σ 0), b (σ 1), b (σ 2)] := by
    congr 1; funext j; match j with
    | 0 => simp [one_mul]
    | 1 => rfl
    | 2 => rfl
  have h1 : PiTensorProduct.tprod ℂ (fun j : Fin 3 =>
      if j.val < 1 then ![1, b (σ 0), b (σ 1), b (σ 2)] j.castSucc
      else if j.val = 1 then ![1, b (σ 0), b (σ 1), b (σ 2)] j.castSucc *
          ![1, b (σ 0), b (σ 1), b (σ 2)] j.succ
      else ![1, b (σ 0), b (σ 1), b (σ 2)] j.succ) =
      PiTensorProduct.tprod ℂ ![1, b (σ 0) * b (σ 1), b (σ 2)] := by
    congr 1; funext j; match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  have h2 : PiTensorProduct.tprod ℂ (fun j : Fin 3 =>
      if j.val < 2 then ![1, b (σ 0), b (σ 1), b (σ 2)] j.castSucc
      else if j.val = 2 then ![1, b (σ 0), b (σ 1), b (σ 2)] j.castSucc *
          ![1, b (σ 0), b (σ 1), b (σ 2)] j.succ
      else ![1, b (σ 0), b (σ 1), b (σ 2)] j.succ) =
      PiTensorProduct.tprod ℂ ![1, b (σ 0), b (σ 1) * b (σ 2)] := by
    congr 1; funext j; match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  have h3 : PiTensorProduct.tprod ℂ (fun j : Fin 3 =>
      if j.val = 0 then ![1, b (σ 0), b (σ 1), b (σ 2)] (Fin.last (2 + 1)) *
          ![1, b (σ 0), b (σ 1), b (σ 2)] 0
      else ![1, b (σ 0), b (σ 1), b (σ 2)] j.castSucc) =
      PiTensorProduct.tprod ℂ ![b (σ 2), b (σ 0), b (σ 1)] := by
    congr 1; funext j; match j with
    | 0 => simp [mul_one]
    | 1 => rfl
    | 2 => rfl
  have hv0 : ((0 : Fin (2 + 1)) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin (2 + 1)) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin (2 + 1)) : ℕ) = 2 := rfl
  simp only [hv0, hv1, hv2]
  rw [h0, h1, h2, h3]
  simp only [pow_zero, pow_one,
    show (-1 : ℂ) ^ 2 = 1 by norm_num,
    show (-1 : ℂ) ^ (2 + 1) = -1 by norm_num,
    one_smul, neg_smul, smul_add, smul_neg, sub_eq_add_neg, add_assoc]

private lemma abstract_S0_eq_S3 {B : Type} [CommRing B] [Algebra ℂ B] (b : Fin 3 → B) :
    (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![b (σ 0), b (σ 1), b (σ 2)]) =
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![b (σ 2), b (σ 0), b (σ 1)] := by
  let cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  have hne01 : (0 : Fin 3) ≠ 1 := by intro h; cases h
  have hne02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
  have hne12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
  have hcyc_sign : Equiv.Perm.sign cyc = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne02, Equiv.Perm.sign_swap hne12]
    rfl
  have h0 : cyc 0 = 2 := by
    simp only [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne01, hne02, ↓reduceIte]
  have h1 : cyc 1 = 0 := by
    simp only [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne02.symm, ↓reduceIte]
  have h2 : cyc 2 = 1 := by
    simp only [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne12, hne01.symm, hne12.symm,
      ↓reduceIte]
  rw [← Equiv.sum_comp (Equiv.mulRight cyc)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change ((Equiv.Perm.sign (σ * cyc) : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![b ((σ * cyc) 0), b ((σ * cyc) 1), b ((σ * cyc) 2)] = _
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.sign_mul, hcyc_sign, mul_one, h0, h1, h2]

private lemma abstract_S1_zero {B : Type} [CommRing B] [Algebra ℂ B] (b : Fin 3 → B) :
    (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![1, b (σ 0) * b (σ 1), b (σ 2)]) = 0 := by
  let S₁ := ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![1, b (σ 0) * b (σ 1), b (σ 2)]
  change S₁ = 0
  have hS1 : S₁ = -S₁ := by
    let tau : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hne01 : (0 : Fin 3) ≠ 1 := by intro h; cases h
    have hne02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
    have hne12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
    have htau_sign : Equiv.Perm.sign tau = -1 := Equiv.Perm.sign_swap hne01
    have ht0 : tau 0 = 1 := Equiv.swap_apply_left 0 1
    have ht1 : tau 1 = 0 := Equiv.swap_apply_right 0 1
    have ht2 : tau 2 = 2 := Equiv.swap_apply_of_ne_of_ne hne02.symm hne12.symm
    dsimp [S₁]
    nth_rw 1 [← Equiv.sum_comp (Equiv.mulRight tau)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ((Equiv.Perm.sign (σ * tau) : ℤ) : ℂ) •
        PiTensorProduct.tprod ℂ ![1, b ((σ * tau) 0) * b ((σ * tau) 1), b ((σ * tau) 2)] = _
    have hv : ![1, b ((σ * tau) 0) * b ((σ * tau) 1), b ((σ * tau) 2)] =
        ![1, b (σ 0) * b (σ 1), b (σ 2)] := by
      have hs (a : Fin 3) : (σ * tau) a = σ (tau a) := rfl
      funext j
      match j with
      | 0 => rfl
      | 1 =>
        change b ((σ * tau) 0) * b ((σ * tau) 1) = b (σ 0) * b (σ 1)
        rw [hs, hs, ht0, ht1, mul_comm]
      | 2 =>
        change b ((σ * tau) 2) = b (σ 2)
        rw [hs, ht2]
    rw [hv, Equiv.Perm.sign_mul, htau_sign, mul_neg_one, Units.val_neg, Int.cast_neg]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul, neg_add_cancel, zero_smul]
  have h2 : (2 : ℂ) • S₁ = 0 := by rw [two_smul]; nth_rw 1 [hS1]; exact neg_add_cancel _
  calc S₁ = ((2 : ℂ)⁻¹ * 2) • S₁ := by norm_num
    _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • S₁) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

private lemma abstract_S2_zero {B : Type} [CommRing B] [Algebra ℂ B] (b : Fin 3 → B) :
    (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![1, b (σ 0), b (σ 1) * b (σ 2)]) = 0 := by
  let S₂ := ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      PiTensorProduct.tprod ℂ ![1, b (σ 0), b (σ 1) * b (σ 2)]
  change S₂ = 0
  have hS2 : S₂ = -S₂ := by
    let tau : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hne01 : (0 : Fin 3) ≠ 1 := by intro h; cases h
    have hne02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
    have hne12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
    have htau_sign : Equiv.Perm.sign tau = -1 := Equiv.Perm.sign_swap hne12
    have ht0 : tau 0 = 0 := Equiv.swap_apply_of_ne_of_ne hne01 hne02
    have ht1 : tau 1 = 2 := Equiv.swap_apply_left 1 2
    have ht2 : tau 2 = 1 := Equiv.swap_apply_right 1 2
    dsimp [S₂]
    nth_rw 1 [← Equiv.sum_comp (Equiv.mulRight tau)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ((Equiv.Perm.sign (σ * tau) : ℤ) : ℂ) •
        PiTensorProduct.tprod ℂ ![1, b ((σ * tau) 0), b ((σ * tau) 1) * b ((σ * tau) 2)] = _
    have hv : ![1, b ((σ * tau) 0), b ((σ * tau) 1) * b ((σ * tau) 2)] =
        ![1, b (σ 0), b (σ 1) * b (σ 2)] := by
      have hs (a : Fin 3) : (σ * tau) a = σ (tau a) := rfl
      funext j
      match j with
      | 0 => rfl
      | 1 =>
        change b ((σ * tau) 0) = b (σ 0)
        rw [hs, ht0]
      | 2 =>
        change b ((σ * tau) 1) * b ((σ * tau) 2) = b (σ 1) * b (σ 2)
        rw [hs, hs, ht1, ht2, mul_comm]
    rw [hv, Equiv.Perm.sign_mul, htau_sign, mul_neg_one, Units.val_neg, Int.cast_neg]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul, neg_add_cancel, zero_smul]
  have h2 : (2 : ℂ) • S₂ = 0 := by rw [two_smul]; nth_rw 1 [hS2]; exact neg_add_cancel _
  calc S₂ = ((2 : ℂ)⁻¹ * 2) • S₂ := by norm_num
    _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • S₂) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

private lemma cycle_z_mem_ker : cycle_z ∈ LinearMap.ker (hochschildBoundary B₂ 2) := by
  rw [LinearMap.mem_ker]
  dsimp [cycle_z]
  rw [map_sum]
  simp_rw [abstract_hterm basis3]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [abstract_S0_eq_S3 basis3, abstract_S1_zero basis3, abstract_S2_zero basis3]
  simp only [sub_zero, add_zero, sub_self]

private lemma coeff_X_mul_X (a b : Fin 2) (m : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff m ((MvPolynomial.X a : A₂) * MvPolynomial.X b) =
      if Finsupp.single a 1 + Finsupp.single b 1 = m then (1 : ℂ) else 0 := by
  change MvPolynomial.coeff m
    (MvPolynomial.monomial (Finsupp.single a 1) (1 : ℂ) *
     MvPolynomial.monomial (Finsupp.single b 1) (1 : ℂ)) = _
  rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]

private lemma Q_u : Q u_el = ![1, 0, 0] := by
  ext i; fin_cases i
  · change MvPolynomial.coeff m₀ (MvPolynomial.X 0 ^ 2 : A₂) = 1
    rw [sq, coeff_X_mul_X, if_pos (by ext j; fin_cases j <;> simp [m₀])]
  · change MvPolynomial.coeff m₁ (MvPolynomial.X 0 ^ 2 : A₂) = 0
    rw [sq, coeff_X_mul_X, if_neg (by intro h; have := congrArg (fun f => f 0) h; simp [m₁] at this)]
  · change MvPolynomial.coeff m₂ (MvPolynomial.X 0 ^ 2 : A₂) = 0
    rw [sq, coeff_X_mul_X, if_neg (by intro h; have := congrArg (fun f => f 0) h; simp [m₂] at this)]

private lemma Q_v : Q v_el = ![0, 1, 0] := by
  ext i; fin_cases i
  · change MvPolynomial.coeff m₀ (MvPolynomial.X 0 * MvPolynomial.X 1 : A₂) = 0
    rw [coeff_X_mul_X, if_neg (by intro h; have := congrArg (fun f => f 0) h; simp [m₀] at this)]
  · change MvPolynomial.coeff m₁ (MvPolynomial.X 0 * MvPolynomial.X 1 : A₂) = 1
    rw [coeff_X_mul_X, if_pos (by rfl : Finsupp.single 0 1 + Finsupp.single 1 1 = m₁)]
  · change MvPolynomial.coeff m₂ (MvPolynomial.X 0 * MvPolynomial.X 1 : A₂) = 0
    rw [coeff_X_mul_X, if_neg (by intro h; have := congrArg (fun f => f 0) h; simp [m₂] at this)]

private lemma Q_w : Q w_el = ![0, 0, 1] := by
  ext i; fin_cases i
  · change MvPolynomial.coeff m₀ (MvPolynomial.X 1 ^ 2 : A₂) = 0
    rw [sq, coeff_X_mul_X, if_neg (by intro h; have := congrArg (fun f => f 1) h; simp [m₀] at this)]
  · change MvPolynomial.coeff m₁ (MvPolynomial.X 1 ^ 2 : A₂) = 0
    rw [sq, coeff_X_mul_X, if_neg (by intro h; have := congrArg (fun f => f 0) h; simp [m₁] at this)]
  · change MvPolynomial.coeff m₂ (MvPolynomial.X 1 ^ 2 : A₂) = 1
    rw [sq, coeff_X_mul_X, if_pos (by ext j; fin_cases j <;> simp [m₂])]

private lemma Q_basis3 (j : Fin 3) : Q (basis3 j) = Pi.single j (1 : ℂ) := by
  fin_cases j
  · simp [basis3, Q_u]; ext i; fin_cases i <;> simp
  · simp [basis3, Q_v]; ext i; fin_cases i <;> simp
  · simp [basis3, Q_w]; ext i; fin_cases i <;> simp

private lemma det3_perm (σ : Equiv.Perm (Fin 3)) :
    det3 (fun i => Pi.single (σ i) (1 : ℂ)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  have hmat : det3 (fun i => Pi.single (σ i) (1 : ℂ)) =
      (Matrix.of (fun i j : Fin 3 => Pi.single (σ i) (1 : ℂ) j)).det := by
    rw [Matrix.det_fin_three]; dsimp [det3]; ring
  rw [hmat]
  have hsub : Matrix.of (fun i j : Fin 3 => Pi.single (σ i) (1 : ℂ) j) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix σ id := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]

private lemma φ_cycle_z : φ cycle_z = 6 := by
  dsimp [cycle_z, φ]
  rw [map_sum]
  have h1 (σ : Equiv.Perm (Fin 3)) :
      PiTensorProduct.lift φ_multi
        (((Equiv.Perm.sign σ : ℤ) : ℂ) •
          PiTensorProduct.tprod ℂ ![1, basis3 (σ 0), basis3 (σ 1), basis3 (σ 2)]) = 1 := by
    rw [LinearMap.map_smul, PiTensorProduct.lift.tprod]
    dsimp [φ_multi]
    have hε1 : ε (1 : B₂) = 1 := map_one ε
    have hmat : (fun i : Fin 3 => Q (![1, basis3 (σ 0), basis3 (σ 1), basis3 (σ 2)] i.succ)) =
        fun i => Pi.single (σ i) (1 : ℂ) := by
      ext i j
      fin_cases i <;> simp [Q_basis3]
    rw [hε1, one_mul, hmat, det3_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

theorem main : ¬ (type_of% @OMA.S_mo_509933.main) := by
  intro h
  obtain ⟨e⟩ := h G₂ A₂ 3
  have _ : Subsingleton (invariantForms G₂ A₂ 3) := invariantForms_subsingleton
  let K := LinearMap.ker (hochschildBoundary B₂ 2)
  let R := (LinearMap.range (hochschildBoundary B₂ 3)).comap K.subtype
  have hle : R ≤ LinearMap.ker (φ.comp K.subtype) := by
    rintro ⟨x, hx⟩ hxR
    simp only [R, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hxR
    obtain ⟨y, hy⟩ := hxR
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← hy]
    exact LinearMap.congr_fun hφ_b4 y
  let φ_HH : HH B₂ 3 →ₗ[ℂ] ℂ := Submodule.liftQ R (φ.comp K.subtype) hle
  let zcls : HH B₂ 3 := Submodule.Quotient.mk ⟨cycle_z, cycle_z_mem_ker⟩
  have hne : zcls ≠ 0 := by
    intro hz0
    have h6 : φ_HH zcls = 0 := by rw [hz0, map_zero]
    have hval : φ_HH zcls = 6 := φ_cycle_z
    rw [hval] at h6
    norm_num at h6
  have h0 : zcls = 0 := e.injective (Subsingleton.elim (e zcls) (e 0))
  exact hne h0

end

end OMA_mo_509933_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509933.main) := OMA_mo_509933_Proof.main
