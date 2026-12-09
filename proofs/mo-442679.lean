import OMAStatements.S_mo_442679

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators Matrix

namespace OMA.S_mo_442679

abbrev Seq := BoundedContinuousFunction ℕ ℂ
abbrev DualSeq := Seq →L[ℂ] ℂ

noncomputable def pairing (k : ℕ) :
    Seq →L[ℂ] DualSeq →L[ℂ] ContinuousMultilinearMap ℂ (fun _ : Fin k => ℂ) ℂ :=
  let p := (ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ)
  (ContinuousLinearMap.compL ℂ DualSeq ℂ _ p).comp (ContinuousLinearMap.apply ℂ ℂ)

lemma pairing_apply (k : ℕ) (x : Seq) (y : DualSeq) (z : Fin k → ℂ) :
    pairing k x y z = y x * ∏ j, z j := by
  simp [pairing, smul_eq_mul]

noncomputable def boundedSeq (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroup f continuous_of_discreteTopology 1 hf

lemma boundedSeq_norm (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) : ‖boundedSeq f hf‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one hf

noncomputable def basisSeq (j : ℕ) : Seq :=
  boundedSeq (fun i => if i = j then 1 else 0) (by intro i; split <;> simp)

noncomputable def evalSeq (j : ℕ) : DualSeq := BoundedContinuousFunction.evalCLM ℂ j

lemma evalSeq_norm (j : ℕ) : ‖evalSeq j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa [evalSeq] using f.norm_coe_le_norm j

lemma eval_basis (i j : ℕ) : evalSeq i (basisSeq j) = if i = j then 1 else 0 := by
  rfl

def signVal {I : Type} (s : I → Bool) (i : I) : ℂ := if s i then 1 else -1

@[local simp] lemma star_signVal {I : Type} (s : I → Bool) (i : I) : star (signVal s i) = signVal s i := by
  unfold signVal
  split <;> simp

lemma sign_sq {I : Type} (s : I → Bool) (i : I) : signVal s i * signVal s i = 1 := by
  unfold signVal
  split <;> simp

lemma sign_orth {I : Type} [Fintype I] [DecidableEq I] (i j : I) :
    ∑ s : I → Bool, signVal s i * signVal s j =
      if i = j then (Fintype.card (I → Bool) : ℂ) else 0 := by
  classical
  split_ifs with h
  · subst j
    simp [sign_sq]
  · let flip (s : I → Bool) := Function.update s i (!(s i))
    have inv : Function.Involutive flip := by
      intro s
      funext t
      by_cases ht : t = i
      · subst t; simp [flip]
      · simp [flip, Function.update_of_ne ht]
    let e : (I → Bool) ≃ (I → Bool) := { toFun := flip, invFun := flip, left_inv := inv, right_inv := inv }
    have he (s : I → Bool) : signVal (e s) i * signVal (e s) j = -(signVal s i * signVal s j) := by
      change signVal (flip s) i * signVal (flip s) j = _
      simp only [signVal, flip, Function.update_self, Function.update_of_ne (Ne.symm h)]
      cases s i <;> cases s j <;> simp
    have hs := Equiv.sum_comp e (fun s => signVal s i * signVal s j)
    simp only [he, Finset.sum_neg_distrib] at hs
    linear_combination -hs / 2

lemma gram_bound {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix J I ℂ} {d : I → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : Aᴴ * A = diagonal d) (hd : ∀ i, ‖d i‖ ≤ b) : ‖A‖ ≤ Real.sqrt b := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [h, Matrix.l2_opNorm_diagonal] at hh
  have h' : ‖d‖ ≤ b := (pi_norm_le_iff_of_nonneg hb).2 hd
  nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b, norm_nonneg A]

def colOnes {I J : Type} [DecidableEq I] (c : I) : Matrix J I ℂ :=
  Matrix.of fun _ j => if j = c then 1 else 0

lemma colOnes_bound {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (c : I) :
    ‖(colOnes c : Matrix J I ℂ)‖ ≤ Real.sqrt (Fintype.card J) := by
  apply gram_bound (d := fun i => if i = c then (Fintype.card J : ℂ) else 0) (by positivity)
  · ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = c <;> simp [Matrix.mul_apply, colOnes, hi]
    · by_cases hi : i = c <;> by_cases hj : j = c <;> simp_all [Matrix.mul_apply, colOnes]
  · intro i
    split <;> simp

lemma diag_sandwich {I J E : Type} [Fintype J] [DecidableEq J]
    [AddCommMonoid E] [Module ℂ E] (L : Matrix I J ℂ) (x : J → E) (R : Matrix J I ℂ) (r c : I) :
    (∑ u, ∑ v, (L r u * R v c) • (diagonal x) u v) = ∑ u, (L r u * R u c) • x u := by
  simp [Matrix.diagonal_apply, smul_ite]

noncomputable def testRow (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) Seq :=
  Matrix.of fun r j => if r = 0 then basisSeq j.val else 0

noncomputable def testCol (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) DualSeq :=
  Matrix.of fun i c => if c = 0 then evalSeq i.val else 0

lemma col_bound (n : ℕ) (v : OperatorNorms DualSeq) : v.size (testCol n) ≤ Real.sqrt (n+1) := by
  let I := Fin (n+1)
  let R : Matrix I I ℂ := colOnes 0
  let x : I → DualSeq := fun i => evalSeq i.val
  have h := v.sandwich (1 : Matrix I I ℂ) (diagonal x) R
  have he : (Matrix.of fun r c => ∑ u, ∑ t, ((1 : Matrix I I ℂ) r u * R t c) • (diagonal x) u t) = testCol n := by
    ext r c
    simp only [Matrix.of_apply, diag_sandwich]
    simp [Matrix.one_apply, R, colOnes, testCol, x, ite_smul, Finset.sum_ite_eq]
  rw [he] at h
  have hd := v.diagonalBound x 1 zero_le_one (fun i => evalSeq_norm i.val)
  have hR : ‖R‖ ≤ Real.sqrt (n+1) := by
    simpa [I, R, Nat.cast_add] using (colOnes_bound (J := I) (0 : I))
  have h1 : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
  calc
    _ ≤ ‖(1 : Matrix I I ℂ)‖ * v.size (diagonal x) * ‖R‖ := h
    _ ≤ 1 * 1 * Real.sqrt (n+1) := by
      gcongr
      exact v.nonneg _
    _ = _ := by simp

lemma row_bound (n : ℕ) (v : OperatorNorms Seq) : v.size (testRow n) ≤ 1 := by
  classical
  let I := Fin (n+1)
  let S := I → Bool
  let m := Fintype.card S
  have hm : 0 < m := Fintype.card_pos
  let L : Matrix I S ℂ := (m : ℂ)⁻¹ • (colOnes (0 : I) : Matrix S I ℂ)ᴴ
  let R : Matrix S I ℂ := Matrix.of signVal
  let x : S → Seq := fun s => boundedSeq (fun t => if h : t < n+1 then signVal s ⟨t,h⟩ else 0) (by
    intro t
    split
    · unfold signVal; split <;> simp
    · simp)
  have hR : ‖R‖ ≤ Real.sqrt m := by
    apply gram_bound (d := fun _ => (m : ℂ)) (by positivity)
    · ext i j
      simpa only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_signVal, Matrix.diagonal_apply] using sign_orth i j
    · intro i; simp
  have hL : ‖L‖ ≤ (m : ℝ)⁻¹ * Real.sqrt m := by
    dsimp only [L]
    rw [norm_smul, norm_inv, Complex.norm_natCast, Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_left (colOnes_bound (0 : I)) (by positivity)
  have he : (Matrix.of fun r c => ∑ u, ∑ t, (L r u * R t c) • (diagonal x) u t) = testRow n := by
    ext1 r j
    simp only [Matrix.of_apply, diag_sandwich]
    apply BoundedContinuousFunction.ext
    intro t
    change evalSeq t (∑ u, (L r u * R u j) • x u) = evalSeq t (testRow n r j)
    rw [map_sum]
    by_cases hr : r = 0
    · subst r
      have hL' (s : S) : L 0 s = (m : ℂ)⁻¹ := by simp [L, colOnes]
      simp only [hL', R, Matrix.of_apply, map_smul, smul_eq_mul, testRow, if_true, eval_basis]
      by_cases ht : t < n+1
      · let i : I := ⟨t, ht⟩
        have hx (s : S) : evalSeq t (x s) = signVal s i := dif_pos ht
        simp_rw [hx, mul_assoc, ← Finset.mul_sum]
        rw [sign_orth j i]
        by_cases hj : j = i
        · have htj : t = j.val := (congrArg Fin.val hj).symm
          rw [if_pos hj, if_pos htj]
          change (m : ℂ)⁻¹ * (m : ℂ) = 1
          exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')
        · have htj : t ≠ j.val := fun he => hj (Fin.ext he.symm)
          simp [hj, htj]
      · have hx (s : S) : evalSeq t (x s) = 0 := dif_neg ht
        have htj : t ≠ j.val := fun he => ht (he ▸ j.isLt)
        simp [hx, htj]
    · have hL' (s : S) : L r s = 0 := by simp [L, colOnes, hr]
      simp [hL', testRow, hr]
  have h := v.sandwich L (diagonal x) R
  rw [he] at h
  have hd := v.diagonalBound x 1 zero_le_one (fun s => boundedSeq_norm _ _)
  calc
    _ ≤ ‖L‖ * v.size (diagonal x) * ‖R‖ := h
    _ ≤ ((m : ℝ)⁻¹ * Real.sqrt m) * 1 * Real.sqrt m := by
      gcongr
      exact v.nonneg _
    _ = 1 := by
      rw [mul_one, mul_assoc, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

lemma const_path {k : ℕ} {I : Type} (g : Fin (k+1) → I)
    (h : ∀ j : Fin k, g j.castSucc = g j.succ) : ∀ i, g i = g 0 := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => exact (h j).symm.trans ih

lemma pairing_path (k n : ℕ) (g : Fin (k+1) → Fin (n+1)) :
    pairing k (testRow n 0 (g 0)) (testCol n (g (Fin.last k)) 0)
      (fun j => (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (g j.castSucc) (g j.succ)) =
    ∑ t : Fin (n+1), if g = (fun _ => t) then 1 else 0 := by
  classical
  simp only [pairing_apply, testRow, testCol, Matrix.of_apply, if_true, eval_basis, Matrix.one_apply]
  by_cases h : ∀ j : Fin k, g j.castSucc = g j.succ
  · have hc : g = fun _ => g 0 := funext (const_path g h)
    have ht (t : Fin (n+1)) : (g = fun _ => t) ↔ t = g 0 := by
      constructor
      · intro e
        exact (congrFun e 0).symm
      · rintro rfl
        exact hc
    simp [h, const_path g h (Fin.last k), ht, Finset.sum_ite_eq']
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hp : (∏ i : Fin k, if g i.castSucc = g i.succ then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [hp, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro t _
    exact if_neg (fun he => hj (by rw [he]))

lemma scalar_size {I : Type} [Fintype I] [DecidableEq I] (w : OperatorNorms ℂ) (M : Matrix I I ℂ) :
    w.size M = ‖M‖ := by
  have h := w.scalarTensor M (1 : ℂ)
  simp only [smul_eq_mul, mul_one, norm_one] at h
  exact h

lemma entry_bound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (i j : I) :
    ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ I := PiLp.single 2 j 1
  have he : e.ofLp = Pi.single j (1 : ℂ) := rfl
  let x := (EuclideanSpace.equiv I ℂ).symm (A.mulVec e.ofLp)
  have hx : x.ofLp i = A i j := by
    change (A.mulVec e.ofLp) i = _
    rw [he]
    simp [Matrix.mulVec_single]
  have h := Matrix.l2_opNorm_mulVec A e
  have hx' : ‖x‖ ≤ ‖A‖ := by
    change ‖x‖ ≤ ‖A‖ * ‖e‖ at h
    simpa [e] using h
  have hxi := PiLp.norm_apply_le x i
  rw [hx] at hxi
  exact hxi.trans hx'

lemma notAutomatic (k : ℕ) (b : Bool) : ¬ Automatic k b := by
  classical
  intro h
  obtain ⟨u, v, w, q, _, _, _, _, C, hC, hbound⟩ := h Seq DualSeq ℂ (fun _ => ℂ) (pairing k)
  obtain ⟨n, hn⟩ := exists_nat_gt (C * C)
  let I := Fin (n+1)
  let D : Fin k → Matrix I I ℂ := fun _ => 1
  let M : Matrix I I ℂ := Matrix.of fun r c => ∑ g : Fin (k+1) → I,
    pairing k (testRow n r (g 0)) (testCol n (g (Fin.last k)) c) (fun j => D j (g j.castSucc) (g j.succ))
  have hM : M 0 0 = (n+1 : ℕ) := by
    change (∑ g : Fin (k+1) → I, pairing k (testRow n 0 (g 0)) (testCol n (g (Fin.last k)) 0)
      (fun j => (1 : Matrix I I ℂ) (g j.castSucc) (g j.succ))) = _
    simp_rw [pairing_path]
    rw [Finset.sum_comm]
    simp [I]
  have hlo : (n+1 : ℝ) ≤ w.size M := by
    rw [scalar_size]
    have he := entry_bound M 0 0
    rw [hM, Complex.norm_natCast] at he
    simpa only [Nat.cast_add, Nat.cast_one] using he
  have hD (j : Fin k) : (q j).size (D j) ≤ 1 := by
    have hd := (q j).diagonalBound (fun _ : I => (1 : ℂ)) 1 zero_le_one (fun _ => by simp)
    simpa [D, Matrix.diagonal_one] using hd
  have hprod : (∏ j, (q j).size (D j)) ≤ 1 := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin k => (1 : ℝ))
      (fun j _ => (q j).nonneg (D j)) (fun j _ => hD j)
  have hprod0 : 0 ≤ ∏ j, (q j).size (D j) := Finset.prod_nonneg fun j _ => (q j).nonneg (D j)
  have hhi : w.size M ≤ C * Real.sqrt (n+1) := calc
    _ ≤ C * u.size (testRow n) * v.size (testCol n) * ∏ j, (q j).size (D j) :=
      hbound I (testRow n) (testCol n) D
    _ ≤ C * 1 * Real.sqrt (n+1) * 1 := by
      gcongr <;> first | exact u.nonneg _ | exact v.nonneg _ | exact row_bound n u | exact col_bound n v
    _ = _ := by ring
  have hs : 0 < Real.sqrt (n+1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hle : Real.sqrt (n+1 : ℝ) ≤ C := by
    apply le_of_mul_le_mul_right _ hs
    rw [Real.mul_self_sqrt (by positivity)]
    exact hlo.trans hhi
  have hab := mul_le_mul hle hle hs.le hC
  rw [Real.mul_self_sqrt (by positivity)] at hab
  linarith

end OMA.S_mo_442679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442679.main) := by
  rintro ⟨k, h | h⟩
  · exact OMA.S_mo_442679.notAutomatic k false h
  · exact OMA.S_mo_442679.notAutomatic k true h