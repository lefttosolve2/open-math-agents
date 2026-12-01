import OMAStatements.S_mo_47591

namespace OMA.Mo47591

open Matrix

private lemma orderOf_eq_two_of_sq_eq_one_of_ne_one {G : Type*} [Group G] {g : G}
    (hsq : g ^ 2 = 1) (hne : g ≠ 1) : orderOf g = 2 := by
  have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hne1 : orderOf g ≠ 1 := by simpa [orderOf_eq_one_iff] using hne
  exact (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hne1

private lemma neg_one_ne_one_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (-1 : F) ≠ 1 := by
  intro h
  apply h2
  calc
    (2 : F) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := by rw [h]
    _ = 0 := neg_add_cancel 1

private lemma neg_one_eq_one_of_two_eq_zero {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    (-1 : F) = 1 := by
  calc
    (-1 : F) = -1 + (2 : F) := by rw [h2, add_zero]
    _ = -1 + (1 + 1) := by rw [one_add_one_eq_two]
    _ = 1 := by ring

private lemma diagonal_mul_single {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (d : n → F) (i j : n) (a : F) :
    diagonal d * Matrix.single i j a = Matrix.single i j (d i * a) := by
  ext r s
  simp only [mul_apply, diagonal_apply, single_apply]
  rw [Finset.sum_eq_single i]
  · split_ifs with h1 h2 h2 <;> simp_all
  · intro k _ hk
    simp [hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma single_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (i j : n) (a : F) (d : n → F) :
    Matrix.single i j a * diagonal d = Matrix.single i j (a * d j) := by
  ext r s
  simp only [mul_apply, diagonal_apply, single_apply]
  rw [Finset.sum_eq_single j]
  · split_ifs with h1 h2 h2 <;> simp_all
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma single_mul_single_eq {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (i j k l : n) (a b : F) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext r s
  simp only [mul_apply, single_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [Finset.sum_eq_single j]
    · split_ifs <;> simp_all
    · intro m _ hm
      simp [Ne.symm hm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [if_neg hjk, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hjm : m = j
    · subst hjm
      simp [Ne.symm hjk]
    · simp [Ne.symm hjm]

private def diagNegMat {n : ℕ} (F : Type*) [Field F] (i : Fin n) :
    Matrix (Fin n) (Fin n) F :=
  diagonal (fun k => if k = i then (-1 : F) else 1)

private lemma diagNegMat_sq {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    diagNegMat F i * diagNegMat F i = 1 := by
  rw [diagNegMat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  split_ifs <;> simp

private def diagNeg {n : ℕ} {F : Type*} [Field F] (i : Fin n) : GL (Fin n) F :=
  ⟨diagNegMat F i, diagNegMat F i, diagNegMat_sq i, diagNegMat_sq i⟩

private lemma det_diagNeg {n : ℕ} {F : Type*} [Field F] (i : Fin n) :
    Matrix.det (diagNeg (F := F) i).val = -1 := by
  change Matrix.det (diagNegMat F i) = -1
  rw [diagNegMat, det_diagonal]
  simp [Finset.prod_ite_eq']

private lemma diagNeg_mem_closure {n : ℕ} {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (i : Fin n) :
    diagNeg (F := F) i ∈ Subgroup.closure {h : GL (Fin n) F | orderOf h = 2} := by
  apply Subgroup.subset_closure
  apply orderOf_eq_two_of_sq_eq_one_of_ne_one
  · ext1
    simp [sq, diagNeg, diagNegMat_sq]
  · intro h1
    have hval : (diagNeg (F := F) i).val i i = (1 : GL (Fin n) F).val i i := by
      rw [h1]
    simp [diagNeg, diagNegMat] at hval
    exact neg_one_ne_one_of_two_ne_zero h2 hval

private lemma transvection_toGL_mem_closure {n : ℕ} {F : Type*} [Field F]
    {i j : Fin n} (hij : i ≠ j) (a : F) :
    (Matrix.SpecialLinearGroup.transvection (F := F) hij a).toGL ∈
      Subgroup.closure {h : GL (Fin n) F | orderOf h = 2} := by
  set S := Subgroup.closure {h : GL (Fin n) F | orderOf h = 2}
  set t := (Matrix.SpecialLinearGroup.transvection (F := F) hij a).toGL
  by_cases ha : a = 0
  · subst ha
    have ht1 : t = 1 := by
      ext1
      simp [t, Matrix.SpecialLinearGroup.transvection_coeff_zero]
    rw [ht1]
    exact Subgroup.one_mem S
  · by_cases h2 : (2 : F) = 0
    · apply Subgroup.subset_closure
      apply orderOf_eq_two_of_sq_eq_one_of_ne_one
      · ext1
        have htv : t.val = 1 + Matrix.single i j a := rfl
        rw [Units.val_pow_eq_pow_val, sq, htv, Units.val_one]
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, single_mul_single_eq,
          if_neg hij.symm, add_zero, add_assoc]
        have hsum : Matrix.single i j a + Matrix.single i j a = (0 : Matrix (Fin n) (Fin n) F) := by
          ext r s
          simp only [Matrix.add_apply, single_apply, Matrix.zero_apply]
          split_ifs
          · calc a + a = 2 * a := (two_mul a).symm
              _ = 0 := by rw [h2, zero_mul]
          · ring
        rw [hsum, add_zero]
      · intro h1
        have hval : t.val i j = (1 : GL (Fin n) F).val i j := by rw [h1]
        have htv : t.val = 1 + Matrix.single i j a := rfl
        rw [htv, Units.val_one, Matrix.add_apply, one_apply_ne hij, single_apply_same, zero_add] at hval
        exact ha hval
    · set J : GL (Fin n) F := diagNeg i
      set u : GL (Fin n) F := J * t
      have hJ : J ∈ S := diagNeg_mem_closure h2 i
      have hu : u ∈ S := by
        apply Subgroup.subset_closure
        apply orderOf_eq_two_of_sq_eq_one_of_ne_one
        · ext1
          have htv : t.val = 1 + Matrix.single i j a := rfl
          have huv : u.val = diagNegMat F i - Matrix.single i j a := by
            change diagNegMat F i * t.val = _
            rw [htv, mul_add, mul_one, diagNegMat, diagonal_mul_single, if_pos rfl,
              neg_one_mul, ← single_neg, sub_eq_add_neg]
          rw [Units.val_pow_eq_pow_val, sq, huv, Units.val_one]
          rw [sub_mul, mul_sub, mul_sub, diagNegMat_sq, diagNegMat, diagonal_mul_single,
            single_mul_diagonal, single_mul_single_eq, if_pos rfl, if_neg hij.symm,
            if_neg hij.symm]
          simp only [neg_one_mul, mul_one, sub_zero]
          ext r s
          simp only [Matrix.sub_apply, Matrix.one_apply, single_apply]
          split_ifs <;> ring
        · intro h1
          have hval : u.val i i = (1 : GL (Fin n) F).val i i := by rw [h1]
          have htv : t.val = 1 + Matrix.single i j a := rfl
          have huv : u.val = diagNegMat F i - Matrix.single i j a := by
            change diagNegMat F i * t.val = _
            rw [htv, mul_add, mul_one, diagNegMat, diagonal_mul_single, if_pos rfl,
              neg_one_mul, ← single_neg, sub_eq_add_neg]
          simp [huv, diagNegMat, hij.symm] at hval
          exact neg_one_ne_one_of_two_ne_zero h2 hval
      have htu : t = J⁻¹ * u := by simp [u]
      rw [htu]
      exact Subgroup.mul_mem S (Subgroup.inv_mem S hJ) hu

private def swapScaleMat {n : ℕ} (F : Type*) [Field F] (i j : Fin n) (c : F) :
    Matrix (Fin n) (Fin n) F :=
  diagonal (fun k => if k = i ∨ k = j then 0 else (1 : F)) +
    Matrix.single i j c + Matrix.single j i c⁻¹

private lemma swapScaleMat_mul {n : ℕ} {F : Type*} [Field F] {i j : Fin n} (hij : i ≠ j)
    (c d : F) :
    swapScaleMat F i j c * swapScaleMat F i j d =
      diagonal (fun k => if k = i then c * d⁻¹ else if k = j then c⁻¹ * d else 1) := by
  set D : Matrix (Fin n) (Fin n) F :=
    diagonal (fun k => if k = i ∨ k = j then 0 else (1 : F))
  change (D + Matrix.single i j c + Matrix.single j i c⁻¹) *
    (D + Matrix.single i j d + Matrix.single j i d⁻¹) = _
  rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
  have hDD : D * D = D := by
    rw [show D = diagonal (fun k => if k = i ∨ k = j then 0 else (1 : F)) from rfl,
      diagonal_mul_diagonal]
    congr 1; funext k; split_ifs <;> simp
  have hD1 : D * Matrix.single i j d = 0 := by
    rw [show D = diagonal _ from rfl, diagonal_mul_single, if_pos (Or.inl rfl), zero_mul,
      single_zero]
  have hD2 : D * Matrix.single j i d⁻¹ = 0 := by
    rw [show D = diagonal _ from rfl, diagonal_mul_single, if_pos (Or.inr rfl), zero_mul,
      single_zero]
  have h1D : Matrix.single i j c * D = 0 := by
    rw [show D = diagonal _ from rfl, single_mul_diagonal, if_pos (Or.inr rfl), mul_zero,
      single_zero]
  have h2D : Matrix.single j i c⁻¹ * D = 0 := by
    rw [show D = diagonal _ from rfl, single_mul_diagonal, if_pos (Or.inl rfl), mul_zero,
      single_zero]
  rw [hDD, hD1, hD2, h1D, h2D, single_mul_single_eq, single_mul_single_eq,
    single_mul_single_eq, single_mul_single_eq,
    if_neg hij.symm, if_pos rfl, if_pos rfl, if_neg hij]
  ext r s
  simp only [Matrix.add_apply, Matrix.zero_apply, diagonal_apply, single_apply, D]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hsi : s = i <;> by_cases hsj : s = j <;>
    simp_all [Ne.symm]

private lemma swapScaleMat_sq {n : ℕ} {F : Type*} [Field F] {i j : Fin n} (hij : i ≠ j)
    {c : F} (hc : c ≠ 0) :
    swapScaleMat F i j c * swapScaleMat F i j c = 1 := by
  rw [swapScaleMat_mul hij c c, ← diagonal_one]
  congr 1
  funext k
  simp [mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]

private def swapScale {n : ℕ} {F : Type*} [Field F] {i j : Fin n} (hij : i ≠ j)
    {c : F} (hc : c ≠ 0) : GL (Fin n) F :=
  ⟨swapScaleMat F i j c, swapScaleMat F i j c, swapScaleMat_sq hij hc, swapScaleMat_sq hij hc⟩

private lemma swapScale_mem_closure {n : ℕ} {F : Type*} [Field F] {i j : Fin n} (hij : i ≠ j)
    {c : F} (hc : c ≠ 0) :
    swapScale hij hc ∈ Subgroup.closure {h : GL (Fin n) F | orderOf h = 2} := by
  apply Subgroup.subset_closure
  apply orderOf_eq_two_of_sq_eq_one_of_ne_one
  · ext1
    simp [sq, swapScale, swapScaleMat_sq hij hc]
  · intro h1
    have hval : (swapScale hij hc).val i i = (1 : GL (Fin n) F).val i i := by rw [h1]
    simp [swapScale, swapScaleMat, hij, hij.symm] at hval

private lemma diag2n_toGL_mem_closure {n : ℕ} {F : Type*} [Field F] {i j : Fin n} (hij : i ≠ j)
    {c : F} (hc : c ≠ 0) :
    (Matrix.SpecialLinearGroup.diag2n (F := F) hij c hc).toGL ∈
      Subgroup.closure {h : GL (Fin n) F | orderOf h = 2} := by
  set S := Subgroup.closure {h : GL (Fin n) F | orderOf h = 2}
  have hprod : (Matrix.SpecialLinearGroup.diag2n (F := F) hij c hc).toGL =
      swapScale hij hc * swapScale hij (one_ne_zero (α := F)) := by
    ext1
    change (Matrix.SpecialLinearGroup.diag2n (F := F) hij c hc).1 =
      swapScaleMat F i j c * swapScaleMat F i j 1
    rw [Matrix.SpecialLinearGroup.diag2n_coe, swapScaleMat_mul hij c 1]
    simp
  rw [hprod]
  exact Subgroup.mul_mem S (swapScale_mem_closure hij hc) (swapScale_mem_closure hij one_ne_zero)

private lemma sl_toGL_mem_closure {n : ℕ} [Nontrivial (Fin n)] {F : Type*} [Field F]
    (M : Matrix.SpecialLinearGroup (Fin n) F) :
    M.toGL ∈ Subgroup.closure {h : GL (Fin n) F | orderOf h = 2} := by
  set S := Subgroup.closure {h : GL (Fin n) F | orderOf h = 2}
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' (fun M => M.toGL ∈ S) M
    (fun i j hij c hc => diag2n_toGL_mem_closure hij hc)
    (fun i j hij a => transvection_toGL_mem_closure hij a)
    (fun A B hA hB => by
      rw [map_mul]
      exact Subgroup.mul_mem S hA hB)

end OMA.Mo47591

theorem OMA.solution : type_of% @OMA.S_mo_47591.main := by
  intro F _ n g
  set S : Subgroup (GL (Fin n) F) := Subgroup.closure {h : GL (Fin n) F | orderOf h = 2}
  constructor
  · intro hg
    let H : Subgroup (GL (Fin n) F) :=
      { carrier := {x | Matrix.det (x : Matrix (Fin n) (Fin n) F) = 1 ∨
          Matrix.det (x : Matrix (Fin n) (Fin n) F) = -1}
        one_mem' := Or.inl Matrix.det_one
        mul_mem' := by
          intro a b ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            simp [Matrix.det_mul, ha, hb]
        inv_mem' := by
          intro a ha
          have hmul : Matrix.det (a⁻¹ : GL (Fin n) F).val * Matrix.det a.val = 1 := by
            rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
          rcases ha with ha | ha
          · left; simpa [ha] using hmul
          · right
            rw [ha, mul_neg_one] at hmul
            exact neg_eq_iff_eq_neg.mp hmul }
    have hSH : S ≤ H := (Subgroup.closure_le H).mpr fun h hh => by
      have hsq : h ^ 2 = 1 := by rw [← hh]; exact pow_orderOf_eq_one h
      have hdet : Matrix.det h.val ^ 2 = 1 := by
        rw [sq, ← Matrix.det_mul, ← Units.val_mul, ← sq, hsq, Units.val_one, Matrix.det_one]
      exact sq_eq_one_iff.mp hdet
    exact hSH hg
  · intro hdet
    rcases n with _ | _ | k
    · have hg1 : g = 1 := Subsingleton.elim g 1
      rw [hg1]
      exact Subgroup.one_mem S
    · have h00 : g.val 0 0 = Matrix.det g.val := by simp
      rcases hdet with h1 | hm1
      · have hg1 : g = 1 := by
          ext1
          ext i j
          have hi : i = 0 := Fin.ext (by omega)
          have hj : j = 0 := Fin.ext (by omega)
          subst hi; subst hj
          rw [h00, h1, Units.val_one, Matrix.one_apply_eq]
        rw [hg1]
        exact Subgroup.one_mem S
      · by_cases h2 : (2 : F) = 0
        · have hg1 : g = 1 := by
            ext1
            ext i j
            have hi : i = 0 := Fin.ext (by omega)
            have hj : j = 0 := Fin.ext (by omega)
            subst hi; subst hj
            rw [h00, hm1, OMA.Mo47591.neg_one_eq_one_of_two_eq_zero h2, Units.val_one,
              Matrix.one_apply_eq]
          rw [hg1]
          exact Subgroup.one_mem S
        · apply Subgroup.subset_closure
          apply OMA.Mo47591.orderOf_eq_two_of_sq_eq_one_of_ne_one
          · ext1
            rw [Units.val_pow_eq_pow_val, sq, Units.val_one]
            ext i j
            have hi : i = 0 := Fin.ext (by omega)
            have hj : j = 0 := Fin.ext (by omega)
            subst hi; subst hj
            rw [Matrix.mul_apply, Fin.sum_univ_one, h00, hm1, neg_one_mul, neg_neg,
              Matrix.one_apply_eq]
          · intro hg1
            have hv : g.val 0 0 = (1 : GL (Fin 1) F).val 0 0 := by rw [hg1]
            rw [h00, hm1, Units.val_one, Matrix.one_apply_eq] at hv
            exact OMA.Mo47591.neg_one_ne_one_of_two_ne_zero h2 hv
    · have sl_case : ∀ x : GL (Fin (k + 2)) F, Matrix.det x.val = 1 → x ∈ S := fun x hx => by
        let M : Matrix.SpecialLinearGroup (Fin (k + 2)) F := ⟨x.val, hx⟩
        have hM : M.toGL = x := Units.ext rfl
        rw [← hM]
        exact OMA.Mo47591.sl_toGL_mem_closure M
      rcases hdet with h1 | hm1
      · exact sl_case g h1
      · by_cases h2 : (2 : F) = 0
        · exact sl_case g (hm1.trans (OMA.Mo47591.neg_one_eq_one_of_two_eq_zero h2))
        · set J : GL (Fin (k + 2)) F := OMA.Mo47591.diagNeg (0 : Fin (k + 2))
          have hJ : J ∈ S := OMA.Mo47591.diagNeg_mem_closure h2 0
          have hdetJg : Matrix.det (J * g).val = 1 := by
            rw [Units.val_mul, Matrix.det_mul, OMA.Mo47591.det_diagNeg, hm1, neg_one_mul, neg_neg]
          have hJg : J * g ∈ S := sl_case (J * g) hdetJg
          have hgg : g = J⁻¹ * (J * g) := by simp
          rw [hgg]
          exact Subgroup.mul_mem S (Subgroup.inv_mem S hJ) hJg
