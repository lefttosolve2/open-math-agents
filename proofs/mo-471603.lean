import OMAStatements.S_mo_471603

open OMA.S_mo_471603 SemidirectProduct
open scoped commutatorElement Matrix

namespace Mo471603

/-! ## Two by two integer matrices of determinant one -/

theorem det_one_sub (N : Matrix (Fin 2) (Fin 2) ℤ) :
    (1 - N).det = 1 - N.trace + N.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

theorem cayley (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : N.det = 1) :
    N ^ 2 = N.trace • N - 1 := by
  rw [Matrix.det_fin_two] at hN
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.smul_apply,
      -zsmul_eq_mul] <;>
    first | ring1 | linear_combination hN | linear_combination -hN

theorem trace_rec (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : N.det = 1) (k : ℕ) :
    (N ^ (k + 2)).trace = N.trace * (N ^ (k + 1)).trace - (N ^ k).trace := by
  have h : N ^ (k + 2) = N.trace • N ^ (k + 1) - N ^ k := by
    rw [pow_add, cayley N hN, Matrix.mul_sub, Matrix.mul_smul, pow_succ, Matrix.mul_one]
  rw [h, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

theorem trace_growth (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : N.det = 1) (hτ : 2 < |N.trace|) :
    ∀ k : ℕ, 2 ≤ |(N ^ k).trace| ∧ |(N ^ k).trace| < |(N ^ (k + 1)).trace| := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [Matrix.trace_one]
    · simpa [Matrix.trace_one] using hτ
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by omega, ?_⟩
    rw [trace_rec N hN k]
    have h3 := abs_sub_abs_le_abs_sub (N.trace * (N ^ (k + 1)).trace) ((N ^ k).trace)
    rw [abs_mul] at h3
    have h4 : 3 * |(N ^ (k + 1)).trace| ≤ |N.trace| * |(N ^ (k + 1)).trace| :=
      mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
    omega

theorem det_one_sub_pow_ne (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : N.det = 1)
    (hτ : 2 < |N.trace|) (m : ℕ) (hm : 0 < m) : (1 - N ^ m).det ≠ 0 := by
  rw [det_one_sub, Matrix.det_pow, hN, one_pow]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨h1, h2⟩ := trace_growth N hN hτ k
  intro h
  have h5 : (N ^ (k + 1)).trace = 2 := by omega
  rw [h5] at h2
  simp at h2
  omega

theorem mulVec_eq_zero (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : N.det ≠ 0) (v : Fin 2 → ℤ)
    (h : N.mulVec v = 0) : v = 0 := by
  have h1 : (N.adjugate * N).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  exact (smul_eq_zero.mp h1).resolve_left hN

/-! ## The semidirect product -/

theorem comm_inl_inr {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} (a : N) (g : G) :
    ⁅(inl a : N ⋊[φ] G), (inr g : N ⋊[φ] G)⁆ = inl (a * φ g a⁻¹) := by
  rw [map_mul, inl_aut, map_inv, map_inv, commutatorElement_def]
  simp only [mul_assoc]

theorem autOf_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    autOf A (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd ((A : Matrix (Fin 2) (Fin 2) ℤ).mulVec v) := rfl

theorem autOf_pow (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : ℕ) (v : Fin 2 → ℤ) :
    (autOf A ^ m) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (((A : Matrix (Fin 2) (Fin 2) ℤ) ^ m).mulVec v) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, MulAut.mul_apply, autOf_apply, ih, Matrix.mulVec_mulVec, ← pow_succ]

theorem act_natCast (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : ℕ) (v : Fin 2 → ℤ) :
    (zpowersHom (MulAut (Multiplicative (Fin 2 → ℤ))) (autOf A))
      (Multiplicative.ofAdd (m : ℤ)) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (((A : Matrix (Fin 2) (Fin 2) ℤ) ^ m).mulVec v) := by
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_natCast, autOf_pow]

theorem key_comm (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : ℕ) (w : Fin 2 → ℤ) :
    ⁅(inl (Multiplicative.ofAdd w) : TorusBundleGroup A),
      (inr (Multiplicative.ofAdd (m : ℤ)) : TorusBundleGroup A)⁆ =
      inl (Multiplicative.ofAdd
        ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ) ^ m).mulVec w)) := by
  rw [comm_inl_inr, ← ofAdd_neg, act_natCast, ← ofAdd_add]
  congr 2
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg]
  abel

/-! ## Not virtually nilpotent -/

theorem not_nilpotent (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)|)
    (H : Subgroup (TorusBundleGroup A)) (hH : H.FiniteIndex) : ¬ Group.IsNilpotent H := by
  intro hnil
  rw [Subgroup.isNilpotent_iff_lowerCentralSeries] at hnil
  obtain ⟨c, hc⟩ := hnil
  have hKH : H.normalCore ≤ H := H.normalCore_le
  have hm : 0 < H.normalCore.index :=
    Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H.normalCore))
  set m := H.normalCore.index with hmdef
  set M : Matrix (Fin 2) (Fin 2) ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ) with hMdef
  let e : Fin 2 → ℤ := Pi.single 0 1
  have hT : (inr (Multiplicative.ofAdd (m : ℤ)) : TorusBundleGroup A) ∈ H := by
    apply hKH
    have h1 := H.normalCore.pow_index_mem
      (inr (Multiplicative.ofAdd (1 : ℤ)) : TorusBundleGroup A)
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one] at h1
    exact h1
  have hX : (inl (Multiplicative.ofAdd (m • e)) : TorusBundleGroup A) ∈ H := by
    apply hKH
    have h1 := H.normalCore.pow_index_mem (inl (Multiplicative.ofAdd e) : TorusBundleGroup A)
    rw [← map_pow, ← ofAdd_nsmul] at h1
    exact h1
  have hser : ∀ j : ℕ, (inl (Multiplicative.ofAdd (((1 - M ^ m) ^ j).mulVec (m • e))) :
      TorusBundleGroup A) ∈ H.lowerCentralSeries j := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec, Subgroup.lowerCentralSeries_zero]
      exact hX
    | succ j ih =>
      rw [Subgroup.mem_lowerCentralSeries_succ_iff]
      apply Subgroup.subset_closure
      refine ⟨_, ih, _, hT, ?_⟩
      rw [key_comm, Matrix.mulVec_mulVec, ← pow_succ']
  have hzero := hser c
  rw [hc, Subgroup.mem_bot] at hzero
  have h2 : ((1 - M ^ m) ^ c).mulVec (m • e) = 0 := by
    have h3 : (inl (Multiplicative.ofAdd (((1 - M ^ m) ^ c).mulVec (m • e))) :
        TorusBundleGroup A) = inl (Multiplicative.ofAdd 0) := by
      rw [hzero, ofAdd_zero, map_one]
    exact Multiplicative.ofAdd.injective (inl_injective h3)
  have hdet : ((1 - M ^ m) ^ c).det ≠ 0 := by
    rw [Matrix.det_pow]
    exact pow_ne_zero _ (det_one_sub_pow_ne M (Matrix.SpecialLinearGroup.det_coe A) hA m hm)
  have h4 := mulVec_eq_zero _ hdet _ h2
  have h5 := congrFun h4 0
  simp [e] at h5
  omega

theorem solvable (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Group.IsSolvable (TorusBundleGroup A) :=
  Group.isSolvable_of_ker_le_range inl rightHom (le_of_eq range_inl_eq_ker_rightHom.symm)

/-! ## Converse: non-hyperbolic monodromy gives a virtually nilpotent group -/

def autHom : Matrix.SpecialLinearGroup (Fin 2) ℤ →* MulAut (Multiplicative (Fin 2 → ℤ)) where
  toFun := autOf
  map_one' := by
    refine MulEquiv.ext fun x => ?_
    change Multiplicative.ofAdd (((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd x)) = x
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    rfl
  map_mul' A B := by
    refine MulEquiv.ext fun x => ?_
    change Multiplicative.ofAdd (((A * B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd x)) =
      Multiplicative.ofAdd ((A : Matrix (Fin 2) (Fin 2) ℤ).mulVec
        ((B : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Multiplicative.toAdd x)))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

theorem act_zpow (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (n : ℤ)
    (y : Multiplicative (Fin 2 → ℤ)) :
    Multiplicative.toAdd ((zpowersHom (MulAut (Multiplicative (Fin 2 → ℤ))) (autOf A))
      (Multiplicative.ofAdd n) y) =
      ((A ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).mulVec
        (Multiplicative.toAdd y) := by
  rw [zpowersHom_apply, toAdd_ofAdd]
  change Multiplicative.toAdd ((autHom A ^ n) y) = _
  rw [← map_zpow]
  rfl

theorem unip_zpow (U : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hU : ((U : Matrix (Fin 2) (Fin 2) ℤ) - 1) * ((U : Matrix (Fin 2) (Fin 2) ℤ) - 1) = 0)
    (β : ℤ) : ((U ^ β : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      1 + β • ((U : Matrix (Fin 2) (Fin 2) ℤ) - 1) := by
  set Nm := (U : Matrix (Fin 2) (Fin 2) ℤ) - 1 with hNm
  have hU' : (U : Matrix (Fin 2) (Fin 2) ℤ) = 1 + Nm := by
    rw [hNm]
    abel
  have hprod : (1 + Nm) * (1 - Nm) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hU, sub_zero, sub_add_cancel]
  have hinv : ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      1 - Nm := by
    have h1 : ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        (U : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
        = ((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((1 + Nm) * (1 - Nm)) := by rw [hprod, mul_one]
      _ = (((U⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
            (U : Matrix (Fin 2) (Fin 2) ℤ)) * (1 - Nm) := by rw [hU', mul_assoc]
      _ = 1 - Nm := by rw [h1, one_mul]
  induction β using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ih, hU', mul_add, mul_one, add_mul,
      one_mul, smul_mul_assoc, hU, smul_zero, add_zero, add_smul, one_smul]
    abel
  | pred i ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Matrix.SpecialLinearGroup.coe_mul, ih, hinv,
      mul_sub, mul_one, add_mul, one_mul, smul_mul_assoc, hU, smul_zero, add_zero, add_smul]
    simp only [neg_smul, one_smul]
    abel

theorem comm_formula {N G : Type*} [CommGroup N] [CommGroup G] {φ : G →* MulAut N}
    (p q : N ⋊[φ] G) :
    ⁅p, q⁆ = inl (p.left * φ p.right q.left * (φ q.right p.left)⁻¹ * q.left⁻¹) := by
  have e1 : p.right * q.right * p.right⁻¹ = q.right := by
    rw [mul_comm p.right, mul_assoc, mul_inv_cancel, mul_one]
  ext
  · simp only [commutatorElement_def, mul_left, inv_left, mul_right, inv_right, left_inl]
    rw [← MulAut.mul_apply, ← map_mul, e1, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, MulAut.one_apply, map_inv]
  · simp only [commutatorElement_def, mul_right, inv_right, right_inl]
    rw [e1, mul_inv_cancel]

theorem two_cases (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) (hτ : |M.trace| ≤ 2) :
    ∃ k : ℕ, 0 < k ∧ (M ^ k - 1) * (M ^ k - 1) = 0 := by
  have hc := cayley M hM
  have hcases : M.trace = -2 ∨ M.trace = -1 ∨ M.trace = 0 ∨ M.trace = 1 ∨ M.trace = 2 := by
    rw [abs_le] at hτ
    omega
  rcases hcases with h | h | h | h | h
  · refine ⟨2, by norm_num, ?_⟩
    rw [h] at hc
    rw [hc]
    have h2 : M * M = (-2 : ℤ) • M - 1 := by rw [← sq, hc]
    have e : ((-2 : ℤ) • M - 1 - 1) * ((-2 : ℤ) • M - 1 - 1) =
        (4 : ℤ) • (M * M) + (8 : ℤ) • M + (4 : ℤ) • 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [e, h2]
    module
  · refine ⟨3, by norm_num, ?_⟩
    rw [h, neg_one_smul] at hc
    have h3 : M ^ 3 = 1 := by
      rw [pow_succ', hc, mul_sub, mul_neg, mul_one, ← sq, hc]
      abel
    rw [h3, sub_self, mul_zero]
  · refine ⟨4, by norm_num, ?_⟩
    rw [h, zero_smul, zero_sub] at hc
    have h4 : M ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hc, neg_one_sq]
    rw [h4, sub_self, mul_zero]
  · refine ⟨6, by norm_num, ?_⟩
    rw [h, one_smul] at hc
    have h3 : M ^ 3 = -1 := by
      rw [pow_succ', hc, mul_sub, mul_one, ← sq, hc]
      abel
    have h6 : M ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h3, neg_one_sq]
    rw [h6, sub_self, mul_zero]
  · refine ⟨1, by norm_num, ?_⟩
    rw [h] at hc
    rw [pow_one]
    have h2 : M * M = (2 : ℤ) • M - 1 := by rw [← sq, hc]
    rw [sub_mul, mul_sub, mul_sub, h2, mul_one, one_mul, mul_one]
    module

theorem virt_nil (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA : |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| ≤ 2) :
    ∃ H : Subgroup (TorusBundleGroup A), H.FiniteIndex ∧ Group.IsNilpotent H := by
  obtain ⟨k, hk, hU⟩ := two_cases (A : Matrix (Fin 2) (Fin 2) ℤ)
    (Matrix.SpecialLinearGroup.det_coe A) hA
  rw [← Matrix.SpecialLinearGroup.coe_pow] at hU
  have hact : ∀ (β : ℤ) (y : Multiplicative (Fin 2 → ℤ)),
      Multiplicative.toAdd ((zpowersHom (MulAut (Multiplicative (Fin 2 → ℤ))) (autOf A))
        (Multiplicative.ofAdd ((k : ℤ) * β)) y) =
      (1 + β • (((A ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) - 1))
        *ᵥ Multiplicative.toAdd y := by
    intro β y
    rw [act_zpow, zpow_mul, zpow_natCast, unip_zpow (A ^ k) hU β]
  let K : Subgroup (Multiplicative ℤ) := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (k : ℤ))
  let H : Subgroup (TorusBundleGroup A) := Subgroup.comap rightHom K
  have hmemH : ∀ x : TorusBundleGroup A, x ∈ H →
      ∃ β : ℤ, x.right = Multiplicative.ofAdd ((k : ℤ) * β) := by
    intro x hx
    have hx' : Multiplicative.toAdd (rightHom x) ∈ AddSubgroup.zmultiples (k : ℤ) := hx
    obtain ⟨β, hβ⟩ := AddSubgroup.mem_zmultiples_iff.mp hx'
    refine ⟨β, ?_⟩
    rw [rightHom_eq_right] at hβ
    rw [← ofAdd_toAdd x.right, ← hβ, smul_eq_mul, mul_comm]
  have hcomm : ∀ (p q : TorusBundleGroup A) (βp βq : ℤ),
      p.right = Multiplicative.ofAdd ((k : ℤ) * βp) →
      q.right = Multiplicative.ofAdd ((k : ℤ) * βq) →
      ⁅p, q⁆ = inl (Multiplicative.ofAdd
        ((((A ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) - 1) *ᵥ
          (βp • Multiplicative.toAdd q.left - βq • Multiplicative.toAdd p.left))) := by
    intro p q βp βq hp hq
    rw [comm_formula]
    congr 1
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, toAdd_mul, toAdd_mul, toAdd_mul, toAdd_inv, toAdd_inv, hp, hq, hact, hact,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    abel
  let K1 : Subgroup (Multiplicative (Fin 2 → ℤ)) := AddSubgroup.toSubgroup
    (LinearMap.ker (Matrix.mulVecLin
      (((A ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) - 1))).toAddSubgroup
  let S1 : Subgroup (TorusBundleGroup A) := K1.map inl
  have hK1 : ∀ w : Fin 2 → ℤ,
      (((A ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) - 1) *ᵥ w = 0 →
      Multiplicative.ofAdd w ∈ K1 := by
    intro w hw
    have hw' : w ∈ LinearMap.ker (Matrix.mulVecLin
        (((A ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) - 1)) :=
      LinearMap.mem_ker.mpr hw
    exact hw'
  have hK1' : ∀ y : Multiplicative (Fin 2 → ℤ), y ∈ K1 →
      (((A ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) - 1) *ᵥ
        Multiplicative.toAdd y = 0 := by
    intro y hy
    have hy' : Multiplicative.toAdd y ∈ LinearMap.ker (Matrix.mulVecLin
        (((A ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) - 1)) := hy
    exact LinearMap.mem_ker.mp hy'
  have hHH : ∀ p ∈ H, ∀ q ∈ H, ⁅p, q⁆ ∈ S1 := by
    intro p hp q hq
    obtain ⟨βp, hβp⟩ := hmemH p hp
    obtain ⟨βq, hβq⟩ := hmemH q hq
    rw [hcomm p q βp βq hβp hβq]
    apply Subgroup.mem_map_of_mem
    apply hK1
    rw [Matrix.mulVec_mulVec, hU, Matrix.zero_mulVec]
  have hS1H : ∀ p ∈ S1, ∀ q ∈ H, ⁅p, q⁆ = 1 := by
    intro p hp q hq
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hp
    obtain ⟨βq, hβq⟩ := hmemH q hq
    have h0 : (inl y : TorusBundleGroup A).right = Multiplicative.ofAdd ((k : ℤ) * 0) := by
      rw [right_inl, mul_zero, ofAdd_zero]
    rw [hcomm _ q 0 βq h0 hβq, left_inl, zero_smul, zero_sub, Matrix.mulVec_neg,
      Matrix.mulVec_smul, hK1' y hy, smul_zero, neg_zero, ofAdd_zero, map_one]
  have h1 : H.lowerCentralSeries 1 ≤ S1 := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_le.mpr hHH
  have h2 : H.lowerCentralSeries 2 ≤ ⊥ := by
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono h1 le_rfl).trans ?_
    refine Subgroup.commutator_le.mpr fun p hp q hq => ?_
    rw [hS1H p hp q hq]
    exact Subgroup.one_mem _
  refine ⟨H, ⟨?_⟩, (Subgroup.isNilpotent_iff_lowerCentralSeries H).mpr ⟨2, le_bot_iff.mp h2⟩⟩
  show (Subgroup.comap rightHom
    (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (k : ℤ)))).index ≠ 0
  rw [Subgroup.index_comap_of_surjective _ rightHom_surjective, AddSubgroup.index_toSubgroup,
    Int.index_zmultiples]
  omega

end Mo471603

theorem OMA.solution : type_of% @OMA.S_mo_471603.main := by
  intro A
  refine ⟨Mo471603.solvable A, ⟨fun ⟨H, hH, hnil⟩ => ?_, Mo471603.virt_nil A⟩⟩
  by_contra hlt
  push Not at hlt
  exact Mo471603.not_nilpotent A hlt H hH hnil
