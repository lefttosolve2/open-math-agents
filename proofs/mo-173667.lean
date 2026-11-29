import OMAStatements.S_mo_173667
import Mathlib

open OMA.S_mo_173667

/-!
Proof. In the basis `T`, `g j m` is the Killing form `B (T j) (T m)` and `S i j m` is
`B ⁅T i, T j⁆ (T m)`, so `S` vanishes identically iff `B ⁅x, y⁆ z = 0` for all `x y z`.
If so, `L` is solvable by Cartan's criterion (Mathlib). Conversely, if `L` is solvable, base
change to an algebraic closure; there, by Lie's theorem and induction on the dimension of the
module, `ad x * ad y` is nilpotent for `y ∈ ⁅L, L⁆`, so its trace `B x y` vanishes.
-/

open LieModule LieAlgebra Module

universe u

namespace OMA.P_mo_173667

section AlgClosed

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [IsSolvable L]

lemma weight_lie_eq_zero {V : Type*} [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] (χ : Module.Dual K L) (v : V) (hv : v ∈ weightSpace V χ) (hv0 : v ≠ 0)
    (a b : L) : χ ⁅a, b⁆ = 0 := by
  rw [mem_weightSpace] at hv
  have h := hv ⁅a, b⁆
  rw [lie_lie, hv a, hv b, lie_smul, lie_smul, hv a, hv b, smul_smul, smul_smul, mul_comm,
    sub_self] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hv0

lemma weight_derived_eq_zero {V : Type*} [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] (χ : Module.Dual K L) (v : V) (hv : v ∈ weightSpace V χ) (hv0 : v ≠ 0)
    (y : L) (hy : y ∈ derivedSeries K L 1) : χ y = 0 := by
  have hy' : y ∈ Submodule.span K {⁅x, y⁆ | (x : L) (y : L)} := by
    rw [← coe_derivedSeries_one_eq]; exact hy
  refine Submodule.span_induction ?_ ?_ (fun u w _ _ hu hw ↦ ?_) (fun t u _ hu ↦ ?_) hy'
  · rintro - ⟨a, b, rfl⟩
    exact weight_lie_eq_zero χ v hv hv0 a b
  · simp
  · simp [hu, hw]
  · simp [hu]

lemma nilp_aux (n : ℕ) : ∀ (V : Type u) [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [FiniteDimensional K V], finrank K V = n →
    ∀ x : L, ∀ y ∈ derivedSeries K L 1, IsNilpotent (toEnd K L V x * toEnd K L V y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ _ _ hn x y hy
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable K L V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace V χ)
  have hv0' : v ≠ 0 := by simpa using hv0
  set W := weightSpace V χ
  have hlt : finrank K (V ⧸ W) < n := by
    have h1 := Submodule.finrank_quotient_add_finrank (R := K) W.toSubmodule
    have h2 : 0 < finrank K W.toSubmodule := by
      have : Nontrivial W.toSubmodule := hχ
      exact Module.finrank_pos
    change finrank K (V ⧸ W.toSubmodule) < n
    omega
  obtain ⟨k, hk⟩ := ih _ hlt (V ⧸ W) rfl x y hy
  refine ⟨k + 1, ?_⟩
  ext m
  set f := toEnd K L V x * toEnd K L V y
  have hcomm : (toEnd K L (V ⧸ W) x * toEnd K L (V ⧸ W) y).comp
      (LieSubmodule.Quotient.mk' W : V →ₗ[K] V ⧸ W) =
      (LieSubmodule.Quotient.mk' W : V →ₗ[K] V ⧸ W).comp f := by
    ext m
    simp [f]
  have hmem : (f ^ k) m ∈ W := by
    rw [← LieSubmodule.Quotient.mk_eq_zero]
    have := congrArg (fun g => g m) (Module.End.commute_pow_left_of_commute hcomm k)
    simp only [LinearMap.comp_apply] at this
    rw [hk] at this
    simpa using this.symm
  have hy0 : χ y = 0 := weight_derived_eq_zero χ v hv hv0' y hy
  rw [pow_succ', Module.End.mul_apply]
  rw [mem_weightSpace] at hmem
  simp [f, hmem y, hy0]

end AlgClosed

lemma killing_derived_algClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {L : Type*} [LieRing L] [LieAlgebra K L] [IsSolvable L] [FiniteDimensional K L]
    (x y : L) (hy : y ∈ derivedSeries K L 1) : killingForm K L x y = 0 := by
  have h1 := nilp_aux (finrank K L) L rfl x y hy
  have h2 := LinearMap.isNilpotent_trace_of_isNilpotent h1
  rw [killingForm, traceForm_apply_apply, ← Module.End.mul_eq_comp]
  exact h2.eq_zero

open scoped TensorProduct in
lemma killing_derived {K : Type*} [Field K] [CharZero K]
    {L : Type*} [LieRing L] [LieAlgebra K L] [IsSolvable L] [FiniteDimensional K L]
    (x y : L) (hy : y ∈ derivedSeries K L 1) : killingForm K L x y = 0 := by
  let A := AlgebraicClosure K
  have hy' : (1 : A) ⊗ₜ[K] y ∈ derivedSeries A (A ⊗[K] L) 1 := by
    rw [derivedSeries_baseChange]; exact Submodule.tmul_mem_baseChange_of_mem 1 hy
  have h := killing_derived_algClosed (K := A) (L := A ⊗[K] L) (1 ⊗ₜ x) _ hy'
  rw [killingForm, traceForm_baseChange] at h
  simpa using h

lemma main_iff {K : Type*} [Field K] [CharZero K]
    {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    (∀ x y z : L, killingForm K L ⁅x, y⁆ z = 0) ↔ IsSolvable L := by
  constructor
  · intro h
    apply isSolvable_of_killingForm_apply_lie_eq_zero (R := K)
    intro x y hy
    have hy' : y ∈ Submodule.span K {⁅x, y⁆ | (x : L) (y : L)} := by
      rw [← coe_derivedSeries_one_eq]; exact hy
    rw [traceForm_comm]
    refine Submodule.span_induction ?_ ?_ (fun u w _ _ hu hw ↦ ?_) (fun t u _ hu ↦ ?_) hy'
    · rintro - ⟨a, b, rfl⟩
      exact h a b x
    · simp
    · simp [hu, hw]
    · simp [hu]
  · intro hs x y z
    rw [traceForm_comm]
    exact killing_derived z ⁅x, y⁆
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))

section Basis

variable {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]

lemma C_antisymm (T : Module.Basis ι K L) (i j k : ι) : C T j i k = - C T i j k := by
  rw [C, C, ← lie_skew (T i) (T j), map_neg]
  simp

lemma killing_basis (T : Module.Basis ι K L) (a b : ι) [FiniteDimensional K L] :
    killingForm K L (T a) (T b) = ∑ i, ∑ k, C T b i k * C T a k i := by
  rw [killingForm, traceForm_apply_apply, LinearMap.trace_eq_matrix_trace K T, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, toEnd_apply_apply,
    toEnd_apply_apply]
  have h : ⁅T b, T i⁆ = ∑ k, T.repr ⁅T b, T i⁆ k • T k := (T.sum_repr _).symm
  rw [h, lie_sum]
  simp only [lie_smul, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, C]

lemma g_eq (T : Module.Basis ι K L) (j m : ι) [FiniteDimensional K L] :
    g T j m = killingForm K L (T j) (T m) := by
  rw [traceForm_comm, killing_basis, g]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [C_antisymm T i j k, C_antisymm T k m i]; ring

lemma S_eq (T : Module.Basis ι K L) (i j m : ι) [FiniteDimensional K L] :
    S T i j m = killingForm K L ⁅T i, T j⁆ (T m) := by
  simp only [S, g_eq]
  have h : ⁅T i, T j⁆ = ∑ k, T.repr ⁅T i, T j⁆ k • T k := (T.sum_repr _).symm
  conv_rhs => rw [h]
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, C]

lemma basis_induction (T : Module.Basis ι K L) {P : L → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : K) a, P a → P (c • a))
    (hT : ∀ i, P (T i)) (x : L) : P x := by
  have hx : x ∈ Submodule.span K (Set.range T) := by rw [T.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hT i
  | zero => exact h0
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsmul c a ha

lemma vanish_of_basis (T : Module.Basis ι K L)
    (h : ∀ i j m, killingForm K L ⁅T i, T j⁆ (T m) = 0) (x y z : L) :
    killingForm K L ⁅x, y⁆ z = 0 := by
  have h1 : ∀ j m, ∀ x : L, killingForm K L ⁅x, T j⁆ (T m) = 0 := by
    intro j m x
    refine basis_induction T (P := fun x => killingForm K L ⁅x, T j⁆ (T m) = 0) ?_ ?_ ?_
      (fun i => h i j m) x
    · simp
    · intro a b ha hb; simp [add_lie, ha, hb]
    · intro c a ha; simp [smul_lie, ha]
  have h2 : ∀ m, ∀ x y : L, killingForm K L ⁅x, y⁆ (T m) = 0 := by
    intro m x y
    refine basis_induction T (P := fun y => killingForm K L ⁅x, y⁆ (T m) = 0) ?_ ?_ ?_
      (fun j => h1 j m x) y
    · simp
    · intro a b ha hb; simp [lie_add, ha, hb]
    · intro c a ha; simp [lie_smul, ha]
  refine basis_induction T (P := fun z => killingForm K L ⁅x, y⁆ z = 0) ?_ ?_ ?_
    (fun m => h2 m x y) z
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro c a ha; simp [ha]

end Basis

end OMA.P_mo_173667

open OMA.P_mo_173667

theorem OMA.solution : type_of% @OMA.S_mo_173667.main := by
  intro K _ _ L _ _ _ _ ι _ T
  classical
  rw [← main_iff (K := K)]
  constructor
  · intro h x y z
    exact vanish_of_basis T (fun i j m => by rw [← S_eq]; exact h i j m) x y z
  · intro h i j m
    rw [S_eq]
    exact h _ _ _
