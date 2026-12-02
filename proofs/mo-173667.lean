import OMAStatements.S_mo_173667

namespace OMA.S_mo_173667

open scoped TensorProduct

private lemma g_eq_killingForm {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L]
    [Fintype ι] (T : Module.Basis ι K L) (j m : ι) :
    g T j m = killingForm K L (T j) (T m) := by
  classical
  have : FiniteDimensional K L := Module.Finite.of_basis T
  rw [killingForm, LieModule.traceForm_comm K L L (T j) (T m),
    LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace K T]
  rw [Matrix.trace, Matrix.diag]
  unfold g
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieModule.toEnd_apply_apply]
  have h1 : ⁅T j, T i⁆ = - ∑ k : ι, C T i j k • T k := by
    rw [← lie_skew (T i) (T j)]
    congr 1
    exact (T.sum_repr ⁅T i, T j⁆).symm
  rw [h1, lie_neg, lie_sum, ← Finset.sum_neg_distrib, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lie_smul, ← smul_neg, neg_lie, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

private lemma S_eq_killingForm {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L]
    [Fintype ι] (T : Module.Basis ι K L) (i j m : ι) :
    S T i j m = killingForm K L ⁅T i, T j⁆ (T m) := by
  unfold S
  simp_rw [g_eq_killingForm]
  conv_rhs => rw [← T.sum_repr ⁅T i, T j⁆]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, C]

private lemma trace_toEnd_lie_comp_eq_zero_of_isSolvable
    {A L' : Type} [Field A] [CharZero A] [IsAlgClosed A]
    [LieRing L'] [LieAlgebra A L'] [LieAlgebra.IsSolvable L']
    (x y z : L') :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module A V] [FiniteDimensional A V]
      [LieRingModule L' V] [LieModule A L' V],
      Module.finrank A V = n →
      LinearMap.trace A V ((LieModule.toEnd A L' V ⁅x, y⁆).comp (LieModule.toEnd A L' V z)) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ _ _ hn
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.mp hn
      have hf : (LieModule.toEnd A L' V ⁅x, y⁆).comp (LieModule.toEnd A L' V z) = 0 := by
        ext v; exact Subsingleton.elim _ _
      rw [hf, map_zero]
    · have hpos_n : 0 < Module.finrank A V := by omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos_n
      obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable A L' V
      obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace V χ)
      have hv_ne : v ≠ 0 := by
        intro hveq
        apply hv0
        exact Subtype.ext hveq
      have hv' : ∀ w : L', ⁅w, v⁆ = χ w • v := (LieModule.mem_weightSpace χ v).mp hv
      have hχ_lie : χ ⁅x, y⁆ = 0 := by
        have h1 : χ ⁅x, y⁆ • v = 0 := by
          calc
            χ ⁅x, y⁆ • v = ⁅⁅x, y⁆, v⁆ := (hv' ⁅x, y⁆).symm
            _ = ⁅x, ⁅y, v⁆⁆ - ⁅y, ⁅x, v⁆⁆ := eq_sub_of_add_eq (leibniz_lie x y v).symm
            _ = ⁅x, χ y • v⁆ - ⁅y, χ x • v⁆ := by rw [hv' y, hv' x]
            _ = χ y • (χ x • v) - χ x • (χ y • v) := by rw [lie_smul, lie_smul, hv' x, hv' y]
            _ = (χ y * χ x - χ x * χ y) • v := by rw [smul_smul, smul_smul, sub_smul]
            _ = 0 := by rw [mul_comm (χ y) (χ x), sub_self, zero_smul]
        exact (smul_eq_zero.mp h1).resolve_right hv_ne
      let N : LieSubmodule A L' V :=
        { toSubmodule := Submodule.span A {v}
          lie_mem := by
            intro w u hu
            change u ∈ Submodule.span A {v} at hu
            change ⁅w, u⁆ ∈ Submodule.span A {v}
            rw [Submodule.mem_span_singleton] at hu ⊢
            rcases hu with ⟨c, rfl⟩
            exact ⟨c * χ w, by rw [lie_smul, hv' w, smul_smul]⟩ }
      let f : V →ₗ[A] V := (LieModule.toEnd A L' V ⁅x, y⁆).comp (LieModule.toEnd A L' V z)
      have hker : N.toSubmodule ≤ LinearMap.ker f := by
        intro u hu
        rw [LinearMap.mem_ker]
        change u ∈ Submodule.span A {v} at hu
        rw [Submodule.mem_span_singleton] at hu
        rcases hu with ⟨c, rfl⟩
        simp only [f, LinearMap.comp_apply, LieModule.toEnd_apply_apply, lie_smul, hv' z,
          hv' ⁅x, y⁆, hχ_lie, zero_smul, smul_zero]
      let g : (V ⧸ N) →ₗ[A] V := N.toSubmodule.liftQ f hker
      have hg1 : g.comp N.toSubmodule.mkQ = f := Submodule.liftQ_mkQ N.toSubmodule f hker
      have hg2 : N.toSubmodule.mkQ.comp g =
          (LieModule.toEnd A L' (V ⧸ N) ⁅x, y⁆).comp (LieModule.toEnd A L' (V ⧸ N) z) := by
        apply LinearMap.ext
        intro q
        refine Submodule.Quotient.induction_on N.toSubmodule q fun w => ?_
        change N.toSubmodule.mkQ (g (Submodule.Quotient.mk w)) =
          ⁅⁅x, y⁆, ⁅z, LieSubmodule.Quotient.mk' N w⁆⁆
        rw [Submodule.liftQ_apply]
        change LieSubmodule.Quotient.mk' N ⁅⁅x, y⁆, ⁅z, w⁆⁆ =
          ⁅⁅x, y⁆, ⁅z, LieSubmodule.Quotient.mk' N w⁆⁆
        rw [LieModuleHom.map_lie, LieModuleHom.map_lie]
      have htr : LinearMap.trace A V f =
          LinearMap.trace A (V ⧸ N)
            ((LieModule.toEnd A L' (V ⧸ N) ⁅x, y⁆).comp (LieModule.toEnd A L' (V ⧸ N) z)) := by
        rw [← hg1, LinearMap.trace_comp_comm' g N.toSubmodule.mkQ, hg2]
      rw [htr]
      have hN_nontriv : Nontrivial N.toSubmodule :=
        nontrivial_of_ne ⟨v, Submodule.subset_span rfl⟩ 0 (by simp [hv_ne])
      have hN_pos : 0 < Module.finrank A N.toSubmodule := Module.finrank_pos
      have hadd := Submodule.finrank_quotient_add_finrank N.toSubmodule
      have hlt : Module.finrank A (V ⧸ N) < n := by
        change Module.finrank A (V ⧸ N.toSubmodule) < n
        omega
      exact ih (Module.finrank A (V ⧸ N)) hlt (V ⧸ N) rfl

private lemma killingForm_lie_eq_zero_of_isSolvable
    {K L : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsSolvable L] (x y z : L) :
    killingForm K L ⁅x, y⁆ z = 0 := by
  let A := AlgebraicClosure K
  suffices algebraMap K A (killingForm K L ⁅x, y⁆ z) = 0 by
    exact (map_eq_zero_iff (algebraMap K A) (algebraMap K A).injective).mp this
  rw [killingForm, LieModule.traceForm_apply_apply,
    ← LinearMap.trace_baseChange (S := A), LinearMap.baseChange_comp,
    ← LieModule.toEnd_baseChange, ← LieModule.toEnd_baseChange]
  have hlie : (1 : A) ⊗ₜ[K] ⁅x, y⁆ = ⁅(1 : A) ⊗ₜ[K] x, (1 : A) ⊗ₜ[K] y⁆ := by
    simp
  rw [hlie]
  exact trace_toEnd_lie_comp_eq_zero_of_isSolvable
    ((1 : A) ⊗ₜ[K] x) ((1 : A) ⊗ₜ[K] y) ((1 : A) ⊗ₜ[K] z)
    (Module.finrank A (A ⊗[K] L)) (A ⊗[K] L) rfl

private lemma w_main : ∀ (K : Type) [Field K] [CharZero K] (L : Type) [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L], ¬ LieAlgebra.IsSemisimple K L →
    ∀ (ι : Type) [Fintype ι] (T : Module.Basis ι K L),
      ((∀ i j m : ι, S T i j m = 0) ↔ LieAlgebra.IsSolvable L) := by
  intro K _ _ L _ _ _ _ ι _ T
  constructor
  · intro hS
    have hbasis : ∀ i j m : ι, killingForm K L ⁅T i, T j⁆ (T m) = 0 := by
      intro i j m
      rw [← S_eq_killingForm T i j m]
      exact hS i j m
    have hall : ∀ x y z : L, killingForm K L ⁅x, y⁆ z = 0 := by
      intro x y z
      rw [← T.sum_repr x, ← T.sum_repr y, ← T.sum_repr z]
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, LinearMap.coe_sum,
        Finset.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      refine Finset.sum_eq_zero fun j _ => ?_
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [hbasis i j m, mul_zero, mul_zero, mul_zero]
    refine LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := K) (L := L) ?_
    intro z w hw
    rw [killingForm, LieModule.traceForm_comm K L L z w]
    change killingForm K L w z = 0
    have hw' : w ∈ Submodule.span K { ⁅(a : L), (b : L)⁆ | (a : (⊤ : LieIdeal K L)) (b : (⊤ : LieIdeal K L)) } := by
      rw [← LieSubmodule.lieIdeal_oper_eq_linear_span]
      simpa [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal] using hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw'
    · rintro _ ⟨a, b, rfl⟩
      exact hall a b z
    · simp
    · intro u v _ _ hu hv
      rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
    · intro c u _ hu
      rw [map_smul, LinearMap.smul_apply, hu, smul_zero]
  · intro hsolv i j m
    rw [S_eq_killingForm T i j m]
    exact killingForm_lie_eq_zero_of_isSolvable (T i) (T j) (T m)

end OMA.S_mo_173667

theorem OMA.solution : type_of% @OMA.S_mo_173667.main := OMA.S_mo_173667.w_main
