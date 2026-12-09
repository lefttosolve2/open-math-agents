import OMAStatements.S_mo_300592

open OMA.S_mo_300592 TensorProduct

namespace OMA.S_mo_300592

section aux
variable {M : Type} [AddCommGroup M] [Module ℝ M]

private abbrev Ev (M : Type) [AddCommGroup M] [Module ℝ M] : Subalgebra ℝ (ExteriorAlgebra ℝ M) :=
  Algebra.adjoin ℝ {x | ∃ a b : M, x = ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b}

private lemma ev_comm (e : M) {x : ExteriorAlgebra ℝ M} (hx : x ∈ Ev M) :
    ExteriorAlgebra.ι ℝ e * x = x * ExteriorAlgebra.ι ℝ e := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    have h1 := ExteriorAlgebra.ι_add_mul_swap (R := ℝ) e a
    have h2 := ExteriorAlgebra.ι_add_mul_swap (R := ℝ) e b
    have h1' : ExteriorAlgebra.ι ℝ e * ExteriorAlgebra.ι ℝ a
        = -(ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ e) := eq_neg_of_add_eq_zero_left h1
    have h2' : ExteriorAlgebra.ι ℝ e * ExteriorAlgebra.ι ℝ b
        = -(ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ e) := eq_neg_of_add_eq_zero_left h2
    rw [← mul_assoc, h1', neg_mul, mul_assoc, h2', mul_neg, neg_neg, mul_assoc]
  | algebraMap r => exact (Algebra.commutes r _).symm
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

private lemma contract_even (d : Module.Dual ℝ M) {x : ExteriorAlgebra ℝ M} (hx : x ∈ Ev M)
    (b : ExteriorAlgebra ℝ M) :
    CliffordAlgebra.contractLeft d (x * b)
      = CliffordAlgebra.contractLeft d x * b + x * CliffordAlgebra.contractLeft d b := by
  induction hx using Algebra.adjoin_induction generalizing b with
  | mem x hx =>
    obtain ⟨a, a', rfl⟩ := hx
    rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι]
    simp only [smul_mul_assoc, mul_sub, mul_smul_comm, ← mul_assoc, sub_mul, Algebra.algebraMap_eq_smul_one, mul_one]
    abel
  | algebraMap r =>
    rw [← Algebra.smul_def, map_smul, CliffordAlgebra.contractLeft_algebraMap, zero_mul, zero_add,
      Algebra.smul_def]
  | add x y _ _ hx hy => simp only [add_mul, map_add, hx, hy]; abel
  | mul x y _ _ hx hy =>
    have h1 := hx (y * b)
    have h2 := hy b
    have h3 := hx y
    rw [mul_assoc, h1, h2, h3]
    simp only [add_mul, mul_add, mul_assoc]
    abel

private noncomputable def Dj (e : M) (d : Module.Dual ℝ M) :
    ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M →ₗ[ℝ]
      ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M :=
  TensorProduct.map (LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ e)) (CliffordAlgebra.contractLeft d)

private abbrev P (M : Type) [AddCommGroup M] [Module ℝ M] :
    Submodule ℝ (ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M) :=
  Submodule.span ℝ {t | ∃ a ∈ Ev M, ∃ b ∈ Ev M, t = a ⊗ₜ[ℝ] b}

private lemma Dj_deriv (e : M) (d : Module.Dual ℝ M) {x : ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M}
    (hx : x ∈ P M) (y : ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M) :
    Dj e d (x * y) = Dj e d x * y + x * Dj e d y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d' =>
      simp only [Dj, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply, contract_even d hb]
      rw [TensorProduct.tmul_add, ← mul_assoc, ev_comm e ha, mul_assoc]
    | add y1 y2 h1 h2 => simp only [mul_add, map_add, h1, h2]; abel
  | zero => simp
  | add x1 x2 _ _ h1 h2 => simp only [add_mul, map_add, h1, h2]; abel
  | smul r x _ h => simp only [smul_mul_assoc, map_smul, h, smul_add]

private lemma P_mul {x y : ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M} (hx : x ∈ P M)
    (hy : y ∈ P M) : x * y ∈ P M := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, d, hd, rfl⟩ := hy
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.subset_span ⟨a * c, (Ev M).mul_mem ha hc, b * d, (Ev M).mul_mem hb hd, rfl⟩
    | zero => simp
    | add y1 y2 _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | zero => simp
  | add x1 x2 _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

private lemma one_mem_P : (1 : ExteriorAlgebra ℝ M ⊗[ℝ] ExteriorAlgebra ℝ M) ∈ P M := by
  rw [Algebra.TensorProduct.one_def]
  exact Submodule.subset_span ⟨1, (Ev M).one_mem, 1, (Ev M).one_mem, rfl⟩

end aux

end OMA.S_mo_300592

theorem OMA.solution : type_of% @OMA.S_mo_300592.main := by
  intro M _ _ _ R hR hB k
  have hRP : R ∈ OMA.S_mo_300592.P M := by
    refine Submodule.span_mono ?_ hR
    rintro t ⟨a, b, c, d, rfl⟩
    exact ⟨_, Algebra.subset_adjoin ⟨a, b, rfl⟩, _, Algebra.subset_adjoin ⟨c, d, rfl⟩, rfl⟩
  have hpow : ∀ k : ℕ, R ^ k ∈ OMA.S_mo_300592.P M := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact OMA.S_mo_300592.one_mem_P
    | succ k ih => rw [pow_succ']; exact OMA.S_mo_300592.P_mul hRP ih
  have hder : ∀ x ∈ OMA.S_mo_300592.P M, ∀ y,
      bianchiOp M (x * y) = bianchiOp M x * y + x * bianchiOp M y := by
    intro x hx y
    simp only [bianchiOp, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact OMA.S_mo_300592.Dj_deriv _ _ hx y
  induction k with
  | zero =>
    rw [pow_zero, Algebra.TensorProduct.one_def]
    simp [bianchiOp]
  | succ k ih =>
    rw [pow_succ', hder R hRP, hB, ih]
    simp
