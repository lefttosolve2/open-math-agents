import OMAStatements.S_mo_190833

namespace OMA.P_mo_190833

open OMA.S_mo_190833

universe u v w

private lemma diag_one {G : Type u} {M : Type v} {N : Type w} [Group G]
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (a : Representation ℚ G M) (b : Representation ℚ G N) :
    diag a b 1 = LinearMap.id := by
  apply TensorProduct.ext'
  intro m n
  simp [diag, map_one]

private lemma diag_mul {G : Type u} {M : Type v} {N : Type w} [Group G]
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (a : Representation ℚ G M) (b : Representation ℚ G N) (g k : G) (t : T M N) :
    diag a b (g * k) t = diag a b g (diag a b k t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => simp [diag, map_mul]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

theorem solution : type_of% @OMA.S_mo_190833.main := by
  intro G M N _ _ _ _ _ H a b
  let f₀ : (G →₀ T M N) →ₗ[ℚ] (T M N ⧸ RS H a b) :=
    Finsupp.lsum ℚ fun g => (RS H a b).mkQ.comp (diag a b g)
  have hf₀_ker : LS H a b ≤ LinearMap.ker f₀ := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases hx with
    | inner h g t =>
      simp only [f₀, map_sub, Finsupp.lsum_single, LinearMap.comp_apply, diag_mul]
      rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨h, diag a b g t, rfl⟩
    | outer g k t =>
      simp only [f₀, map_sub, Finsupp.lsum_single, LinearMap.comp_apply, diag_mul, sub_self]
  let fwd : ((G →₀ T M N) ⧸ LS H a b) →ₗ[ℚ] (T M N ⧸ RS H a b) :=
    (LS H a b).liftQ f₀ hf₀_ker
  let g₀ : T M N →ₗ[ℚ] ((G →₀ T M N) ⧸ LS H a b) :=
    (LS H a b).mkQ.comp (Finsupp.lsingle 1)
  have hg₀_ker : RS H a b ≤ LinearMap.ker g₀ := by
    unfold RS
    rw [Submodule.span_le]
    rintro x ⟨h, t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [g₀, LinearMap.comp_apply, Finsupp.lsingle_apply, map_sub]
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have h1 : Finsupp.single (1 * h.val) t - Finsupp.single 1 (diag a b h.val t) ∈ LS H a b :=
      Submodule.subset_span (LRel.outer 1 h.val t)
    have h2 : Finsupp.single (h.val * 1) t - Finsupp.single 1 t ∈ LS H a b :=
      Submodule.subset_span (LRel.inner h 1 t)
    rw [one_mul] at h1
    rw [mul_one] at h2
    have hdiff : Finsupp.single 1 (diag a b h.val t) - Finsupp.single 1 t =
        (Finsupp.single h.val t - Finsupp.single 1 t) -
        (Finsupp.single h.val t - Finsupp.single 1 (diag a b h.val t)) := by abel
    rw [hdiff]
    exact Submodule.sub_mem _ h2 h1
  let bwd : (T M N ⧸ RS H a b) →ₗ[ℚ] ((G →₀ T M N) ⧸ LS H a b) :=
    (RS H a b).liftQ g₀ hg₀_ker
  have hcomp1 : fwd.comp bwd = LinearMap.id := by
    apply Submodule.linearMap_qext
    ext t
    simp [fwd, bwd, f₀, g₀, diag_one]
  have hcomp2 : bwd.comp fwd = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext
    intro t
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
      fwd, bwd, f₀, g₀]
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, Finsupp.lsum_single, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hout : Finsupp.single (1 * g) t - Finsupp.single 1 (diag a b g t) ∈ LS H a b :=
      Submodule.subset_span (LRel.outer 1 g t)
    rw [one_mul] at hout
    have hneg : Finsupp.single 1 (diag a b g t) - Finsupp.single g t =
        -(Finsupp.single g t - Finsupp.single 1 (diag a b g t)) := by abel
    rw [hneg]
    exact Submodule.neg_mem _ hout
  refine ⟨LinearEquiv.ofLinearMap fwd bwd hcomp1 hcomp2, ?_⟩
  intro g t
  simp [fwd, f₀]

end OMA.P_mo_190833

theorem OMA.solution : type_of% @OMA.S_mo_190833.main :=
  OMA.P_mo_190833.solution
