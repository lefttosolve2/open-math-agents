import OMAStatements.S_mo_190833
import Mathlib

namespace OMA.P190833

open OMA.S_mo_190833

universe u v w

variable {G : Type u} {M : Type v} {N : Type w} [Group G] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

theorem diag_one (a : Representation ℚ G M) (b : Representation ℚ G N) (t : T M N) :
    diag a b 1 t = t := by
  simp [diag]

theorem diag_mul (a : Representation ℚ G M) (b : Representation ℚ G N) (g k : G) (t : T M N) :
    diag a b (g * k) t = diag a b g (diag a b k t) := by
  simp only [diag, map_mul]
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, TensorProduct.map_comp]
  rfl

/-- The forward map on the free level. -/
noncomputable def Phi (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    (G →₀ T M N) →ₗ[ℚ] (T M N ⧸ RS H a b) :=
  Finsupp.lsum ℚ (fun g => (RS H a b).mkQ ∘ₗ diag a b g)

theorem Phi_single (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N)
    (g : G) (t : T M N) :
    Phi H a b (Finsupp.single g t) = (RS H a b).mkQ (diag a b g t) := by
  simp [Phi]

theorem LS_le_ker (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    LS H a b ≤ LinearMap.ker (Phi H a b) := by
  change Submodule.span ℚ (setOf (LRel H a b)) ≤ _
  rw [Submodule.span_le]
  intro x hx
  have hx' : LRel H a b x := hx
  cases hx' with
  | inner h g t =>
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Phi_single]
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, diag_mul]
    exact Submodule.subset_span ⟨h, diag a b g t, rfl⟩
  | outer g k t =>
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Phi_single, diag_mul, sub_self]

/-- The backward map on the tensor level. -/
noncomputable def Psi (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    T M N →ₗ[ℚ] ((G →₀ T M N) ⧸ LS H a b) :=
  (LS H a b).mkQ ∘ₗ Finsupp.lsingle (1 : G)

theorem Psi_apply (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N)
    (t : T M N) :
    Psi H a b t = (LS H a b).mkQ (Finsupp.single (1 : G) t) := rfl

theorem RS_le_ker (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    RS H a b ≤ LinearMap.ker (Psi H a b) := by
  unfold RS
  rw [Submodule.span_le]
  rintro x ⟨h, t, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Psi_apply]
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h1 : Finsupp.single ((1 : G) * h.val) t - Finsupp.single (1 : G) (diag a b h.val t)
      ∈ LS H a b := Submodule.subset_span (LRel.outer 1 h.val t)
  have h2 : Finsupp.single (h.val * (1 : G)) t - Finsupp.single (1 : G) t ∈ LS H a b :=
    Submodule.subset_span (LRel.inner h 1 t)
  rw [one_mul] at h1
  rw [mul_one] at h2
  have h3 := Submodule.sub_mem _ h2 h1
  convert h3 using 1
  abel

theorem phi_psi (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    ((LS H a b).liftQ (Phi H a b) (LS_le_ker H a b)) ∘ₗ
      ((RS H a b).liftQ (Psi H a b) (RS_le_ker H a b)) = LinearMap.id := by
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun t => ?_
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.id_apply, Psi_apply, Phi_single, diag_one]

theorem psi_phi (H : Subgroup G) (a : Representation ℚ G M) (b : Representation ℚ G N) :
    ((RS H a b).liftQ (Psi H a b) (RS_le_ker H a b)) ∘ₗ
      ((LS H a b).liftQ (Phi H a b) (LS_le_ker H a b)) = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext
  intro g t
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.id_apply, Psi_apply, Phi_single]
  symm
  rw [Submodule.Quotient.eq]
  have h1 : Finsupp.single ((1 : G) * g) t - Finsupp.single (1 : G) (diag a b g t)
      ∈ LS H a b := Submodule.subset_span (LRel.outer 1 g t)
  rw [one_mul] at h1
  exact h1

end OMA.P190833

open OMA.S_mo_190833 OMA.P190833 in
theorem OMA.solution : type_of% @OMA.S_mo_190833.main := by
  intro G M N _ _ _ _ _ H a b
  refine ⟨LinearEquiv.ofLinearMap ((LS H a b).liftQ (Phi H a b) (LS_le_ker H a b))
    ((RS H a b).liftQ (Psi H a b) (RS_le_ker H a b)) (phi_psi H a b) (psi_phi H a b), ?_⟩
  intro g t
  simp only [LinearEquiv.coe_ofLinearMap, Submodule.mkQ_apply, Submodule.liftQ_apply, Phi_single]
