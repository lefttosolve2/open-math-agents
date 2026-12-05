import OMAStatements.S_arxiv_2310_12728

/-! The quaternion lines give rank-one coefficient operators on four dimensions.
A cotensor realization would force a central idempotent with incompatible
coefficients at the identity and involutions. -/
open scoped BigOperators
namespace OMA.S_arxiv_2310_12728

variable {k G V : Type} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V]

private def IsPartial (P : G → Module.End k V) : Prop :=
  (∑ g, P g) = 1 ∧
  (∀ a b, (∑ u, P a * P u * P (b⁻¹ * u)) = P a * P (b⁻¹ * a)) ∧
  ∀ a b, (∑ u, P u * P (a⁻¹ * u) * P b) = P (a * b) * P b

private def IsSimple (P : G → Module.End k V) : Prop :=
  Nontrivial V ∧
  ∀ U : Submodule k V, (∀ g x, x ∈ U → P g x ∈ U) → U = ⊥ ∨ U = ⊤

private def translate (g : G) (e : G → k) : G → k := fun h => e (g⁻¹ * h)

end OMA.S_arxiv_2310_12728
open scoped TensorProduct
open Coalgebra TensorProduct

namespace OMA.S_arxiv_2310_12728
noncomputable section

variable {k G V : Type} [Field k] [Group G] [Fintype G] [DecidableEq G]
  [AddCommGroup V] [Module k V]

private abbrev Alg (k G : Type) [Field k] [Group G] := MonoidAlgebra k G

private abbrev grp (g : G) : Alg k G := MonoidAlgebra.of k G g

private abbrev coeff (g : G) : Alg k G →ₗ[k] k := (MonoidAlgebra.basis G k).coord g

private lemma coeff_grp (g h : G) : coeff (k := k) g (grp h) = if h = g then 1 else 0 := by
  simp [Module.Basis.coord_apply, MonoidAlgebra.basis, Finsupp.single_apply, eq_comm]

private lemma group_comul (g : G) :
    comul (R := k) (grp (k := k) g) = grp g ⊗ₜ[k] grp g :=
  (MonoidAlgebra.isGroupLikeElem_of (R := k) (A := k) g).2

private lemma group_counit (g : G) : counit (R := k) (grp (k := k) g) = 1 :=
  (MonoidAlgebra.isGroupLikeElem_of (R := k) (A := k) g).1

private lemma group_antipode (g : G) :
    HopfAlgebra.antipode k (grp (k := k) g) = grp g⁻¹ := by
  simp [HopfAlgebra.antipode]

private lemma slice_tmul {X Y : Type} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (f : Y →ₗ[k] k) (v : X) (h : Y) :
    slice f (v ⊗ₜ[k] h) = f h • v := by simp [slice]

private lemma repr_group (h : Alg k G) : (∑ g, coeff g h • grp g) = h := by
  exact (MonoidAlgebra.basis G k).sum_equivFun h

private lemma repr_tensor (z : V ⊗[k] Alg k G) :
    (∑ g : G, slice (coeff g) z ⊗ₜ[k] grp g) = z := by
  induction z with
  | zero => simp
  | tmul v h =>
    simp_rw [slice_tmul, smul_tmul]
    rw [← tmul_sum, repr_group]
  | add x y hx hy =>
    simp_rw [map_add, add_tmul, Finset.sum_add_distrib, hx, hy]

private def makeCoact (P : G → Module.End k V) : V →ₗ[k] V ⊗[k] Alg k G :=
  ∑ g : G, (TensorProduct.mk k V (Alg k G)).flip (grp g) ∘ₗ P g

private lemma coact_apply (P : G → Module.End k V) (v : V) :
    makeCoact P v = ∑ g : G, P g v ⊗ₜ[k] grp g := by
  simp [makeCoact, LinearMap.sum_apply]

private lemma partial2_grp (a b : G) :
    partialLeft₂ (k := k) (H := Alg k G) (grp a ⊗ₜ[k] grp b) = grp a ⊗ₜ[k] grp (a * b⁻¹) := by
  simp [partialLeft₂, group_comul, group_antipode, ← map_mul]

private lemma partial3_grp (a b : G) :
    partialLeft₃ (k := k) (H := Alg k G) (grp a ⊗ₜ[k] grp b) = grp (a * b⁻¹) ⊗ₜ[k] grp b := by
  simp [partialLeft₃, group_comul, group_antipode, ← map_mul]

private lemma mulAnti_grp (a b : G) :
    mulAntipode (k := k) (H := Alg k G) (grp a ⊗ₜ[k] grp b) = grp (a * b⁻¹) := by
  simp [mulAntipode, group_antipode, ← map_mul]

private def divIndex (a : G) : G ≃ G :=
  { toFun := fun h => h⁻¹ * a
    invFun := fun b => a * b⁻¹
    left_inv := by intro; simp [mul_assoc]
    right_inv := by intro; simp [mul_assoc] }

set_option maxHeartbeats 1200000 in
private lemma coact_partial (P : G → Module.End k V) (hp : IsPartial P) :
    IsPartialCoaction (makeCoact P) := by
  rcases hp with ⟨h₁, h₂, h₃⟩
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [LinearMap.comp_apply, coact_apply, map_sum, slice_tmul, group_counit,
      one_smul, LinearMap.id_apply, ← LinearMap.sum_apply, h₁, Module.End.one_apply]
  · apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, twice, thrice, coact_apply, map_sum, LinearMap.rTensor_tmul,
      sum_tmul, tmul_sum, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
      partial2_grp, mulAnti_grp]
    let f (a b : G) (w : V) := (w ⊗ₜ[k] (grp a : Alg k G)) ⊗ₜ[k] (grp b : Alg k G)
    change (∑ c, ∑ a, f a (a * c⁻¹) (P a (P c v))) =
      ∑ c, ∑ u, ∑ a, f a (u * c⁻¹) (P a (P u (P c v)))
    calc
      _ = ∑ a, ∑ c, f a (a * c⁻¹) (P a (P c v)) := Finset.sum_comm
      _ = ∑ a, ∑ b, f a b (P a (P (b⁻¹ * a) v)) := by
        apply Finset.sum_congr rfl
        intro a _
        convert (Equiv.sum_comp (divIndex a)
          (fun c => f a (a * c⁻¹) (P a (P c v)))).symm using 1
        apply Finset.sum_congr rfl
        intro b _
        simp [divIndex, mul_assoc]
      _ = ∑ a, ∑ b, ∑ u, f a b (P a (P u (P (b⁻¹ * u) v))) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        have h := congrArg (fun L : Module.End k V => L v) (h₂ a b)
        simp only [LinearMap.sum_apply, Module.End.mul_apply] at h
        unfold f
        rw [← sum_tmul, ← sum_tmul, h]
      _ = ∑ a, ∑ u, ∑ b, f a b (P a (P u (P (b⁻¹ * u) v))) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ a, ∑ u, ∑ c, f a (u * c⁻¹) (P a (P u (P c v))) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro u _
        convert Equiv.sum_comp (divIndex u)
          (fun c => f a (u * c⁻¹) (P a (P u (P c v)))) using 1
        apply Finset.sum_congr rfl
        intro b _
        simp [divIndex, mul_assoc]
      _ = ∑ u, ∑ a, ∑ c, f a (u * c⁻¹) (P a (P u (P c v))) := Finset.sum_comm
      _ = ∑ u, ∑ c, ∑ a, f a (u * c⁻¹) (P a (P u (P c v))) := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  · apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, twice, thrice, coact_apply, map_sum, LinearMap.rTensor_tmul,
      sum_tmul, tmul_sum, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
      partial3_grp, mulAnti_grp]
    let f (a b : G) (w : V) := w ⊗ₜ[k] ((grp a : Alg k G) ⊗ₜ[k] (grp b : Alg k G))
    change (∑ b, ∑ a, f (a * b⁻¹) b (P a (P b v))) =
      ∑ b, ∑ c, ∑ u, f (u * c⁻¹) b (P u (P c (P b v)))
    apply Finset.sum_congr rfl
    intro b _
    calc
      _ = ∑ a, f a b (P (a * b) (P b v)) := by
        convert (Equiv.sum_comp (Equiv.mulRight b)
          (fun a => f (a * b⁻¹) b (P a (P b v)))).symm using 1
        apply Finset.sum_congr rfl
        intro a _
        simp
      _ = ∑ a, ∑ u, f a b (P u (P (a⁻¹ * u) (P b v))) := by
        apply Finset.sum_congr rfl
        intro a _
        have h := congrArg (fun L : Module.End k V => L v) (h₃ a b)
        simp only [LinearMap.sum_apply, Module.End.mul_apply] at h
        unfold f
        rw [← sum_tmul, h]
      _ = ∑ u, ∑ a, f a b (P u (P (a⁻¹ * u) (P b v))) := Finset.sum_comm
      _ = ∑ u, ∑ c, f (u * c⁻¹) b (P u (P c (P b v))) := by
        apply Finset.sum_congr rfl
        intro u _
        convert Equiv.sum_comp (divIndex u)
          (fun c => f (u * c⁻¹) b (P u (P c (P b v)))) using 1
        apply Finset.sum_congr rfl
        intro a _
        simp [divIndex, mul_assoc]
      _ = _ := Finset.sum_comm

private lemma coact_simple (P : G → Module.End k V) (hs : IsSimple P) :
    IsSimpleCoaction (makeCoact P) := by
  refine ⟨hs.1, ?_⟩
  intro U hU
  apply hs.2 U
  intro g v hv
  obtain ⟨z, hz⟩ := hU v hv
  have hx (y : U ⊗[k] Alg k G) : slice (coeff g) (U.subtype.rTensor (Alg k G) y) =
      U.subtype (slice (coeff g) y) := by
    induction y with
    | zero => simp
    | tmul u x => simp [slice_tmul]
    | add x y hx hy => simp [hx, hy]
  have he := hx z
  rw [hz, coact_apply, map_sum] at he
  simp only [slice_tmul, coeff_grp, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at he
  rw [he]
  exact (slice (coeff g) z).property

private lemma apply_slice {X Y A : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
    [Module k X] [Module k Y] [Module k A] (F : X →ₗ[k] Y) (f : A →ₗ[k] k)
    (z : X ⊗[k] A) : slice f (F.rTensor A z) = F (slice f z) := by
  induction z with
  | zero => simp
  | tmul x a => simp [slice_tmul]
  | add x y hx hy => simp [hx, hy]

private lemma associated_slice {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] (f : Alg k G →ₗ[k] k)
    (z : X ⊗[k] (Y ⊗[k] Alg k G)) :
    slice f ((TensorProduct.assoc k X Y (Alg k G)).symm z) =
      (slice f).lTensor X z := by
  induction z with
  | zero => simp
  | tmul x u =>
    induction u with
    | zero => simp
    | tmul y a => simp [slice_tmul, TensorProduct.tmul_smul]
    | add y a hy ha => simp [tmul_add, hy, ha]
  | add x y hx hy => simp [hx, hy]

private lemma slice_comul (a : Alg k G) (g : G) :
    slice (coeff g) (comul (R := k) a) = coeff g a • grp g := by
  induction a using MonoidAlgebra.induction_on with
  | of u =>
    rw [group_comul, slice_tmul, coeff_grp]
    split <;> simp_all
  | add x y hx hy => simp [hx, hy, add_smul]
  | smul r x hx => simp [hx, smul_smul]

private lemma subgroup_of_coideal (A : Subalgebra k (Alg k G))
    (hA : IsRightCoideal A) (a : Alg k G) (ha : a ∈ A)
    (g : G) (hg : coeff g a ≠ 0) : grp g ∈ A := by
  obtain ⟨z, hz⟩ := hA a ha
  have hh := apply_slice A.toSubmodule.subtype (coeff g) z
  rw [hz, slice_comul] at hh
  have h : coeff g a • (grp g : Alg k G) ∈ A := by rw [hh]; exact (slice (coeff g) z).property
  have he := A.smul_mem h (coeff g a)⁻¹
  rw [smul_smul, inv_mul_cancel₀ hg, one_smul] at he
  exact he

private def monomialSubgroup (A : Subalgebra k (Alg k G)) : Subgroup G where
  carrier := {g | grp g ∈ A}
  one_mem' := by
    change (MonoidAlgebra.of k G (1 : G)) ∈ A
    rw [map_one]
    exact A.one_mem
  mul_mem' := by
    intro a b ha hb
    change (MonoidAlgebra.of k G (a * b)) ∈ A
    rw [map_mul]
    exact A.mul_mem ha hb
  inv_mem' := by
    intro g hg
    have hp : 0 < orderOf g := orderOf_pos g
    have h : g⁻¹ = g ^ (orderOf g - 1) := by
      apply mul_left_cancel (a := g)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel (by omega), pow_orderOf_eq_one]
    change (MonoidAlgebra.of k G g⁻¹) ∈ A
    rw [h, map_pow]
    exact A.pow_mem hg _

private lemma collapsed_quotient (A : Subalgebra k (Alg k G)) (hA : IsRightCoideal A)
    {Q : Type} [AddCommGroup Q] [Module k Q] (q : Alg k G →ₗ[k] Q)
    (hker : q.ker = Submodule.span k
      {x | ∃ h a : Alg k G, a ∈ A ∧ counit (R := k) a = 0 ∧ x = h * a})
    (hq : ∀ g : G, q (grp g) = q (grp 1)) (g : G) : grp g ∈ A := by
  classical
  let S := monomialSubgroup A
  let f : Alg k G →ₗ[k] k :=
    (MonoidAlgebra.basis G k).constr k (fun r => if r ∈ S then 1 else 0)
  have hf (r : G) : f (grp r) = if r ∈ S then 1 else 0 :=
    (MonoidAlgebra.basis G k).constr_basis k _ r
  have hspan (a : Alg k G) (ha : a ∈ A) (r : G) :
      f (grp r * a) = (if r ∈ S then 1 else 0) * counit (R := k) a := by
    conv_lhs => rw [← repr_group a]
    conv_rhs => rw [← repr_group a]
    simp only [Finset.mul_sum, map_sum, map_smul, smul_eq_mul, group_counit, mul_one,
      mul_smul_comm, ← map_mul, hf]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : coeff h a = 0
    · simp [hh]
    · have hhS : h ∈ S := subgroup_of_coideal A hA a ha h hh
      have hiff : r * h ∈ S ↔ r ∈ S := by
        constructor
        · intro hr
          simpa using S.mul_mem hr (S.inv_mem hhS)
        · exact fun hr => S.mul_mem hr hhS
      rw [hiff, mul_comm]
  have hfker : q.ker ≤ f.ker := by
    rw [hker]
    apply Submodule.span_le.2
    rintro x ⟨h, a, ha, haz, rfl⟩
    change f (h * a) = 0
    induction h using MonoidAlgebra.induction_on with
    | of r => rw [hspan a ha r, haz, mul_zero]
    | add u v hu hv => simp [add_mul, hu, hv]
    | smul c u hu => simp [smul_mul_assoc, hu]
  have hz : grp g - grp (k := k) 1 ∈ q.ker := by
    change q (grp g - grp 1) = 0
    rw [map_sub, hq g, sub_self]
  have he : (if g ∈ S then (1 : k) else 0) = 1 := by
    have hh := hfker hz
    change f (grp g - grp 1) = 0 at hh
    rw [map_sub, sub_eq_zero, hf, hf, if_pos S.one_mem] at hh
    exact hh
  by_contra h
  rw [if_neg (show g ∉ S from h)] at he
  exact zero_ne_one he

private lemma coeff_left (g h : G) (e : Alg k G) :
    coeff h (grp g * e) = coeff (g⁻¹ * h) e := by
  change (MonoidAlgebra.single g 1 * e).coeff h = e.coeff (g⁻¹ * h)
  simpa only [one_mul] using
    (MonoidAlgebra.coeff_single_mul_eq_mul_coeff (x := e) (r := (1 : k)) (m := g) (m₁ := h)
      (g⁻¹ * h) (by intros; rw [eq_inv_mul_iff_mul_eq]))

private lemma coeff_mul_sum (e f : Alg k G) (g : G) :
    coeff g (e * f) = ∑ h, coeff h e * coeff (h⁻¹ * g) f := by
  conv_lhs => rw [← repr_group e]
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, coeff_left, smul_eq_mul]

private lemma coeff_conj (g h : G) (e : Alg k G) (hc : e * grp g = grp g * e) :
    coeff (g * h * g⁻¹) e = coeff h e := by
  have hh := congrArg (coeff (g * h)) hc
  rw [coeff_left] at hh
  simp only [inv_mul_cancel_left] at hh
  have he : coeff (g * h) (e * grp g) = coeff (g * h * g⁻¹) e := by
    change (e * MonoidAlgebra.single g 1).coeff (g * h) = e.coeff (g * h * g⁻¹)
    simpa only [mul_one] using
      (MonoidAlgebra.coeff_mul_single_eq_coeff_mul (x := e) (r := (1 : k))
        (m := g) (m₁ := g * h) (g * h * g⁻¹)
        (by intros; rw [eq_mul_inv_iff_mul_eq]))
  rwa [he] at hh

private lemma slice_after_left {W X : Type} [AddCommGroup W] [AddCommGroup X]
    [Module k W] [Module k X] (L : Alg k G →ₗ[k] X ⊗[k] Alg k G)
    (z : W ⊗[k] Alg k G) (g : G) (c : X)
    (h : ∀ u : G, slice (coeff g) (L (grp u)) = if u = g then c else 0) :
    (slice (coeff g)).lTensor W (L.lTensor W z) = slice (coeff g) z ⊗ₜ[k] c := by
  conv_lhs => rw [← repr_tensor z]
  simp only [map_sum, LinearMap.lTensor_tmul, h, tmul_ite, tmul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma slice_makeCoact (P : G → Module.End k V) (g : G) (v : V) :
    slice (coeff g) (makeCoact P v) = P g v := by
  simp only [coact_apply, map_sum, slice_tmul, coeff_grp, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma cotensor_obstruction (P : G → Module.End k V)
    (eigen : ∀ g, ∃ v : V, v ≠ 0 ∧ ∃ c : k, c ≠ 0 ∧ P g v = c • v) :
    ComesFromCotensor (makeCoact P) →
    ∃ (e : G → k) (F : V →ₗ[k] (G → k)), Function.Injective F ∧
      (∀ a b, e (a * b * a⁻¹) = e b) ∧
      (∀ g, (∑ u, e u * e (u⁻¹ * g)) = e g) ∧
      ∀ g v, F (P g v) = F v g • translate g e := by
  rintro ⟨e, A, hne, hidem, heA, hcent, hA, hmin, Q, _, _, _, q, hsurj, hker,
    W, _, _, σ, hε, hΔ, hsimple, F, hinj, hF_range, hF⟩
  let w (g : G) (v : V) : W := slice (coeff g) (F v)
  have hquot (g : G) (v : V) : σ (w g v) = w g v ⊗ₜ[k] q (grp g) := by
    have h := ((Set.ext_iff.mp hF_range (F v)).mp ⟨v, rfl⟩).2
    apply_fun fun z => slice (coeff g) ((TensorProduct.assoc k W Q (Alg k G)).symm z) at h
    rw [LinearEquiv.symm_apply_apply, apply_slice, associated_slice] at h
    rw [slice_after_left _ _ g (q (grp g))] at h
    · exact h
    · intro u
      simp only [LinearMap.comp_apply, group_comul, TensorProduct.map_tmul, LinearMap.id_apply,
        slice_tmul, coeff_grp, ite_smul, one_smul, zero_smul, CoalgHom.coe_toLinearMap]
      split <;> simp_all
  have hρ (g : G) (v : V) : F (P g v) = w g v ⊗ₜ[k] (grp g * e) := by
    have he := congrArg (slice (coeff g)) (hF v)
    rw [apply_slice, slice_makeCoact, associated_slice] at he
    rw [slice_after_left _ _ g (grp g * e)] at he
    · exact he
    · intro u
      simp only [LinearMap.comp_apply, group_comul, TensorProduct.map_tmul, LinearMap.id_apply,
        slice_tmul, coeff_grp, ite_smul, one_smul, zero_smul, RightMultiply, LinearMap.flip_apply,
        LinearMap.mul_apply']
      split <;> simp_all
  have hw (g : G) : ∃ v, w g v ≠ 0 := by
    obtain ⟨v, hv, c, hc, hcv⟩ := eigen g
    refine ⟨v, ?_⟩
    intro hz
    have he := hρ g v
    rw [hcv, map_smul, hz, zero_tmul] at he
    have hf0 := (smul_eq_zero.mp he).resolve_left hc
    apply hv (hinj (hf0.trans F.map_zero.symm))
  obtain ⟨v₀, hw₀⟩ := hw 1
  let w₀ := w 1 v₀
  let U := Submodule.span k {w₀}
  have hwU : w₀ ∈ U := Submodule.subset_span (by simp)
  have hstable (x : W) (hx : x ∈ U) : σ x ∈ LinearMap.range (U.subtype.rTensor Q) := by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨t • (⟨w₀, hwU⟩ : U) ⊗ₜ[k] q (grp 1), ?_⟩
    rw [← ht]
    change t • (w₀ ⊗ₜ[k] q (grp 1)) = σ (t • w₀)
    rw [map_smul, show σ w₀ = w₀ ⊗ₜ[k] q (grp 1) from hquot 1 v₀]
  have ht : U = ⊤ := (hsimple.2 U hstable).resolve_left (by
    intro h
    exact hw₀ (by simpa [h] using hwU))
  let L : k →ₗ[k] W := (LinearMap.id : k →ₗ[k] k).smulRight w₀
  have hL_inj : Function.Injective L := by
    intro a b hab
    apply sub_eq_zero.mp
    have h : (a - b) • w₀ = 0 := by change a • w₀ = b • w₀ at hab; rw [sub_smul, hab, sub_self]
    exact (smul_eq_zero.mp h).resolve_right hw₀
  have hL_surj : Function.Surjective L := by
    intro x
    have hx : x ∈ U := by rw [ht]; trivial
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨t, ht⟩
  let φ := (LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩).symm
  have hφ₀ : φ w₀ = 1 := by
    have hL₁ : L 1 = w₀ := by simp [L]
    rw [← hL₁]
    exact (LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩).symm_apply_apply 1
  have hq (g : G) : q (grp g) = q (grp 1) := by
    obtain ⟨v, hv⟩ := hw g
    have hmem : w g v ∈ U := by rw [ht]; trivial
    obtain ⟨t, ht'⟩ := Submodule.mem_span_singleton.mp hmem
    have htn : t ≠ 0 := by intro h; exact hv (by simpa [h] using ht'.symm)
    have hs := hquot g v
    rw [← ht', map_smul, hquot 1 v₀, smul_tmul'] at hs
    apply_fun fun z => TensorProduct.lid k Q (φ.toLinearMap.rTensor Q z) at hs
    simp only [LinearMap.rTensor_tmul, LinearEquiv.coe_coe, map_smul, hφ₀, smul_eq_mul,
      mul_one, TensorProduct.lid_tmul] at hs
    have hφ₁ : φ (w 1 v₀) = 1 := hφ₀
    rw [hφ₁, mul_one] at hs
    exact smul_right_injective Q htn hs.symm
  let F' : V →ₗ[k] (G → k) :=
    (MonoidAlgebra.basis G k).equivFun.toLinearMap ∘ₗ
      (TensorProduct.lid k (Alg k G)).toLinearMap ∘ₗ (φ.rTensor (Alg k G)).toLinearMap ∘ₗ F
  refine ⟨fun g => coeff g e, F', ?_, ?_, ?_, ?_⟩
  · exact (MonoidAlgebra.basis G k).equivFun.injective.comp
      ((TensorProduct.lid k (Alg k G)).injective.comp ((φ.rTensor (Alg k G)).injective.comp hinj))
  · intro a b
    exact coeff_conj a b e (hcent _ (collapsed_quotient A hA q.toLinearMap hker hq a))
  · intro g
    rw [← coeff_mul_sum e e g, hidem]
  · intro g v
    have hF' (x : V) (j : G) : F' x j = φ (w j x) := by
      change coeff j (TensorProduct.lid k (Alg k G) (φ.rTensor (Alg k G) (F x))) = φ (slice (coeff j) (F x))
      generalize F x = z
      induction z with
      | zero => simp
      | tmul y a => simp [slice_tmul, mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    funext j
    have hh := congrArg (φ.toLinearMap ∘ₗ slice (coeff j)) (hρ g v)
    simp only [LinearMap.comp_apply, slice_tmul, map_smul, coeff_left] at hh
    change φ (w j (P g v)) = coeff (g⁻¹ * j) e • φ (w g v) at hh
    simpa [hF', translate, smul_eq_mul, mul_comm] using hh

end
end OMA.S_arxiv_2310_12728

open scoped BigOperators
open Matrix
namespace OMA.S_arxiv_2310_12728

-- The twelve quaternion lines in the binary tetrahedral group.
private def Tetra := Fin 12

private instance : Fintype Tetra := inferInstanceAs (Fintype (Fin 12))
private instance : DecidableEq Tetra := inferInstanceAs (DecidableEq (Fin 12))

private def mulTable : Fin 12 → Fin 12 → Fin 12 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ![1, 0, 3, 2, 9, 11, 8, 10, 6, 4, 7, 5],
    ![2, 3, 0, 1, 10, 6, 5, 9, 11, 7, 4, 8],
    ![3, 2, 1, 0, 7, 8, 11, 4, 5, 10, 9, 6],
    ![4, 10, 7, 9, 11, 2, 1, 5, 3, 8, 6, 0],
    ![5, 8, 11, 6, 1, 10, 7, 3, 4, 2, 0, 9],
    ![6, 11, 8, 5, 3, 4, 9, 1, 10, 0, 2, 7],
    ![7, 9, 4, 10, 6, 1, 2, 8, 0, 5, 11, 3],
    ![8, 5, 6, 11, 2, 9, 4, 0, 7, 1, 3, 10],
    ![9, 7, 10, 4, 5, 3, 0, 11, 2, 6, 8, 1],
    ![10, 4, 9, 7, 8, 0, 3, 6, 1, 11, 5, 2],
    ![11, 6, 5, 8, 0, 7, 10, 2, 9, 3, 1, 4]]

private def invTable : Fin 12 → Fin 12 :=
  ![0, 1, 2, 3, 11, 10, 9, 8, 7, 6, 5, 4]

private def quaternionCoordinates : Fin 12 → Fin 4 → ZMod 5 :=
  ![![2, 0, 0, 0],
    ![0, 2, 0, 0],
    ![0, 0, 2, 0],
    ![0, 0, 0, 2],
    ![1, 1, 1, 1],
    ![1, 1, 1, -1],
    ![1, 1, -1, 1],
    ![1, 1, -1, -1],
    ![1, -1, 1, 1],
    ![1, -1, 1, -1],
    ![1, -1, -1, 1],
    ![1, -1, -1, -1]]

private instance : Group Tetra where
  mul := mulTable
  one := (0 : Fin 12)
  inv := invTable
  mul_assoc := by
    have h : ∀ a b c : Fin 12, mulTable (mulTable a b) c = mulTable a (mulTable b c) := by decide
    exact h
  one_mul := by
    have h : ∀ a : Fin 12, mulTable 0 a = a := by decide
    exact h
  mul_one := by
    have h : ∀ a : Fin 12, mulTable a 0 = a := by decide
    exact h
  inv_mul_cancel := by
    have h : ∀ a : Fin 12, mulTable (invTable a) a = 0 := by decide
    exact h

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev K := ZMod 5
private abbrev Quad := Fin 4 → K

private def frame (g : Tetra) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => 3 * quaternionCoordinates g i * quaternionCoordinates g j

end OMA.S_arxiv_2310_12728

namespace OMA.S_arxiv_2310_12728

private def ix (i : Fin 12) : Tetra := i
private def qvec (g : Tetra) : Quad := quaternionCoordinates g
private def pure (i : Fin 4) : Quad := Pi.single i 1
private def allOnes : Quad := fun _ => 1

private def P (g : Tetra) : Module.End K Quad := Matrix.toLinAlgEquiv' (frame g)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma frame_one : ∀ i j : Fin 4, (∑ g, frame g) i j = (1 : Matrix (Fin 4) (Fin 4) K) i j := by
  intro i j
  have h : ∀ ij : Fin 4 × Fin 4,
      (∑ g, frame g) ij.1 ij.2 = (1 : Matrix (Fin 4) (Fin 4) K) ij.1 ij.2 := by decide
  exact h (i, j)

private def signTable : Fin 12 → Fin 12 → Bool :=
  ![![false, false, false, false, false, false, false, false, false, false, false, false],
    ![false, true, false, true, true, true, true, true, false, false, false, false],
    ![false, true, true, false, true, true, false, false, true, true, false, false],
    ![false, false, true, true, true, false, true, false, true, false, true, false],
    ![false, true, true, true, true, false, false, false, false, false, false, false],
    ![false, true, true, false, false, true, false, true, false, false, false, false],
    ![false, true, false, true, false, false, true, false, false, false, true, false],
    ![false, true, false, false, false, false, true, true, false, false, false, true],
    ![false, false, true, true, false, false, false, false, true, true, false, false],
    ![false, false, true, false, false, true, false, false, false, true, false, true],
    ![false, false, false, true, false, false, false, false, true, false, true, true],
    ![false, false, false, false, false, false, false, true, false, true, true, true]]

private def dot (g h : Tetra) : K := qvec g ⬝ᵥ qvec h

private def rot (a : Tetra) : Matrix (Fin 4) (Fin 4) K :=
  let w := qvec a 0
  let x := qvec a 1
  let y := qvec a 2
  let z := qvec a 3
  (3 : K) • !![w, -x, -y, -z; x, w, -z, y; y, z, w, -x; z, -y, x, w]

private lemma quat_norm (g : Tetra) : dot g g = 4 := by
  revert g
  decide

private lemma dot_rot (a u : Tetra) : qvec u ⬝ᵥ (rot a *ᵥ qvec u) = (2 : K) * qvec a 0 := by
  have h : qvec u ⬝ᵥ (rot a *ᵥ qvec u) = (3 : K) * qvec a 0 * dot u u := by
    simp [dot, dotProduct, Matrix.mulVec, rot, Fin.sum_univ_four, smul_eq_mul]
    ring
  rw [h, quat_norm]
  rw [mul_comm (3 : K), mul_assoc, show (3 : K) * 4 = 2 by decide, mul_comm]

private def twistSign (a b : Tetra) : K :=
  if signTable a b then -1 else 1

private def rotateCoordinate (a b : Tetra) (i : Fin 4) : K :=
  rot a i 0 * qvec b 0 + rot a i 1 * qvec b 1 +
    rot a i 2 * qvec b 2 + rot a i 3 * qvec b 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private lemma rot_mul (a b : Tetra) :
    rot a *ᵥ qvec b = twistSign a b • qvec (a * b) := by
  have h (a' : Fin 12) :
      ∀ p : Tetra × Fin 4,
        rotateCoordinate (ix a') p.1 p.2 =
          twistSign (ix a') p.1 * qvec (ix a' * p.1) p.2 := by
    fin_cases a' <;> decide
  funext j
  simpa [ix, rotateCoordinate, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Pi.smul_apply, smul_eq_mul] using h a (b, j)

private lemma sign_sq (a b : Tetra) : twistSign a b * twistSign a b = 1 := by
  unfold twistSign
  split <;> simp

private lemma frame_outer (g : Tetra) :
    frame g = (3 : K) • Matrix.vecMulVec (qvec g) (qvec g) := by
  ext i j
  simp [frame, qvec, Matrix.vecMulVec_apply, mul_assoc]

private lemma pair_frame (a u : Tetra) :
    frame u * frame (a * u) =
      ((3 : K) * (2 * qvec a 0)) • (frame u * (rot a)ᵀ) := by
  have hdot := dot_rot a u
  rw [rot_mul, dotProduct_smul] at hdot
  change twistSign a u * dot u (a * u) = 2 * qvec a 0 at hdot
  have hl (i j : Fin 4) :
      (frame u * frame (a * u)) i j =
        (9 : K) * (qvec u i * dot u (a * u) * qvec (a * u) j) := by
    rw [frame_outer u, frame_outer (a * u)]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dot]
    ring
  have hrmat :
      frame u * (rot a)ᵀ =
        (3 : K) • Matrix.vecMulVec (qvec u) (rot a *ᵥ qvec u) := by
    rw [frame_outer, smul_mul_assoc, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  ext i j
  rw [hl, hrmat, rot_mul, ← hdot]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hs := sign_sq a u
  linear_combination (norm := ring_nf)
    -9 * qvec u i * dot u (a * u) * qvec (a * u) j * hs

private lemma sum_frame : (∑ g, frame g) = (1 : Matrix (Fin 4) (Fin 4) K) :=
  Matrix.ext frame_one

private lemma full_left (a b : Tetra) :
    (∑ u, frame a * frame u * frame (b⁻¹ * u)) =
      frame a * frame (b⁻¹ * a) := by
  simp_rw [mul_assoc, pair_frame b⁻¹, mul_smul_comm, ← Finset.smul_sum,
    ← Matrix.mul_sum, ← Matrix.sum_mul, sum_frame, Matrix.one_mul]

private lemma frame_transpose (g : Tetra) : (frame g)ᵀ = frame g := by
  rw [frame_outer, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

private lemma full_right (a b : Tetra) :
    (∑ u, frame u * frame (a⁻¹ * u) * frame b) =
      frame (a * b) * frame b := by
  have ht := congrArg Matrix.transpose (full_left b a⁻¹)
  simp only [Matrix.transpose_sum, Matrix.transpose_mul, frame_transpose,
    inv_inv, ← mul_assoc] at ht
  rw [← ht]
  convert (Equiv.sum_comp (Equiv.mulLeft a) (fun u : Tetra =>
    frame u * frame (a⁻¹ * u) * frame b)).symm using 1
  simp

private lemma p_partial : IsPartial (k := K) P := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4)) (Matrix.ext frame_one)
    simpa only [map_sum, map_one, P] using h
  · intro a b
    have h := congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4))
      (full_left a b)
    simpa only [map_sum, map_mul, P] using h
  · intro a b
    have h := congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4))
      (full_right a b)
    simpa only [map_sum, map_mul, P] using h

private def coordLabel (i : Fin 4) : Tetra := ix ⟨i, by omega⟩

private lemma pure_frame (i j k : Fin 4) :
    frame (coordLabel i) j k = if j = i ∧ k = i then 2 else 0 := by
  have h : ∀ ijk : Fin 4 × Fin 4 × Fin 4,
      frame (coordLabel ijk.1) ijk.2.1 ijk.2.2 =
        if ijk.2.1 = ijk.1 ∧ ijk.2.2 = ijk.1 then 2 else 0 := by decide
  exact h (i, j, k)

private lemma allones_frame (i j : Fin 4) : frame (ix 4) i j = 3 := by
  have h : ∀ ij : Fin 4 × Fin 4, frame (ix 4) ij.1 ij.2 = 3 := by decide
  exact h (i, j)

private lemma p_coord (i : Fin 4) (v : Quad) :
    P (coordLabel i) v = (2 * v i) • pure i := by
  ext j
  rw [P, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]
  simp only [pure_frame, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst j
    simp [pure, ite_mul]
  · simp [h, pure]

private lemma p_allones (i : Fin 4) : P (ix 4) (pure i) = (3 : K) • allOnes := by
  ext j
  rw [P, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]
  simp [allones_frame, pure, allOnes, Pi.single_apply, mul_ite]

private lemma remove_smul {V : Type} [AddCommGroup V] [Module K V]
    (W : Submodule K V) {c : K} (hc : c ≠ 0) {v : V} (hv : c • v ∈ W) : v ∈ W := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ hv

private lemma p_simple : IsSimple (k := K) P := by
  refine ⟨inferInstance, ?_⟩
  intro U hu
  by_cases hU : U = ⊥
  · exact Or.inl hU
  right
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have hn' : ∃ i : Fin 4, v i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i, hi⟩ := hn'
  have h2 : (2 : K) ≠ 0 := by decide
  have h3 : (3 : K) ≠ 0 := by decide
  have hpi : pure i ∈ U := by
    have hp := hu (coordLabel i) v hv
    rw [p_coord] at hp
    exact remove_smul U (mul_ne_zero h2 hi) hp
  have hAll : allOnes ∈ U := by
    have hp := hu (ix 4) (pure i) hpi
    rw [p_allones] at hp
    exact remove_smul U h3 hp
  have hpure (j : Fin 4) : pure j ∈ U := by
    have hp := hu (coordLabel j) allOnes hAll
    rw [p_coord] at hp
    exact remove_smul U (mul_ne_zero h2 one_ne_zero) hp
  apply Submodule.eq_top_iff'.2
  intro w
  have hsum : (∑ j, w j • pure j) = w := by
    ext j
    simp [pure, Pi.single_apply, mul_ite, Finset.sum_apply]
  rw [← hsum]
  exact U.sum_mem (fun j _ => U.smul_mem (w j) (hpure j))

private lemma q_self (g : Tetra) : P g (qvec g) = (2 : K) • qvec g := by
  have he : ∀ (g : Tetra) (i : Fin 4),
      (frame g *ᵥ qvec g) i = ((2 : K) • qvec g) i := by decide
  funext i
  exact he g i

private lemma q_nonzero (g : Tetra) : qvec g ≠ 0 := by
  revert g
  decide

private lemma one_ix : (1 : Tetra) = ix 0 := rfl

private lemma q_involutions (i : Fin 3) :
    P (ix ⟨(i : ℕ) + 1, by omega⟩) (qvec (1 : Tetra)) = 0 := by
  have he : ∀ (i : Fin 3) (j : Fin 4),
      (frame (ix ⟨(i : ℕ) + 1, by omega⟩) *ᵥ qvec (1 : Tetra)) j = 0 := by decide
  exact funext (he i)

private def centerVec (b c : K) (g : Tetra) : K :=
  (![2, 0, 0, 0, b, c, c, b, c, b, b, c] : Fin 12 → K) g

private lemma no_center_projection (b c : K) :
    ¬ (∀ g, (∑ u : Tetra, centerVec b c u * centerVec b c (u⁻¹ * g)) = centerVec b c g) := by
  revert b c
  decide

private lemma center_values (e : Tetra → K)
    (hc : ∀ a b : Tetra, e (a * b * a⁻¹) = e b)
    (he : e 1 = 2)
    (hi : ∀ i : Fin 3, e (ix ⟨(i : ℕ) + 1, by omega⟩) = 0) :
    e = centerVec (e (ix 4)) (e (ix 5)) := by
  funext g
  change Fin 12 at g
  fin_cases g
  · exact he
  · exact hi 0
  · exact hi 1
  · exact hi 2
  · rfl
  · rfl
  · exact hc (ix 1) (ix 5)
  · exact hc (ix 1) (ix 4)
  · exact hc (ix 2) (ix 5)
  · exact hc (ix 2) (ix 4)
  · exact hc (ix 3) (ix 4)
  · exact hc (ix 3) (ix 5)

private lemma coefficient_obstruction (e : Tetra → K) (F : Quad →ₗ[K] (Tetra → K))
    (hinj : Function.Injective F)
    (hcentre : ∀ a b : Tetra, e (a * b * a⁻¹) = e b)
    (hidem : ∀ g : Tetra, (∑ u, e u * e (u⁻¹ * g)) = e g)
    (hF : ∀ g v, F (P g v) = F v g • translate g e) : False := by
  have hnonzero (g : Tetra) : F (qvec g) ≠ 0 := by
    intro h
    apply q_nonzero g
    apply hinj
    simpa using h
  have hcoord (g : Tetra) : F (qvec g) g ≠ 0 := by
    intro h0
    have heq := hF g (qvec g)
    rw [q_self, map_smul, h0, zero_smul] at heq
    exact hnonzero g ((smul_eq_zero.mp heq).resolve_left (by decide))
  have he1 : e 1 = 2 := by
    have hh := congrFun (hF (1 : Tetra) (qvec 1)) 1
    rw [q_self, map_smul] at hh
    simp only [Pi.smul_apply, smul_eq_mul, translate, inv_mul_cancel] at hh
    exact mul_right_cancel₀ (hcoord 1) (by simpa [mul_comm] using hh.symm)
  have hei (i : Fin 3) : e (ix ⟨(i : ℕ) + 1, by omega⟩) = 0 := by
    let g := ix ⟨(i : ℕ) + 1, by omega⟩
    have hzero : F (qvec 1) g = 0 := by
      have hg := congrFun (hF g (qvec 1)) g
      rw [q_involutions, map_zero] at hg
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, translate, inv_mul_cancel, he1] at hg
      exact (mul_eq_zero.mp hg.symm).resolve_right (by decide)
    have hh := congrFun (hF (1 : Tetra) (qvec 1)) g
    rw [q_self, map_smul] at hh
    simp only [Pi.smul_apply, smul_eq_mul, hzero, mul_zero, translate, inv_one, one_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (hcoord 1)
  have hc := center_values e hcentre he1 hei
  rw [hc] at hidem
  exact no_center_projection _ _ hidem

end OMA.S_arxiv_2310_12728

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_12728.main) := by
  intro h
  open OMA.S_arxiv_2310_12728 in
  have he := h K inferInstance (Alg K Tetra) inferInstance inferInstance Quad
    inferInstance inferInstance inferInstance (makeCoact P) (coact_partial P p_partial)
    (coact_simple P p_simple)
  open OMA.S_arxiv_2310_12728 in
  obtain ⟨e, F, hi, hc, hee, hF⟩ := cotensor_obstruction P
    (fun g => ⟨qvec g, q_nonzero g, 2, by decide, q_self g⟩) he
  open OMA.S_arxiv_2310_12728 in
  exact coefficient_obstruction e F hi hc hee hF
