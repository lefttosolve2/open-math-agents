import OMAStatements.S_mo_253906

/-!
# Proof of MO 253906: Functorial closure of a subfunctor / subgroup functor

Source: https://mathoverflow.net/questions/253906

We prove both parts of MO 253906 over an arbitrary field `k`:
1. For any affine scheme `G = Spec A` over `k` and any subfunctor `H ⊆ G`, the vanishing ideal
   `I = closureIdeal k A H` defines the smallest closed subscheme containing `H`. By the Yoneda
   identification `NatToA1 k A ≃ A` (`α ↦ α.app A (AlgHom.id k A)`), `ClosedPoints k A I R`
   coincides with `FunctorialClosure k A H R` for every `k`-algebra `R`, and also with
   `FunctorialClosureOverX k A H R` (using injectivity of `T →ₐ[k] R ⊗[k] T` when `Nontrivial R`,
   and triviality when `Subsingleton R`).
2. When `G = Spec A` is an affine group scheme over `k` and `H ≤ G` is a subgroup functor,
   `I` is automatically a Hopf ideal: `ε(I) = 0`, `S(I) ⊆ I`, and `(q ⊗ q)(Δ f) = 0` in
   `(A ⧸ I) ⊗[k] (A ⧸ I)` for all `f ∈ I` (proved via dual linear functionals and bases over `k`).
   Hence `Spec(A ⧸ I)` is a closed subgroup scheme of `G`, and therefore the smallest closed
   subgroup scheme containing `H`.
-/

namespace OMA_Proof_253906

open OMA.S_mo_253906
open scoped TensorProduct

universe u

section AffineClosure

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

private lemma closureIdeal_add_mem (H : Subfunctor k A) {a b : A}
    (ha : ∀ (S : Type u) [CommRing S] [Algebra k S] (h : A →ₐ[k] S), h ∈ H.pts S → h a = 0)
    (hb : ∀ (S : Type u) [CommRing S] [Algebra k S] (h : A →ₐ[k] S), h ∈ H.pts S → h b = 0) :
    ∀ (S : Type u) [CommRing S] [Algebra k S] (h : A →ₐ[k] S), h ∈ H.pts S → h (a + b) = 0 := by
  intro S _ _ h hh
  rw [map_add, ha S h hh, hb S h hh, add_zero]

private lemma closureIdeal_zero_mem (H : Subfunctor k A) :
    ∀ (S : Type u) [CommRing S] [Algebra k S] (h : A →ₐ[k] S), h ∈ H.pts S → h 0 = 0 := by
  intro S _ _ h _
  exact map_zero h

private lemma closureIdeal_smul_mem (H : Subfunctor k A) (c : A) {x : A}
    (hx : ∀ (S : Type u) [CommRing S] [Algebra k S] (h : A →ₐ[k] S), h ∈ H.pts S → h x = 0) :
    ∀ (S : Type u) [CommRing S] [Algebra k S] (h : A →ₐ[k] S), h ∈ H.pts S → h (c • x) = 0 := by
  intro S _ _ h hh
  rw [smul_eq_mul, map_mul, hx S h hh, mul_zero]

/-- The vanishing ideal of a subfunctor `H ⊆ Spec A`. -/
def closureIdeal (H : Subfunctor k A) : Ideal A :=
  { carrier := {a : A | ∀ (S : Type u) [CommRing S] [Algebra k S] (h : A →ₐ[k] S),
      h ∈ H.pts S → h a = 0}
    add_mem' := fun ha hb => closureIdeal_add_mem H ha hb
    zero_mem' := closureIdeal_zero_mem H
    smul_mem' := fun c _ hx => closureIdeal_smul_mem H c hx }

/-- Evaluation at `a ∈ A` as a natural transformation `Spec A ⇒ 𝔸¹_k`. -/
private def evalNat (a : A) : NatToA1 k A :=
  { app := fun _ _ _ g => g a
    natural := fun _ _ => rfl }

/-- Yoneda lemma for `NatToA1 k A`: every `α : Spec A ⇒ 𝔸¹_k` is evaluation at `α_A(id_A)`. -/
private lemma natToA1_eq_eval (α : NatToA1 k A)
    (R : Type u) [CommRing R] [Algebra k R] (g : A →ₐ[k] R) :
    α.app R g = g (α.app A (AlgHom.id k A)) := by
  have h := α.natural g (AlgHom.id k A)
  simpa [AlgHom.comp_id] using h

private lemma vec_dual_eq_zero {V : Type u} [AddCommGroup V] [Module k V] {v : V}
    (h : ∀ ℓ : V →ₗ[k] k, ℓ v = 0) : v = 0 := by
  let b := Module.Basis.ofVectorSpace k V
  apply b.ext_elem
  intro i
  rw [map_zero]
  exact h (b.coord i)

private lemma exists_linear_functional_one {R : Type u} [CommRing R] [Algebra k R] [Nontrivial R] :
    ∃ ℓ : R →ₗ[k] k, ℓ 1 = 1 := by
  have hne : (1 : R) ≠ 0 := one_ne_zero
  have hex : ∃ ℓ : R →ₗ[k] k, ℓ 1 ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (vec_dual_eq_zero hall)
  rcases hex with ⟨ℓ, hℓ⟩
  refine ⟨(ℓ 1)⁻¹ • ℓ, ?_⟩
  simp [hℓ]

private lemma includeRight_injective {R T : Type u}
    [CommRing R] [Algebra k R] [CommRing T] [Algebra k T] [Nontrivial R] :
    Function.Injective (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := T)) := by
  obtain ⟨ℓ, hℓ⟩ := exists_linear_functional_one (k := k) (R := R)
  intro t₁ t₂ ht
  let proj : R ⊗[k] T →ₗ[k] T :=
    (TensorProduct.lid k T).toLinearMap.comp (TensorProduct.map ℓ LinearMap.id)
  have hproj : ∀ t : T, proj (Algebra.TensorProduct.includeRight t) = t := by
    intro t
    change TensorProduct.lid k T (TensorProduct.map ℓ LinearMap.id ((1 : R) ⊗ₜ[k] t)) = t
    rw [TensorProduct.map_tmul, LinearMap.id_apply, hℓ, TensorProduct.lid_tmul, one_smul]
  have h := congrArg proj ht
  rwa [hproj t₁, hproj t₂] at h

lemma H_subset_closure (H : Subfunctor k A)
    (R : Type u) [CommRing R] [Algebra k R] :
    H.pts R ⊆ ClosedPoints k A (closureIdeal H) R := by
  intro g hg a ha
  exact ha R g hg

lemma closure_minimal (H : Subfunctor k A) (J : Ideal A)
    (hJ : ∀ (R : Type u) [CommRing R] [Algebra k R], H.pts R ⊆ ClosedPoints k A J R)
    (R : Type u) [CommRing R] [Algebra k R] :
    ClosedPoints k A (closureIdeal H) R ⊆ ClosedPoints k A J R := by
  intro g hg a ha
  apply hg a
  intro S _ _ h hh
  exact hJ S hh a ha

lemma closedPoints_eq_functorialClosure (H : Subfunctor k A)
    (R : Type u) [CommRing R] [Algebra k R] :
    ClosedPoints k A (closureIdeal H) R = FunctorialClosure k A H R := by
  ext g
  constructor
  · intro hg α hα
    rw [natToA1_eq_eval α R g]
    apply hg (α.app A (AlgHom.id k A))
    intro S _ _ h hh
    rw [← natToA1_eq_eval α S h]
    exact hα S h hh
  · intro hg a ha
    exact hg (evalNat a) (fun S _ _ h hh => ha S h hh)

lemma closedPoints_eq_functorialClosureOverX (H : Subfunctor k A)
    (R : Type u) [CommRing R] [Algebra k R] :
    ClosedPoints k A (closureIdeal H) R = FunctorialClosureOverX k A H R := by
  ext g
  constructor
  · intro hg α hα
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · exact Subsingleton.elim _ 0
    · rw [natToA1_eq_eval α R g]
      apply hg (α.app A (AlgHom.id k A))
      intro T _ _ h hh
      let φ : R →ₐ[k] R ⊗[k] T := Algebra.TensorProduct.includeLeft
      let ι : T →ₐ[k] R ⊗[k] T := Algebra.TensorProduct.includeRight
      have hιh : ι.comp h ∈ H.pts (R ⊗[k] T) := H.map_mem ι h hh
      have h0 : α.app (R ⊗[k] T) (ι.comp h) = 0 := hα (R ⊗[k] T) φ (ι.comp h) hιh
      rw [α.natural ι h, natToA1_eq_eval α T h] at h0
      apply includeRight_injective (k := k) (R := R) (T := T)
      simpa [ι] using h0
  · intro hg a ha
    exact hg (evalNat a) (fun S _ _ _ h hh => ha S h hh)

end AffineClosure

section GroupClosure

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

private lemma tensor_dual_eq_zero {V W : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {z : V ⊗[k] W}
    (h : ∀ (ℓ₁ : V →ₗ[k] k) (ℓ₂ : W →ₗ[k] k),
      TensorProduct.lid k k (TensorProduct.map ℓ₁ ℓ₂ z) = 0) :
    z = 0 := by
  let bV := Module.Basis.ofVectorSpace k V
  let bW := Module.Basis.ofVectorSpace k W
  let b := bV.tensorProduct bW
  apply b.ext_elem
  intro p
  rw [map_zero]
  have heq : b.coord p =
      (TensorProduct.lid k k).toLinearMap.comp
        (TensorProduct.map (bV.coord p.1) (bW.coord p.2)) := by
    apply TensorProduct.ext'
    intro v w
    change b.repr (v ⊗ₜ[k] w) p =
      TensorProduct.lid k k (TensorProduct.map (bV.coord p.1) (bW.coord p.2) (v ⊗ₜ[k] w))
    rw [Module.Basis.tensorProduct_repr_tmul_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      smul_eq_mul, mul_comm]
    rfl
  change b.coord p z = 0
  rw [heq]
  exact h (bV.coord p.1) (bW.coord p.2)

private lemma mulPts_includeLeft_includeRight {R₁ R₂ : Type u}
    [CommRing R₁] [Algebra k R₁] [CommRing R₂] [Algebra k R₂]
    (Δ : A →ₐ[k] A ⊗[k] A) (h₁ : A →ₐ[k] R₁) (h₂ : A →ₐ[k] R₂) :
    mulPts Δ (Algebra.TensorProduct.includeLeft.comp h₁)
      (Algebra.TensorProduct.includeRight.comp h₂) =
      (Algebra.TensorProduct.map h₁ h₂).comp Δ := by
  ext a
  change Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft.comp h₁)
      (Algebra.TensorProduct.includeRight.comp h₂) (fun _ _ => Commute.all _ _) (Δ a) =
    Algebra.TensorProduct.map h₁ h₂ (Δ a)
  refine TensorProduct.induction_on (Δ a) ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro x y
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul]
    change ((h₁ x) ⊗ₜ[k] (1 : R₂)) * ((1 : R₁) ⊗ₜ[k] (h₂ y)) = (h₁ x) ⊗ₜ[k] (h₂ y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

private lemma lift_comp_map_quot {I : Ideal A} {R : Type u} [CommRing R] [Algebra k R]
    (g₁ g₂ : A →ₐ[k] R) (hg₁ : ∀ a ∈ I, g₁ a = 0) (hg₂ : ∀ a ∈ I, g₂ a = 0) (t : A ⊗[k] A) :
    let q := Ideal.Quotient.mkₐ k I
    let gb₁ := Ideal.Quotient.liftₐ I g₁ hg₁
    let gb₂ := Ideal.Quotient.liftₐ I g₂ hg₂
    Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _) t =
      Algebra.TensorProduct.lift gb₁ gb₂ (fun _ _ => Commute.all _ _)
        (TensorProduct.map q.toLinearMap q.toLinearMap t) := by
  dsimp only
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · rw [map_zero, map_zero, map_zero]
  · intro x y
    rw [TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    rfl
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]

private lemma map_comp_map_quot {I : Ideal A} {R₁ R₂ : Type u}
    [CommRing R₁] [Algebra k R₁] [CommRing R₂] [Algebra k R₂]
    (h₁ : A →ₐ[k] R₁) (h₂ : A →ₐ[k] R₂)
    (hh₁ : ∀ a ∈ I, h₁ a = 0) (hh₂ : ∀ a ∈ I, h₂ a = 0) (t : A ⊗[k] A) :
    let q := Ideal.Quotient.mkₐ k I
    let hb₁ := Ideal.Quotient.liftₐ I h₁ hh₁
    let hb₂ := Ideal.Quotient.liftₐ I h₂ hh₂
    Algebra.TensorProduct.map h₁ h₂ t =
      TensorProduct.map hb₁.toLinearMap hb₂.toLinearMap
        (TensorProduct.map q.toLinearMap q.toLinearMap t) := by
  dsimp only
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · rw [map_zero, map_zero, map_zero]
  · intro x y
    rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
    rfl
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]

private lemma lid_map_left_comp {V W R : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup R] [Module k R]
    (f : W →ₗ[k] R) (ℓ : V →ₗ[k] k) (z : V ⊗[k] W) :
    f (TensorProduct.lid k W (TensorProduct.map ℓ LinearMap.id z)) =
      TensorProduct.lid k R
        (TensorProduct.map ℓ LinearMap.id (TensorProduct.map LinearMap.id f z)) := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp
  · intro v w
    simp [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_smul]
  · intro x y hx hy
    simp [map_add, hx, hy]

private lemma eval_swap_tensor {V W R : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup R] [Module k R]
    (f : V →ₗ[k] R) (ℓ₁ : R →ₗ[k] k) (ℓ₂ : W →ₗ[k] k) (z : V ⊗[k] W) :
    ℓ₁ (f (TensorProduct.rid k V (TensorProduct.map LinearMap.id ℓ₂ z))) =
      ℓ₂ (TensorProduct.lid k W (TensorProduct.map (ℓ₁.comp f) LinearMap.id z)) := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp
  · intro v w
    simp [TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul, map_smul,
      smul_eq_mul, mul_comm]
  · intro x y hx hy
    simp [map_add, hx, hy]

private lemma lid_map_eq_eval_rid {V W : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ℓ₁ : V →ₗ[k] k) (ℓ₂ : W →ₗ[k] k) (z : V ⊗[k] W) :
    TensorProduct.lid k k (TensorProduct.map ℓ₁ ℓ₂ z) =
      ℓ₁ (TensorProduct.rid k V (TensorProduct.map LinearMap.id ℓ₂ z)) := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp
  · intro v w
    simp [TensorProduct.map_tmul, TensorProduct.rid_tmul, TensorProduct.lid_tmul, map_smul,
      smul_eq_mul, mul_comm]
  · intro x y hx hy
    simp [map_add, hx, hy]

private lemma comul_quot_eq_zero (G : AffineGroupScheme k A) (H : SubgroupFunctor G)
    {f : A} (hf : f ∈ closureIdeal H.toSubfunctor) :
    let I := closureIdeal H.toSubfunctor
    let q := Ideal.Quotient.mkₐ k I
    TensorProduct.map q.toLinearMap q.toLinearMap (G.Δ f) = 0 := by
  set I := closureIdeal H.toSubfunctor
  set q := Ideal.Quotient.mkₐ k I
  set z : (A ⧸ I) ⊗[k] (A ⧸ I) := TensorProduct.map q.toLinearMap q.toLinearMap (G.Δ f)
  have hpair : ∀ (R₁ : Type u) [CommRing R₁] [Algebra k R₁] (h₁ : A →ₐ[k] R₁) (hh₁ : h₁ ∈ H.pts R₁)
      (R₂ : Type u) [CommRing R₂] [Algebra k R₂] (h₂ : A →ₐ[k] R₂) (hh₂ : h₂ ∈ H.pts R₂),
      let hb₁ := Ideal.Quotient.liftₐ I h₁ (fun a ha => ha R₁ h₁ hh₁)
      let hb₂ := Ideal.Quotient.liftₐ I h₂ (fun a ha => ha R₂ h₂ hh₂)
      TensorProduct.map hb₁.toLinearMap hb₂.toLinearMap z = 0 := by
    intro R₁ _ _ h₁ hh₁ R₂ _ _ h₂ hh₂
    dsimp only
    rw [← map_comp_map_quot (I := I) h₁ h₂ (fun a ha => ha R₁ h₁ hh₁)
      (fun a ha => ha R₂ h₂ hh₂) (G.Δ f)]
    let ι₁ : R₁ →ₐ[k] R₁ ⊗[k] R₂ := Algebra.TensorProduct.includeLeft
    let ι₂ : R₂ →ₐ[k] R₁ ⊗[k] R₂ := Algebra.TensorProduct.includeRight
    have hL : ι₁.comp h₁ ∈ H.pts (R₁ ⊗[k] R₂) := H.map_mem ι₁ h₁ hh₁
    have hR : ι₂.comp h₂ ∈ H.pts (R₁ ⊗[k] R₂) := H.map_mem ι₂ h₂ hh₂
    have hmul : mulPts G.Δ (ι₁.comp h₁) (ι₂.comp h₂) ∈ H.pts (R₁ ⊗[k] R₂) :=
      H.mul_mem (R₁ ⊗[k] R₂) _ _ hL hR
    have h0 := hf (R₁ ⊗[k] R₂) _ hmul
    rw [mulPts_includeLeft_includeRight G.Δ h₁ h₂] at h0
    exact h0
  have hu_zero : ∀ (R₁ : Type u) [CommRing R₁] [Algebra k R₁]
      (h₁ : A →ₐ[k] R₁) (hh₁ : h₁ ∈ H.pts R₁) (ℓ₁ : R₁ →ₗ[k] k),
      let hb₁ := Ideal.Quotient.liftₐ I h₁ (fun a ha => ha R₁ h₁ hh₁)
      TensorProduct.lid k (A ⧸ I)
        (TensorProduct.map (ℓ₁.comp hb₁.toLinearMap) LinearMap.id z) = 0 := by
    intro R₁ _ _ h₁ hh₁ ℓ₁
    dsimp only
    set hb₁ := Ideal.Quotient.liftₐ I h₁ (fun a ha => ha R₁ h₁ hh₁)
    set u : A ⧸ I :=
      TensorProduct.lid k (A ⧸ I) (TensorProduct.map (ℓ₁.comp hb₁.toLinearMap) LinearMap.id z)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u
    have haI : a ∈ I := by
      intro R₂ _ _ h₂ hh₂
      set hb₂ := Ideal.Quotient.liftₐ I h₂ (fun b hb => hb R₂ h₂ hh₂)
      have hEq : h₂ a = hb₂.toLinearMap u := by
        rw [← ha]
        rfl
      rw [hEq]
      have hcomp :
          TensorProduct.map (ℓ₁.comp hb₁.toLinearMap) LinearMap.id z =
            TensorProduct.map ℓ₁ LinearMap.id
              (TensorProduct.map hb₁.toLinearMap LinearMap.id z) :=
        TensorProduct.induction_on z (by simp) (fun _ _ => by simp)
          (fun _ _ hx hy => by simp [hx, hy])
      have hcomm :
          TensorProduct.map LinearMap.id hb₂.toLinearMap
              (TensorProduct.map hb₁.toLinearMap LinearMap.id z) =
            TensorProduct.map hb₁.toLinearMap hb₂.toLinearMap z :=
        TensorProduct.induction_on z (by simp) (fun _ _ => by simp)
          (fun _ _ hx hy => by simp [hx, hy])
      change hb₂.toLinearMap (TensorProduct.lid k (A ⧸ I)
        (TensorProduct.map (ℓ₁.comp hb₁.toLinearMap) LinearMap.id z)) = 0
      rw [hcomp, lid_map_left_comp hb₂.toLinearMap ℓ₁ _, hcomm,
        hpair R₁ h₁ hh₁ R₂ h₂ hh₂, map_zero, map_zero]
    rw [← ha]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr haI
  have hw_zero : ∀ ℓ₂ : (A ⧸ I) →ₗ[k] k,
      TensorProduct.rid k (A ⧸ I) (TensorProduct.map LinearMap.id ℓ₂ z) = 0 := by
    intro ℓ₂
    set w : A ⧸ I := TensorProduct.rid k (A ⧸ I) (TensorProduct.map LinearMap.id ℓ₂ z)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective w
    have haI : a ∈ I := by
      intro R₁ _ _ h₁ hh₁
      set hb₁ := Ideal.Quotient.liftₐ I h₁ (fun b hb => hb R₁ h₁ hh₁)
      have hEq : h₁ a = hb₁.toLinearMap w := by
        rw [← ha]
        rfl
      rw [hEq]
      apply vec_dual_eq_zero (k := k)
      intro ℓ₁
      rw [eval_swap_tensor hb₁.toLinearMap ℓ₁ ℓ₂ z, hu_zero R₁ h₁ hh₁ ℓ₁, map_zero]
    rw [← ha]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr haI
  apply tensor_dual_eq_zero (k := k)
  intro ℓ₁ ℓ₂
  rw [lid_map_eq_eval_rid ℓ₁ ℓ₂ z, hw_zero ℓ₂, map_zero]

lemma isClosedSubgroupScheme_closure (G : AffineGroupScheme k A) (H : SubgroupFunctor G) :
    IsClosedSubgroupScheme G (closureIdeal H.toSubfunctor) := by
  intro R _ _
  refine ⟨?_, ?_, ?_⟩
  · exact H_subset_closure H.toSubfunctor R (H.one_mem R)
  · intro g₁ g₂ hg₁ hg₂ f hf
    change Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _) (G.Δ f) = 0
    rw [lift_comp_map_quot g₁ g₂ hg₁ hg₂ (G.Δ f), comul_quot_eq_zero G H hf, map_zero]
  · intro g hg f hf
    apply hg (G.S f)
    intro S _ _ h hh
    exact hf S (invPts G.S h) (H.inv_mem S h hh)

end GroupClosure

end OMA_Proof_253906

open OMA.S_mo_253906 OMA_Proof_253906

theorem OMA.solution : type_of% @OMA.S_mo_253906.main := by
  constructor
  · intro k A _ _ _ H
    exact ⟨closureIdeal H, H_subset_closure H, closure_minimal H,
      closedPoints_eq_functorialClosure H, closedPoints_eq_functorialClosureOverX H⟩
  · intro k A _ _ _ G H
    exact ⟨closureIdeal H.toSubfunctor, isClosedSubgroupScheme_closure G H,
      H_subset_closure H.toSubfunctor,
      fun J _ hJ => closure_minimal H.toSubfunctor J hJ,
      closedPoints_eq_functorialClosure H.toSubfunctor,
      closedPoints_eq_functorialClosureOverX H.toSubfunctor⟩
