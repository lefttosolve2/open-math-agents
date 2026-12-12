import OMAStatements.S_mo_346179
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_346179
open scoped TensorProduct

private noncomputable def coproductInl (R : Type*) [CommRing R] {I : Type*} (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (i : I) :
    A i →ₐ[R] algCoproduct R A where
  toFun a := Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A)) (MvPolynomial.X ⟨i, a⟩)
  map_one' := by
    have h : MvPolynomial.X ⟨i, algebraMap R (A i) (1 : R)⟩ - MvPolynomial.C (1 : R) ∈
        Ideal.span (algCoproductRelSet R A) :=
      Ideal.subset_span (Or.inr (Or.inr ⟨i, (1 : R), rfl⟩))
    rw [map_one, map_one] at h
    rw [← map_one (Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A))), Ideal.Quotient.eq]
    exact h
  map_mul' a b := by
    rw [← map_mul (Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A))), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inr (Or.inl ⟨i, a, b, rfl⟩))
  map_zero' := by
    have h : MvPolynomial.X ⟨i, algebraMap R (A i) (0 : R)⟩ - MvPolynomial.C (0 : R) ∈
        Ideal.span (algCoproductRelSet R A) :=
      Ideal.subset_span (Or.inr (Or.inr ⟨i, (0 : R), rfl⟩))
    rw [map_zero, map_zero] at h
    rw [← map_zero (Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A))), Ideal.Quotient.eq]
    exact h
  map_add' a b := by
    rw [← map_add (Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A))), Ideal.Quotient.eq,
      sub_add_eq_sub_sub]
    exact Ideal.subset_span (Or.inl ⟨i, a, b, rfl⟩)
  commutes' r := by
    have h : MvPolynomial.X ⟨i, algebraMap R (A i) r⟩ - MvPolynomial.C r ∈
        Ideal.span (algCoproductRelSet R A) :=
      Ideal.subset_span (Or.inr (Or.inr ⟨i, r, rfl⟩))
    have halg : algebraMap R (algCoproduct R A) r =
        Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A)) (MvPolynomial.C r) := rfl
    rw [halg, Ideal.Quotient.eq]
    exact h

private lemma splitsModule_baseChange {R A B X : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [AddCommGroup X] [Module R X] {d : ℕ}
    (φ : A →ₐ[R] B) (hsplit : splitsModule R A X d) :
    splitsModule R B X d := by
  obtain ⟨e⟩ := hsplit
  let μ : (A ⊗[R] X) →ₗ[R] (B ⊗[R] X) := TensorProduct.map φ.toLinearMap LinearMap.id
  have hμ_smul : ∀ (a : A) (t : A ⊗[R] X), μ (a • t) = φ a • μ t := by
    intro a t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a' x =>
      change φ (a * a') ⊗ₜ[R] x = (φ a * φ a') ⊗ₜ[R] x
      rw [map_mul]
    | add t₁ t₂ ht₁ ht₂ =>
      simp [smul_add, map_add, ht₁, ht₂]
  let bilin : B →ₗ[R] X →ₗ[R] (Fin d → B) :=
    LinearMap.mk₂ R (fun b x k => b * φ (e (1 ⊗ₜ[R] x) k))
      (fun b₁ b₂ x => by ext k; simp [add_mul])
      (fun r b x => by ext k; simp [Algebra.smul_def, mul_assoc])
      (fun b x₁ x₂ => by ext k; simp [TensorProduct.tmul_add, map_add, mul_add])
      (fun r b x => by
        ext k
        have hsmul : (1 : A) ⊗ₜ[R] (r • x) = algebraMap R A r • ((1 : A) ⊗ₜ[R] x) := by
          rw [TensorProduct.tmul_smul, ← algebraMap_smul A r ((1 : A) ⊗ₜ[R] x)]
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, AlgHom.commutes]
        simp [Algebra.smul_def, mul_left_comm])
  let fwdR : (B ⊗[R] X) →ₗ[R] (Fin d → B) := TensorProduct.lift bilin
  have hfwd_smul : ∀ (b : B) (t : B ⊗[R] X), fwdR (b • t) = b • fwdR t := by
    intro b t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b' x =>
      ext k
      change (b * b') * φ (e (1 ⊗ₜ[R] x) k) = b * (b' * φ (e (1 ⊗ₜ[R] x) k))
      exact mul_assoc b b' _
    | add t₁ t₂ ht₁ ht₂ =>
      simp [smul_add, map_add, ht₁, ht₂]
  let fwd : (B ⊗[R] X) →ₗ[B] (Fin d → B) :=
    { toFun := fwdR
      map_add' := fwdR.map_add
      map_smul' := hfwd_smul }
  let inv : (Fin d → B) →ₗ[B] (B ⊗[R] X) :=
    { toFun := fun w => ∑ k : Fin d, w k • μ (e.symm (Pi.single k 1))
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun b w => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hcomp : ∀ (t : A ⊗[R] X), fwd (μ t) = fun k => φ (e t k) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => ext k; simp
    | tmul a x =>
      ext k
      change φ a * φ (e (1 ⊗ₜ[R] x) k) = φ (e (a ⊗ₜ[R] x) k)
      have ha : a ⊗ₜ[R] x = a • ((1 : A) ⊗ₜ[R] x) := by
        change a ⊗ₜ[R] x = (a * 1) ⊗ₜ[R] x
        rw [mul_one]
      rw [ha, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    | add t₁ t₂ ht₁ ht₂ =>
      ext k
      simp [map_add, ht₁, ht₂]
  refine ⟨LinearEquiv.ofLinearMap fwd inv ?_ ?_⟩
  · ext w j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, hcomp, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      change (∑ k : Fin d, (b * φ (e (1 ⊗ₜ[R] x) k)) • μ (e.symm (Pi.single k 1))) = b ⊗ₜ[R] x
      have hexp : (1 : A) ⊗ₜ[R] x = ∑ k : Fin d, e (1 ⊗ₜ[R] x) k • e.symm (Pi.single k 1) := by
        apply e.injective
        ext j
        simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [Pi.single_eq_of_ne (Ne.symm hk)]
        · intro h
          exact absurd (Finset.mem_univ j) h
      have hμ1 := congr_arg μ hexp
      simp only [map_sum, hμ_smul] at hμ1
      have hμ1' : (1 : B) ⊗ₜ[R] x =
          ∑ k : Fin d, φ (e (1 ⊗ₜ[R] x) k) • μ (e.symm (Pi.single k 1)) := by
        simpa [μ] using hμ1
      calc (∑ k : Fin d, (b * φ (e (1 ⊗ₜ[R] x) k)) • μ (e.symm (Pi.single k 1)))
          = b • (∑ k : Fin d, φ (e (1 ⊗ₜ[R] x) k) • μ (e.symm (Pi.single k 1))) := by
            simp [Finset.smul_sum, mul_smul]
        _ = b • ((1 : B) ⊗ₜ[R] x) := by rw [← hμ1']
        _ = b ⊗ₜ[R] x := by
            change (b * 1) ⊗ₜ[R] x = b ⊗ₜ[R] x
            rw [mul_one]
    | add t₁ t₂ ht₁ ht₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at ht₁ ht₂ ⊢
      rw [ht₁, ht₂]

private lemma nontrivial_tensorProduct_field (k B₁ B₂ : Type*)
    [Field k] [CommRing B₁] [CommRing B₂] [Algebra k B₁] [Algebra k B₂]
    [Nontrivial B₁] [Nontrivial B₂] :
    Nontrivial (B₁ ⊗[k] B₂) := by
  have h1 : Function.Injective (Algebra.linearMap k B₁) :=
    RingHom.injective (algebraMap k B₁)
  have h2 : Function.Injective (Algebra.linearMap k B₂) :=
    RingHom.injective (algebraMap k B₂)
  obtain ⟨r₁, hr₁⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k B₁)
    (LinearMap.ker_eq_bot.mpr h1)
  obtain ⟨r₂, hr₂⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k B₂)
    (LinearMap.ker_eq_bot.mpr h2)
  have hr₁1 : r₁ 1 = 1 := by
    have h := LinearMap.congr_fun hr₁ (1 : k)
    simpa [Algebra.linearMap_apply] using h
  have hr₂1 : r₂ 1 = 1 := by
    have h := LinearMap.congr_fun hr₂ (1 : k)
    simpa [Algebra.linearMap_apply] using h
  let ψ : (B₁ ⊗[k] B₂) →ₗ[k] k :=
    TensorProduct.lift
      (LinearMap.mk₂ k (fun x y => r₁ x * r₂ y)
        (fun x₁ x₂ y => by simp [map_add, add_mul])
        (fun c x y => by simp [map_smul, mul_assoc])
        (fun x y₁ y₂ => by simp [map_add, mul_add])
        (fun c x y => by simp [map_smul, mul_left_comm]))
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h10
  have hψ := congr_arg ψ h10
  have h1val : ψ 1 = 1 := by
    change r₁ 1 * r₂ 1 = 1
    rw [hr₁1, hr₂1, mul_one]
  rw [h1val, map_zero] at hψ
  exact one_ne_zero hψ

private lemma exists_nontrivial_target_finset.{u, v, w}
    (k : Type u) [Field k] (I : Type v) (A : I → Type w)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Nontrivial (A i)]
    (F : Finset I) :
    ∃ (C : Type max u w) (_ : CommRing C) (_ : Algebra k C),
      Nontrivial C ∧ ∀ i ∈ F, Nonempty (A i →ₐ[k] C) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨ULift.{w} k, inferInstance, inferInstance, inferInstance, ?_⟩
    intro i hi
    exact absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
    obtain ⟨C, _, _, _, hf⟩ := ih
    have : Nontrivial (C ⊗[k] A a) := nontrivial_tensorProduct_field k C (A a)
    refine ⟨C ⊗[k] A a, inferInstance, inferInstance, this, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ⟨Algebra.TensorProduct.includeRight⟩
    · obtain ⟨fi⟩ := hf i his
      exact ⟨Algebra.TensorProduct.includeLeft.comp fi⟩

theorem OMA.solution : type_of% @OMA.S_mo_346179.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Universal property of the infinite tensor product
    intro R _ I A _ _
    refine ⟨coproductInl R A, fun i a => rfl, ?_⟩
    intro C _ _ f
    let ev : MvPolynomial (Σ i : I, A i) R →ₐ[R] C :=
      MvPolynomial.aeval (fun p : Σ i : I, A i => f p.1 p.2)
    have hker : ∀ p ∈ Ideal.span (algCoproductRelSet R A), ev p = 0 := by
      have hle : Ideal.span (algCoproductRelSet R A) ≤ RingHom.ker ev.toRingHom := by
        rw [Ideal.span_le]
        rintro p (⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩ | ⟨i, r, rfl⟩)
        · simp [ev, RingHom.mem_ker, map_add, sub_self]
        · simp [ev, RingHom.mem_ker, map_mul, sub_self]
        · simp [ev, RingHom.mem_ker, AlgHom.commutes, sub_self]
      intro p hp
      exact hle hp
    let Φ : algCoproduct R A →ₐ[R] C :=
      Ideal.Quotient.liftₐ (Ideal.span (algCoproductRelSet R A)) ev hker
    refine ⟨Φ, ?_, ?_⟩
    · intro i
      ext a
      change ev (MvPolynomial.X ⟨i, a⟩) = f i a
      simp [ev]
    · intro Ψ hΨ
      apply Ideal.Quotient.algHom_ext R
      apply MvPolynomial.algHom_ext
      rintro ⟨i, a⟩
      change Ψ (coproductInl R A i a) = ev (MvPolynomial.X ⟨i, a⟩)
      rw [← AlgHom.comp_apply, hΨ i]
      simp [ev]
  · -- Part 2: Simultaneous trivialization by base change
    intro R _ I A _ _ X _ _ d hsplit i
    exact splitsModule_baseChange (coproductInl R A i) (hsplit i)
  · -- Part 3: Non-triviality over a field k
    intro k _ I A _ _ _
    have hnt : Nontrivial (algCoproduct k A) := by
      refine ⟨⟨1, 0, ?_⟩⟩
      intro h10
      have h1mem : (1 : MvPolynomial (Σ i : I, A i) k) ∈ Ideal.span (algCoproductRelSet k A) := by
        have hq : Ideal.Quotient.mk (Ideal.span (algCoproductRelSet k A)) (1 : MvPolynomial (Σ i : I, A i) k) =
            Ideal.Quotient.mk (Ideal.span (algCoproductRelSet k A)) 0 := by
          simpa using h10
        simpa using Ideal.Quotient.eq.mp hq
      rw [Ideal.span, Submodule.mem_span_set] at h1mem
      obtain ⟨c, hcsupp, hcsum⟩ := h1mem
      have hidx : ∀ g : MvPolynomial (Σ i : I, A i) k, g ∈ algCoproductRelSet k A →
          ∃ i : I, (∃ a b : A i, g = MvPolynomial.X ⟨i, a + b⟩ - MvPolynomial.X ⟨i, a⟩ - MvPolynomial.X ⟨i, b⟩) ∨
                   (∃ a b : A i, g = MvPolynomial.X ⟨i, a * b⟩ - MvPolynomial.X ⟨i, a⟩ * MvPolynomial.X ⟨i, b⟩) ∨
                   (∃ r : k, g = MvPolynomial.X ⟨i, algebraMap k (A i) r⟩ - MvPolynomial.C r) := by
        rintro g (⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩ | ⟨i, r, rfl⟩)
        · exact ⟨i, Or.inl ⟨a, b, rfl⟩⟩
        · exact ⟨i, Or.inr (Or.inl ⟨a, b, rfl⟩)⟩
        · exact ⟨i, Or.inr (Or.inr ⟨r, rfl⟩)⟩
      classical
      let idx : MvPolynomial (Σ i : I, A i) k → Option I :=
        fun g => if h : g ∈ algCoproductRelSet k A then some (Classical.choose (hidx g h)) else none
      let F : Finset I := c.support.biUnion (fun g => (idx g).toFinset)
      obtain ⟨C, _, _, _, hf⟩ := exists_nontrivial_target_finset k I A F
      let f : ∀ i ∈ F, A i →ₐ[k] C := fun i hi => Classical.choice (hf i hi)
      let val : (Σ i : I, A i) → C := fun p => if h : p.1 ∈ F then f p.1 h p.2 else 0
      let ev : MvPolynomial (Σ i : I, A i) k →ₐ[k] C := MvPolynomial.aeval val
      have hzero : ev (c.sum fun g r => r • g) = 0 := by
        rw [Finsupp.sum, map_sum]
        apply Finset.sum_eq_zero
        intro g hg
        have hgs : g ∈ algCoproductRelSet k A := hcsupp hg
        have hiF : Classical.choose (hidx g hgs) ∈ F := by
          refine Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩
          simp [idx, hgs]
        have hgrel := Classical.choose_spec (hidx g hgs)
        have hevg : ev g = 0 := by
          rcases hgrel with ⟨a, b, hgeq⟩ | ⟨a, b, hgeq⟩ | ⟨r, hgeq⟩
          · rw [hgeq]
            simp [ev, val, hiF]
          · rw [hgeq]
            simp [ev, val, hiF]
          · rw [hgeq]
            simp [ev, val, hiF]
        simp [smul_eq_mul, map_mul, hevg]
      rw [hcsum, map_one] at hzero
      exact one_ne_zero hzero
    exact ⟨hnt, RingHom.injective (algebraMap k (algCoproduct k A))⟩
  · -- Part 4: Why the direct sum fails
    refine ⟨?_, ?_⟩
    · -- 4a: Infinite direct sum has no multiplicative unit
      intro I _ A _ _
      rintro ⟨⟨e, hfin⟩, he⟩
      obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset hfin.toFinset
      have hej : e j = 0 := by
        by_contra hne
        exact hj (hfin.mem_toFinset.mpr hne)
      classical
      let xfun : ∀ i : I, A i := fun i => if h : i = j then h ▸ (1 : A j) else 0
      have hxfin : Set.Finite { i : I | xfun i ≠ 0 } := by
        refine (Set.finite_singleton j).subset ?_
        intro i hi
        change xfun i ≠ 0 at hi
        by_contra hne
        simp [Set.mem_singleton_iff] at hne
        exact hi (dif_neg hne)
      have hxj := he ⟨xfun, hxfin⟩ j
      simp only [hej, zero_mul, xfun, dif_pos rfl] at hxj
      exact zero_ne_one hxj
    · -- 4b: Finite product A₁ × A₂ forces both factors to split X
      intro R _ A₁ A₂ _ _ _ _ X _ _ d hsplit
      exact ⟨splitsModule_baseChange (AlgHom.fst R A₁ A₂) hsplit,
             splitsModule_baseChange (AlgHom.snd R A₁ A₂) hsplit⟩
