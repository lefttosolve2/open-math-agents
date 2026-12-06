import OMAStatements.S_mo_250396
import Mathlib

/-!
# Proof for MathOverflow 250396: Derivations on dual numbers and Ext¹

Proves all eight conjuncts of `OMA.S_mo_250396.main` for `A = DualNumber ℚ`
(`TrivSqZeroExt ℚ ℚ`) with residue module `ℚ` via `TrivSqZeroExt.algebraBase ℚ ℚ`:
1. `IsLocalRing A`, since `a : A` is a unit iff `a.fst ≠ 0`.
2. `FiniteDimensional ℚ A`, spanned over `ℚ` by `1` and `DualNumber.eps`.
3. `Module.Injective A A` via Baer's criterion, classifying ideals `I : Ideal A`.
4. `¬ IsSemisimpleRing A`, since `(DualNumber.eps)` has no ideal complement.
5. `Module.Finite A ℚ`, spanned over `A` by `{1}`.
6. `¬ Module.Projective A ℚ`, since `DualNumber.eps • (1 : ℚ) = 0` blocks splitting.
7. Nonzero `ℚ`-derivation `a ↦ TrivSqZeroExt.inr a.snd`.
8. Every `d : Derivation ℚ A A` has `(d a).fst = 0` from `d(ε * ε) = 0`.
-/

namespace OMA.P_mo_250396

abbrev A := DualNumber ℚ

lemma fst_inl (x : ℚ) : (TrivSqZeroExt.inl x : A).fst = x := rfl
lemma snd_inl (x : ℚ) : (TrivSqZeroExt.inl x : A).snd = 0 := rfl
lemma fst_inr (x : ℚ) : (TrivSqZeroExt.inr x : A).fst = 0 := rfl
lemma snd_inr (x : ℚ) : (TrivSqZeroExt.inr x : A).snd = x := rfl

lemma eps_ne_zero : (DualNumber.eps : A) ≠ 0 := by
  intro h
  have hs := congrArg TrivSqZeroExt.snd h
  simp at hs

lemma eps_mul_eps : (DualNumber.eps : A) * DualNumber.eps = 0 := by
  ext <;> simp

lemma isUnit_iff_fst_ne_zero (a : A) : IsUnit a ↔ a.fst ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg TrivSqZeroExt.fst u.val_inv
    rw [TrivSqZeroExt.fst_mul, h0, zero_mul, TrivSqZeroExt.fst_one] at h1
    exact zero_ne_one h1
  · intro ha
    let b : A :=
      TrivSqZeroExt.inl a.fst⁻¹ + TrivSqZeroExt.inr (-a.snd * a.fst⁻¹ * a.fst⁻¹)
    have hab : a * b = 1 := by
      ext
      · simp [b, mul_inv_cancel₀ ha]
      · simp only [b, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
          fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, add_zero, zero_add, TrivSqZeroExt.snd_one]
        field_simp [ha]
        ring
    refine ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, rfl⟩

lemma local_ring_A : IsLocalRing A := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases ha : a.fst = 0
  · right
    rw [isUnit_iff_fst_ne_zero]
    simp [ha]
  · left
    exact (isUnit_iff_fst_ne_zero a).mpr ha

lemma finite_dim_A : FiniteDimensional ℚ A := by
  classical
  refine ⟨⟨{(1 : A), DualNumber.eps}, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  have ha : a = a.fst • (1 : A) + a.snd • DualNumber.eps := by
    ext <;> simp
  rw [ha]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

lemma injective_A : Module.Injective A A := by
  apply Module.Baer.injective
  intro I f
  by_cases h1 : ∃ x ∈ I, x.fst ≠ 0
  · obtain ⟨x, hxI, hxf⟩ := h1
    obtain ⟨u, hux⟩ := (isUnit_iff_fst_ne_zero x).mpr hxf
    have h1I : (1 : A) ∈ I := by
      simpa [← hux, smul_eq_mul] using I.smul_mem ((u⁻¹ : Aˣ) : A) hxI
    refine ⟨LinearMap.mulLeft A (f ⟨1, h1I⟩), fun y hy => ?_⟩
    have hmul : (y : A) • (⟨1, h1I⟩ : I) = ⟨y, hy⟩ := Subtype.ext (mul_one y)
    conv_rhs => rw [← hmul, f.map_smul]
    simp [LinearMap.mulLeft_apply, smul_eq_mul, mul_comm]
  · push Not at h1
    by_cases hbot : I = ⊥
    · refine ⟨0, fun y hy => ?_⟩
      subst hbot
      rw [Submodule.mem_bot] at hy
      subst hy
      exact (map_zero f).symm
    · have hne : ∃ e ∈ I, e ≠ 0 := by
        by_contra h
        push Not at h
        exact hbot (eq_bot_iff.mpr fun x hx => h x hx)
      obtain ⟨e, heI, he0⟩ := hne
      have hefst : e.fst = 0 := h1 e heI
      have hesnd : e.snd ≠ 0 := by
        intro hs
        apply he0
        ext <;> simp [hefst, hs]
      have heps_eq : TrivSqZeroExt.inl e.snd⁻¹ * e = DualNumber.eps := by
        ext <;> simp [hefst, hesnd]
      have hepsI : DualNumber.eps ∈ I := by
        have := I.smul_mem (TrivSqZeroExt.inl e.snd⁻¹) heI
        rwa [smul_eq_mul, heps_eq] at this
      have hfeps_fst : (f ⟨DualNumber.eps, hepsI⟩).fst = 0 := by
        have h0 : (DualNumber.eps : A) • (⟨DualNumber.eps, hepsI⟩ : I) = 0 := by
          ext <;> simp
        have hf0 := congrArg f h0
        rw [f.map_smul, map_zero] at hf0
        have hsnd := congrArg TrivSqZeroExt.snd hf0
        simpa [smul_eq_mul] using hsnd
      let c : A := TrivSqZeroExt.inl (f ⟨DualNumber.eps, hepsI⟩).snd
      have hceps : c * DualNumber.eps = f ⟨DualNumber.eps, hepsI⟩ := by
        ext <;> simp [c, hfeps_fst]
      refine ⟨LinearMap.mulLeft A c, fun y hy => ?_⟩
      have hyfst : y.fst = 0 := h1 y hy
      have hyeps : (TrivSqZeroExt.inl y.snd : A) * DualNumber.eps = y := by
        ext <;> simp [hyfst]
      have hysub : (TrivSqZeroExt.inl y.snd : A) • (⟨DualNumber.eps, hepsI⟩ : I) = ⟨y, hy⟩ :=
        Subtype.ext hyeps
      conv_rhs => rw [← hysub, f.map_smul, smul_eq_mul, ← hceps]
      simp only [LinearMap.mulLeft_apply]
      conv_lhs => rw [← hyeps]
      ring

lemma not_semisimple_A : ¬ IsSemisimpleRing A := by
  intro hss
  have : IsSemisimpleRing A := hss
  obtain ⟨J, hIJ⟩ := exists_isCompl (Ideal.span {(DualNumber.eps : A)})
  have h1mem : (1 : A) ∈ Ideal.span {(DualNumber.eps : A)} ⊔ J := by
    rw [hIJ.sup_eq_top]
    trivial
  rw [Submodule.mem_sup] at h1mem
  obtain ⟨i, hi, j, hj, hij⟩ := h1mem
  rw [Ideal.mem_span_singleton] at hi
  obtain ⟨r, rfl⟩ := hi
  have hifst : (DualNumber.eps * r).fst = 0 := by simp
  have hjfst : j.fst = 1 := by
    have h1 := congrArg TrivSqZeroExt.fst hij
    simp [hifst] at h1
    exact h1
  obtain ⟨u, huj⟩ := (isUnit_iff_fst_ne_zero j).mpr (by simp [hjfst])
  have h1J : (1 : A) ∈ J := by
    simpa [← huj, smul_eq_mul] using J.smul_mem ((u⁻¹ : Aˣ) : A) hj
  have hepsJ : (DualNumber.eps : A) ∈ J := by
    simpa [smul_eq_mul] using J.smul_mem (DualNumber.eps : A) h1J
  have hepsInf : (DualNumber.eps : A) ∈ Ideal.span {(DualNumber.eps : A)} ⊓ J :=
    ⟨Ideal.subset_span rfl, hepsJ⟩
  rw [hIJ.inf_eq_bot, Submodule.mem_bot] at hepsInf
  exact eps_ne_zero hepsInf

lemma nonempty_derivation : ∃ d : Derivation ℚ A A, d ≠ 0 := by
  let d : Derivation ℚ A A :=
    { toFun := fun a => TrivSqZeroExt.inr a.snd
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun r a => by ext <;> simp
      map_one_eq_zero' := by ext <;> simp
      leibniz' := fun a b => by
        ext
        · simp
        · simp [smul_eq_mul]; ring }
  refine ⟨d, fun h => ?_⟩
  have h0 := congrArg (fun f : Derivation ℚ A A => f DualNumber.eps) h
  have : (DualNumber.eps : A) = 0 := by simpa [d] using h0
  exact eps_ne_zero this

lemma derivation_fst_eq_zero : ∀ (d : Derivation ℚ A A) (a : A), (d a).fst = 0 := by
  intro d a
  have ha : a = algebraMap ℚ A a.fst + a.snd • DualNumber.eps := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext <;> simp
  have heps2 : (DualNumber.eps : A) * DualNumber.eps = 0 := eps_mul_eps
  have hleib := congrArg d heps2
  rw [d.leibniz, map_zero] at hleib
  have hsnd := congrArg TrivSqZeroExt.snd hleib.symm
  simp only [TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_add, smul_eq_mul, TrivSqZeroExt.snd_mul,
    DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, zero_add, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op] at hsnd
  have heps_fst : (d DualNumber.eps).fst = 0 := by linarith
  rw [ha, map_add, d.map_algebraMap, zero_add, d.map_smul]
  simp [heps_fst]

end OMA.P_mo_250396

/-- Proves all properties of `DualNumber ℚ` and its residue module `ℚ` in `OMA.S_mo_250396.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_250396.main := by
  let : Algebra OMA.S_mo_250396.A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ
  refine ⟨OMA.P_mo_250396.local_ring_A, OMA.P_mo_250396.finite_dim_A,
    OMA.P_mo_250396.injective_A, OMA.P_mo_250396.not_semisimple_A, ?_, ?_,
    OMA.P_mo_250396.nonempty_derivation, OMA.P_mo_250396.derivation_fst_eq_zero⟩
  · refine ⟨⟨{(1 : ℚ)}, ?_⟩⟩
    rw [eq_top_iff]
    intro q _
    have hq : (TrivSqZeroExt.inl q : OMA.S_mo_250396.A) • (1 : ℚ) = q := by
      change TrivSqZeroExt.fst (TrivSqZeroExt.inl q) * 1 = q
      simp
    rw [← hq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro hproj
    have : Module.Projective OMA.S_mo_250396.A ℚ := hproj
    let f : OMA.S_mo_250396.A →ₗ[OMA.S_mo_250396.A] ℚ :=
      Algebra.linearMap OMA.S_mo_250396.A ℚ
    have hsurj : Function.Surjective f := by
      intro q
      refine ⟨(TrivSqZeroExt.inl q : OMA.S_mo_250396.A), ?_⟩
      change TrivSqZeroExt.fst (TrivSqZeroExt.inl q : OMA.S_mo_250396.A) = q
      rfl
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hsurj
    have h1 : (s 1).fst = 1 := by
      have h1' := congrArg (fun g : ℚ →ₗ[OMA.S_mo_250396.A] ℚ => g 1) hs
      exact h1'
    have heps0 : (DualNumber.eps : OMA.S_mo_250396.A) • (1 : ℚ) = 0 := by
      change TrivSqZeroExt.fst (DualNumber.eps : OMA.S_mo_250396.A) * 1 = 0
      simp
    have hs0 : (DualNumber.eps : OMA.S_mo_250396.A) • s 1 = 0 := by
      rw [← s.map_smul, heps0, map_zero]
    have hsnd := congrArg TrivSqZeroExt.snd hs0
    simp [smul_eq_mul, h1] at hsnd
