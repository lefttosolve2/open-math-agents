import OMAStatements.S_mo_280138
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Mo280138Proof

open OMA.S_mo_280138 Polynomial
open scoped TensorProduct

universe u

/-! ### Section 1: Projective-cover uniqueness, nilpotent ideals, and syzygy dimensions -/

private lemma projectiveCover_ker_equiv {R P₁ M₁ P₂ M₂ : Type u} [Ring R]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup P₂] [Module R P₂] [AddCommGroup M₂] [Module R M₂]
    {f₁ : P₁ →ₗ[R] M₁} {f₂ : P₂ →ₗ[R] M₂}
    (hf₁ : IsProjectiveCover R f₁) (hf₂ : IsProjectiveCover R f₂)
    (e : M₁ ≃ₗ[R] M₂) : Nonempty (LinearMap.ker f₁ ≃ₗ[R] LinearMap.ker f₂) := by
  rcases hf₁ with ⟨hproj₁, hsurj₁, hsup₁⟩
  rcases hf₂ with ⟨hproj₂, hsurj₂, hsup₂⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f₂ (e.toLinearMap.comp f₁) hsurj₂
  have hsurj_h : Function.Surjective h := by
    have htop : LinearMap.ker f₂ ⊔ LinearMap.range h = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨p, hp⟩ := hsurj₁ (e.symm (f₂ q))
      have hfq : f₂ (h p) = f₂ q := by
        have := LinearMap.congr_fun hh p
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hp] at this
        exact this.trans (e.apply_symm_apply (f₂ q))
      have hmem : q - h p ∈ LinearMap.ker f₂ := by
        simp [LinearMap.mem_ker, map_sub, hfq]
      rw [show q = (q - h p) + h p from (sub_add_cancel q (h p)).symm]
      exact Submodule.add_mem_sup hmem ⟨p, rfl⟩
    have hr := hsup₂ (LinearMap.range h) htop
    intro q
    exact LinearMap.mem_range.mp (hr.symm ▸ Submodule.mem_top)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property h LinearMap.id hsurj_h
  have hsurj_s : Function.Surjective s := by
    have htop : LinearMap.ker f₁ ⊔ LinearMap.range s = ⊤ := by
      rw [eq_top_iff]
      intro p _
      have hhp : h (p - s (h p)) = 0 := by
        have : h (s (h p)) = h p := LinearMap.congr_fun hs (h p)
        rw [map_sub, this, sub_self]
      have hmem : p - s (h p) ∈ LinearMap.ker f₁ := by
        rw [LinearMap.mem_ker]
        apply e.injective
        rw [map_zero]
        have := LinearMap.congr_fun hh (p - s (h p))
        simpa [LinearMap.comp_apply, hhp] using this.symm
      rw [show p = (p - s (h p)) + s (h p) from (sub_add_cancel p (s (h p))).symm]
      exact Submodule.add_mem_sup hmem ⟨h p, rfl⟩
    have hr := hsup₁ (LinearMap.range s) htop
    intro p
    exact LinearMap.mem_range.mp (hr.symm ▸ Submodule.mem_top)
  have hinj_h : Function.Injective h := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := hsurj_s x
    obtain ⟨b, rfl⟩ := hsurj_s y
    have ha : h (s a) = a := LinearMap.congr_fun hs a
    have hb : h (s b) = b := LinearMap.congr_fun hs b
    rw [ha, hb] at hxy
    rw [hxy]
  let eP : P₁ ≃ₗ[R] P₂ := LinearEquiv.ofBijective h ⟨hinj_h, hsurj_h⟩
  have hker : ∀ p : P₁, p ∈ LinearMap.ker f₁ ↔ eP p ∈ LinearMap.ker f₂ := by
    intro p
    have hfh : f₂ (eP p) = e (f₁ p) := LinearMap.congr_fun hh p
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hfh]
    exact ⟨fun hp => by simp [hp], fun hp => e.injective (by simpa using hp)⟩
  exact ⟨{
    toFun := fun x => ⟨eP x.1, (hker x.1).mp x.2⟩
    invFun := fun y => ⟨eP.symm y.1, (hker (eP.symm y.1)).mpr (by simp [y.2])⟩
    map_add' := fun x y => Subtype.ext (map_add eP x.1 y.1)
    map_smul' := fun r x => Subtype.ext (map_smul eP r x.1)
    left_inv := fun x => Subtype.ext (eP.symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext (eP.apply_symm_apply y.1) }⟩

private lemma isNthSyzygy_unique {R : Type u} [Ring R] :
    ∀ {n : ℕ} {M₁ N₁ M₂ N₂ : Type u}
      [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
      [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂],
      IsNthSyzygy R n M₁ N₁ → IsNthSyzygy R n M₂ N₂ →
      Nonempty (M₁ ≃ₗ[R] M₂) → Nonempty (N₁ ≃ₗ[R] N₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂, ⟨e⟩ => by
    cases h₁ with
    | zero _ _ h₁ =>
      cases h₂ with
      | zero _ _ h₂ =>
        rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
        exact ⟨e₁.symm.trans (e.trans e₂)⟩
  | n + 1, _, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂, he => by
    cases h₁ with
    | succ _ M₁' P₁ _ f₁ hs₁ hc₁ hk₁ =>
      cases h₂ with
      | succ _ M₂' P₂ _ f₂ hs₂ hc₂ hk₂ =>
        obtain ⟨e'⟩ := isNthSyzygy_unique hs₁ hs₂ he
        obtain ⟨ek⟩ := projectiveCover_ker_equiv hc₁ hc₂ e'
        rcases hk₁ with ⟨e₁⟩; rcases hk₂ with ⟨e₂⟩
        exact ⟨e₁.symm.trans (ek.trans e₂)⟩

private lemma finrank_eq_of_tower_equiv {K R N₁ N₂ : Type u} [Field K] [Ring R] [Algebra K R]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    [Module K N₁] [Module K N₂]
    [IsScalarTower K R N₁] [IsScalarTower K R N₂]
    (e : N₁ ≃ₗ[R] N₂) : Module.finrank K N₁ = Module.finrank K N₂ :=
  (e.restrictScalars K).finrank_eq

private lemma isSuperfluous_of_nilpotent {R P : Type u} [CommRing R] [AddCommGroup P] [Module R P]
    {J : Ideal R} {m : ℕ} (hJ : J ^ m = ⊥) {N : Submodule R P}
    (hN : N ≤ J • (⊤ : Submodule R P)) : IsSuperfluous N := by
  intro L hL
  have hJL : J • (⊤ : Submodule R P) ⊔ L = ⊤ :=
    top_unique (hL ▸ sup_le_sup_right hN L)
  have hpow : ∀ k : ℕ, (⊤ : Submodule R P) ≤ (J ^ k) • (⊤ : Submodule R P) ⊔ L := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (⊤ : Submodule R P)
          ≤ (J ^ k) • (⊤ : Submodule R P) ⊔ L := ih
        _ = (J ^ k) • (J • (⊤ : Submodule R P) ⊔ L) ⊔ L := by rw [hJL]
        _ ≤ (J ^ (k + 1)) • (⊤ : Submodule R P) ⊔ L := by
          refine sup_le ?_ le_sup_right
          rw [Submodule.smul_sup, pow_succ, mul_smul]
          exact sup_le le_sup_left (Submodule.smul_le_right.trans le_sup_right)
  have := hpow m
  rw [hJ, Submodule.bot_smul, bot_sup_eq] at this
  exact top_unique this

private lemma local_of_aug_nilpotent {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    [Nontrivial A] (aug : A →ₐ[K] K) {m : ℕ} (hnil : (RingHom.ker aug.toRingHom) ^ m = ⊥) :
    let J : Ideal A := RingHom.ker aug.toRingHom
    (∀ a : A, a ∉ J → IsUnit a) ∧
    (∀ e : A, e * e = e → e = 0 ∨ e = 1) ∧
    IsSimpleModule A (A ⧸ J) ∧
    Module.finrank K (A ⧸ J) = 1 ∧
    (∀ (S : Type u) [AddCommGroup S] [Module A S],
      IsSimpleModule A S → Nonempty (S ≃ₗ[A] (A ⧸ J))) := by
  intro J
  have hunit : ∀ a : A, a ∉ J → IsUnit a := by
    intro a ha
    have hc : aug a ≠ 0 := ha
    let u : A := algebraMap K A (aug a)⁻¹ * a
    have h1 : 1 - u ∈ J := by
      change aug (1 - u) = 0
      simp [u, map_sub, map_mul, AlgHom.commutes, inv_mul_cancel₀ hc]
    have hpow : (1 - u) ^ m = 0 := by
      have : (1 - u) ^ m ∈ (⊥ : Ideal A) := hnil ▸ Ideal.pow_mem_pow h1 m
      simpa using this
    have hu : IsUnit u := by
      have hgeom : (1 - (1 - u)) * ∑ i ∈ Finset.range m, (1 - u) ^ i = 1 - (1 - u) ^ m := by
        rw [mul_comm]; exact geom_sum_mul_neg (1 - u) m
      rw [sub_sub_cancel, hpow, sub_zero] at hgeom
      exact IsUnit.of_mul_eq_one _ hgeom
    have hcU : IsUnit (algebraMap K A (aug a)) := (IsUnit.mk0 (aug a) hc).map (algebraMap K A)
    have : algebraMap K A (aug a) * u = a := by
      simp only [u, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    exact this ▸ hcU.mul hu
  have hJne : J ≠ ⊤ := fun h => one_ne_zero (α := K) (by
    have h1 : (1 : A) ∈ J := h.symm ▸ Submodule.mem_top
    simp [J] at h1)
  have hJmax : J.IsMaximal := ⟨⟨hJne, fun I hJI => Classical.byContradiction fun hIt => by
    obtain ⟨a, haI, haJ⟩ : ∃ a ∈ I, a ∉ J :=
      Set.not_subset.mp fun h => (lt_irrefl J) (lt_of_lt_of_le hJI h)
    exact hIt (Ideal.eq_top_of_isUnit_mem I haI (hunit a haJ))⟩⟩
  have hidem : ∀ e : A, e * e = e → e = 0 ∨ e = 1 := by
    intro e he
    by_cases heJ : e ∈ J
    · left
      have : ∀ k : ℕ, 1 ≤ k → e ^ k = e := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          rcases k with _ | k
          · simp
          · rw [pow_succ, ih (by omega), he]
      rcases m with _ | m'
      · have : (1 : A) = 0 := by
          have h1 : (1 : A) ∈ J ^ 0 := by simp
          rw [hnil] at h1; exact h1
        exact absurd this one_ne_zero
      · have hm0 : e ^ (m' + 1) = 0 := by
          have : e ^ (m' + 1) ∈ (⊥ : Ideal A) := hnil ▸ Ideal.pow_mem_pow heJ (m' + 1)
          simpa using this
        exact (this (m' + 1) (by omega)).symm.trans hm0
    · right
      obtain ⟨u, rfl⟩ := hunit e heJ
      have hu2 : u * u = u * 1 := Units.ext (by simpa only [Units.val_mul, mul_one] using he)
      exact congrArg Units.val (mul_left_cancel hu2)
  have hJ_unique : ∀ M : Ideal A, M.IsMaximal → M = J := by
    intro M hM
    have hMJ : M ≤ J := fun a ha => by
      by_contra haJ
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M ha (hunit a haJ))
    exact hM.eq_of_le hJne hMJ
  have hsimple : IsSimpleModule A (A ⧸ J) := by
    have _ : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJne
    suffices h : IsSimpleOrder (Submodule A (A ⧸ J)) from @IsSimpleModule.mk A _ (A ⧸ J) _ _ h
    refine @IsSimpleOrder.mk (Submodule A (A ⧸ J)) _ _ _ fun L => ?_
    by_cases hL : L = ⊥
    · exact Or.inl hL
    · right; rw [eq_top_iff]; intro q _
      obtain ⟨x, hxL, hx0⟩ : ∃ x ∈ L, x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hL (eq_bot_iff.mpr fun x hx => hall x hx)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have haJ : a ∉ J := fun ha => hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
      obtain ⟨u, rfl⟩ := hunit a haJ
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hsm := L.smul_mem (r * (u⁻¹ : Aˣ)) hxL
      have heq : (r * (u⁻¹ : Aˣ)) • Ideal.Quotient.mk J (u : A) = Ideal.Quotient.mk J r := by
        change Ideal.Quotient.mk J (r * ((u⁻¹ : Aˣ) : A) * (u : A)) = _
        rw [mul_assoc, Units.inv_mul, mul_one]
      exact heq ▸ hsm
  have heqK : Nonempty ((A ⧸ J) ≃ₗ[K] K) := by
    refine ⟨LinearEquiv.ofBijective
      (Submodule.liftQ (LinearMap.ker aug.toLinearMap) aug.toLinearMap le_rfl) ⟨?_, ?_⟩⟩
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact (Submodule.Quotient.eq _).mpr (by
        change aug (a - b) = 0
        rw [map_sub, sub_eq_zero]; exact hxy)
    · intro c
      exact ⟨Submodule.Quotient.mk (algebraMap K A c), by simp [AlgHom.commutes]⟩
  have hfr : Module.finrank K (A ⧸ J) = 1 := by
    obtain ⟨eK⟩ := heqK
    exact eK.finrank_eq.trans (Module.finrank_self K)
  have huniqS : ∀ (S : Type u) [AddCommGroup S] [Module A S],
      IsSimpleModule A S → Nonempty (S ≃ₗ[A] (A ⧸ J)) := by
    intro S _ _ hS
    have _ : Nontrivial S := hS.nontrivial
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    let g : A →ₗ[A] S := LinearMap.toSpanSingleton A S s
    have hgs : Function.Surjective g := by
      have hne : LinearMap.range g ≠ ⊥ := fun h => hs (by
        have : g 1 ∈ (⊥ : Submodule A S) := h ▸ ⟨1, rfl⟩
        simpa [g] using this)
      exact LinearMap.range_eq_top.mp ((eq_bot_or_eq_top (LinearMap.range g)).resolve_left hne)
    let M : Ideal A := LinearMap.ker g
    have hM : M.IsMaximal := ⟨⟨fun h => hs (by
      have : (1 : A) ∈ M := h ▸ Submodule.mem_top
      simpa [M, g] using this), fun I hMI => by
      have hmap : Submodule.map g I ≠ ⊥ := by
        obtain ⟨a, haI, haM⟩ := Set.not_subset.mp (not_le_of_gt hMI)
        exact fun h => haM (by
          have : g a ∈ (⊥ : Submodule A S) := h ▸ ⟨a, haI, rfl⟩
          simpa [M] using this)
      have htop : Submodule.map g I = ⊤ := (eq_bot_or_eq_top _).resolve_left hmap
      rw [eq_top_iff]; intro r _
      obtain ⟨a, haI, har⟩ := Submodule.mem_map.mp (htop.symm ▸ Submodule.mem_top (x := g r))
      have hsub : r - a ∈ I := hMI.le (by simp [M, map_sub, har])
      simpa using I.add_mem hsub haI⟩⟩
    have hMJ : M = J := hJ_unique M hM
    exact ⟨(g.quotKerEquivOfSurjective hgs).symm.trans
      { (Ideal.quotEquivOfEq hMJ) with
        map_smul' := fun r q => by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl }⟩
  exact ⟨hunit, hidem, hsimple, hfr, huniqS⟩

/-! ### Section 2: Minimal free resolutions via iterated Shamash construction -/

private structure FreeRes (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    (J : Ideal R) where
  rk : ℕ → ℕ
  d : ∀ n : ℕ, (Fin (rk (n + 1)) → R) →ₗ[R] (Fin (rk n) → R)
  eps : (Fin (rk 0) → R) →ₗ[R] M
  eps_surj : Function.Surjective eps
  exact_zero : ∀ x : Fin (rk 0) → R, eps x = 0 ↔ ∃ y, d 0 y = x
  exact_succ : ∀ (n : ℕ) (x : Fin (rk (n + 1)) → R), d n x = 0 ↔ ∃ y, d (n + 1) y = x
  d_mem : ∀ (n : ℕ) (y : Fin (rk (n + 1)) → R) (i : Fin (rk n)), d n y i ∈ J

private lemma FreeRes.d_comp_d {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) (n : ℕ) (z : Fin (F.rk (n + 2)) → R) :
    F.d n (F.d (n + 1) z) = 0 :=
  (F.exact_succ n (F.d (n + 1) z)).mpr ⟨z, rfl⟩

private def syzRec (rk : ℕ → ℕ) (dC dM : ℕ) : ℕ → ℕ
  | 0 => rk 0 * dC - dM
  | n + 1 => rk (n + 1) * dC - syzRec rk dC dM n

private lemma FreeRes.syzygy_finrank {K C M : Type u} [Field K] [CommRing C] [Algebra K C]
    [Module.Finite K C] [AddCommGroup M] [Module K M] [Module C M] [IsScalarTower K C M]
    [Module.Finite K M] {J : Ideal C} {m : ℕ} (hJ : J ^ m = ⊥) (F : FreeRes C M J) (n : ℕ) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module K N) (_ : Module C N)
      (_ : IsScalarTower K C N),
      IsNthSyzygy C (n + 1) M N ∧
      Module.finrank K N = syzRec F.rk (Module.finrank K C) (Module.finrank K M) n := by
  have hcov : ∀ {k : ℕ} {Q : Type u} [AddCommGroup Q] [Module C Q]
      (g : (Fin (F.rk k) → C) →ₗ[C] Q),
      Function.Surjective g → LinearMap.ker g = LinearMap.range (F.d k) →
      IsProjectiveCover C g := by
    intro k Q _ _ g hgs hkg
    refine ⟨inferInstance, hgs, isSuperfluous_of_nilpotent hJ ?_⟩
    rw [hkg]
    rintro _ ⟨y, rfl⟩
    rw [show F.d k y = ∑ i : Fin (F.rk k), (F.d k y i) • Pi.single i (1 : C) from
      (pi_eq_sum_univ' (F.d k y))]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (F.d_mem k y i) Submodule.mem_top
  induction n with
  | zero =>
    have hkg : LinearMap.ker F.eps = LinearMap.range (F.d 0) := by
      ext x; exact F.exact_zero x
    have hc : IsProjectiveCover C F.eps := hcov F.eps F.eps_surj hkg
    have hfr : Module.finrank K (LinearMap.ker F.eps) =
        F.rk 0 * Module.finrank K C - Module.finrank K M := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (F.eps.restrictScalars K)
      have hr : Module.finrank K (LinearMap.range (F.eps.restrictScalars K)) =
          Module.finrank K M :=
        LinearEquiv.finrank_eq (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr F.eps_surj))
      have hp : Module.finrank K (Fin (F.rk 0) → C) = F.rk 0 * Module.finrank K C := by
        simp [Module.finrank_pi_fintype]
      have hk : Module.finrank K (LinearMap.ker (F.eps.restrictScalars K)) =
          Module.finrank K (LinearMap.ker F.eps) := rfl
      rw [hr, hp, hk] at h1
      change _ = F.rk 0 * _ - _; omega
    exact ⟨LinearMap.ker F.eps, inferInstance, inferInstance, inferInstance, inferInstance,
      IsNthSyzygy.succ M M (Fin (F.rk 0) → C) (LinearMap.ker F.eps) F.eps
        (IsNthSyzygy.zero M M ⟨LinearEquiv.refl C M⟩) hc ⟨LinearEquiv.refl C _⟩, hfr⟩
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        let g : (Fin (F.rk (k + 1)) → C) →ₗ[C] LinearMap.range (F.d k) := (F.d k).rangeRestrict
        IsProjectiveCover C g ∧
        Module.finrank K (LinearMap.ker g) =
          F.rk (k + 1) * Module.finrank K C - Module.finrank K (LinearMap.range (F.d k)) := by
      intro k g
      have hkg : LinearMap.ker g = LinearMap.range (F.d (k + 1)) := by
        ext x
        exact (LinearMap.mem_ker.trans Subtype.ext_iff).trans (F.exact_succ k x)
      have hc : IsProjectiveCover C g := hcov g (F.d k).surjective_rangeRestrict hkg
      have h1 := LinearMap.finrank_range_add_finrank_ker (g.restrictScalars K)
      have hr : Module.finrank K (LinearMap.range (g.restrictScalars K)) =
          Module.finrank K (LinearMap.range (F.d k)) :=
        LinearEquiv.finrank_eq
          (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr (F.d k).surjective_rangeRestrict))
      have hp : Module.finrank K (Fin (F.rk (k + 1)) → C) = F.rk (k + 1) * Module.finrank K C := by
        simp [Module.finrank_pi_fintype]
      have hk : Module.finrank K (LinearMap.ker (g.restrictScalars K)) =
          Module.finrank K (LinearMap.ker g) := rfl
      rw [hr, hp, hk] at h1
      exact ⟨hc, by omega⟩
    have hrange : ∀ k : ℕ,
        IsNthSyzygy C (k + 1) M (LinearMap.range (F.d k)) ∧
        Module.finrank K (LinearMap.range (F.d k)) =
          syzRec F.rk (Module.finrank K C) (Module.finrank K M) k := by
      intro k
      induction k with
      | zero =>
        have hkg : LinearMap.ker F.eps = LinearMap.range (F.d 0) := by
          ext x; exact F.exact_zero x
        have e0 : LinearMap.ker F.eps ≃ₗ[C] LinearMap.range (F.d 0) := LinearEquiv.ofEq _ _ hkg
        have hc : IsProjectiveCover C F.eps := hcov F.eps F.eps_surj hkg
        have h1 := LinearMap.finrank_range_add_finrank_ker (F.eps.restrictScalars K)
        have hr : Module.finrank K (LinearMap.range (F.eps.restrictScalars K)) =
            Module.finrank K M :=
          LinearEquiv.finrank_eq (LinearEquiv.ofTop (LinearMap.range (F.eps.restrictScalars K))
            (LinearMap.range_eq_top.mpr F.eps_surj))
        have hp : Module.finrank K (Fin (F.rk 0) → C) = F.rk 0 * Module.finrank K C := by
          simp [Module.finrank_pi_fintype]
        have hk : Module.finrank K (LinearMap.ker (F.eps.restrictScalars K)) =
            Module.finrank K (LinearMap.range (F.d 0)) :=
          @LinearEquiv.finrank_eq K _ _ _ _ _ _ _ (e0.restrictScalars K)
        rw [hr, hp, hk] at h1
        exact ⟨IsNthSyzygy.succ M M _ _ F.eps (IsNthSyzygy.zero M M ⟨LinearEquiv.refl C M⟩)
          hc ⟨e0⟩, by change _ = F.rk 0 * _ - _; omega⟩
      | succ k ihk =>
        obtain ⟨hc, hfk⟩ := hstep k
        have hkg : LinearMap.ker (F.d k).rangeRestrict = LinearMap.range (F.d (k + 1)) := by
          ext x; exact (LinearMap.mem_ker.trans Subtype.ext_iff).trans (F.exact_succ k x)
        have ek : LinearMap.ker (F.d k).rangeRestrict ≃ₗ[C] LinearMap.range (F.d (k + 1)) :=
          LinearEquiv.ofEq _ _ hkg
        refine ⟨IsNthSyzygy.succ M _ _ _ (F.d k).rangeRestrict ihk.1 hc ⟨ek⟩, ?_⟩
        rw [← (ek.restrictScalars K).finrank_eq, hfk, ihk.2]; rfl
    obtain ⟨hs, hfr⟩ := hrange (n + 1)
    exact ⟨LinearMap.range (F.d (n + 1)), inferInstance, inferInstance, inferInstance,
      inferInstance, hs, hfr⟩

/-- Degree-`+1` square-zero homotopy for multiplication by `f` on `F : FreeRes R M J`. -/
private structure Homotopy {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) (f : R) where
  s : ∀ n : ℕ, (Fin (F.rk n) → R) →ₗ[R] (Fin (F.rk (n + 1)) → R)
  htpy_zero : ∀ x : Fin (F.rk 0) → R, F.d 0 (s 0 x) = f • x
  htpy_succ : ∀ (n : ℕ) (x : Fin (F.rk (n + 1)) → R),
    F.d (n + 1) (s (n + 1) x) + s n (F.d n x) = f • x
  sq_zero : ∀ (n : ℕ) (x : Fin (F.rk n) → R), s (n + 1) (s n x) = 0
  s_mem : ∀ (n : ℕ) (x : Fin (F.rk n) → R) (i : Fin (F.rk (n + 1))), s n x i ∈ J

/-- Shamash complex index in degree `n`: pairs `(j, i)` with `j ≤ n / 2` and `i < rk (n - 2j)`. -/
private abbrev ShIdx (rk : ℕ → ℕ) (n : ℕ) :=
  Σ j : Fin (n / 2 + 1), Fin (rk (n - 2 * j.1))

private noncomputable def shamashEquiv (rk : ℕ → ℕ) (n : ℕ) :
    ShIdx rk n ≃ Fin (∑ j : Fin (n / 2 + 1), rk (n - 2 * j.1)) :=
  Fintype.equivFinOfCardEq (by simp [ShIdx])

private noncomputable def shamashDiffR {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) {f : R} (H : Homotopy F f) (n : ℕ) :
    (ShIdx F.rk (n + 1) → R) →ₗ[R] (ShIdx F.rk n → R) where
  toFun z p :=
    let j := p.1.1
    have hj1 : j < (n + 1) / 2 + 1 := by omega
    have heq1 : n + 1 - 2 * j = (n - 2 * j) + 1 := by omega
    let zj : Fin (F.rk ((n - 2 * j) + 1)) → R := fun i =>
      z ⟨⟨j, hj1⟩, Fin.cast (congrArg F.rk heq1.symm) i⟩
    let t1 : R := F.d (n - 2 * j) zj p.2
    let t2 : R :=
      if hj2 : j + 1 < (n + 1) / 2 + 1 then
        have heq2 : n + 1 - 2 * (j + 1) + 1 = n - 2 * j := by omega
        let zj1 : Fin (F.rk (n + 1 - 2 * (j + 1))) → R := fun i => z ⟨⟨j + 1, hj2⟩, i⟩
        H.s (n + 1 - 2 * (j + 1)) zj1 (Fin.cast (congrArg F.rk heq2.symm) p.2)
      else 0
    t1 + t2
  map_add' z₁ z₂ := by
    funext p
    have hj1 : p.1.1 < (n + 1) / 2 + 1 := by omega
    have heq1 : n + 1 - 2 * p.1.1 = (n - 2 * p.1.1) + 1 := by omega
    have e1 := congrFun (map_add (F.d (n - 2 * p.1.1))
      (fun i => z₁ ⟨⟨p.1.1, hj1⟩, Fin.cast (congrArg F.rk heq1.symm) i⟩)
      (fun i => z₂ ⟨⟨p.1.1, hj1⟩, Fin.cast (congrArg F.rk heq1.symm) i⟩)) p.2
    dsimp only [Pi.add_apply]
    by_cases hj2 : p.1.1 + 1 < (n + 1) / 2 + 1
    · rw [dif_pos hj2, dif_pos hj2, dif_pos hj2]
      have heq2 : n + 1 - 2 * (p.1.1 + 1) + 1 = n - 2 * p.1.1 := by omega
      have e2 := congrFun (map_add (H.s (n + 1 - 2 * (p.1.1 + 1)))
        (fun i => z₁ ⟨⟨p.1.1 + 1, hj2⟩, i⟩) (fun i => z₂ ⟨⟨p.1.1 + 1, hj2⟩, i⟩))
        (Fin.cast (congrArg F.rk heq2.symm) p.2)
      dsimp only [Pi.add_apply] at e1 e2
      exact (congrArg₂ (· + ·) e1 e2).trans (by ring)
    · rw [dif_neg hj2, dif_neg hj2, dif_neg hj2, add_zero, add_zero, add_zero]
      exact e1
  map_smul' r z := by
    funext p
    have hj1 : p.1.1 < (n + 1) / 2 + 1 := by omega
    have heq1 : n + 1 - 2 * p.1.1 = (n - 2 * p.1.1) + 1 := by omega
    have e1 := congrFun (map_smul (F.d (n - 2 * p.1.1)) r
      (fun i => z ⟨⟨p.1.1, hj1⟩, Fin.cast (congrArg F.rk heq1.symm) i⟩)) p.2
    dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    by_cases hj2 : p.1.1 + 1 < (n + 1) / 2 + 1
    · rw [dif_pos hj2, dif_pos hj2]
      have heq2 : n + 1 - 2 * (p.1.1 + 1) + 1 = n - 2 * p.1.1 := by omega
      have e2 := congrFun (map_smul (H.s (n + 1 - 2 * (p.1.1 + 1))) r
        (fun i => z ⟨⟨p.1.1 + 1, hj2⟩, i⟩)) (Fin.cast (congrArg F.rk heq2.symm) p.2)
      dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul] at e1 e2
      exact (congrArg₂ (· + ·) e1 e2).trans (by ring)
    · rw [dif_neg hj2, dif_neg hj2, add_zero, add_zero]
      exact e1

private lemma shamashDiffR_slice {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) {f : R} (H : Homotopy F f) (n j : ℕ) (hjn : 2 * j ≤ n)
    (z : ShIdx F.rk (n + 1) → R) :
    (fun i : Fin (F.rk (n - 2 * j)) =>
      shamashDiffR F H n z ⟨⟨j, by omega⟩, i⟩) =
    F.d (n - 2 * j)
      (fun i => z ⟨⟨j, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) i⟩) +
      if hj2 : 2 * (j + 1) ≤ n + 1 then
        fun i => H.s (n + 1 - 2 * (j + 1))
          (fun a => z ⟨⟨j + 1, by omega⟩, a⟩) (Fin.cast (congrArg F.rk (by omega)) i)
      else 0 := by
  funext i
  simp only [shamashDiffR, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  congr 1
  by_cases h : 2 * (j + 1) ≤ n + 1
  · have h' : j + 1 < (n + 1) / 2 + 1 := by omega
    rw [dif_pos h', dif_pos h]
  · have h' : ¬ (j + 1 < (n + 1) / 2 + 1) := by omega
    rw [dif_neg h', dif_neg h]; rfl

private lemma d_cast {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) {a b : ℕ} (h : a = b)
    (v : Fin (F.rk (a + 1)) → R) (i : Fin (F.rk b)) :
    F.d b (fun k => v (Fin.cast (congrArg F.rk (by omega)) k)) i =
      F.d a v (Fin.cast (congrArg F.rk (by omega)) i) := by
  subst h; rfl

private lemma ds_cast {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) {f : R} (H : Homotopy F f) {a b : ℕ} (h : a = b)
    (v : Fin (F.rk a) → R) (i : Fin (F.rk b)) :
    F.d a (H.s a v) (Fin.cast (congrArg F.rk h.symm) i) =
      F.d b (H.s b (fun k => v (Fin.cast (congrArg F.rk h.symm) k))) i := by
  subst h; rfl

private lemma s_cast {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} {F : FreeRes R M J} {f : R} (H : Homotopy F f) {a b : ℕ} (h : a = b)
    (v : Fin (F.rk a) → R) (i : Fin (F.rk (b + 1))) :
    H.s b (fun k => v (Fin.cast (congrArg F.rk (by omega)) k)) i =
      H.s a v (Fin.cast (congrArg F.rk (by omega)) i) := by
  subst h; rfl

private lemma shamashDiffR_comp {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) {f : R} (H : Homotopy F f) (n : ℕ)
    (y : ShIdx F.rk (n + 2) → R) :
    ∃ w : ShIdx F.rk n → R, shamashDiffR F H n (shamashDiffR F H (n + 1) y) = f • w := by
  refine ⟨fun p =>
    if hj : 2 * (p.1.1 + 1) ≤ n + 2 then
      y ⟨⟨p.1.1 + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) p.2⟩
    else 0, ?_⟩
  funext ⟨⟨j, hj0⟩, i⟩
  have hjn : 2 * j ≤ n := by omega
  have hslice := congrFun (shamashDiffR_slice F H n j hjn (shamashDiffR F H (n + 1) y)) i
  rw [hslice]
  have hs0 : (fun a : Fin (F.rk ((n - 2 * j) + 1)) =>
      shamashDiffR F H (n + 1) y
        ⟨⟨j, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) a⟩) =
      (fun a => F.d (n + 1 - 2 * j)
        (fun b => y ⟨⟨j, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩)
        (Fin.cast (congrArg F.rk (by omega)) a)) +
      (fun a => H.s (n - 2 * j)
        (fun b => y ⟨⟨j + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩) a) := by
    funext a
    have h1 := congrFun (shamashDiffR_slice F H (n + 1) j (by omega) y)
      (Fin.cast (congrArg F.rk (by omega)) a)
    rw [h1, dif_pos (by omega)]
    simp only [Pi.add_apply]
    congr 1
    have hsc := s_cast H (show n + 1 + 1 - 2 * (j + 1) = n - 2 * j by omega)
      (fun b => y ⟨⟨j + 1, by omega⟩, b⟩) a
    simpa only [Fin.cast_cast] using hsc.symm
  have hdd : F.d (n - 2 * j) (fun a => F.d (n + 1 - 2 * j)
      (fun b => y ⟨⟨j, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩)
      (Fin.cast (congrArg F.rk (by omega)) a)) i = 0 := by
    have : (fun a : Fin (F.rk ((n - 2 * j) + 1)) => F.d (n + 1 - 2 * j)
        (fun b => y ⟨⟨j, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩)
        (Fin.cast (congrArg F.rk (by omega)) a)) =
        F.d ((n - 2 * j) + 1)
          (fun b => y ⟨⟨j, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩) := by
      funext a; exact (d_cast F (by omega) _ _).symm
    rw [this, F.d_comp_d, Pi.zero_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs0, map_add, hdd, zero_add]
  by_cases h2 : 2 * (j + 1) ≤ n + 1
  · rw [dif_pos h2, dif_pos (show 2 * (j + 1) ≤ n + 2 by omega)]
    have hm : n - 2 * j = (n + 1 - 2 * (j + 1)) + 1 := by omega
    set k := n + 1 - 2 * (j + 1)
    have hs1 : (fun a : Fin (F.rk k) => shamashDiffR F H (n + 1) y ⟨⟨j + 1, by omega⟩, a⟩) =
        F.d k (fun b => y ⟨⟨j + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩) +
        if h3 : 2 * (j + 2) ≤ n + 2 then
          fun a => H.s (n + 2 - 2 * (j + 2))
            (fun b => y ⟨⟨j + 2, by omega⟩, b⟩) (Fin.cast (congrArg F.rk (by omega)) a)
        else 0 := shamashDiffR_slice F H (n + 1) (j + 1) h2 y
    rw [hs1, map_add, Pi.add_apply]
    have hss : H.s k (if h3 : 2 * (j + 2) ≤ n + 2 then
        fun a => H.s (n + 2 - 2 * (j + 2))
          (fun b => y ⟨⟨j + 2, by omega⟩, b⟩) (Fin.cast (congrArg F.rk (by omega)) a)
        else 0) (Fin.cast (congrArg F.rk hm) i) = 0 := by
      split_ifs with h3
      · have hk2 : (n + 2 - 2 * (j + 2)) + 1 = k := by omega
        have := s_cast H hk2 (H.s (n + 2 - 2 * (j + 2))
          (fun b => y ⟨⟨j + 2, by omega⟩, b⟩)) (Fin.cast (congrArg F.rk hm) i)
        rw [this, H.sq_zero]; rfl
      · simp
    rw [hss, add_zero]
    let v : Fin (F.rk (k + 1)) → R := fun b =>
      y ⟨⟨j + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩
    have ht1 : F.d (n - 2 * j) (H.s (n - 2 * j)
        (fun b => y ⟨⟨j + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩)) i =
        F.d (k + 1) (H.s (k + 1) v) (Fin.cast (congrArg F.rk hm) i) := by
      have h0 := ds_cast F H hm
        (fun b => y ⟨⟨j + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩)
        (Fin.cast (congrArg F.rk hm) i)
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using h0
    rw [ht1, ← Pi.add_apply, H.htpy_succ k v, Pi.smul_apply, smul_eq_mul]; rfl
  · have h2' : 2 * (j + 1) = n + 2 := by omega
    have hm0 : n - 2 * j = 0 := by omega
    rw [dif_neg h2, dif_pos (show 2 * (j + 1) ≤ n + 2 by omega), Pi.zero_apply, add_zero]
    let v : Fin (F.rk 0) → R := fun b =>
      y ⟨⟨j + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩
    have ht0 : F.d (n - 2 * j) (H.s (n - 2 * j)
        (fun b => y ⟨⟨j + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩)) i =
        F.d 0 (H.s 0 v) (Fin.cast (congrArg F.rk hm0) i) := by
      have h0 := ds_cast F H hm0
        (fun b => y ⟨⟨j + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩)
        (Fin.cast (congrArg F.rk hm0) i)
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using h0
    rw [ht0, H.htpy_zero v, Pi.smul_apply, smul_eq_mul]; rfl

private lemma shamashDiffR_exact {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) {f : R} (hf : ∀ x : R, f * x = 0 → x = 0)
    (H : Homotopy F f) (n : ℕ) :
    ∀ (k : ℕ) (z : ShIdx F.rk (n + 1) → R),
      (∀ p : ShIdx F.rk (n + 1), k ≤ p.1.1 → z p = 0) →
      (∃ w : ShIdx F.rk n → R, shamashDiffR F H n z = f • w) →
      ∃ (y : ShIdx F.rk (n + 2) → R) (u : ShIdx F.rk (n + 1) → R),
        shamashDiffR F H (n + 1) y = z + f • u := by
  intro k
  induction k with
  | zero =>
    intro z hz _
    refine ⟨0, 0, ?_⟩
    funext p; simp [hz p (Nat.zero_le _)]
  | succ k ih =>
    intro z hz ⟨w, hw⟩
    let mkSingle : ∀ (r : ℕ) (hr : 2 * r ≤ n + 2),
        (Fin (F.rk (n + 2 - 2 * r)) → R) → (ShIdx F.rk (n + 2) → R) :=
      fun r _ v p => if h : p.1.1 = r then v (Fin.cast (congrArg F.rk (by rw [h])) p.2) else 0
    have hreduce : ∀ y₀ : ShIdx F.rk (n + 2) → R,
        (∀ p : ShIdx F.rk (n + 1), k ≤ p.1.1 → shamashDiffR F H (n + 1) y₀ p = z p) →
        ∃ y u, shamashDiffR F H (n + 1) y = z + f • u := by
      intro y₀ hy₀
      obtain ⟨w₀, hw₀⟩ := shamashDiffR_comp F H n y₀
      obtain ⟨y₁, u₁, hy₁⟩ := ih (z - shamashDiffR F H (n + 1) y₀)
        (fun p hp => sub_eq_zero.mpr (hy₀ p hp).symm)
        ⟨w - w₀, by rw [map_sub, hw, hw₀, smul_sub]⟩
      refine ⟨y₀ + y₁, u₁, ?_⟩
      rw [map_add, hy₁]; abel
    by_cases hkn : 2 * k ≤ n + 1
    · by_cases hkn0 : 2 * k ≤ n
      · have hslice := shamashDiffR_slice F H n k hkn0 z
        have htop0 : (if hj2 : 2 * (k + 1) ≤ n + 1 then
            fun i : Fin (F.rk (n - 2 * k)) => H.s (n + 1 - 2 * (k + 1))
              (fun a => z ⟨⟨k + 1, by omega⟩, a⟩) (Fin.cast (congrArg F.rk (by omega)) i)
            else 0) = 0 := by
          split_ifs with hj2
          · have h0 : (fun a => z ⟨⟨k + 1, by omega⟩, a⟩) = 0 :=
              funext fun a => hz ⟨⟨k + 1, by omega⟩, a⟩ (le_refl _)
            funext i; rw [h0, map_zero, Pi.zero_apply, Pi.zero_apply]
          · rfl
        rw [htop0, add_zero] at hslice
        let zk : Fin (F.rk ((n - 2 * k) + 1)) → R :=
          fun i => z ⟨⟨k, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) i⟩
        let wk : Fin (F.rk (n - 2 * k)) → R := fun i => w ⟨⟨k, by omega⟩, i⟩
        have hdzk : F.d (n - 2 * k) zk = f • wk := by
          funext i
          exact (congrFun hslice i).symm.trans (congrFun hw ⟨⟨k, by omega⟩, i⟩)
        have hdw_zero : ∀ (m' : ℕ) (hm : n - 2 * k = m' + 1),
            F.d m' (fun a => wk (Fin.cast (congrArg F.rk hm.symm) a)) = 0 := by
          intro m' hm; funext a; apply hf
          have hsm_eq : f * F.d m' (fun b => wk (Fin.cast (congrArg F.rk hm.symm) b)) a =
              F.d m' (fun b => (f • wk) (Fin.cast (congrArg F.rk hm.symm) b)) a :=
            (congrFun
              (map_smul (F.d m') f (fun b => wk (Fin.cast (congrArg F.rk hm.symm) b))) a).symm
          rw [hsm_eq, ← hdzk]
          have : (fun b => F.d (n - 2 * k) zk (Fin.cast (congrArg F.rk hm.symm) b)) =
              F.d (m' + 1)
                (fun b => zk (Fin.cast (congrArg F.rk (congrArg (· + 1) hm.symm)) b)) := by
            funext b; exact (d_cast F hm zk b).symm
          rw [this, F.d_comp_d, Pi.zero_apply]
        have hker : F.d (n - 2 * k) (zk - H.s (n - 2 * k) wk) = 0 := by
          rw [map_sub, hdzk]
          by_cases hm0 : n - 2 * k = 0
          · funext a; simp only [Pi.sub_apply, Pi.zero_apply]
            have hds := ds_cast F H hm0 wk (Fin.cast (congrArg F.rk hm0) a)
            simp only [Fin.cast_cast, Fin.cast_eq_self] at hds
            rw [hds, H.htpy_zero, Pi.smul_apply, Pi.smul_apply, Fin.cast_cast,
                Fin.cast_eq_self, sub_self]
          · obtain ⟨m', hm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
            have hdw := hdw_zero m' hm
            funext a; simp only [Pi.sub_apply, Pi.zero_apply]
            have hds := ds_cast F H hm wk (Fin.cast (congrArg F.rk hm) a)
            simp only [Fin.cast_cast, Fin.cast_eq_self] at hds
            have ht := congrFun (H.htpy_succ m' (fun b => wk (Fin.cast (congrArg F.rk hm.symm) b)))
              (Fin.cast (congrArg F.rk hm) a)
            rw [Pi.add_apply, hdw, map_zero, Pi.zero_apply, add_zero] at ht
            rw [hds, ht, Pi.smul_apply, Pi.smul_apply, Fin.cast_cast,
                Fin.cast_eq_self, sub_self]
        obtain ⟨uk, huk⟩ := (F.exact_succ (n - 2 * k) _).mp hker
        let y₀ : ShIdx F.rk (n + 2) → R :=
          mkSingle k (by omega) (fun a => uk (Fin.cast (congrArg F.rk (by omega)) a)) +
          mkSingle (k + 1) (by omega) (fun a => wk (Fin.cast (congrArg F.rk (by omega)) a))
        refine hreduce y₀ fun ⟨⟨j, hj⟩, i⟩ hjk => ?_
        have hjk' : k ≤ j := hjk
        have h1 := congrFun (shamashDiffR_slice F H (n + 1) j (by omega) y₀) i
        rw [h1]
        rcases eq_or_lt_of_le hjk' with heq | hlt
        · subst heq
          have hkn1 : (n - 2 * k) + 1 = n + 1 - 2 * k := by omega
          have hkn2 : n - 2 * k = n + 2 - 2 * (k + 1) := by omega
          rw [dif_pos (show 2 * (k + 1) ≤ n + 2 by omega), Pi.add_apply]
          have ha : (fun b : Fin (F.rk ((n + 1 - 2 * k) + 1)) =>
              y₀ ⟨⟨k, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩) =
              fun b => uk (Fin.cast (congrArg F.rk (by omega)) b) := by
            funext b; simp [y₀, mkSingle]
          have hb : (fun b : Fin (F.rk (n + 2 - 2 * (k + 1))) =>
              y₀ ⟨⟨k + 1, by omega⟩, b⟩) =
              fun b => wk (Fin.cast (congrArg F.rk (by omega)) b) := by
            funext b; simp [y₀, mkSingle]
          rw [ha, hb, d_cast F hkn1 uk i,
              s_cast H hkn2 wk (Fin.cast (congrArg F.rk (by dsimp only; omega)) i)]
          have hzk_eq : F.d ((n - 2 * k) + 1) uk + H.s (n - 2 * k) wk = zk := by
            rw [huk]; abel
          have hi := congrFun hzk_eq (Fin.cast (congrArg F.rk hkn1.symm) i)
          simpa only [Pi.add_apply, zk, Fin.cast_cast, Fin.cast_eq_self] using hi
        · rw [hz ⟨⟨j, hj⟩, i⟩ (show k + 1 ≤ j by omega)]
          rcases eq_or_lt_of_le (show k + 1 ≤ j by omega) with rfl | hlt2
          · have hm' : n - 2 * k = (n + 1 - 2 * (k + 1)) + 1 := by omega
            have ha : (fun b : Fin (F.rk ((n + 1 - 2 * (k + 1)) + 1)) =>
                y₀ ⟨⟨k + 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩) =
                fun b => wk (Fin.cast (congrArg F.rk hm'.symm) b) := by
              funext b; simp [y₀, mkSingle]
            have h2z : (if hj2 : 2 * (k + 1 + 1) ≤ n + 2 then
                fun i' : Fin (F.rk (n + 1 - 2 * (k + 1))) => H.s (n + 2 - 2 * (k + 1 + 1))
                  (fun a => y₀ ⟨⟨k + 1 + 1, by omega⟩, a⟩) (Fin.cast (congrArg F.rk (by omega)) i')
                else 0) i = 0 := by
              split_ifs with hj2
              · have : (fun a => y₀ ⟨⟨k + 1 + 1, by omega⟩, a⟩) = 0 := by
                  funext a; simp [y₀, mkSingle, show k + 1 + 1 ≠ k by omega]
                simp [this]
              · rfl
            simp only [Pi.add_apply, ha, hdw_zero _ hm', Pi.zero_apply, h2z, add_zero]
          · have ha : (fun b : Fin (F.rk ((n + 1 - 2 * j) + 1)) =>
                y₀ ⟨⟨j, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩) = 0 := by
              funext b; simp [y₀, mkSingle, show j ≠ k by omega, show j ≠ k + 1 by omega]
            have h2z : (if hj2 : 2 * (j + 1) ≤ n + 2 then
                fun i' : Fin (F.rk (n + 1 - 2 * j)) => H.s (n + 2 - 2 * (j + 1))
                  (fun a => y₀ ⟨⟨j + 1, by omega⟩, a⟩) (Fin.cast (congrArg F.rk (by omega)) i')
                else 0) i = 0 := by
              split_ifs with hj2
              · have : (fun a => y₀ ⟨⟨j + 1, by omega⟩, a⟩) = 0 := by
                  funext a; simp [y₀, mkSingle, show j + 1 ≠ k by omega, show j ≠ k by omega]
                simp [this]
              · rfl
            simp only [Pi.add_apply, ha, map_zero, Pi.zero_apply, h2z, add_zero]
      · -- Case `2 * k = n + 1` (hence `k ≥ 1`, `n = 2 * k - 1`):
        have h2k : 2 * k = n + 1 := by omega
        have hkpos : 1 ≤ k := by omega
        have hslice := shamashDiffR_slice F H n (k - 1) (by omega) z
        rw [dif_pos (show 2 * (k - 1 + 1) ≤ n + 1 by omega)] at hslice
        have hm1 : n - 2 * (k - 1) = 1 := by omega
        have hm0 : n + 1 - 2 * (k - 1 + 1) = 0 := by omega
        let zk : Fin (F.rk 0) → R := fun a =>
          z ⟨⟨k, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) a⟩
        let wk1 : Fin (F.rk 1) → R := fun a =>
          w ⟨⟨k - 1, by omega⟩, Fin.cast (congrArg F.rk hm1.symm) a⟩
        let zk1 : Fin (F.rk 2) → R := fun a =>
          z ⟨⟨k - 1, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) a⟩
        have heq1 : F.d 1 zk1 + H.s 0 zk = f • wk1 := by
          funext a
          have hi := (congrFun hslice (Fin.cast (congrArg F.rk hm1.symm) a)).symm.trans
            (congrFun hw ⟨⟨k - 1, by omega⟩, Fin.cast (congrArg F.rk hm1.symm) a⟩)
          simp only [Pi.add_apply, Pi.smul_apply] at hi ⊢
          rw [← hi]; congr 1
          · have hd1 := d_cast F hm1.symm zk1 (Fin.cast (congrArg F.rk hm1.symm) a)
            simp only [Fin.cast_cast, Fin.cast_eq_self] at hd1
            exact hd1.symm
          · have hs1 := s_cast H hm0.symm zk
              (Fin.cast
                (congrArg F.rk (show n - 2 * (k - 1) = (n + 1 - 2 * (k - 1 + 1)) + 1 by omega))
                (Fin.cast (congrArg F.rk hm1.symm) a))
            have harg : (fun k_1 => zk (Fin.cast (congrArg F.rk hm0) k_1)) =
                fun a_1 => z ⟨⟨k - 1 + 1, by omega⟩, a_1⟩ := by
              funext b; dsimp only [zk]
              congr 1
              have hke : k = k - 1 + 1 := by omega
              refine Sigma.ext (Fin.ext hke) ?_
              rw [Fin.heq_ext_iff
                (congrArg F.rk (show n + 1 - 2 * k = n + 1 - 2 * (k - 1 + 1) by omega))]
              simp only [Fin.val_cast]
            rw [harg] at hs1
            simpa only [Fin.cast_cast, Fin.cast_eq_self] using hs1.symm
        have hzk : F.d 0 wk1 = zk := by
          have hd0 := congrArg (F.d 0) heq1
          rw [map_add, F.d_comp_d, zero_add, H.htpy_zero, map_smul] at hd0
          funext a
          have hsub : f * (F.d 0 wk1 a - zk a) = 0 := by
            have hda := congrFun hd0 a
            simp only [Pi.smul_apply, smul_eq_mul] at hda
            linear_combination -hda
          exact eq_of_sub_eq_zero (hf _ hsub)
        let y₀ : ShIdx F.rk (n + 2) → R :=
          mkSingle k (by omega) (fun a => wk1 (Fin.cast (congrArg F.rk (by omega)) a))
        refine hreduce y₀ fun ⟨⟨j, hj⟩, i⟩ hjk => ?_
        dsimp only at hjk
        have hjkeq : j = k := by omega
        rcases hjkeq with rfl
        have h1 := congrFun (shamashDiffR_slice F H (n + 1) j (by omega) y₀) i
        rw [h1, dif_neg (show ¬ (2 * (j + 1) ≤ n + 2) by omega), add_zero]
        have ha : (fun b : Fin (F.rk ((n + 1 - 2 * j) + 1)) =>
            y₀ ⟨⟨j, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) b⟩) =
            fun b => wk1 (Fin.cast (congrArg F.rk (by omega)) b) := by
          funext b; simp [y₀, mkSingle]
        rw [ha, d_cast F (show 0 = n + 1 - 2 * j by omega) wk1 i, hzk]
        dsimp only [zk]; rfl
    · exact ih z (fun ⟨⟨j, hj⟩, _⟩ _ => by omega) ⟨w, hw⟩

private noncomputable def shamash {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) {f : R} (hf : ∀ x : R, f * x = 0 → x = 0)
    (H : Homotopy F f) (M' : Type u) [AddCommGroup M'] [Module (R ⧸ Ideal.span {f}) M']
    (eM : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ M M' _ _ _
      (Module.compHom M' (Ideal.Quotient.mk (Ideal.span {f})))) :
    FreeRes (R ⧸ Ideal.span {f}) M' (J.map (Ideal.Quotient.mk (Ideal.span {f}))) :=
  let S := R ⧸ Ideal.span {f}
  let mk : R →+* S := Ideal.Quotient.mk (Ideal.span {f})
  let rk' : ℕ → ℕ := fun n => ∑ j : Fin (n / 2 + 1), F.rk (n - 2 * j.1)
  let eqv : ∀ n, ShIdx F.rk n ≃ Fin (rk' n) := shamashEquiv F.rk
  have hmk_zero : ∀ r : R, mk r = 0 ↔ ∃ c : R, r = f * c := fun r => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]
  let d' : ∀ n, (Fin (rk' (n + 1)) → S) →ₗ[S] (Fin (rk' n) → S) := fun n => by
    classical
    exact
      { toFun := fun v i =>
          ∑ a : ShIdx F.rk (n + 1),
            v (eqv (n + 1) a) * mk (shamashDiffR F H n (Pi.single a 1) ((eqv n).symm i))
        map_add' := fun u v => funext fun i => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s v => funext fun i => by
          simp [smul_eq_mul, mul_assoc, ← Finset.mul_sum] }
  have hd' : ∀ (n : ℕ) (z : ShIdx F.rk (n + 1) → R) (p : ShIdx F.rk n),
      d' n (fun i => mk (z ((eqv (n + 1)).symm i))) (eqv n p) = mk (shamashDiffR F H n z p) := by
    intro n z p
    classical
    dsimp only [d', LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Equiv.symm_apply_apply, ← map_mul, ← map_sum]
    congr 1
    have hlin : shamashDiffR F H n z p =
        shamashDiffR F H n (∑ a : ShIdx F.rk (n + 1), z a • Pi.single a (1 : R)) p :=
      congrArg (fun u => shamashDiffR F H n u p) (pi_eq_sum_univ' z)
    rw [hlin, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  let p0 : Fin (F.rk 0) → ShIdx F.rk 0 := fun i => ⟨⟨0, Nat.zero_lt_one⟩, i⟩
  let eps' : (Fin (rk' 0) → S) →ₗ[S] M' := by
    classical
    exact
      { toFun := fun v => ∑ i : Fin (F.rk 0), v (eqv 0 (p0 i)) • eM (F.eps (Pi.single i 1))
        map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun s v => by simp [smul_eq_mul, mul_smul, Finset.smul_sum] }
  let q0 : ShIdx F.rk 0 → Fin (F.rk 0) :=
    fun q => Fin.cast (congrArg F.rk (Nat.zero_sub _)) q.2
  have heps' : ∀ x : Fin (F.rk 0) → R,
      eps' (fun i => mk (x (q0 ((eqv 0).symm i)))) = eM (F.eps x) := by
    intro x
    classical
    dsimp only [eps', LinearMap.coe_mk, AddHom.coe_mk]
    have hsm : ∀ (r : R) (m : M), (mk r) • eM m = eM (r • m) := fun r m => (eM.map_smul r m).symm
    simp only [Equiv.symm_apply_apply, p0, q0, Fin.cast_eq_self, hsm, ← map_sum]
    congr 1
    have hlin : F.eps x = F.eps (∑ a : Fin (F.rk 0), x a • Pi.single a (1 : R)) :=
      congrArg F.eps (pi_eq_sum_univ' x)
    rw [hlin, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul]
  have hlift_vec : ∀ {ι : Type} (v : ι → S), ∃ z : ι → R, ∀ i, mk (z i) = v i := fun v =>
    ⟨fun i => (Ideal.Quotient.mk_surjective (v i)).choose,
     fun i => (Ideal.Quotient.mk_surjective (v i)).choose_spec⟩
  { rk := rk'
    d := d'
    eps := eps'
    eps_surj := fun m' => by
      obtain ⟨x, hx⟩ := F.eps_surj (eM.symm m')
      refine ⟨fun i => mk (x (q0 ((eqv 0).symm i))), ?_⟩
      rw [heps', hx, eM.apply_symm_apply]
    exact_zero := fun v => by
      obtain ⟨z, hz⟩ := hlift_vec (fun i : Fin (F.rk 0) => v (eqv 0 (p0 i)))
      have hv : v = fun i => mk (z (q0 ((eqv 0).symm i))) := by
        funext i
        obtain ⟨⟨⟨j, hj⟩, a⟩, rfl⟩ := (eqv 0).surjective i
        have hj0 : j = 0 := by omega
        subst hj0
        simpa [p0, q0] using (hz a).symm
      rw [hv, heps']
      constructor
      · intro h0
        have he0 : F.eps z = 0 := eM.injective (h0.trans eM.map_zero.symm)
        obtain ⟨y, hy⟩ := (F.exact_zero z).mp he0
        let y' : ShIdx F.rk 1 → R := fun p =>
          y (Fin.cast (congrArg F.rk (by have := p.1.2; omega)) p.2)
        refine ⟨fun i => mk (y' ((eqv 1).symm i)), ?_⟩
        funext i
        obtain ⟨⟨⟨j, hj⟩, a⟩, rfl⟩ := (eqv 0).surjective i
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hd']
        simp only [Equiv.symm_apply_apply]
        have hs := congrFun (shamashDiffR_slice F H 0 0 (le_refl 0) y') a
        rw [dif_neg (by omega), add_zero] at hs
        rw [hs]; exact congrArg mk (congrFun hy a)
      · rintro ⟨u, hu⟩
        obtain ⟨y, hy⟩ := hlift_vec (fun q : ShIdx F.rk 1 => u (eqv 1 q))
        have hu' : u = fun i => mk (y ((eqv 1).symm i)) := by
          funext i; simp [hy]
        rw [hu'] at hu
        have hdiff : ∀ a : Fin (F.rk 0),
            ∃ c : R, z a - F.d 0 (fun b => y ⟨⟨0, by omega⟩, b⟩) a = f * c := by
          intro a
          apply (hmk_zero _).mp
          rw [map_sub, sub_eq_zero]
          have h1 := (congrFun hu (eqv 0 (p0 a))).symm
          rw [hd'] at h1
          simp only [Equiv.symm_apply_apply, p0] at h1
          have hs := congrFun (shamashDiffR_slice F H 0 0 (le_refl 0) y) a
          rw [dif_neg (by omega), add_zero] at hs
          exact h1.trans (congrArg mk hs)
        let c : Fin (F.rk 0) → R := fun a => (hdiff a).choose
        have hzeq : z = F.d 0 ((fun b => y ⟨⟨0, by omega⟩, b⟩) + H.s 0 c) := by
          funext a
          rw [map_add, Pi.add_apply, H.htpy_zero, Pi.smul_apply, smul_eq_mul,
              ← (hdiff a).choose_spec]
          ring
        have : F.eps z = 0 := (F.exact_zero z).mpr ⟨_, hzeq.symm⟩
        rw [this, map_zero]
    exact_succ := fun n v => by
      obtain ⟨z, hz⟩ := hlift_vec (fun q : ShIdx F.rk (n + 1) => v (eqv (n + 1) q))
      have hv : v = fun i => mk (z ((eqv (n + 1)).symm i)) := by funext i; simp [hz]
      rw [hv]
      constructor
      · intro h0
        have hw : ∀ p : ShIdx F.rk n, ∃ c : R, shamashDiffR F H n z p = f * c := fun p =>
          (hmk_zero _).mp (by have := congrFun h0 (eqv n p); rwa [hd'] at this)
        obtain ⟨y, u, hy⟩ := shamashDiffR_exact F hf H n ((n + 1) / 2 + 1) z
          (fun p hp => absurd p.1.2 (not_lt.mpr hp))
          ⟨fun p => (hw p).choose, funext fun p => (hw p).choose_spec⟩
        refine ⟨fun i => mk (y ((eqv (n + 2)).symm i)), ?_⟩
        funext i
        obtain ⟨q, rfl⟩ := (eqv (n + 1)).surjective i
        rw [hd', hy]
        simp only [Equiv.symm_apply_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
        have hmf : mk (f * u q) = 0 := (hmk_zero _).mpr ⟨u q, rfl⟩
        rw [hmf, add_zero]
      · rintro ⟨u, hu⟩
        obtain ⟨y, hy⟩ := hlift_vec (fun q : ShIdx F.rk (n + 2) => u (eqv (n + 2) q))
        have hu' : u = fun i => mk (y ((eqv (n + 2)).symm i)) := by funext i; simp [hy]
        rw [hu'] at hu
        have h1 : ∀ q, ∃ c, z q - shamashDiffR F H (n + 1) y q = f * c := fun q =>
          (hmk_zero _).mp (by
            rw [map_sub, sub_eq_zero]
            have := (congrFun hu (eqv (n + 1) q)).symm
            rw [hd'] at this; simpa using this)
        let c : ShIdx F.rk (n + 1) → R := fun q => (h1 q).choose
        have hzeq : z = shamashDiffR F H (n + 1) y + f • c :=
          funext fun q => (eq_add_of_sub_eq (h1 q).choose_spec).trans (add_comm _ _)
        obtain ⟨w, hw⟩ := shamashDiffR_comp F H n y
        funext i
        obtain ⟨p, rfl⟩ := (eqv n).surjective i
        rw [hd', hzeq, map_add, map_smul, hw, ← smul_add, Pi.smul_apply, smul_eq_mul]
        exact (hmk_zero _).mpr ⟨_, rfl⟩
    d_mem := fun n v i => by
      classical
      dsimp only [d', LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem mk ?_)
      obtain ⟨⟨j, hj⟩, idx⟩ := (eqv n).symm i
      have hs := congrFun (shamashDiffR_slice F H n j (by omega) (Pi.single a 1)) idx
      rw [hs, Pi.add_apply]
      refine Ideal.add_mem _ (F.d_mem _ _ _) ?_
      split_ifs
      · exact H.s_mem _ _ _
      · exact J.zero_mem }

/-- Lift a second homotopy `H₂` (anticommuting with `H₁`) to `shamash F hf H₁`. -/
private noncomputable def shamashHomotopy {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (F : FreeRes R M J) {f₁ f₂ : R} (hf₁ : ∀ x : R, f₁ * x = 0 → x = 0)
    (H₁ : Homotopy F f₁) (H₂ : Homotopy F f₂)
    (hanti : ∀ (n : ℕ) (x : Fin (F.rk n) → R),
      H₁.s (n + 1) (H₂.s n x) + H₂.s (n + 1) (H₁.s n x) = 0)
    (M' : Type u) [AddCommGroup M'] [Module (R ⧸ Ideal.span {f₁}) M']
    (eM : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ M M' _ _ _
      (Module.compHom M' (Ideal.Quotient.mk (Ideal.span {f₁})))) :
    Homotopy (shamash F hf₁ H₁ M' eM) (Ideal.Quotient.mk (Ideal.span {f₁}) f₂) := by
  classical
  let S := R ⧸ Ideal.span {f₁}
  let mk : R →+* S := Ideal.Quotient.mk (Ideal.span {f₁})
  let F' := shamash F hf₁ H₁ M' eM
  let eqv : ∀ n, ShIdx F.rk n ≃ Fin (F'.rk n) := shamashEquiv F.rk
  let tR : ∀ n, (ShIdx F.rk n → R) →ₗ[R] (ShIdx F.rk (n + 1) → R) := fun n =>
    { toFun := fun z p =>
        if hj : 2 * p.1.1 ≤ n then
          H₂.s (n - 2 * p.1.1) (fun a => z ⟨⟨p.1.1, by omega⟩, a⟩)
            (Fin.cast (congrArg F.rk (by omega)) p.2)
        else 0
      map_add' := fun z₁ z₂ => funext fun p => by
        by_cases hj : 2 * p.1.1 ≤ n
        · simp only [Pi.add_apply, dif_pos hj]
          exact congrFun (map_add (H₂.s (n - 2 * p.1.1))
            (fun a => z₁ ⟨⟨p.1.1, by omega⟩, a⟩) (fun a => z₂ ⟨⟨p.1.1, by omega⟩, a⟩)) _
        · simp only [Pi.add_apply, dif_neg hj, add_zero]
      map_smul' := fun r z => funext fun p => by
        by_cases hj : 2 * p.1.1 ≤ n
        · simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, dif_pos hj]
          exact congrFun (map_smul (H₂.s (n - 2 * p.1.1)) r
            (fun a => z ⟨⟨p.1.1, by omega⟩, a⟩)) _
        · simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, dif_neg hj, mul_zero] }
  let s' : ∀ n, (Fin (F'.rk n) → S) →ₗ[S] (Fin (F'.rk (n + 1)) → S) := fun n =>
    { toFun := fun v i =>
        ∑ a : ShIdx F.rk n, v (eqv n a) * mk (tR n (Pi.single a 1) ((eqv (n + 1)).symm i))
      map_add' := fun u v => funext fun i => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => funext fun i => by simp [smul_eq_mul, mul_assoc, ← Finset.mul_sum] }
  have hs' : ∀ (n : ℕ) (z : ShIdx F.rk n → R) (p : ShIdx F.rk (n + 1)),
      s' n (fun i => mk (z ((eqv n).symm i))) (eqv (n + 1) p) = mk (tR n z p) := by
    intro n z p
    dsimp only [s', LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Equiv.symm_apply_apply, ← map_mul, ← map_sum]
    congr 1
    have hlin : tR n z p = tR n (∑ a : ShIdx F.rk n, z a • Pi.single a (1 : R)) p :=
      congrArg (fun u => tR n u p) (pi_eq_sum_univ' z)
    rw [hlin, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hd' : ∀ (n : ℕ) (z : ShIdx F.rk (n + 1) → R) (p : ShIdx F.rk n),
      F'.d n (fun i => mk (z ((eqv (n + 1)).symm i))) (eqv n p) =
        mk (shamashDiffR F H₁ n z p) := by
    intro n z p
    dsimp only [F', shamash, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : (∑ a : ShIdx F.rk (n + 1),
        mk (z ((eqv (n + 1)).symm (eqv (n + 1) a))) *
        mk (shamashDiffR F H₁ n (Pi.single a 1) ((eqv n).symm (eqv n p)))) =
        mk (shamashDiffR F H₁ n z p) := by
      simp only [← map_mul, ← map_sum]
      congr 1
      calc ∑ a : ShIdx F.rk (n + 1), z ((eqv (n + 1)).symm (eqv (n + 1) a)) *
              shamashDiffR F H₁ n (Pi.single a 1) ((eqv n).symm (eqv n p))
          = ∑ a : ShIdx F.rk (n + 1), z a * shamashDiffR F H₁ n (Pi.single a 1) p :=
            Finset.sum_congr rfl fun a _ => by simp only [Equiv.symm_apply_apply]
        _ = shamashDiffR F H₁ n z p := by
            symm
            have hlin : shamashDiffR F H₁ n z p =
                shamashDiffR F H₁ n (∑ a : ShIdx F.rk (n + 1), z a • Pi.single a (1 : R)) p :=
              congrArg (fun u => shamashDiffR F H₁ n u p) (pi_eq_sum_univ' z)
            rw [hlin, map_sum, Finset.sum_apply]
            exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact hsum
  have hlift : ∀ {n : ℕ} (v : Fin (F'.rk n) → S),
      ∃ z : ShIdx F.rk n → R, v = fun i => mk (z ((eqv n).symm i)) := fun {n} v => by
    refine ⟨fun p => (Ideal.Quotient.mk_surjective (v (eqv n p))).choose, funext fun i => ?_⟩
    have hc := (Ideal.Quotient.mk_surjective (v (eqv n ((eqv n).symm i)))).choose_spec
    simpa only [Equiv.apply_symm_apply] using hc.symm
  refine
    { s := s'
      htpy_zero := fun v => by
        obtain ⟨z, rfl⟩ := hlift v
        have h1 : s' 0 (fun i => mk (z ((eqv 0).symm i))) =
            fun i => mk (tR 0 z ((eqv 1).symm i)) := by
          funext i; obtain ⟨p, rfl⟩ := (eqv 1).surjective i; simpa using hs' 0 z p
        rw [h1]; funext i; obtain ⟨⟨⟨j, hj⟩, a⟩, rfl⟩ := (eqv 0).surjective i
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
        simp only [Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
        rw [hd', ← map_mul]; congr 1
        have hsl := congrFun (shamashDiffR_slice F H₁ 0 0 (le_refl 0) (tR 0 z)) a
        rw [dif_neg (by omega), add_zero] at hsl
        rw [hsl]
        have harg : (fun i_1 : Fin (F.rk ((0 - 2 * 0) + 1)) =>
            tR 0 z ⟨⟨0, Nat.zero_lt_one⟩, Fin.cast (congrArg F.rk rfl) i_1⟩) =
            H₂.s 0 (fun b => z ⟨⟨0, hj⟩, b⟩) := by
          funext k; dsimp only [tR, LinearMap.coe_mk, AddHom.coe_mk]
          rw [dif_pos (le_refl 0)]; rfl
        rw [harg, H₂.htpy_zero, Pi.smul_apply, smul_eq_mul]
      htpy_succ := fun n v => by
        obtain ⟨z, rfl⟩ := hlift v
        have h1 : s' (n + 1) (fun i => mk (z ((eqv (n + 1)).symm i))) =
            fun i => mk (tR (n + 1) z ((eqv (n + 2)).symm i)) := by
          funext i; obtain ⟨p, rfl⟩ := (eqv (n + 2)).surjective i; simpa using hs' (n + 1) z p
        have h2 : F'.d n (fun i => mk (z ((eqv (n + 1)).symm i))) =
            fun i => mk (shamashDiffR F H₁ n z ((eqv n).symm i)) := by
          funext i; obtain ⟨p, rfl⟩ := (eqv n).surjective i; simpa using hd' n z p
        rw [h1, h2]; funext i; obtain ⟨⟨⟨j, hj⟩, a⟩, rfl⟩ := (eqv (n + 1)).surjective i
        have hjn : 2 * j ≤ n + 1 := by omega
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
        rw [hd', hs', ← map_add, ← map_mul]
        congr 1
        have hsl := congrFun (shamashDiffR_slice F H₁ (n + 1) j hjn (tR (n + 1) z)) a
        rw [hsl]; dsimp only [tR, LinearMap.coe_mk, AddHom.coe_mk]
        have ha1 : ∀ (h1 : j < (n + 1 + 1) / 2 + 1)
            (h2 : n + 1 + 1 - 2 * j = n + 1 - 2 * j + 1)
            (h3 : n + 1 - 2 * j + 1 = n + 1 + 1 - 2 * j),
            (fun b : Fin (F.rk ((n + 1 - 2 * j) + 1)) =>
              if h : 2 * (⟨j, h1⟩ : Fin _).1 ≤ n + 1 then
                H₂.s (n + 1 - 2 * (⟨j, h1⟩ : Fin _).1) (fun c => z ⟨⟨j, by omega⟩, c⟩)
                  (Fin.cast (congrArg F.rk h2) (Fin.cast (congrArg F.rk h3) b))
              else 0) = H₂.s (n + 1 - 2 * j) (fun c => z ⟨⟨j, hj⟩, c⟩) := by
          intro h1 h2 h3; funext b; dsimp only; rw [dif_pos hjn]
          simp only [Fin.cast_cast, Fin.cast_eq_self]
        by_cases hjn0 : 2 * j ≤ n
        · rw [dif_pos hjn0, Pi.add_apply, ha1 _ (by omega) (by omega)]
          have hm : n + 1 - 2 * j = (n - 2 * j) + 1 := by omega
          have hdz := shamashDiffR_slice F H₁ n j hjn0 z
          rw [hdz, map_add, Pi.add_apply]
          have hmain : F.d (n + 1 - 2 * j) (H₂.s (n + 1 - 2 * j) (fun c => z ⟨⟨j, hj⟩, c⟩)) a +
              H₂.s (n - 2 * j) (F.d (n - 2 * j)
                (fun c => z ⟨⟨j, by omega⟩, Fin.cast (congrArg F.rk (by dsimp only; omega)) c⟩))
                (Fin.cast (congrArg F.rk hm) a) =
              f₂ * z ⟨⟨j, hj⟩, a⟩ := by
            let vz : Fin (F.rk ((n - 2 * j) + 1)) → R :=
              fun c => z ⟨⟨j, hj⟩, Fin.cast (congrArg F.rk hm.symm) c⟩
            have : F.d (n + 1 - 2 * j) (H₂.s (n + 1 - 2 * j) (fun c => z ⟨⟨j, hj⟩, c⟩)) a =
                F.d ((n - 2 * j) + 1) (H₂.s ((n - 2 * j) + 1) vz)
                  (Fin.cast (congrArg F.rk hm) a) := by
              simpa only [Fin.cast_cast, Fin.cast_eq_self] using
                ds_cast F H₂ hm (fun c => z ⟨⟨j, hj⟩, c⟩) (Fin.cast (congrArg F.rk hm) a)
            rw [this, ← Pi.add_apply, H₂.htpy_succ (n - 2 * j) vz, Pi.smul_apply, smul_eq_mul]
            dsimp only [vz]; simp only [Fin.cast_cast, Fin.cast_eq_self]
          have hcross : (if hj2 : 2 * (j + 1) ≤ n + 2 then
              fun i' : Fin (F.rk (n + 1 - 2 * j)) => H₁.s (n + 2 - 2 * (j + 1))
                (fun b => if h : 2 * (j + 1) ≤ n + 1 then
                  H₂.s (n + 1 - 2 * (j + 1)) (fun c => z ⟨⟨j + 1, by omega⟩, c⟩)
                    (Fin.cast (congrArg F.rk (by omega)) b)
                else 0) (Fin.cast (congrArg F.rk (by omega)) i')
              else 0) a +
              H₂.s (n - 2 * j) (if hj2 : 2 * (j + 1) ≤ n + 1 then
                fun i' => H₁.s (n + 1 - 2 * (j + 1))
                  (fun c => z ⟨⟨j + 1, by omega⟩, c⟩) (Fin.cast (congrArg F.rk (by omega)) i')
                else 0) (Fin.cast (congrArg F.rk hm) a) = 0 := by
            by_cases h2 : 2 * (j + 1) ≤ n + 1
            · rw [dif_pos (show 2 * (j + 1) ≤ n + 2 by omega), dif_pos h2]
              simp only [dif_pos h2]
              set q := n + 1 - 2 * (j + 1)
              let vz1 : Fin (F.rk q) → R := fun c => z ⟨⟨j + 1, by omega⟩, c⟩
              have e1 : H₁.s (n + 2 - 2 * (j + 1))
                  (fun b => H₂.s q vz1 (Fin.cast (congrArg F.rk (by omega)) b))
                  (Fin.cast (congrArg F.rk (by dsimp only; omega)) a) =
                  H₁.s (q + 1) (H₂.s q vz1) (Fin.cast (congrArg F.rk (by dsimp only; omega)) a) :=
                s_cast H₁ (show q + 1 = n + 2 - 2 * (j + 1) by omega) (H₂.s q vz1) _
              have e2 : H₂.s (n - 2 * j)
                  (fun b => H₁.s q vz1 (Fin.cast (congrArg F.rk (by omega)) b))
                  (Fin.cast (congrArg F.rk hm) a) =
                  H₂.s (q + 1) (H₁.s q vz1) (Fin.cast (congrArg F.rk (by dsimp only; omega)) a) :=
                s_cast H₂ (show q + 1 = n - 2 * j by omega) (H₁.s q vz1) _
              rw [e1, e2, ← Pi.add_apply, hanti q vz1, Pi.zero_apply]
            · rw [dif_pos (show 2 * (j + 1) ≤ n + 2 by omega), dif_neg h2, map_zero,
                  Pi.zero_apply, add_zero]
              simp only [dif_neg h2]
              change H₁.s (n + 2 - 2 * (j + 1)) 0 _ = 0
              rw [map_zero, Pi.zero_apply]
          linear_combination hmain + hcross
        · have hm0 : n + 1 - 2 * j = 0 := by omega
          rw [dif_neg hjn0, dif_neg (show ¬ (2 * (j + 1) ≤ n + 2) by omega),
              Pi.add_apply, Pi.zero_apply, add_zero, add_zero, ha1 _ (by omega) (by omega)]
          let vz : Fin (F.rk 0) → R := fun c => z ⟨⟨j, hj⟩, Fin.cast (congrArg F.rk hm0.symm) c⟩
          have : F.d (n + 1 - 2 * j) (H₂.s (n + 1 - 2 * j) (fun c => z ⟨⟨j, hj⟩, c⟩)) a =
              F.d 0 (H₂.s 0 vz) (Fin.cast (congrArg F.rk hm0) a) := by
            simpa only [Fin.cast_cast, Fin.cast_eq_self] using
              ds_cast F H₂ hm0 (fun c => z ⟨⟨j, hj⟩, c⟩) (Fin.cast (congrArg F.rk hm0) a)
          rw [this, H₂.htpy_zero vz, Pi.smul_apply, smul_eq_mul]
          dsimp only [vz]; simp only [Fin.cast_cast, Fin.cast_eq_self]
      sq_zero := fun n v => by
        obtain ⟨z, rfl⟩ := hlift v
        have h1 : s' n (fun i => mk (z ((eqv n).symm i))) =
            fun i => mk (tR n z ((eqv (n + 1)).symm i)) := by
          funext i; obtain ⟨p, rfl⟩ := (eqv (n + 1)).surjective i; simpa using hs' n z p
        rw [h1]; funext i; obtain ⟨⟨⟨j, hj⟩, a⟩, rfl⟩ := (eqv (n + 2)).surjective i
        rw [hs']; dsimp only [tR, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hjn : 2 * j ≤ n
        · rw [dif_pos (show 2 * j ≤ n + 1 by omega)]
          simp only [dif_pos hjn]
          have hsc := s_cast H₂ (show (n - 2 * j) + 1 = n + 1 - 2 * j by omega)
            (H₂.s (n - 2 * j) (fun c => z ⟨⟨j, by omega⟩, c⟩))
            (Fin.cast (congrArg F.rk (by dsimp only; omega)) a)
          rw [hsc, H₂.sq_zero, Pi.zero_apply, map_zero]; rfl
        · split_ifs with h1'
          · have h0 : (fun _ : Fin (F.rk (n + 1 - 2 * j)) => (0 : R)) = 0 := rfl
            rw [h0, map_zero, Pi.zero_apply, map_zero]; rfl
          · exact map_zero mk
      s_mem := fun n v i => by
        dsimp only [s', LinearMap.coe_mk, AddHom.coe_mk]
        refine Submodule.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem mk ?_)
        dsimp only [tR, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs
        · exact H₂.s_mem _ _ _
        · exact J.zero_mem }

/-! ### Section 3: 2-variable Koszul complex and general 2-relation complete intersections -/

private abbrev kRk : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ + 3 => 0

private lemma shamash2_rk (n : ℕ) :
    (∑ j : Fin (n / 2 + 1),
      ∑ k : Fin ((n - 2 * j.1) / 2 + 1), kRk (n - 2 * j.1 - 2 * k.1)) = n + 1 := by
  have h1 : ∀ m : ℕ, (∑ k : Fin (m / 2 + 1), kRk (m - 2 * k.1)) = if m = 0 then 1 else 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | m
      · rfl
      · rfl
      · have hsplit : (∑ k : Fin ((m + 2) / 2 + 1), kRk (m + 2 - 2 * k.1)) =
            kRk (m + 2) + ∑ k : Fin (m / 2 + 1), kRk (m - 2 * k.1) := by
          have he : (m + 2) / 2 = m / 2 + 1 := by omega
          let e : Fin (m / 2 + 1 + 1) ≃ Fin ((m + 2) / 2 + 1) := finCongr (by omega)
          rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          change kRk (m + 2 - 2 * (k.1 + 1)) = kRk (m - 2 * k.1)
          congr 1; omega
        rw [hsplit, ih m (by omega)]
        rcases m with _ | m <;> rfl
  simp_rw [h1]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · rfl
    · rfl
    · have hsplit : (∑ j : Fin ((n + 2) / 2 + 1), if n + 2 - 2 * j.1 = 0 then 1 else 2) =
          2 + ∑ j : Fin (n / 2 + 1), if n - 2 * j.1 = 0 then 1 else 2 := by
        let e : Fin (n / 2 + 1 + 1) ≃ Fin ((n + 2) / 2 + 1) := finCongr (by omega)
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        change (if n + 2 - 2 * (j.1 + 1) = 0 then 1 else 2) = _
        have : n + 2 - 2 * (j.1 + 1) = n - 2 * j.1 := by omega
        rw [this]
      rw [hsplit, ih n (by omega)]; omega

private noncomputable def evalXY {B : Type u} [CommRing B] (a₁ a₂ : B) : B[X][X] →+* B :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom a₁) a₂

private lemma sub_eval_eq_mul {A : Type u} [CommRing A] (a : A) (p : A[X]) :
    ∃ q : A[X], p = C (p.eval a) + (X - C a) * q := by
  refine Polynomial.induction_on' p ?_ ?_
  · rintro p₁ p₂ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    rw [Polynomial.eval_add, map_add, mul_add]
    linear_combination h₁ + h₂
  · intro k c
    have hk : ∃ r : A[X], (X : A[X]) ^ k - C (a ^ k) = (X - C a) * r := by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        rcases ih with ⟨r, hr⟩
        refine ⟨X ^ k + C a * r, ?_⟩
        calc (X : A[X]) ^ (k + 1) - C (a ^ (k + 1))
            = (X - C a) * X ^ k + C a * (X ^ k - C (a ^ k)) := by
              simp only [pow_succ, map_mul]; ring
          _ = (X - C a) * (X ^ k + C a * r) := by rw [hr]; ring
    rcases hk with ⟨r, hr⟩
    refine ⟨C c * r, ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_mul]
    linear_combination C c * hr

private lemma X_sub_C_mul_eq_zero {A : Type u} [CommRing A] (a : A) {p : A[X]}
    (hp : (X - C a) * p = 0) : p = 0 := by
  by_contra hp0
  have hc := congrArg (fun f : A[X] => f.coeff (p.natDegree + 1)) hp
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero, sub_zero,
      Polynomial.coeff_zero] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hc

private noncomputable def koszul2D {B : Type u} [CommRing B] (a₁ a₂ : B) :
    ∀ n : ℕ, (Fin (kRk (n + 1)) → B[X][X]) →ₗ[B[X][X]] (Fin (kRk n) → B[X][X])
  | 0 =>
    { toFun := fun v _ => C (X - C a₁) * v 0 + (X - C (C a₂)) * v 1
      map_add' := fun u v => funext fun _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun r v => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | 1 =>
    { toFun := fun w i => if i = 0 then -(X - C (C a₂)) * w 0 else C (X - C a₁) * w 0
      map_add' := fun u v => funext fun i => by
        dsimp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r v => funext fun i => by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  | _ + 2 => 0

private noncomputable def koszul2 {B : Type u} [CommRing B] (a₁ a₂ : B) (J : Ideal B[X][X])
    (hdx : C (X - C a₁) ∈ J) (hdy : (X - C (C a₂) : B[X][X]) ∈ J) :
    @FreeRes B[X][X] B _ _ (Module.compHom B (evalXY a₁ a₂)) J :=
  let mB : Module B[X][X] B := Module.compHom B (evalXY a₁ a₂)
  let dx : B[X][X] := C (X - C a₁)
  let dy : B[X][X] := X - C (C a₂)
  have hreg : ∀ u v : B[X][X], dx * u + dy * v = 0 →
      ∃ w : B[X][X], u = -dy * w ∧ v = dx * w := fun u v huv => by
    have hev : (X - C a₁) * u.eval (C a₂) = 0 := by
      have := congrArg (Polynomial.eval (C a₂)) huv
      simpa [dx, dy] using this
    have hu0 : u.eval (C a₂) = 0 := X_sub_C_mul_eq_zero a₁ hev
    obtain ⟨q, hq⟩ := sub_eval_eq_mul (C a₂) u
    rw [hu0, map_zero, zero_add] at hq
    refine ⟨-q, by rw [hq]; ring, ?_⟩
    exact sub_eq_zero.mp (X_sub_C_mul_eq_zero (C a₂)
      (show dy * (v - dx * (-q)) = 0 by dsimp only [dy]; linear_combination huv - dx * hq))
  let d := koszul2D a₁ a₂
  let eps : @LinearMap B[X][X] B[X][X] _ _ (RingHom.id _) (Fin (kRk 0) → B[X][X]) B _ _ _ mB :=
    { toFun := fun v => evalXY a₁ a₂ (v 0)
      map_add' := fun u v => map_add (evalXY a₁ a₂) (u 0) (v 0)
      map_smul' := fun r v => map_mul (evalXY a₁ a₂) r (v 0) }
  @FreeRes.mk B[X][X] B _ _ mB J kRk d eps
    (fun b => ⟨fun _ => C (C b), by simp [eps, evalXY]⟩)
    (fun v => by
      constructor
      · intro hv
        have hev_eq : ∀ p : B[X][X], evalXY a₁ a₂ p = (p.eval (C a₂)).eval a₁ := fun p => by
          refine Polynomial.induction_on' p
            (fun p₁ p₂ h₁ h₂ => by simp only [map_add, Polynomial.eval_add, h₁, h₂])
            (fun k q => by simp [evalXY])
        have h0 : ((v 0).eval (C a₂)).eval a₁ = 0 := (hev_eq (v 0)).symm.trans hv
        obtain ⟨q₂, hq₂⟩ := sub_eval_eq_mul (C a₂) (v 0)
        obtain ⟨q₁, hq₁⟩ := sub_eval_eq_mul a₁ ((v 0).eval (C a₂))
        rw [h0, map_zero, zero_add] at hq₁
        refine ⟨![C q₁, q₂], funext fun i => ?_⟩
        fin_cases i
        change dx * C q₁ + dy * q₂ = v 0
        rw [show dx * C q₁ = C ((v 0).eval (C a₂)) by simp only [dx, ← map_mul, ← hq₁]]
        exact hq₂.symm
      · rintro ⟨y, rfl⟩
        change evalXY a₁ a₂ (dx * y 0 + dy * y 1) = 0
        simp [dx, dy, evalXY])
    (fun n v => by
      rcases n with _ | _ | n
      · refine ⟨fun hv => ?_, fun ⟨w, hw⟩ => ?_⟩
        · obtain ⟨w, hw0, hw1⟩ := hreg (v 0) (v 1) (congrFun hv 0)
          exact ⟨fun _ => w, funext fun i => by fin_cases i; exact hw0.symm; exact hw1.symm⟩
        · rw [← hw]; funext i; fin_cases i
          change dx * (-dy * w 0) + dy * (dx * w 0) = 0; ring
      · refine ⟨fun hv => ?_, fun ⟨w, hw⟩ => by rw [← hw]; exact map_zero (d 1)⟩
        have h0 : -dy * v 0 = 0 := congrFun hv 0
        have h0' : -(dy * v 0) = 0 := (neg_mul dy (v 0)).symm.trans h0
        have h1 : dy * v 0 = 0 := neg_eq_zero.mp h0'
        have hv0 : v 0 = 0 := X_sub_C_mul_eq_zero (C a₂) h1
        exact ⟨0, funext fun i => by fin_cases i; exact hv0.symm⟩
      · exact ⟨fun _ => ⟨0, funext fun i => Fin.elim0 i⟩,
               fun ⟨w, hw⟩ => by rw [← hw]; rfl⟩)
    (fun n y i => by
      rcases n with _ | _ | n
      · exact J.add_mem (J.mul_mem_right _ hdx) (J.mul_mem_right _ hdy)
      · change (if i = 0 then -dy * y 0 else dx * y 0) ∈ J
        split_ifs
        · have : -dy * y 0 = -(dy * y 0) := neg_mul dy (y 0)
          rw [this]; exact J.neg_mem (J.mul_mem_right _ hdy)
        · exact J.mul_mem_right _ hdx
      · exact J.zero_mem)

private noncomputable def koszul2S {B : Type u} [CommRing B] (u₁ u₂ : B[X][X]) :
    ∀ n : ℕ, (Fin (kRk n) → B[X][X]) →ₗ[B[X][X]] (Fin (kRk (n + 1)) → B[X][X])
  | 0 =>
    { toFun := fun v i => if i = 0 then u₁ * v 0 else u₂ * v 0
      map_add' := fun x y => funext fun i => by
        dsimp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r x => funext fun i => by
        dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
  | 1 =>
    { toFun := fun v _ => -u₂ * v 0 + u₁ * v 1
      map_add' := fun x y => funext fun _ => by dsimp only [Pi.add_apply]; ring
      map_smul' := fun r x => funext fun _ => by
        dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  | _ + 2 => 0

private noncomputable def koszul2Homotopy {B : Type u} [CommRing B] (a₁ a₂ : B)
    (J : Ideal B[X][X]) (hdx : C (X - C a₁) ∈ J) (hdy : (X - C (C a₂) : B[X][X]) ∈ J)
    {f u₁ u₂ : B[X][X]} (hf : f = u₁ * C (X - C a₁) + u₂ * (X - C (C a₂)))
    (hu₁ : u₁ ∈ J) (hu₂ : u₂ ∈ J) :
    @Homotopy B[X][X] B _ _ (Module.compHom B (evalXY a₁ a₂)) J
      (koszul2 a₁ a₂ J hdx hdy) f := by
  let mB : Module B[X][X] B := Module.compHom B (evalXY a₁ a₂)
  let d := koszul2D a₁ a₂
  let s := koszul2S u₁ u₂
  have hd0 : ∀ (v : Fin (kRk 1) → B[X][X]) (i : Fin (kRk 0)),
      d 0 v i = C (X - C a₁) * v 0 + (X - C (C a₂)) * v 1 := fun _ _ => rfl
  have hd1 : ∀ (v : Fin (kRk 2) → B[X][X]) (i : Fin (kRk 1)),
      d 1 v i = if i = 0 then -(X - C (C a₂)) * v 0 else C (X - C a₁) * v 0 := fun _ _ => rfl
  have hd2 : ∀ (v : Fin (kRk 3) → B[X][X]) (i : Fin (kRk 2)), d 2 v i = 0 := fun _ _ => rfl
  have hs0 : ∀ (v : Fin (kRk 0) → B[X][X]) (i : Fin (kRk 1)),
      s 0 v i = if i = 0 then u₁ * v 0 else u₂ * v 0 := fun _ _ => rfl
  have hs1 : ∀ (v : Fin (kRk 1) → B[X][X]) (i : Fin (kRk 2)),
      s 1 v i = -u₂ * v 0 + u₁ * v 1 := fun _ _ => rfl
  have hzero : ∀ x : Fin (kRk 0) → B[X][X], d 0 (s 0 x) = f • x := fun x =>
    funext fun i => by
      rw [hd0, hs0, hs0, if_pos rfl, if_neg one_ne_zero, Pi.smul_apply, smul_eq_mul, hf,
          Subsingleton.elim i 0]
      ring
  have hsucc : ∀ (n : ℕ) (x : Fin (kRk (n + 1)) → B[X][X]),
      d (n + 1) (s (n + 1) x) + s n (d n x) = f • x := fun n x => by
    rcases n with _ | _ | n
    · funext i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd1, hs0, hs1, hd0, hf]
      fin_cases i
      · change (if (0 : Fin 2) = 0 then _ else _) + (if (0 : Fin 2) = 0 then _ else _) = _ * x 0
        rw [if_pos rfl, if_pos rfl]; ring
      · change (if (1 : Fin 2) = 0 then _ else _) + (if (1 : Fin 2) = 0 then _ else _) = _ * x 1
        rw [if_neg one_ne_zero, if_neg one_ne_zero]; ring
    · funext i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd2, zero_add, hs1, hd1, hd1,
          if_pos rfl, if_neg one_ne_zero, hf, Subsingleton.elim i 0]
      ring
    · funext i; exact Fin.elim0 i
  have hsq : ∀ (n : ℕ) (x : Fin (kRk n) → B[X][X]), s (n + 1) (s n x) = 0 := fun n x => by
    rcases n with _ | n
    · funext i; rw [hs1, hs0, hs0, if_pos rfl, if_neg one_ne_zero, Pi.zero_apply]; ring
    · funext i; exact Fin.elim0 i
  have hmem : ∀ (n : ℕ) (x : Fin (kRk n) → B[X][X]) (i : Fin (kRk (n + 1))), s n x i ∈ J :=
    fun n x i => by
      rcases n with _ | _ | n
      · rw [hs0]; split_ifs
        · exact Ideal.mul_mem_right _ _ hu₁
        · exact Ideal.mul_mem_right _ _ hu₂
      · rw [hs1]; refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ hu₁)
        have hneg : -u₂ * x 0 = -(u₂ * x 0) := neg_mul u₂ (x 0)
        rw [hneg]; exact J.neg_mem (Ideal.mul_mem_right _ _ hu₂)
      · exact Fin.elim0 i
  exact @Homotopy.mk B[X][X] B _ _ mB J (koszul2 a₁ a₂ J hdx hdy) f s hzero hsucc hsq hmem

private noncomputable def mapFreeRes {R D B : Type u} [CommRing R] [CommRing D]
    [CommRing B] (e : R ≃+* D) (aug : D →+* B) {JR : Ideal R} {JD : Ideal D}
    (hJ : JR.map e.toRingHom ≤ JD)
    (F : @FreeRes R B _ _ (Module.compHom B (aug.comp e.toRingHom)) JR) :
    @FreeRes D B _ _ (Module.compHom B aug) JD :=
  let mBR : Module R B := Module.compHom B (aug.comp e.toRingHom)
  let mBD : Module D B := Module.compHom B aug
  @FreeRes.mk D B _ _ mBD JD F.rk
    (fun k =>
      { toFun := fun v i => e (F.d k (fun j => e.symm (v j)) i)
        map_add' := fun u v => funext fun i => by
          have he : (fun j => e.symm ((u + v) j)) =
              (fun j => e.symm (u j)) + (fun j => e.symm (v j)) :=
            funext fun j => map_add e.symm (u j) (v j)
          rw [he, map_add, Pi.add_apply, map_add, Pi.add_apply]
        map_smul' := fun c v => funext fun i => by
          have he : (fun j => e.symm ((c • v) j)) = e.symm c • (fun j => e.symm (v j)) :=
            funext fun j => map_mul e.symm c (v j)
          rw [he, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, e.apply_symm_apply]; rfl })
    (@LinearMap.mk D D _ _ (RingHom.id D) (Fin (F.rk 0) → D) B _ _ _ mBD
      { toFun := fun v => F.eps (fun j => e.symm (v j))
        map_add' := fun u v => by
          have he : (fun j => e.symm ((u + v) j)) =
              (fun j => e.symm (u j)) + (fun j => e.symm (v j)) :=
            funext fun j => map_add e.symm (u j) (v j)
          rw [he, map_add] }
      (fun c v => by
        let _ : Module R B := mBR
        have hm := F.eps.map_smul (e.symm c) (fun j => e.symm (v j))
        have he : (fun j => e.symm ((c • v) j)) = e.symm c • (fun j => e.symm (v j)) :=
          funext fun j => map_mul e.symm c (v j)
        change F.eps (fun j => e.symm ((c • v) j)) = aug c * F.eps (fun j => e.symm (v j))
        rw [he, hm]
        change aug (e (e.symm c)) * _ = aug c * _
        rw [e.apply_symm_apply]))
    (fun b => by
      obtain ⟨u, rfl⟩ := F.eps_surj b
      refine ⟨fun j => e (u j), ?_⟩
      change F.eps (fun j => e.symm (e (u j))) = F.eps u
      simp only [RingEquiv.symm_apply_apply])
    (fun v => by
      change F.eps (fun j => e.symm (v j)) = 0 ↔ _
      rw [F.exact_zero]
      refine ⟨fun ⟨y, hy⟩ => ⟨fun j => e (y j), funext fun i => ?_⟩,
        fun ⟨y, hy⟩ => ⟨fun j => e.symm (y j), funext fun i => ?_⟩⟩
      · change e (F.d 0 (fun j => e.symm (e (y j))) i) = v i
        simp only [RingEquiv.symm_apply_apply]
        exact (congrArg e (congrFun hy i)).trans (e.apply_symm_apply (v i))
      · apply e.injective
        rw [e.apply_symm_apply]; exact congrFun hy i)
    (fun k v => by
      have h0 : (fun i => e (F.d k (fun j => e.symm (v j)) i)) = 0 ↔
          F.d k (fun j => e.symm (v j)) = 0 :=
        ⟨fun h => funext fun i => e.injective ((congrFun h i).trans (map_zero e).symm),
         fun h => funext fun i => by change e _ = 0; rw [congrFun h i, Pi.zero_apply, map_zero]⟩
      change (fun i => e (F.d k (fun j => e.symm (v j)) i)) = 0 ↔ _
      rw [h0, F.exact_succ]
      refine ⟨fun ⟨y, hy⟩ => ⟨fun j => e (y j), funext fun i => ?_⟩,
        fun ⟨y, hy⟩ => ⟨fun j => e.symm (y j), funext fun i => ?_⟩⟩
      · change e (F.d (k + 1) (fun j => e.symm (e (y j))) i) = v i
        simp only [RingEquiv.symm_apply_apply]
        exact (congrArg e (congrFun hy i)).trans (e.apply_symm_apply (v i))
      · apply e.injective
        rw [e.apply_symm_apply]; exact congrFun hy i)
    (fun k _ i => hJ (Ideal.mem_map_of_mem e.toRingHom (F.d_mem k _ i)))

private lemma koszul2Homotopy_anti {B : Type u} [CommRing B] (a₁ a₂ : B)
    (J : Ideal B[X][X]) (hdx : C (X - C a₁) ∈ J) (hdy : (X - C (C a₂) : B[X][X]) ∈ J)
    {f₁ f₂ u₁₁ u₁₂ u₂₁ u₂₂ : B[X][X]}
    (hf₁ : f₁ = u₁₁ * C (X - C a₁) + u₁₂ * (X - C (C a₂)))
    (hf₂ : f₂ = u₂₁ * C (X - C a₁) + u₂₂ * (X - C (C a₂)))
    (hu₁₁ : u₁₁ ∈ J) (hu₁₂ : u₁₂ ∈ J) (hu₂₁ : u₂₁ ∈ J) (hu₂₂ : u₂₂ ∈ J)
    (k : ℕ) (x : Fin (kRk k) → B[X][X]) :
    let _ : Module B[X][X] B := Module.compHom B (evalXY a₁ a₂)
    (koszul2Homotopy a₁ a₂ J hdx hdy hf₁ hu₁₁ hu₁₂).s (k + 1)
      ((koszul2Homotopy a₁ a₂ J hdx hdy hf₂ hu₂₁ hu₂₂).s k x) +
    (koszul2Homotopy a₁ a₂ J hdx hdy hf₂ hu₂₁ hu₂₂).s (k + 1)
      ((koszul2Homotopy a₁ a₂ J hdx hdy hf₁ hu₁₁ hu₁₂).s k x) = 0 := by
  intro _
  rcases k with _ | k
  · funext (_ : Fin 1)
    change (-u₁₂ * (u₂₁ * x 0) + u₁₁ * (u₂₂ * x 0)) +
        (-u₂₂ * (u₁₁ * x 0) + u₂₁ * (u₁₂ * x 0)) = 0
    ring
  · funext i; exact Fin.elim0 i

private def compHomEquiv {R S : Type u} [CommRing R] [CommRing S] (M : Type u) [CommRing M]
    (f : R →+* M) (g : S →+* M) (h : R →+* S) (hfg : ∀ r, f r = g (h r)) :
    @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ M M _ _
      (Module.compHom M f) (Module.compHom M (g.comp h)) :=
  @LinearEquiv.mk R R _ _ (RingHom.id R) (RingHom.id R) _ _ M M _ _
    (Module.compHom M f) (Module.compHom M (g.comp h))
    (@LinearMap.mk R R _ _ (RingHom.id R) M M _ _ (Module.compHom M f)
      (Module.compHom M (g.comp h)) ⟨id, fun _ _ => rfl⟩ fun r b => congrArg (· * b) (hfg r))
    id (fun _ => rfl) (fun _ => rfl)

/-- Unified 2-relation complete intersection syzygy-dimension theorem. -/
private lemma ci2_syzygy_finrank {K B D : Type u} [Field K]
    [CommRing B] [Algebra K B] [Module.Finite K B]
    [CommRing D] [Algebra K D] [Module.Finite K D]
    (a₁ a₂ : B) (f₁ f₂ u₁₁ u₁₂ u₂₁ u₂₂ : B[X][X])
    (hf₁_eq : f₁ = u₁₁ * C (X - C a₁) + u₁₂ * (X - C (C a₂)))
    (hf₂_eq : f₂ = u₂₁ * C (X - C a₁) + u₂₂ * (X - C (C a₂)))
    (hf₁_reg : ∀ p : B[X][X], f₁ * p = 0 → p = 0)
    (hf₂_reg : ∀ p q : B[X][X], f₂ * p = f₁ * q → ∃ r : B[X][X], p = f₁ * r)
    (eC : (B[X][X] ⧸ Ideal.span ({f₁, f₂} : Set B[X][X])) ≃+* D)
    (heC_K : ∀ c : K, eC (Ideal.Quotient.mk _ (C (C (algebraMap K B c)))) = algebraMap K D c)
    (aug : D →+* B)
    (haug : ∀ p : B[X][X], aug (eC (Ideal.Quotient.mk _ p)) = evalXY a₁ a₂ p)
    (JC : Ideal D) {m : ℕ} (hJC : JC ^ m = ⊥)
    (hmem : ∀ g ∈ ({C (X - C a₁), X - C (C a₂), u₁₁, u₁₂, u₂₁, u₂₂} : Set B[X][X]),
      eC (Ideal.Quotient.mk _ g) ∈ JC) (n : ℕ) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module K N) (_ : Module D N)
      (_ : IsScalarTower K D N),
      @IsNthSyzygy D _ (n + 1) B N _ (Module.compHom B aug) _ _ ∧
      Module.finrank K N = syzRec (· + 1) (Module.finrank K D) (Module.finrank K B) n := by
  let S : Set B[X][X] := {C (X - C a₁), X - C (C a₂), u₁₁, u₁₂, u₂₁, u₂₂}
  let J : Ideal B[X][X] := Ideal.span S
  have hdx : C (X - C a₁) ∈ J := Ideal.subset_span (by simp [S])
  have hdy : (X - C (C a₂) : B[X][X]) ∈ J := Ideal.subset_span (by simp [S])
  have hu11 : u₁₁ ∈ J := Ideal.subset_span (by simp [S])
  have hu12 : u₁₂ ∈ J := Ideal.subset_span (by simp [S])
  have hu21 : u₂₁ ∈ J := Ideal.subset_span (by simp [S])
  have hu22 : u₂₂ ∈ J := Ideal.subset_span (by simp [S])
  let mB0 : Module B[X][X] B := Module.compHom B (evalXY a₁ a₂)
  let K0 := koszul2 a₁ a₂ J hdx hdy
  let H1 := koszul2Homotopy a₁ a₂ J hdx hdy hf₁_eq hu11 hu12
  let H2 := koszul2Homotopy a₁ a₂ J hdx hdy hf₂_eq hu21 hu22
  have hanti := koszul2Homotopy_anti a₁ a₂ J hdx hdy hf₁_eq hf₂_eq hu11 hu12 hu21 hu22
  let R1 := B[X][X] ⧸ Ideal.span ({f₁} : Set B[X][X])
  let _ : CommRing R1 := Ideal.Quotient.commRing _
  let mk1 : B[X][X] →+* R1 := Ideal.Quotient.mk _
  have hf1_ev : evalXY a₁ a₂ f₁ = 0 := by simp [hf₁_eq, evalXY]
  let ev1 : R1 →+* B := Ideal.Quotient.lift _ (evalXY a₁ a₂) fun p hp => by
    rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩; simp [map_mul, hf1_ev]
  let mB1 : Module R1 B := Module.compHom B ev1
  let eM1 : @LinearEquiv B[X][X] B[X][X] _ _ (RingHom.id _) (RingHom.id _) _ _ B B _ _ mB0
      (let _ := mB1; Module.compHom B mk1) :=
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let K1 := @shamash B[X][X] B _ _ mB0 J K0 f₁ hf₁_reg H1 B _ mB1 eM1
  let H2' := @shamashHomotopy B[X][X] B _ _ mB0 J K0 f₁ f₂ hf₁_reg H1 H2 hanti B _ mB1 eM1
  have hf2'_reg : ∀ x : R1, mk1 f₂ * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨q, hq⟩
    obtain ⟨r, rfl⟩ := hf₂_reg p q hq
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))
  let R2 := R1 ⧸ Ideal.span ({mk1 f₂} : Set R1)
  let _ : CommRing R2 := Ideal.Quotient.commRing _
  let mk2 : R1 →+* R2 := Ideal.Quotient.mk _
  let I12 : Ideal B[X][X] := Ideal.span ({f₁, f₂} : Set B[X][X])
  let toD1 : R1 →+* D :=
    Ideal.Quotient.lift (Ideal.span ({f₁} : Set B[X][X]))
      (eC.toRingHom.comp (Ideal.Quotient.mk I12)) fun p hp => by
      rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩
      have hf0 : Ideal.Quotient.mk I12 (f₁ * q) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right q I12 (Ideal.subset_span (Set.mem_insert f₁ {f₂})))
      change eC (Ideal.Quotient.mk I12 (f₁ * q)) = 0
      rw [hf0, map_zero]
  let toD : R2 →+* D :=
    Ideal.Quotient.lift (Ideal.span ({mk1 f₂} : Set R1)) toD1 fun x hx => by
      rw [Ideal.mem_span_singleton] at hx; rcases hx with ⟨y, rfl⟩
      have hf0 : toD1 (mk1 f₂) = 0 := by
        have hq0 : Ideal.Quotient.mk I12 f₂ = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_insert_of_mem f₁ (Set.mem_singleton f₂)))
        change eC (Ideal.Quotient.mk I12 f₂) = 0
        rw [hq0, map_zero]
      rw [map_mul, hf0, zero_mul]
  let fromQ : (B[X][X] ⧸ I12) →+* R2 :=
    Ideal.Quotient.lift I12 (mk2.comp mk1) fun p hp => by
      refine Submodule.span_induction ?_ (map_zero _)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
      rintro x (hx | hx)
      · rw [hx]; change mk2 (mk1 f₁) = 0
        rw [show mk1 f₁ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
            map_zero]
      · rw [Set.mem_singleton_iff.mp hx]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let eR2C : R2 ≃+* D :=
    { toFun := toD
      invFun := fun c => fromQ (eC.symm c)
      left_inv := fun z => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
        change fromQ (eC.symm (eC (Ideal.Quotient.mk I12 p))) = mk2 (mk1 p)
        rw [eC.symm_apply_apply]; rfl
      right_inv := fun c => by
        obtain ⟨q, rfl⟩ := eC.surjective c
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        change toD (fromQ (eC.symm (eC (Ideal.Quotient.mk I12 p)))) = eC (Ideal.Quotient.mk I12 p)
        rw [eC.symm_apply_apply]; rfl
      map_mul' := map_mul toD
      map_add' := map_add toD }
  let mBC : Module D B := Module.compHom B aug
  let mB2 : Module R2 B := Module.compHom B (aug.comp eR2C.toRingHom)
  have heM2 : ∀ r : R1, ev1 r = (aug.comp eR2C.toRingHom) (mk2 r) := fun r => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (haug p).symm
  let eM2 := compHomEquiv B ev1 (aug.comp eR2C.toRingHom) mk2 heM2
  let K2 := @shamash R1 B _ _ mB1 _ K1 (mk1 f₂) hf2'_reg H2' B _ mB2 eM2
  have hJmap : ((J.map mk1).map mk2).map eR2C.toRingHom ≤ JC := by
    rw [Ideal.map_map, Ideal.map_map, Ideal.map_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hmem g hg
  let KC : @FreeRes D B _ _ mBC JC := mapFreeRes eR2C aug hJmap K2
  have htower : @IsScalarTower K D B _ mBC.toSMul _ :=
    IsScalarTower.of_algebraMap_smul fun c b => by
      change aug (algebraMap K D c) * b = c • b
      rw [← heC_K c, haug]; simp [evalXY, Algebra.smul_def]
  have hrk : KC.rk = (· + 1) := funext shamash2_rk
  obtain ⟨N, hN1, hN2, hN3, hN4, hsyz, hfr⟩ :=
    @FreeRes.syzygy_finrank K D B _ _ _ _ _ _ mBC htower _ JC m hJC KC n
  exact ⟨N, hN1, hN2, hN3, hN4, hsyz, by rwa [hrk] at hfr⟩

/-! ### Section 4: Regular sequences `(X^3, Y^2)` and `(X * Y, Y^4 - X^2)` over any `CommRing B` -/

private lemma reg_A1 (B : Type u) [CommRing B] :
    (∀ p : B[X][X], (C (X ^ 3) : B[X][X]) * p = 0 → p = 0) ∧
    (∀ p q : B[X][X], (X ^ 2 : B[X][X]) * p = C (X ^ 3) * q →
      ∃ r : B[X][X], p = C (X ^ 3) * r) := by
  have h1 : ∀ p : B[X][X], (C (X ^ 3) : B[X][X]) * p = 0 → p = 0 := by
    intro p hp; ext j i
    have hc := congrArg (fun f : B[X][X] => (f.coeff j).coeff (i + 3)) hp
    rwa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero,
         Polynomial.coeff_zero] at hc
  refine ⟨h1, fun p q hpq => ?_⟩
  let r : B[X][X] :=
    ∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.monomial j (q.coeff (j + 2))
  have hrj : ∀ j : ℕ, r.coeff j = q.coeff (j + 2) := fun j => by
    simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  refine ⟨r, ?_⟩
  ext j i
  have hq := congrArg (fun f : B[X][X] => f.coeff (j + 2)) hpq
  rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul] at hq
  rw [Polynomial.coeff_C_mul, hrj, ← hq]

private lemma reg_A2 (B : Type u) [CommRing B] :
    (∀ p : B[X][X], (C X * X : B[X][X]) * p = 0 → p = 0) ∧
    (∀ p q : B[X][X], (X ^ 4 - C (X ^ 2) : B[X][X]) * p = (C X * X) * q →
      ∃ r : B[X][X], p = (C X * X) * r) := by
  have hcoeff_XY : ∀ (g : B[X][X]) (j i : ℕ),
      (((C X * X : B[X][X]) * g).coeff j).coeff i =
        if j = 0 ∨ i = 0 then 0 else (g.coeff (j - 1)).coeff (i - 1) := by
    intro g j i
    rw [mul_assoc, Polynomial.coeff_C_mul]
    rcases j with _ | j
    · simp
    · rw [Polynomial.coeff_X_mul]
      rcases i with _ | i <;> simp
  refine ⟨fun p hp => ?_, fun p q hpq => ?_⟩
  · ext j i
    have hc := congrArg (fun f : B[X][X] => (f.coeff (j + 1)).coeff (i + 1)) hp
    simpa [hcoeff_XY] using hc
  · have hp0i : ∀ i : ℕ, (p.coeff 0).coeff i = 0 := fun i => by
      have h := congrArg (fun f : B[X][X] => (f.coeff 0).coeff (i + 2)) hpq
      rw [hcoeff_XY, if_pos (Or.inl rfl), sub_mul, Polynomial.coeff_sub] at h
      have hz : (((X : B[X][X]) ^ 4 * p).coeff 0) = 0 := by
        rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp
      rw [hz, zero_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_mul, neg_eq_zero] at h
      exact h
    have hpj0 : ∀ j : ℕ, (p.coeff j).coeff 0 = 0 := fun j => by
      have h := congrArg (fun f : B[X][X] => (f.coeff (j + 4)).coeff 0) hpq
      rw [hcoeff_XY, if_pos (Or.inr rfl), sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_sub] at h
      have hz : ((X : B[X]) ^ 2 * p.coeff (j + 4)).coeff 0 = 0 := by
        rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp
      rwa [hz, sub_zero] at h
    let r : B[X][X] :=
      ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j (p.coeff (j + 1)).divX
    have hrj : ∀ j : ℕ, r.coeff j = (p.coeff (j + 1)).divX := fun j => by
      simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with h
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; ext k; simp
    refine ⟨r, ?_⟩
    ext j i
    rw [hcoeff_XY]
    rcases j with _ | j
    · simp [hp0i i]
    · rcases i with _ | i
      · simp [hpj0 (j + 1)]
      · simp only [Nat.add_one_ne_zero, or_self, ↓reduceIte, Nat.add_sub_cancel]
        rw [hrj]
        exact Polynomial.coeff_divX.symm

/-! ### Section 5: General 1-vertex 2-loop bound-quiver presentation helper -/

private abbrev Loop2 : PUnit.{u + 1} → PUnit.{u + 1} → Type u := fun _ _ => ULift.{u} (Fin 2)

private def pathToWord :
    ∀ {a b : PUnit.{u + 1}}, QuiverPath Loop2 a b → FreeMonoid (ULift.{u} (Fin 2))
  | _, _, .nil _ => 1
  | _, _, .cons p e => pathToWord p * FreeMonoid.of e

private def wordToPath :
    FreeMonoid (ULift.{u} (Fin 2)) → QuiverPath Loop2 PUnit.unit PUnit.unit :=
  List.foldl (fun p e => .cons p e) (.nil PUnit.unit)

private lemma pathToWord_comp {a b c : PUnit.{u + 1}}
    (p : QuiverPath Loop2 a b) (q : QuiverPath Loop2 b c) :
    pathToWord (p.comp q) = pathToWord p * pathToWord q := by
  induction q with
  | nil => exact (mul_one _).symm
  | cons q e ih =>
    rw [show p.comp (q.cons e) = (p.comp q).cons e from rfl]
    simp only [pathToWord, ih, mul_assoc]

private lemma pathToWord_length {a b : PUnit.{u + 1}} (p : QuiverPath Loop2 a b) :
    (pathToWord p).length = p.length := by
  induction p with
  | nil => exact FreeMonoid.length_one
  | cons p e ih =>
    rw [show (p.cons e).length = p.length + 1 from rfl]
    simp only [pathToWord, FreeMonoid.length_mul, ih, FreeMonoid.length_of]

private def loop2PathEquiv :
    (Σ u : PUnit.{u + 1}, Σ v : PUnit.{u + 1}, QuiverPath Loop2 u v) ≃
      FreeMonoid (ULift.{u} (Fin 2)) where
  toFun t := pathToWord t.2.2
  invFun w := ⟨PUnit.unit, PUnit.unit, wordToPath w⟩
  left_inv := by
    have hp : ∀ {a b : PUnit.{u + 1}} (p : QuiverPath Loop2 a b),
        (⟨PUnit.unit, PUnit.unit, wordToPath (pathToWord p)⟩ :
          Σ u : PUnit.{u + 1}, Σ v : PUnit.{u + 1}, QuiverPath Loop2 u v) = ⟨a, b, p⟩ := by
      intro a b p; cases a; induction p with
      | nil => rfl
      | cons p e ih =>
        rename_i v₁ w₁
        cases v₁; cases w₁
        have hp' : wordToPath (pathToWord p) = p := by
          have h1 : (⟨PUnit.unit, wordToPath (pathToWord p)⟩ :
              Σ v : PUnit.{u + 1}, QuiverPath Loop2 PUnit.unit v) = ⟨PUnit.unit, p⟩ :=
            eq_of_heq (Sigma.ext_iff.mp ih).2
          exact eq_of_heq (Sigma.ext_iff.mp h1).2
        have hwc : wordToPath (pathToWord (QuiverPath.cons p e)) = QuiverPath.cons p e := by
          change List.foldl (fun r e₀ => QuiverPath.cons r e₀) (QuiverPath.nil PUnit.unit)
            (FreeMonoid.toList (pathToWord p) ++ [e]) = QuiverPath.cons p e
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact congrArg (fun q => QuiverPath.cons q e) hp'
        simp only [hwc]
    rintro ⟨u, v, p⟩; exact hp p
  right_inv w := by
    have hfold : ∀ (q : QuiverPath Loop2 PUnit.unit PUnit.unit) (l : List (ULift.{u} (Fin 2))),
        pathToWord (List.foldl (fun r e => QuiverPath.cons r e) q l) =
          pathToWord q * FreeMonoid.ofList l := by
      intro q l; induction l generalizing q with
      | nil => exact (mul_one _).symm
      | cons e l ih =>
        rw [List.foldl_cons, ih]
        change (pathToWord q * FreeMonoid.of e) * FreeMonoid.ofList l =
          pathToWord q * (FreeMonoid.of e * FreeMonoid.ofList l)
        rw [mul_assoc]
    have h0 := hfold (.nil PUnit.unit) (FreeMonoid.toList w)
    change pathToWord (wordToPath w) = 1 * w at h0
    exact h0.trans (one_mul w)

private lemma isBoundQuiver_of_two_gen {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (x y : A) (m : ℕ) (hm : 2 ≤ m)
    (hgen : Algebra.adjoin K ({x, y} : Set A) = ⊤)
    (hnil : (Ideal.span ({x, y} : Set A)) ^ m = ⊥)
    (hlin : ∀ c₀ c₁ c₂ : K,
      algebraMap K A c₀ + c₁ • x + c₂ • y ∈ (Ideal.span ({x, y} : Set A)) ^ 2 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) :
    IsBoundQuiverAlgebra K A := by
  let W := FreeMonoid (ULift.{u} (Fin 2))
  let R := MonoidAlgebra K W
  let bW : Module.Basis W K R := MonoidAlgebra.basis W K
  let b := bW.reindex loop2PathEquiv.symm
  let gen : ULift.{u} (Fin 2) → A := fun i => if i.down = 0 then x else y
  let π : R →ₐ[K] A := MonoidAlgebra.lift K A W (FreeMonoid.lift gen)
  have hπ_single : ∀ (w : W) (c : K),
      π (MonoidAlgebra.single w c) = c • FreeMonoid.lift gen w := fun w c =>
    MonoidAlgebra.lift_single (FreeMonoid.lift gen) w c
  have hbW_apply : ∀ w : W, bW w = MonoidAlgebra.single w (1 : K) := fun w => rfl
  have hb_apply : ∀ t, b t = MonoidAlgebra.single (pathToWord t.2.2) (1 : K) := fun t => by
    simp [b, hbW_apply, loop2PathEquiv]
  have hwmem : ∀ w : W, FreeMonoid.lift gen w ∈ (Ideal.span ({x, y} : Set A)) ^ w.length := by
    intro w; induction w using FreeMonoid.recOn with
    | one => simp
    | of_mul e w ih =>
      have he : gen e ∈ Ideal.span ({x, y} : Set A) := by
        dsimp only [gen]; split_ifs <;> exact Ideal.subset_span (by simp)
      rw [FreeMonoid.length_mul, FreeMonoid.length_of, add_comm, map_mul,
          FreeMonoid.lift_eval_of, pow_succ']
      exact Ideal.mul_mem_mul he ih
  refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, Loop2, fun _ _ => inferInstance,
    R, inferInstance, inferInstance, b, π, m, ?_, ?_, ?_, hm, ?_, ?_⟩
  · exact ⟨⟨PUnit.unit⟩, fun ⟨⟩ ⟨⟩ => Relation.EqvGen.refl _⟩
  · refine ⟨by simp [hb_apply, pathToWord]; rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ p q
    simp only [hb_apply, ↓reduceDIte, pathToWord_comp]
    rw [MonoidAlgebra.single_mul_single, one_mul]
  · intro a
    have ha : a ∈ Algebra.adjoin K ({x, y} : Set A) := hgen.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_
      (fun c => ⟨algebraMap K R c, π.commutes c⟩)
      (fun a₁ a₂ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ => ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩)
      (fun a₁ a₂ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ => ⟨r₁ * r₂, by rw [map_mul, hr₁, hr₂]⟩) ha
    rintro _ (rfl | rfl)
    · exact ⟨MonoidAlgebra.single (FreeMonoid.of ⟨0⟩) 1, by simp [hπ_single, gen]⟩
    · exact ⟨MonoidAlgebra.single (FreeMonoid.of ⟨1⟩) 1, by simp [hπ_single, gen]⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨⟩, ⟨⟩, p, hpm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, hb_apply, hπ_single,
        one_smul]
    have h1 : FreeMonoid.lift gen (pathToWord p) ∈ (Ideal.span ({x, y} : Set A)) ^ m :=
      Ideal.pow_le_pow_right (by rwa [pathToWord_length]) (hwmem (pathToWord p))
    simpa [hnil] using h1
  · intro r hr
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hr
    have hmem2 : ∀ w : W, 2 ≤ w.length →
        MonoidAlgebra.single w (1 : K) ∈ arrowIdealPow Loop2 b 2 := fun w hw => by
      have heq : pathToWord (wordToPath w) = w := loop2PathEquiv.right_inv w
      refine Submodule.subset_span ⟨PUnit.unit, PUnit.unit, wordToPath w, ?_, ?_⟩
      · rwa [← pathToWord_length, heq]
      · simp only [hb_apply, heq]
    classical
    let cf : W →₀ K := bW.repr r
    let w0 : W := 1
    let wx : W := FreeMonoid.of ⟨0⟩
    let wy : W := FreeMonoid.of ⟨1⟩
    let S1 : Finset W := {w0, wx, wy}
    have hshort : ∀ w : W, w.length < 2 → w ∈ S1 := fun w hw => by
      rcases h : FreeMonoid.toList w with _ | ⟨⟨i⟩, _ | _⟩
      · have hw0 : w = w0 := FreeMonoid.toList.injective h; simp [hw0, S1]
      · fin_cases i
        · have hwx : w = wx := FreeMonoid.toList.injective h; simp [hwx, S1]
        · have hwy : w = wy := FreeMonoid.toList.injective h; simp [hwy, S1]
      · have hlen : (FreeMonoid.toList w).length = w.length := rfl
        rw [h] at hlen; simp at hlen; omega
    have hdecomp : r = (cf w0) • MonoidAlgebra.single w0 (1 : K) +
        (cf wx) • MonoidAlgebra.single wx (1 : K) +
        (cf wy) • MonoidAlgebra.single wy (1 : K) +
        ∑ w ∈ cf.support.filter (fun w => 2 ≤ w.length),
          (cf w) • MonoidAlgebra.single w (1 : K) := by
      have hsum : r = ∑ w ∈ cf.support, (cf w) • MonoidAlgebra.single w (1 : K) := by
        have hbr := (bW.linearCombination_repr r).symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hbr
        simpa only [cf, hbW_apply] using hbr
      have hpart := (Finset.sum_filter_add_sum_filter_not cf.support
        (fun w : W => w.length < 2) (fun w => (cf w) • MonoidAlgebra.single w (1 : K))).symm
      have hsub : cf.support.filter (fun w : W => w.length < 2) ⊆ S1 :=
        fun w hw => hshort w (Finset.mem_filter.mp hw).2
      have hs1 : ∑ w ∈ cf.support.filter (fun w : W => w.length < 2),
          (cf w) • MonoidAlgebra.single w (1 : K) =
          ∑ w ∈ S1, (cf w) • MonoidAlgebra.single w (1 : K) :=
        Finset.sum_subset hsub fun w hwS hwn => by
          have hns : w ∉ cf.support := fun hws =>
            hwn (Finset.mem_filter.mpr ⟨hws, by
              rcases Finset.mem_insert.mp hwS with rfl | h2
              · exact Nat.zero_lt_two
              · rcases Finset.mem_insert.mp h2 with rfl | h3
                · exact Nat.one_lt_two
                · rw [Finset.mem_singleton.mp h3]; exact Nat.one_lt_two⟩)
          rw [Finsupp.notMem_support_iff.mp hns, zero_smul]
      have hne01 : w0 ≠ wx := fun h => by
        have := congrArg FreeMonoid.length h; simp [w0, wx] at this
      have hne02 : w0 ≠ wy := fun h => by
        have := congrArg FreeMonoid.length h; simp [w0, wy] at this
      have hne12 : wx ≠ wy := fun h => by
        have : (⟨0⟩ : ULift.{u} (Fin 2)) = ⟨1⟩ := FreeMonoid.of_injective h
        exact Fin.zero_ne_one (congrArg ULift.down this)
      have hs1_exp : ∑ w ∈ S1, (cf w) • MonoidAlgebra.single w (1 : K) =
          (cf w0) • MonoidAlgebra.single w0 (1 : K) +
          (cf wx) • MonoidAlgebra.single wx (1 : K) +
          (cf wy) • MonoidAlgebra.single wy (1 : K) := by
        have h0n : w0 ∉ ({wx, wy} : Finset W) := by simp [hne01, hne02]
        have h1n : wx ∉ ({wy} : Finset W) := by simp [hne12]
        let term : W → R := fun w => (cf w) • MonoidAlgebra.single w (1 : K)
        change ∑ w ∈ insert w0 (insert wx {wy}), term w = term w0 + term wx + term wy
        rw [Finset.sum_insert h0n, Finset.sum_insert h1n, Finset.sum_singleton, ← add_assoc]
      have hnot : cf.support.filter (fun w : W => ¬ w.length < 2) =
          cf.support.filter (fun w : W => 2 ≤ w.length) := by
        ext w; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      rw [hsum, hpart, hs1, hs1_exp, hnot]
    let r2 := ∑ w ∈ cf.support.filter (fun w => 2 ≤ w.length),
      (cf w) • MonoidAlgebra.single w (1 : K)
    have hr2_mem : r2 ∈ arrowIdealPow Loop2 b 2 :=
      Submodule.sum_mem _ fun w hw =>
        Submodule.smul_mem _ _ (hmem2 w (Finset.mem_filter.mp hw).2)
    have hr2_pi : π r2 ∈ (Ideal.span ({x, y} : Set A)) ^ 2 := by
      simp only [r2, map_sum, map_smul, hπ_single, one_smul]
      refine Submodule.sum_mem _ fun w hw => by
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Finset.mem_filter.mp hw).2 (hwmem w))
    have hlin_in : algebraMap K A (cf w0) + (cf wx) • x + (cf wy) • y ∈
        (Ideal.span ({x, y} : Set A)) ^ 2 := by
      have hpi := congrArg π hdecomp
      rw [hr] at hpi
      have h0 : π ((cf w0) • MonoidAlgebra.single w0 (1 : K)) = algebraMap K A (cf w0) := by
        rw [map_smul, hπ_single, one_smul, Algebra.algebraMap_eq_smul_one]; simp [w0]
      have h1 : π ((cf wx) • MonoidAlgebra.single wx (1 : K)) = (cf wx) • x := by
        rw [map_smul, hπ_single, one_smul]; simp [wx, gen]
      have h2 : π ((cf wy) • MonoidAlgebra.single wy (1 : K)) = (cf wy) • y := by
        rw [map_smul, hπ_single, one_smul]; simp [wy, gen]
      simp only [map_add] at hpi
      have heq : algebraMap K A (cf w0) + (cf wx) • x + (cf wy) • y = -(π r2) := by
        rw [← h0, ← h1, ← h2]; exact eq_neg_of_add_eq_zero_left hpi.symm
      rw [heq]; exact Submodule.neg_mem _ hr2_pi
    obtain ⟨hc0, hc1, hc2⟩ := hlin (cf w0) (cf wx) (cf wy) hlin_in
    rw [hdecomp, hc0, hc1, hc2, zero_smul, zero_smul, zero_smul, add_zero, add_zero, zero_add]
    exact hr2_mem

/-! ### Section 6: The two 6-dimensional algebras `A₁ K` and `A₂ K` over any field `K` -/

private noncomputable def I1 (K : Type u) [Field K] : Ideal K[X][X] :=
  Ideal.span ({(C (X ^ 3) : K[X][X]), X ^ 2} : Set K[X][X])

private abbrev A1 (K : Type u) [Field K] : Type u := K[X][X] ⧸ I1 K

private noncomputable def I2 (K : Type u) [Field K] : Ideal K[X][X] :=
  Ideal.span ({(C X * X : K[X][X]), X ^ 4 - C (X ^ 2)} : Set K[X][X])

private abbrev A2 (K : Type u) [Field K] : Type u := K[X][X] ⧸ I2 K

private lemma basisA1_spec (K : Type u) [Field K] :
    let mk : K[X][X] →+* A1 K := Ideal.Quotient.mk (I1 K)
    let x : A1 K := mk (C X)
    let y : A1 K := mk X
    ∃ b : Module.Basis (Fin 6) K (A1 K),
      (∀ i : Fin 6, b i = (![1, x, x ^ 2, y, x * y, x ^ 2 * y] : Fin 6 → A1 K) i) ∧
      (∀ (p : K[X][X]) (i : Fin 6), b.repr (mk p) i =
        (![(p.coeff 0).coeff 0, (p.coeff 0).coeff 1, (p.coeff 0).coeff 2,
           (p.coeff 1).coeff 0, (p.coeff 1).coeff 1, (p.coeff 1).coeff 2] : Fin 6 → K) i) := by
  intro mk0 x0 y0
  let mk : K[X][X] →ₐ[K] A1 K := Ideal.Quotient.mkₐ K (I1 K)
  let x : A1 K := mk (C X)
  let y : A1 K := mk X
  let v : Fin 6 → A1 K := ![1, x, x ^ 2, y, x * y, x ^ 2 * y]
  let toVec : K[X][X] →ₗ[K] (Fin 6 → K) :=
    { toFun := fun p => ![(p.coeff 0).coeff 0, (p.coeff 0).coeff 1, (p.coeff 0).coeff 2,
                          (p.coeff 1).coeff 0, (p.coeff 1).coeff 1, (p.coeff 1).coeff 2]
      map_add' := fun p q => funext fun i => by fin_cases i <;> simp
      map_smul' := fun c p => funext fun i => by
        fin_cases i <;> simp [Polynomial.coeff_smul, smul_eq_mul] }
  have hvan : ∀ p ∈ I1 K, toVec p = 0 := fun p hp => by
    rw [I1, Ideal.mem_span_pair] at hp
    rcases hp with ⟨a, b, rfl⟩
    have hc : ∀ j k, j < 2 → k < 3 →
        (((a * C (X ^ 3) + b * X ^ 2).coeff j).coeff k) = 0 := fun j k hj hk => by
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
          mul_comm (a.coeff j), Polynomial.coeff_X_pow_mul', if_neg (by omega),
          mul_comm b, Polynomial.coeff_X_pow_mul', if_neg (by omega),
          Polynomial.coeff_zero, add_zero]
    funext i; fin_cases i
    · exact hc 0 0 (by omega) (by omega)
    · exact hc 0 1 (by omega) (by omega)
    · exact hc 0 2 (by omega) (by omega)
    · exact hc 1 0 (by omega) (by omega)
    · exact hc 1 1 (by omega) (by omega)
    · exact hc 1 2 (by omega) (by omega)
  let coord : A1 K →ₗ[K] (Fin 6 → K) :=
    Submodule.liftQ ((I1 K).restrictScalars K) toVec (fun p hp => hvan p hp)
  have htv : ∀ p : K[X][X], coord (mk p) =
      ![(p.coeff 0).coeff 0, (p.coeff 0).coeff 1, (p.coeff 0).coeff 2,
        (p.coeff 1).coeff 0, (p.coeff 1).coeff 1, (p.coeff 1).coeff 2] := fun _ => rfl
  let fromVec : (Fin 6 → K) →ₗ[K] A1 K :=
    { toFun := fun f => ∑ i : Fin 6, f i • v i
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hcoX2 : ∀ k < 3, ((X : K[X]) ^ 2).coeff k = if k = 2 then 1 else 0 := fun k hk => by
    rw [show ((X : K[X]) ^ 2) = X ^ 2 * 1 from (mul_one _).symm,
        Polynomial.coeff_X_pow_mul', Polynomial.coeff_one]
    by_cases h2 : k = 2
    · subst h2; simp
    · rw [if_neg (by omega), if_neg h2]
  have hcv : ∀ f : Fin 6 → K, coord (fromVec f) = f := fun f => by
    have hv0 : coord 1 = ![1, 0, 0, 0, 0, 0] := by
      rw [show (1 : A1 K) = mk 1 from rfl, htv]; simp [Polynomial.coeff_one]
    have hv1 : coord x = ![0, 1, 0, 0, 0, 0] := by
      rw [htv]; simp [Polynomial.coeff_C, Polynomial.coeff_X]
    have hv2 : coord (x ^ 2) = ![0, 0, 1, 0, 0, 0] := by
      rw [show x ^ 2 = mk (C (X ^ 2)) by simp [x, ← map_pow], htv,
          Polynomial.coeff_C_zero, hcoX2 0 (by omega), hcoX2 1 (by omega), hcoX2 2 (by omega),
          Polynomial.coeff_C_of_ne_zero one_ne_zero]
      simp
    have hv3 : coord y = ![0, 0, 0, 1, 0, 0] := by
      rw [htv]; simp [Polynomial.coeff_one]
    have hv4 : coord (x * y) = ![0, 0, 0, 0, 1, 0] := by
      rw [show x * y = mk (C X * X) from (map_mul mk _ _).symm, htv]
      simp [Polynomial.coeff_X]
    have hv5 : coord (x ^ 2 * y) = ![0, 0, 0, 0, 0, 1] := by
      rw [show x ^ 2 * y = mk (C (X ^ 2) * X) by simp [x, y, ← map_pow, ← map_mul], htv]
      have hc0 : ((C (X ^ 2) * X : K[X][X]).coeff 0) = 0 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]
      have hc1 : ((C (X ^ 2) * X : K[X][X]).coeff 1) = X ^ 2 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
      rw [hc0, hc1, hcoX2 0 (by omega), hcoX2 1 (by omega), hcoX2 2 (by omega)]
      simp
    have hexp : fromVec f = f 0 • 1 + f 1 • x + f 2 • x ^ 2 +
        f 3 • y + f 4 • (x * y) + f 5 • (x ^ 2 * y) := by
      simp only [fromVec, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_six, Fin.isValue, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
    rw [hexp]; simp only [map_add, map_smul, hv0, hv1, hv2, hv3, hv4, hv5]
    funext j; fin_cases j <;> simp
  have hx3 : x ^ 3 = (0 : A1 K) := by
    rw [show x ^ 3 = mk (C (X ^ 3)) by simp [x, ← map_pow]]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hy2 : y ^ 2 = (0 : A1 K) := by
    rw [show y ^ 2 = mk (X ^ 2) from (map_pow mk X 2).symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hsub : ∀ i j : ℕ, x ^ i * y ^ j ∈ LinearMap.range fromVec := fun i j => by
    by_cases hj : 2 ≤ j
    · have hz : x ^ i * y ^ j = 0 := by
        rw [show j = 2 + (j - 2) by omega, pow_add]; rw [hy2]; ring
      rw [hz]; exact Submodule.zero_mem _
    · by_cases hi : 3 ≤ i
      · have hz : x ^ i * y ^ j = 0 := by
          rw [show i = 3 + (i - 3) by omega, pow_add]; rw [hx3]; ring
        rw [hz]; exact Submodule.zero_mem _
      · have hj' : j = 0 ∨ j = 1 := by omega
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hj' with rfl | rfl <;> rcases hi' with rfl | rfl | rfl
        · exact ⟨Pi.single 0 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
        · exact ⟨Pi.single 1 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
        · exact ⟨Pi.single 2 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
        · exact ⟨Pi.single 3 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
        · exact ⟨Pi.single 4 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
        · exact ⟨Pi.single 5 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
  have hri : ∀ z : A1 K, fromVec (coord z) = z := fun z => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hspan : mk p ∈ LinearMap.range fromVec := by
      refine Polynomial.induction_on' p
        (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) fun j q => ?_
      refine Polynomial.induction_on' q
        (fun a b ha hb => by
          rw [map_add (Polynomial.monomial j), map_add]
          exact Submodule.add_mem _ ha hb) fun i c => ?_
      have hm : mk (Polynomial.monomial j (Polynomial.monomial i c)) = c • (x ^ i * y ^ j) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            map_mul, map_pow, show C (C c * X ^ i) = algebraMap K K[X][X] c * C X ^ i by
              simp [map_mul, map_pow],
            map_mul, map_pow, AlgHom.commutes, ← Algebra.smul_def, smul_mul_assoc]
      rw [hm]; exact Submodule.smul_mem _ c (hsub i j)
    obtain ⟨f, hf⟩ := hspan
    change fromVec (coord (mk p)) = mk p
    rw [← hf, hcv f]
  let eFun : A1 K ≃ₗ[K] (Fin 6 → K) :=
    { toLinearMap := coord, invFun := fromVec, left_inv := hri, right_inv := hcv }
  refine ⟨Module.Basis.ofRepr (eFun.trans (Finsupp.linearEquivFunOnFinite K K (Fin 6)).symm),
    fun i => ?_, fun _ _ => rfl⟩
  change ∑ j : Fin 6, (Finsupp.single i (1 : K) j) • v j = v i
  rw [Finset.sum_eq_single i
    (fun j _ hj => by rw [Finsupp.single_eq_of_ne' hj.symm, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same, one_smul]

private lemma basisA2_spec (K : Type u) [Field K] :
    let mk : K[X][X] →+* A2 K := Ideal.Quotient.mk (I2 K)
    let x : A2 K := mk (C X)
    let y : A2 K := mk X
    ∃ b : Module.Basis (Fin 6) K (A2 K),
      (∀ i : Fin 6, b i = (![1, y, y ^ 2, y ^ 3, y ^ 4, x] : Fin 6 → A2 K) i) ∧
      (∀ (p : K[X][X]) (i : Fin 6), b.repr (mk p) i =
        (![(p.coeff 0).coeff 0, (p.coeff 1).coeff 0, (p.coeff 2).coeff 0,
           (p.coeff 3).coeff 0, (p.coeff 4).coeff 0 + (p.coeff 0).coeff 2, (p.coeff 0).coeff 1] :
          Fin 6 → K) i) := by
  intro mk0 x0 y0
  let mk : K[X][X] →ₐ[K] A2 K := Ideal.Quotient.mkₐ K (I2 K)
  let x : A2 K := mk (C X)
  let y : A2 K := mk X
  let v : Fin 6 → A2 K := ![1, y, y ^ 2, y ^ 3, y ^ 4, x]
  let toVec : K[X][X] →ₗ[K] (Fin 6 → K) :=
    { toFun := fun p =>
        ![(p.coeff 0).coeff 0, (p.coeff 1).coeff 0, (p.coeff 2).coeff 0,
          (p.coeff 3).coeff 0, (p.coeff 4).coeff 0 + (p.coeff 0).coeff 2, (p.coeff 0).coeff 1]
      map_add' := fun p q => funext fun i => by
        fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Polynomial.coeff_add, Matrix.cons_val, Pi.add_apply]
        ring
      map_smul' := fun c p => funext fun i => by
        fin_cases i <;> simp [Polynomial.coeff_smul, smul_eq_mul, mul_add] }
  have hvan : ∀ p ∈ I2 K, toVec p = 0 := fun p hp => by
    rw [I2, Ideal.mem_span_pair] at hp
    rcases hp with ⟨a, b, rfl⟩
    have hxy0 : ∀ j i, (j = 0 ∨ i = 0) → ((a * (C X * X)).coeff j).coeff i = 0 := by
      intro j i h; rcases h with rfl | rfl
      · rw [show a * ((C X : K[X][X]) * X) = X * (a * C X) by ring,
            Polynomial.coeff_X_mul_zero, Polynomial.coeff_zero]
      · rw [show a * ((C X : K[X][X]) * X) = (a * X) * C X by ring,
            Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_zero]
    have hb1 : ∀ j k, j < 4 → ((b * X ^ 4).coeff j).coeff k = 0 := fun j k hj => by
      rw [mul_comm, Polynomial.coeff_X_pow_mul', if_neg (by omega), Polynomial.coeff_zero]
    have hb2 : ∀ j k, k < 2 → ((b * C (X ^ 2)).coeff j).coeff k = 0 := fun j k hk => by
      rw [Polynomial.coeff_mul_C, mul_comm, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    have hb4 : ((b * X ^ 4).coeff 4).coeff 0 = (b.coeff 0).coeff 0 := by
      rw [mul_comm, Polynomial.coeff_X_pow_mul', if_pos (le_refl 4), Nat.sub_self]
    have hb02 : ((b * C (X ^ 2)).coeff 0).coeff 2 = (b.coeff 0).coeff 0 := by
      rw [Polynomial.coeff_mul_C, mul_comm, Polynomial.coeff_X_pow_mul', if_pos (le_refl 2),
          Nat.sub_self]
    have hpt : ∀ j i, (((a * (C X * X) + b * (X ^ 4 - C (X ^ 2))).coeff j).coeff i) =
        ((a * (C X * X)).coeff j).coeff i +
          (((b * X ^ 4).coeff j).coeff i - ((b * C (X ^ 2)).coeff j).coeff i) := fun j i => by
      rw [Polynomial.coeff_add, Polynomial.coeff_add, mul_sub, Polynomial.coeff_sub,
          Polynomial.coeff_sub]
    funext i; fin_cases i
    · change ((a * (C X * X) + b * (X ^ 4 - C (X ^ 2))).coeff 0).coeff 0 = 0
      rw [hpt, hxy0 0 0 (Or.inl rfl), hb1 0 0 (by omega), hb2 0 0 (by omega)]; ring
    · change ((a * (C X * X) + b * (X ^ 4 - C (X ^ 2))).coeff 1).coeff 0 = 0
      rw [hpt, hxy0 1 0 (Or.inr rfl), hb1 1 0 (by omega), hb2 1 0 (by omega)]; ring
    · change ((a * (C X * X) + b * (X ^ 4 - C (X ^ 2))).coeff 2).coeff 0 = 0
      rw [hpt, hxy0 2 0 (Or.inr rfl), hb1 2 0 (by omega), hb2 2 0 (by omega)]; ring
    · change ((a * (C X * X) + b * (X ^ 4 - C (X ^ 2))).coeff 3).coeff 0 = 0
      rw [hpt, hxy0 3 0 (Or.inr rfl), hb1 3 0 (by omega), hb2 3 0 (by omega)]; ring
    · change ((a * (C X * X) + b * (X ^ 4 - C (X ^ 2))).coeff 4).coeff 0 +
        ((a * (C X * X) + b * (X ^ 4 - C (X ^ 2))).coeff 0).coeff 2 = 0
      rw [hpt, hpt, hxy0 4 0 (Or.inr rfl), hxy0 0 2 (Or.inl rfl), hb4, hb2 4 0 (by omega),
          hb1 0 2 (by omega), hb02]; ring
    · change ((a * (C X * X) + b * (X ^ 4 - C (X ^ 2))).coeff 0).coeff 1 = 0
      rw [hpt, hxy0 0 1 (Or.inl rfl), hb1 0 1 (by omega), hb2 0 1 (by omega)]; ring
  let coord : A2 K →ₗ[K] (Fin 6 → K) :=
    Submodule.liftQ ((I2 K).restrictScalars K) toVec (fun p hp => hvan p hp)
  have htv : ∀ p : K[X][X], coord (mk p) =
      ![(p.coeff 0).coeff 0, (p.coeff 1).coeff 0, (p.coeff 2).coeff 0,
        (p.coeff 3).coeff 0, (p.coeff 4).coeff 0 + (p.coeff 0).coeff 2, (p.coeff 0).coeff 1] :=
    fun _ => rfl
  let fromVec : (Fin 6 → K) →ₗ[K] A2 K :=
    { toFun := fun f => ∑ i : Fin 6, f i • v i
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hcoY : ∀ d j : ℕ, (((X : K[X][X]) ^ d).coeff j).coeff 0 = if j = d then 1 else 0 :=
    fun d j => by
      rw [show ((X : K[X][X]) ^ d) = X ^ d * 1 from (mul_one _).symm,
          Polynomial.coeff_X_pow_mul', Polynomial.coeff_one]
      by_cases h : j = d
      · subst h; simp [Polynomial.coeff_one]
      · by_cases hle : d ≤ j
        · rw [if_pos hle, if_neg (by omega), if_neg h, Polynomial.coeff_zero]
        · rw [if_neg hle, if_neg h, Polynomial.coeff_zero]
  have hcoY0 : ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, (((X : K[X][X]) ^ d).coeff 0).coeff k = 0 :=
    fun d hd k => by
      rw [show ((X : K[X][X]) ^ d) = X ^ d * 1 from (mul_one _).symm,
          Polynomial.coeff_X_pow_mul', if_neg (by omega), Polynomial.coeff_zero]
  have hcv : ∀ f : Fin 6 → K, coord (fromVec f) = f := fun f => by
    have hv0 : coord 1 = ![1, 0, 0, 0, 0, 0] := by
      rw [show (1 : A2 K) = mk 1 from rfl, htv]; simp [Polynomial.coeff_one]
    have hy_d : ∀ d : ℕ, 1 ≤ d → coord (mk (X ^ d)) =
        ![0, if 1 = d then 1 else 0, if 2 = d then 1 else 0,
          if 3 = d then 1 else 0, if 4 = d then 1 else 0, 0] := fun d hd => by
      rw [htv, hcoY0 d hd 0, hcoY0 d hd 1, hcoY0 d hd 2, hcoY d 1, hcoY d 2, hcoY d 3,
          hcoY d 4, add_zero]
    have hv1 : coord y = ![0, 1, 0, 0, 0, 0] := by
      rw [show y = mk (X ^ 1) by rw [pow_one], hy_d 1 (by omega)]; simp
    have hv2 : coord (y ^ 2) = ![0, 0, 1, 0, 0, 0] := by
      rw [show y ^ 2 = mk (X ^ 2) from (map_pow mk X 2).symm, hy_d 2 (by omega)]; simp
    have hv3 : coord (y ^ 3) = ![0, 0, 0, 1, 0, 0] := by
      rw [show y ^ 3 = mk (X ^ 3) from (map_pow mk X 3).symm, hy_d 3 (by omega)]; simp
    have hv4 : coord (y ^ 4) = ![0, 0, 0, 0, 1, 0] := by
      rw [show y ^ 4 = mk (X ^ 4) from (map_pow mk X 4).symm, hy_d 4 (by omega)]; simp
    have hv5 : coord x = ![0, 0, 0, 0, 0, 1] := by
      rw [htv]; simp [Polynomial.coeff_C, Polynomial.coeff_X]
    have hexp : fromVec f = f 0 • 1 + f 1 • y + f 2 • y ^ 2 +
        f 3 • y ^ 3 + f 4 • y ^ 4 + f 5 • x := by
      simp only [fromVec, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_six, Fin.isValue, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
    rw [hexp]; simp only [map_add, map_smul, hv0, hv1, hv2, hv3, hv4, hv5]
    funext j; fin_cases j <;> simp
  have hxy : x * y = (0 : A2 K) := by
    rw [show x * y = mk (C X * X) from (map_mul mk _ _).symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hx2 : x ^ 2 = y ^ 4 := by
    have hsub0 : y ^ 4 - x ^ 2 = (0 : A2 K) := by
      rw [show y ^ 4 - x ^ 2 = mk (X ^ 4 - C (X ^ 2)) by simp [x, y, map_sub, map_pow]]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    exact (eq_of_sub_eq_zero hsub0).symm
  have hy5 : y ^ 5 = (0 : A2 K) := by
    rw [show y ^ 5 = y ^ 4 * y by ring, ← hx2, show x ^ 2 * y = x * (x * y) by ring]; rw [hxy]; ring
  have hx3 : x ^ 3 = (0 : A2 K) := by
    rw [show x ^ 3 = x * x ^ 2 by ring, hx2, show x * y ^ 4 = (x * y) * y ^ 3 by ring, hxy]; ring
  have hsub : ∀ i j : ℕ, x ^ i * y ^ j ∈ LinearMap.range fromVec := fun i j => by
    rcases i with _ | i
    · rw [pow_zero, one_mul]
      by_cases hj : 5 ≤ j
      · have hz : y ^ j = 0 := by rw [show j = 5 + (j - 5) by omega, pow_add]; rw [hy5]; ring
        rw [hz]; exact Submodule.zero_mem _
      · have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hj' with rfl | rfl | rfl | rfl | rfl
        · exact ⟨Pi.single 0 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
        · exact ⟨Pi.single 1 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
        · exact ⟨Pi.single 2 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
        · exact ⟨Pi.single 3 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
        · exact ⟨Pi.single 4 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
    · rcases j with _ | j
      · rw [pow_zero, mul_one]
        by_cases hi : 2 ≤ i
        · have hz : x ^ (i + 1) = 0 := by
            rw [show i + 1 = 3 + (i - 2) by omega, pow_add]; rw [hx3]; ring
          rw [hz]; exact Submodule.zero_mem _
        · have hi' : i = 0 ∨ i = 1 := by omega
          rcases hi' with rfl | rfl
          · exact ⟨Pi.single 5 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
          · rw [hx2]; exact ⟨Pi.single 4 1, by simp [fromVec, v, Fin.sum_univ_six]⟩
      · have hz : x ^ (i + 1) * y ^ (j + 1) = 0 := by
          rw [show x ^ (i + 1) * y ^ (j + 1) = x ^ i * (x * y) * y ^ j by ring]; rw [hxy]; ring
        rw [hz]; exact Submodule.zero_mem _
  have hri : ∀ z : A2 K, fromVec (coord z) = z := fun z => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hspan : mk p ∈ LinearMap.range fromVec := by
      refine Polynomial.induction_on' p
        (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) fun j q => ?_
      refine Polynomial.induction_on' q
        (fun a b ha hb => by
          rw [map_add (Polynomial.monomial j), map_add]
          exact Submodule.add_mem _ ha hb) fun i c => ?_
      have hm : mk (Polynomial.monomial j (Polynomial.monomial i c)) = c • (x ^ i * y ^ j) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            map_mul, map_pow, show C (C c * X ^ i) = algebraMap K K[X][X] c * C X ^ i by
              simp [map_mul, map_pow],
            map_mul, map_pow, AlgHom.commutes, ← Algebra.smul_def, smul_mul_assoc]
      rw [hm]; exact Submodule.smul_mem _ c (hsub i j)
    obtain ⟨f, hf⟩ := hspan
    change fromVec (coord (mk p)) = mk p
    rw [← hf, hcv f]
  let eFun : A2 K ≃ₗ[K] (Fin 6 → K) :=
    { toLinearMap := coord, invFun := fromVec, left_inv := hri, right_inv := hcv }
  refine ⟨Module.Basis.ofRepr (eFun.trans (Finsupp.linearEquivFunOnFinite K K (Fin 6)).symm),
    fun i => ?_, fun _ _ => rfl⟩
  change ∑ j : Fin 6, (Finsupp.single i (1 : K) j) • v j = v i
  rw [Finset.sum_eq_single i
    (fun j _ hj => by rw [Finsupp.single_eq_of_ne' hj.symm, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same, one_smul]

private lemma span_xy_pow_zero {A : Type u} [CommRing A] {x y : A} {m : ℕ}
    (hmon : ∀ a b : ℕ, a + b = m → x ^ a * y ^ b = 0) :
    (Ideal.span ({x, y} : Set A)) ^ m = ⊥ := by
  rw [eq_bot_iff]
  have hstep : ∀ k : ℕ, (Ideal.span ({x, y} : Set A)) ^ k ≤
      Ideal.span {z : A | ∃ a b : ℕ, a + b = k ∧ z = x ^ a * y ^ b} := by
    intro k; induction k with
    | zero =>
      intro r _
      have : (1 : A) ∈ Ideal.span {z : A | ∃ a b : ℕ, a + b = 0 ∧ z = x ^ a * y ^ b} :=
        Ideal.subset_span ⟨0, 0, rfl, by simp⟩
      have hr1 := Ideal.mul_mem_left _ r this; rwa [mul_one] at hr1
    | succ k ih =>
      rw [pow_succ', Ideal.mul_le]
      intro r hr s hs
      have hs' := ih hs
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by rw [add_mul]; exact Ideal.add_mem _ hu hv)
        (fun c u _ hu => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hu) hr
      rintro _ (rfl | rfl)
      · refine Submodule.span_induction ?_ (by simp)
          (fun u v _ _ hu hv => by rw [mul_add]; exact Ideal.add_mem _ hu hv)
          (fun c u _ hu => by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c hu) hs'
        rintro _ ⟨a, b, hab, rfl⟩
        exact Ideal.subset_span ⟨a + 1, b, by omega, by ring⟩
      · refine Submodule.span_induction ?_ (by simp)
          (fun u v _ _ hu hv => by rw [mul_add]; exact Ideal.add_mem _ hu hv)
          (fun c u _ hu => by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c hu) hs'
        rintro _ ⟨a, b, hab, rfl⟩
        exact Ideal.subset_span ⟨a, b + 1, by omega, by ring⟩
  refine (hstep m).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨a, b, hab, rfl⟩
  exact hmon a b hab

private lemma quot_two_gen_adjoin {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (mk : K[X][X] →ₐ[K] A) (hsurj : Function.Surjective mk) :
    Algebra.adjoin K ({mk (C X), mk X} : Set A) = ⊤ := by
  rw [eq_top_iff]; intro z _
  obtain ⟨p, rfl⟩ := hsurj z
  have hx : mk (C X) ∈ Algebra.adjoin K ({mk (C X), mk X} : Set A) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hy : mk X ∈ Algebra.adjoin K ({mk (C X), mk X} : Set A) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  refine Polynomial.induction_on' p
    (fun a b ha hb => by rw [map_add]; exact Subalgebra.add_mem _ ha hb) fun j q => ?_
  refine Polynomial.induction_on' q
    (fun a b ha hb => by
      rw [map_add (Polynomial.monomial j), map_add]; exact Subalgebra.add_mem _ ha hb) fun i c => ?_
  have heq : mk (Polynomial.monomial j (Polynomial.monomial i c)) =
      algebraMap K A c * mk (C X) ^ i * mk X ^ j := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, show C (C c * X ^ i) = algebraMap K K[X][X] c * C X ^ i by
          simp [map_mul, map_pow],
        map_mul, map_pow, AlgHom.commutes]
  rw [heq]
  exact Subalgebra.mul_mem _
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) (Subalgebra.pow_mem _ hx i))
    (Subalgebra.pow_mem _ hy j)

/-- Canonical ring isomorphism `(A[X][X] ⧸ (f₁, f₂)) ≃+* (A ⊗[K] A)` for `A = K[X][X] ⧸ I`. -/
private noncomputable def envEquiv {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (I : Ideal K[X][X]) (g₁ g₂ : K[X][X]) (hI : I = Ideal.span ({g₁, g₂} : Set K[X][X]))
    (eA : (K[X][X] ⧸ I) ≃ₐ[K] A) (f₁ f₂ : A[X][X])
    (hf₁ : Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A)) g₁ = f₁)
    (hf₂ : Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A)) g₂ = f₂) :
    (A[X][X] ⧸ Ideal.span ({f₁, f₂} : Set A[X][X])) ≃+* (A ⊗[K] A) := by
  let liftP : K[X][X] →+* A[X][X] :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A))
  let mkA : K[X][X] →+* A := eA.toRingHom.comp (Ideal.Quotient.mk I)
  let inl : A →+* A ⊗[K] A := (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom
  let inr : A →+* A ⊗[K] A := (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A).toRingHom
  let phi0 : A[X][X] →+* A ⊗[K] A :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom inl (inr (mkA (C X)))) (inr (mkA X))
  have hphi0_lift : ∀ p : K[X][X], phi0 (liftP p) = inr (mkA p) := fun p => by
    refine Polynomial.induction_on' p
      (fun a b ha hb => by simp only [map_add, ha, hb]) fun j q => ?_
    refine Polynomial.induction_on' q
      (fun a b ha hb => by simp only [map_add, ha, hb]) fun i c => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    have hL : phi0 (liftP (C (C c * X ^ i) * X ^ j)) =
        inl (algebraMap K A c) * inr (mkA (C X)) ^ i * inr (mkA X) ^ j := by
      simp only [map_mul, map_pow]
      have h1 : phi0 (liftP (C (C c))) = inl (algebraMap K A c) := by simp [phi0, liftP]
      have h2 : phi0 (liftP (C X)) = inr (mkA (C X)) := by simp [phi0, liftP]
      have h3 : phi0 (liftP X) = inr (mkA X) := by simp [phi0, liftP]
      rw [h1, h2, h3]
    have hR : inr (mkA (C (C c * X ^ i) * X ^ j)) =
        inr (algebraMap K A c) * inr (mkA (C X)) ^ i * inr (mkA X) ^ j := by
      have hc0 : mkA (C (C c)) = algebraMap K A c := eA.commutes c
      simp only [map_mul, map_pow, hc0]
    have hc : inl (algebraMap K A c) = inr (algebraMap K A c) := by
      change algebraMap K A c ⊗ₜ[K] (1 : A) = (1 : A) ⊗ₜ[K] algebraMap K A c
      rw [Algebra.algebraMap_eq_smul_one (A := A) c, TensorProduct.smul_tmul]
    rw [hL, hR, hc]
  let J : Ideal A[X][X] := Ideal.span ({f₁, f₂} : Set A[X][X])
  let _ : CommRing (A[X][X] ⧸ J) := Ideal.Quotient.commRing J
  have hg1 : mkA g₁ = 0 := by
    change eA (Ideal.Quotient.mk I g₁) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.subset_span (Set.mem_insert g₁ {g₂})),
        map_zero]
  have hg2 : mkA g₂ = 0 := by
    change eA (Ideal.Quotient.mk I g₂) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr
      (hI ▸ Ideal.subset_span (Set.mem_insert_of_mem g₁ rfl)), map_zero]
  let toEnv : (A[X][X] ⧸ J) →+* A ⊗[K] A :=
    Ideal.Quotient.lift J phi0 fun p hp => by
      rw [Ideal.mem_span_pair] at hp; rcases hp with ⟨u, v, rfl⟩
      rw [← hf₁, ← hf₂, map_add, map_mul, map_mul, hphi0_lift, hphi0_lift, hg1, hg2,
          map_zero, mul_zero, mul_zero, add_zero]
  let mkQ : A[X][X] →+* (A[X][X] ⧸ J) := Ideal.Quotient.mk J
  let qL : A →ₐ[K] (A[X][X] ⧸ J) :=
    { toRingHom := mkQ.comp (Polynomial.C.comp Polynomial.C)
      commutes' := fun _ => rfl }
  let qR0 : K[X][X] →+* (A[X][X] ⧸ J) := mkQ.comp liftP
  let qR1 : (K[X][X] ⧸ I) →ₐ[K] (A[X][X] ⧸ J) :=
    { toRingHom := Ideal.Quotient.lift I qR0 fun p hp => by
        rw [hI, Ideal.mem_span_pair] at hp; rcases hp with ⟨u, v, rfl⟩
        have h1 : qR0 g₁ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (hf₁.symm ▸ Ideal.subset_span (Set.mem_insert f₁ {f₂}))
        have h2 : qR0 g₂ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (hf₂.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem f₁ rfl))
        rw [map_add, map_mul, map_mul, h1, h2, mul_zero, mul_zero, add_zero]
      commutes' := fun c => by
        change mkQ (liftP (C (C c))) = mkQ (C (C (algebraMap K A c)))
        simp [liftP] }
  let qR : A →ₐ[K] (A[X][X] ⧸ J) := qR1.comp eA.symm.toAlgHom
  let fromEnv : (A ⊗[K] A) →ₐ[K] (A[X][X] ⧸ J) :=
    Algebra.TensorProduct.lift qL qR fun _ _ => Commute.all _ _
  exact
    { toFun := toEnv
      invFun := fromEnv.toRingHom
      left_inv := fun z => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
        change fromEnv (phi0 p) = mkQ p
        refine Polynomial.induction_on' p
          (fun a b ha hb => by simp only [map_add, ha, hb]) fun j q => ?_
        refine Polynomial.induction_on' q
          (fun a b ha hb => by simp only [map_add, ha, hb]) fun i a => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
        have hp0 : phi0 (C (C a * X ^ i) * X ^ j) =
            inl a * inr (mkA (C X)) ^ i * inr (mkA X) ^ j := by
          rw [map_mul, map_mul, map_mul, Polynomial.C_pow, map_pow, map_pow]
          have h1 : phi0 (C (C a)) = inl a := by simp [phi0]
          have h2 : phi0 (C X) = inr (mkA (C X)) := by simp [phi0]
          have h3 : phi0 X = inr (mkA X) := by simp [phi0]
          rw [h1, h2, h3]
        rw [hp0, map_mul, map_mul, map_pow, map_pow]
        have haL : fromEnv (inl a) = mkQ (C (C a)) := by
          change fromEnv (a ⊗ₜ[K] (1 : A)) = mkQ (C (C a))
          rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
        have hfr : ∀ p : K[X][X], fromEnv (inr (mkA p)) = mkQ (liftP p) := fun p => by
          change fromEnv ((1 : A) ⊗ₜ[K] eA (Ideal.Quotient.mk I p)) = mkQ (liftP p)
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          change qR1 (eA.symm (eA (Ideal.Quotient.mk I p))) = mkQ (liftP p)
          rw [eA.symm_apply_apply]; rfl
        have hxR : fromEnv (inr (mkA (C X))) = mkQ (C X) := by rw [hfr]; simp [liftP]
        have hyR : fromEnv (inr (mkA X)) = mkQ X := by rw [hfr]; simp [liftP]
        rw [haL, hxR, hyR]; simp only [map_mul, map_pow]
      right_inv := fun t => by
        change toEnv (fromEnv t) = t
        refine TensorProduct.induction_on t (by simp) (fun a b => ?_)
          (fun u v hu hv => by simp only [map_add, hu, hv])
        obtain ⟨q, rfl⟩ := eA.surjective b
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        have h1 : fromEnv (a ⊗ₜ[K] eA (Ideal.Quotient.mk I p)) = qL a * mkQ (liftP p) := by
          change qL a * qR1 (eA.symm (eA (Ideal.Quotient.mk I p))) = qL a * mkQ (liftP p)
          rw [eA.symm_apply_apply]; rfl
        rw [h1, map_mul]
        have hL : toEnv (qL a) = a ⊗ₜ[K] (1 : A) := by
          change phi0 (C (C a)) = a ⊗ₜ[K] (1 : A); simp [phi0, inl]
        have hR : toEnv (mkQ (liftP p)) = (1 : A) ⊗ₜ[K] eA (Ideal.Quotient.mk I p) :=
          hphi0_lift p
        rw [hL, hR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      map_mul' := map_mul toEnv
      map_add' := map_add toEnv }

private lemma env_nilpotent {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {x y : A} {m : ℕ} (hnil : (Ideal.span ({x, y} : Set A)) ^ m = ⊥) :
    (Ideal.span ({x ⊗ₜ[K] (1 : A), y ⊗ₜ[K] (1 : A),
      (1 : A) ⊗ₜ[K] x, (1 : A) ⊗ₜ[K] y} : Set (A ⊗[K] A))) ^ (2 * m) = ⊥ := by
  let inl : A →+* A ⊗[K] A := (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom
  let inr : A →+* A ⊗[K] A := (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A).toRingHom
  let IL : Ideal (A ⊗[K] A) := (Ideal.span ({x, y} : Set A)).map inl
  let IR : Ideal (A ⊗[K] A) := (Ideal.span ({x, y} : Set A)).map inr
  have hIL : IL ^ m = ⊥ := by rw [← Ideal.map_pow, hnil, Ideal.map_bot]
  have hIR : IR ^ m = ⊥ := by rw [← Ideal.map_pow, hnil, Ideal.map_bot]
  have hsub : Ideal.span ({x ⊗ₜ[K] (1 : A), y ⊗ₜ[K] (1 : A),
      (1 : A) ⊗ₜ[K] x, (1 : A) ⊗ₜ[K] y} : Set (A ⊗[K] A)) ≤ IL ⊔ IR := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact Submodule.mem_sup_left (Ideal.mem_map_of_mem inl (Ideal.subset_span (by simp)))
    · exact Submodule.mem_sup_left (Ideal.mem_map_of_mem inl (Ideal.subset_span (by simp)))
    · exact Submodule.mem_sup_right (Ideal.mem_map_of_mem inr (Ideal.subset_span (by simp)))
    · exact Submodule.mem_sup_right (Ideal.mem_map_of_mem inr (Ideal.subset_span (by simp)))
  rw [eq_bot_iff]
  refine (Ideal.pow_right_mono hsub (2 * m)).trans ?_
  change ((IL + IR) ^ (2 * m)) ≤ ⊥
  have hzero : (IL + IR) ^ (2 * m) = ⊥ := by
    rw [add_pow]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases h1 : m ≤ k
    · have h0 : IL ^ k = ⊥ := eq_bot_iff.mpr ((Ideal.pow_le_pow_right h1).trans hIL.le)
      simp [h0]
    · have h2 : m ≤ 2 * m - k := by omega
      have h0 : IR ^ (2 * m - k) = ⊥ := eq_bot_iff.mpr ((Ideal.pow_le_pow_right h2).trans hIR.le)
      simp [h0]
  exact hzero.le

private lemma ksmul_mem_ideal {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (I : Ideal A) (c : K) {a : A} (ha : a ∈ I) : c • a ∈ I := by
  rw [← one_mul a, ← smul_mul_assoc]
  exact Ideal.mul_mem_left I (c • (1 : A)) ha

private lemma psiSeq_eq_of_syz {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    [Nontrivial A] (aug : A →ₐ[K] K) {m : ℕ} (hker : (RingHom.ker aug.toRingHom) ^ m = ⊥)
    {n d : ℕ}
    (hsyz : ∃ (N : Type u) (h1 : AddCommGroup N) (h2 : Module K N) (h3 : Module A N)
      (_ : @IsScalarTower K A N _ h3.toSMul h2.toSMul),
      @IsNthSyzygy A _ (n + 1) K N _ (Module.compHom K aug.toRingHom) h1 h3 ∧
      @Module.finrank K N _ h1.toAddCommMonoid h2 = d) :
    psiSeq K A n = d := by
  obtain ⟨_, _, hsimp, _, huniqS⟩ := local_of_aug_nilpotent aug hker
  obtain ⟨N, hN1, hN2, hN3, hN4, hsyzN, hfrN⟩ := hsyz
  let mK : Module A K := Module.compHom K aug.toRingHom
  have hsimpK : @IsSimpleModule A _ K _ mK := by
    let fQ : (A ⧸ RingHom.ker aug.toRingHom) →ₗ[K] K :=
      Submodule.liftQ (LinearMap.ker aug.toLinearMap) aug.toLinearMap le_rfl
    have eQK : @LinearEquiv A A _ _ (RingHom.id _) (RingHom.id _) _ _
        (A ⧸ RingHom.ker aug.toRingHom) K _ _ _ mK :=
      @LinearEquiv.mk A A _ _ (RingHom.id _) (RingHom.id _) _ _
        (A ⧸ RingHom.ker aug.toRingHom) K _ _ _ mK
        (@LinearMap.mk A A _ _ (RingHom.id _) (A ⧸ RingHom.ker aug.toRingHom) K _ _ _ mK
          ⟨fQ, map_add fQ⟩ fun r q => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
            exact map_mul aug r a)
        (fun c => Ideal.Quotient.mk _ (algebraMap K A c))
        (fun q => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
          apply Ideal.Quotient.eq.mpr
          change aug (algebraMap K A (aug a) - a) = 0
          simp [map_sub, AlgHom.commutes])
        (fun c => by change aug (algebraMap K A c) = c; exact aug.commutes c)
    exact @IsSimpleModule.congr A _ K _ mK (A ⧸ RingHom.ker aug.toRingHom) _ _ eQK.symm hsimp
  have hex : ∃ d' : ℕ, IsSimpleSyzygyDim K A (n + 1) d' :=
    ⟨d, K, N, inferInstance, mK, hN1, hN2, hN3, hN4, hsimpK, hsyzN, hfrN⟩
  unfold psiSeq; rw [dif_pos hex]
  obtain ⟨S', N', hS1, hS2, hN1', hN2', hN3', hN4', hS', hsyz', hfr'⟩ := Classical.choose_spec hex
  obtain ⟨eS1⟩ := @huniqS S' hS1 hS2 hS'
  obtain ⟨eS2⟩ := @huniqS K _ mK hsimpK
  obtain ⟨eN⟩ := @isNthSyzygy_unique A _ (n + 1) S' N' K N hS1 hS2 hN1' hN3' _ mK
    hN1 hN3 hsyz' hsyzN ⟨eS1.trans eS2.symm⟩
  exact hfr'.symm.trans ((@finrank_eq_of_tower_equiv K A N' N _ _ _
    hN1' hN3' hN1 hN3 hN2' hN2 hN4' hN4 eN).trans hfrN)

private lemma phiSeq_eq_of_syz {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {n d : ℕ}
    (hsyz : ∃ (N : Type u) (h1 : AddCommGroup N) (h2 : Module K N)
      (h3 : Module (A ⊗[K] A) N)
      (_ : @IsScalarTower K (A ⊗[K] A) N _ h3.toSMul h2.toSMul),
      @IsNthSyzygy (A ⊗[K] A) _ (n + 1) A N _
        (Module.compHom A (envelopingMulHom K A).toRingHom) h1 h3 ∧
      @Module.finrank K N _ h1.toAddCommMonoid h2 = d) :
    phiSeq K A n = d := by
  obtain ⟨N, hN1, hN2, hN3, hN4, hsyzN, hfrN⟩ := hsyz
  have hex : ∃ d' : ℕ, IsEnvelopingSyzygyDim K A (n + 1) d' :=
    ⟨d, N, hN1, hN2, hN3, hN4, hsyzN, hfrN⟩
  unfold phiSeq; rw [dif_pos hex]
  obtain ⟨N', hN1', hN2', hN3', hN4', hsyz', hfr'⟩ := Classical.choose_spec hex
  let mE : Module (A ⊗[K] A) A := Module.compHom A (envelopingMulHom K A).toRingHom
  obtain ⟨eN⟩ := @isNthSyzygy_unique (A ⊗[K] A) _ (n + 1) A N' A N
    _ mE hN1' hN3' _ mE hN1 hN3 hsyz' hsyzN ⟨@LinearEquiv.refl (A ⊗[K] A) A _ _ mE⟩
  exact hfr'.symm.trans ((@finrank_eq_of_tower_equiv K (A ⊗[K] A) N' N _ _ _
    hN1' hN3' hN1 hN3 hN2' hN2 hN4' hN4 eN).trans hfrN)

private lemma env_aug_comp {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (x y : A) (p : A[X][X]) :
    envelopingMulHom K A
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom
          (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom
          ((1 : A) ⊗ₜ[K] x))
        ((1 : A) ⊗ₜ[K] y) p) = evalXY x y p := by
  let ev : A[X][X] →+* A ⊗[K] A :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom
        (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom
        ((1 : A) ⊗ₜ[K] x))
      ((1 : A) ⊗ₜ[K] y)
  change envelopingMulHom K A (ev p) = evalXY x y p
  refine Polynomial.induction_on' p
    (fun u v hu hv => by rw [map_add, map_add, map_add, hu, hv]) fun j q => ?_
  refine Polynomial.induction_on' q
    (fun u v hu hv => by rw [map_add, map_add, map_add, map_add, hu, hv]) fun i a => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_mul, map_mul, Polynomial.C_pow, map_pow, map_pow,
      map_mul, map_pow, map_mul, map_pow,
      map_mul (evalXY x y), map_mul (evalXY x y), map_pow, map_pow]
  have h1 : envelopingMulHom K A (ev (C (C a))) = evalXY x y (C (C a)) := by
    simp [ev, evalXY, envelopingMulHom]
  have h2 : envelopingMulHom K A (ev (C X)) = evalXY x y (C X) := by
    simp [ev, evalXY, envelopingMulHom]
  have h3 : envelopingMulHom K A (ev X) = evalXY x y X := by
    simp [ev, evalXY, envelopingMulHom]
  rw [h1, h2, h3]

private lemma phi_A1_gen {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 6) K A) (eA : (K[X][X] ⧸ I1 K) ≃ₐ[K] A) :
    ∀ n : ℕ, phiSeq K A n = syzRec (· + 1) 36 6 n := fun n => by
  let x : A := eA (Ideal.Quotient.mk (I1 K) (C X))
  let y : A := eA (Ideal.Quotient.mk (I1 K) X)
  have hx3 : x ^ 3 = 0 := by
    have h0 : Ideal.Quotient.mk (I1 K) (C (X ^ 3)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [show x ^ 3 = eA (Ideal.Quotient.mk (I1 K) (C (X ^ 3))) by simp [x, ← map_pow], h0, map_zero]
  have hy2 : y ^ 2 = 0 := by
    have h0 : Ideal.Quotient.mk (I1 K) (X ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [show y ^ 2 = eA (Ideal.Quotient.mk (I1 K) (X ^ 2)) by simp [y, ← map_pow], h0, map_zero]
  have hnil4 : (Ideal.span ({x, y} : Set A)) ^ 4 = ⊥ :=
    span_xy_pow_zero (x := x) (y := y) (m := 4) fun i j hij => by
      by_cases hi : 3 ≤ i
      · rw [show i = 3 + (i - 3) by omega, pow_add, hx3]; ring
      · rw [show j = 2 + (j - 2) by omega, pow_add, hy2]; ring
  have _ : Module.Finite K A := Module.Finite.of_basis b
  have _ : Module.Finite K (A ⊗[K] A) := Module.Finite.of_basis (b.tensorProduct b)
  have hfr6 : Module.finrank K A = 6 := by rw [Module.finrank_eq_card_basis b]; simp
  have hfr36 : Module.finrank K (A ⊗[K] A) = 36 := by
    rw [Module.finrank_eq_card_basis (b.tensorProduct b)]; simp
  obtain ⟨hreg1, hreg2⟩ := reg_A1 A
  have hl1 : Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A)) (C (X ^ 3)) =
      (C (X ^ 3) : A[X][X]) := by simp
  have hl2 : Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A)) (X ^ 2) =
      (X ^ 2 : A[X][X]) := by simp
  let eC := envEquiv (I1 K) (C (X ^ 3)) (X ^ 2) rfl eA (C (X ^ 3)) (X ^ 2) hl1 hl2
  let JC : Ideal (A ⊗[K] A) :=
    Ideal.span ({x ⊗ₜ[K] (1 : A), y ⊗ₜ[K] (1 : A),
      (1 : A) ⊗ₜ[K] x, (1 : A) ⊗ₜ[K] y} : Set _)
  have hJC : JC ^ 8 = ⊥ := env_nilpotent (K := K) (m := 4) hnil4
  have hxL : x ⊗ₜ[K] (1 : A) ∈ JC := Ideal.subset_span (by simp)
  have hyL : y ⊗ₜ[K] (1 : A) ∈ JC := Ideal.subset_span (by simp)
  have hxR : (1 : A) ⊗ₜ[K] x ∈ JC := Ideal.subset_span (by simp)
  have hyR : (1 : A) ⊗ₜ[K] y ∈ JC := Ideal.subset_span (by simp)
  have heC_ap : ∀ p : A[X][X], eC (Ideal.Quotient.mk _ p) =
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom
          (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom
          ((1 : A) ⊗ₜ[K] x))
        ((1 : A) ⊗ₜ[K] y) p := fun _ => rfl
  refine phiSeq_eq_of_syz ?_
  rw [show (36 : ℕ) = Module.finrank K (A ⊗[K] A) from hfr36.symm,
      show (6 : ℕ) = Module.finrank K A from hfr6.symm]
  exact ci2_syzygy_finrank (K := K) (B := A) (D := A ⊗[K] A) x y
    (C (X ^ 3)) (X ^ 2) (C (X ^ 2 + C x * X + C (x ^ 2))) 0 0 (X + C (C y))
    (by rw [zero_mul, add_zero, ← map_mul,
          show (X ^ 2 + C x * X + C (x ^ 2)) * (X - C x) = X ^ 3 - C (x ^ 3) by
            rw [Polynomial.C_pow, Polynomial.C_pow]; ring,
          hx3, map_zero, sub_zero])
    (by rw [zero_mul, zero_add,
          show (X + C (C y)) * (X - C (C y)) = X ^ 2 - (C (C y)) ^ 2 by ring,
          ← map_pow, ← map_pow, hy2, map_zero, map_zero, sub_zero])
    hreg1 hreg2 eC
    (fun c => by
      rw [heC_ap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).commutes c)
    (envelopingMulHom K A).toRingHom (fun p => by rw [heC_ap]; exact env_aug_comp x y p)
    JC hJC
    (by
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [heC_ap]; simp only [map_sub, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X]; exact JC.sub_mem hxR hxL
      · rw [heC_ap]; simp only [map_sub, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; exact JC.sub_mem hyR hyL
      · rw [heC_ap]; simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          map_add, map_mul, map_pow, Polynomial.eval₂_X]
        refine JC.add_mem (JC.add_mem ?_ (Ideal.mul_mem_left _ _ hxR)) ?_
        · rw [sq]; exact Ideal.mul_mem_left _ _ hxR
        · rw [sq]; exact Ideal.mul_mem_left _ _ hxL
      · rw [heC_ap, map_zero]; exact JC.zero_mem
      · rw [heC_ap, map_zero]; exact JC.zero_mem
      · rw [heC_ap]; simp only [map_add, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; exact JC.add_mem hyR hyL) n

private lemma phi_A2_gen {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 6) K A) (eA : (K[X][X] ⧸ I2 K) ≃ₐ[K] A) :
    ∀ n : ℕ, phiSeq K A n = syzRec (· + 1) 36 6 n := fun n => by
  let x : A := eA (Ideal.Quotient.mk (I2 K) (C X))
  let y : A := eA (Ideal.Quotient.mk (I2 K) X)
  have hxy : x * y = 0 := by
    have h0 : Ideal.Quotient.mk (I2 K) (C X * X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [show x * y = eA (Ideal.Quotient.mk (I2 K) (C X * X)) by simp [x, y, ← map_mul], h0,
        map_zero]
  have hy4 : y ^ 4 = x ^ 2 := eq_of_sub_eq_zero (by
    have h0 : Ideal.Quotient.mk (I2 K) (X ^ 4 - C (X ^ 2)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [show y ^ 4 - x ^ 2 = eA (Ideal.Quotient.mk (I2 K) (X ^ 4 - C (X ^ 2))) by
          simp [x, y, map_sub, map_pow], h0, map_zero])
  have hy5 : y ^ 5 = 0 := by
    rw [show y ^ 5 = y ^ 4 * y by ring, hy4, show x ^ 2 * y = x * (x * y) by ring, hxy]; ring
  have hx3 : x ^ 3 = 0 := by
    rw [show x ^ 3 = x * x ^ 2 by ring, ← hy4, show x * y ^ 4 = (x * y) * y ^ 3 by ring, hxy]; ring
  have hnil5 : (Ideal.span ({x, y} : Set A)) ^ 5 = ⊥ :=
    span_xy_pow_zero (x := x) (y := y) (m := 5) fun i j hij => by
      rcases i with _ | i
      · rw [show j = 5 by omega, hy5]; ring
      · rcases j with _ | j
        · rw [show i + 1 = 5 by omega, pow_zero, mul_one,
              show x ^ 5 = x ^ 3 * x ^ 2 by ring, hx3]; ring
        · rw [show x ^ (i + 1) * y ^ (j + 1) = x ^ i * (x * y) * y ^ j by ring, hxy]; ring
  have _ : Module.Finite K A := Module.Finite.of_basis b
  have _ : Module.Finite K (A ⊗[K] A) := Module.Finite.of_basis (b.tensorProduct b)
  have hfr6 : Module.finrank K A = 6 := by rw [Module.finrank_eq_card_basis b]; simp
  have hfr36 : Module.finrank K (A ⊗[K] A) = 36 := by
    rw [Module.finrank_eq_card_basis (b.tensorProduct b)]; simp
  obtain ⟨hreg1, hreg2⟩ := reg_A2 A
  have hl1 : Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A)) (C X * X) =
      (C X * X : A[X][X]) := by simp
  have hl2 : Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K A))
      (X ^ 4 - C (X ^ 2)) = (X ^ 4 - C (X ^ 2) : A[X][X]) := by simp
  let eC := envEquiv (I2 K) (C X * X) (X ^ 4 - C (X ^ 2)) rfl eA
    (C X * X) (X ^ 4 - C (X ^ 2)) hl1 hl2
  let JC : Ideal (A ⊗[K] A) :=
    Ideal.span ({x ⊗ₜ[K] (1 : A), y ⊗ₜ[K] (1 : A),
      (1 : A) ⊗ₜ[K] x, (1 : A) ⊗ₜ[K] y} : Set _)
  have hJC : JC ^ 10 = ⊥ := env_nilpotent (K := K) (m := 5) hnil5
  have hxL : x ⊗ₜ[K] (1 : A) ∈ JC := Ideal.subset_span (by simp)
  have hyL : y ⊗ₜ[K] (1 : A) ∈ JC := Ideal.subset_span (by simp)
  have hxR : (1 : A) ⊗ₜ[K] x ∈ JC := Ideal.subset_span (by simp)
  have hyR : (1 : A) ⊗ₜ[K] y ∈ JC := Ideal.subset_span (by simp)
  have heC_ap : ∀ p : A[X][X], eC (Ideal.Quotient.mk _ p) =
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom
          (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom
          ((1 : A) ⊗ₜ[K] x))
        ((1 : A) ⊗ₜ[K] y) p := fun _ => rfl
  refine phiSeq_eq_of_syz ?_
  rw [show (36 : ℕ) = Module.finrank K (A ⊗[K] A) from hfr36.symm,
      show (6 : ℕ) = Module.finrank K A from hfr6.symm]
  exact ci2_syzygy_finrank (K := K) (B := A) (D := A ⊗[K] A) x y
    (C X * X) (X ^ 4 - C (X ^ 2)) X (C (C x))
    (-(C (X + C x) : A[X][X]))
    (X ^ 3 + C (C y) * X ^ 2 + C (C (y ^ 2)) * X + C (C (y ^ 3)))
    (by rw [map_sub, show X * (C X - C (C x)) + C (C x) * (X - C (C y)) =
          C X * X - C (C x) * C (C y) by ring, ← map_mul, ← map_mul, hxy,
          map_zero, map_zero, sub_zero])
    (by
      let u : A[X][X] := C (X + C x)
      let v : A[X][X] := C (X - C x)
      have hneg : (-u) * v = -(u * v) := neg_mul u v
      have h1 : (-(C (X + C x) : A[X][X])) * C (X - C x) = -(C (X ^ 2) - C (C (x ^ 2))) := by
        rw [hneg]; dsimp only [u, v]
        rw [← map_mul, show (X + C x) * (X - C x) = X ^ 2 - C (x ^ 2) by
          rw [Polynomial.C_pow]; ring, map_sub]
      let cy : A[X][X] := C (C y)
      have p2 : (C (C (y ^ 2)) : A[X][X]) = cy ^ 2 := by
        dsimp only [cy]; rw [Polynomial.C_pow, Polynomial.C_pow]
      have p3 : (C (C (y ^ 3)) : A[X][X]) = cy ^ 3 := by
        dsimp only [cy]; rw [Polynomial.C_pow, Polynomial.C_pow]
      have p4 : (C (C (y ^ 4)) : A[X][X]) = cy ^ 4 := by
        dsimp only [cy]; rw [Polynomial.C_pow, Polynomial.C_pow]
      have h2 : (X ^ 3 + C (C y) * X ^ 2 + C (C (y ^ 2)) * X + C (C (y ^ 3))) *
          (X - C (C y)) = X ^ 4 - C (C (y ^ 4)) := by
        rw [p2, p3, p4]; change (X ^ 3 + cy * X ^ 2 + cy ^ 2 * X + cy ^ 3) * (X - cy) =
          X ^ 4 - cy ^ 4; ring
      rw [h1, h2, hy4]; ring)
    hreg1 hreg2 eC
    (fun c => by
      rw [heC_ap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).commutes c)
    (envelopingMulHom K A).toRingHom (fun p => by rw [heC_ap]; exact env_aug_comp x y p)
    JC hJC
    (by
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [heC_ap]; simp only [map_sub, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X]; exact JC.sub_mem hxR hxL
      · rw [heC_ap]; simp only [map_sub, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; exact JC.sub_mem hyR hyL
      · rw [heC_ap]; simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; exact hyR
      · rw [heC_ap]; simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; exact hxL
      · rw [heC_ap]; simp only [map_neg, map_add, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X]; exact JC.neg_mem (JC.add_mem hxR hxL)
      · rw [heC_ap]; simp only [map_add, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        refine JC.add_mem (JC.add_mem (JC.add_mem ?_ ?_) ?_) ?_
        · rw [pow_succ]; exact Ideal.mul_mem_left _ _ hyR
        · rw [sq]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hyR)
        · exact Ideal.mul_mem_left _ _ hyR
        · rw [pow_succ]; exact Ideal.mul_mem_left _ _ hyL) n

private lemma frob_of_A1 {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 6) K A) (x y : A) (hx3 : x ^ 3 = 0) (hy2 : y ^ 2 = 0)
    (hb : b 0 = 1 ∧ b 1 = x ∧ b 2 = x ^ 2 ∧ b 3 = y ∧ b 4 = x * y ∧ b 5 = x ^ 2 * y) :
    IsFrobeniusAlgebra K A := by
  refine ⟨b.coord 5, fun a ha => ?_⟩
  have hco : ∀ i : Fin 6, b.coord 5 (b i) = if i = 5 then 1 else 0 := fun i => by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hc1 : b.coord 5 (x) = 0 := by rw [← hb.2.1, hco]; simp
  have hc2 : b.coord 5 (x ^ 2) = 0 := by rw [← hb.2.2.1, hco]; simp
  have hc3 : b.coord 5 y = 0 := by rw [← hb.2.2.2.1, hco]; simp
  have hc4 : b.coord 5 (x * y) = 0 := by rw [← hb.2.2.2.2.1, hco]; simp
  have hc5 : b.coord 5 (x ^ 2 * y) = 1 := by rw [← hb.2.2.2.2.2, hco]; simp
  have hexp : a = b.repr a 0 • 1 + b.repr a 1 • x + b.repr a 2 • x ^ 2 +
      b.repr a 3 • y + b.repr a 4 • (x * y) + b.repr a 5 • (x ^ 2 * y) := by
    have := (b.sum_repr a).symm; rw [Fin.sum_univ_six] at this
    simpa [hb, add_assoc] using this
  have h5 : b.repr a 5 = 0 := by simpa using ha 1
  have h4 : b.repr a 4 = 0 := by
    have h := ha x
    have hm : a * x = b.repr a 0 • x + b.repr a 1 • x ^ 2 + b.repr a 3 • (x * y) +
        b.repr a 4 • (x ^ 2 * y) := by
      conv_lhs => rw [hexp]
      rw [h5]; simp only [add_mul, smul_mul_assoc, zero_smul, add_zero]
      rw [one_mul, ← sq, show x ^ 2 * x = x ^ 3 by ring, hx3, smul_zero, add_zero, mul_comm y x,
          show x * y * x = x ^ 2 * y by ring]
    rw [hm] at h; simp only [map_add, map_smul, smul_eq_mul, hc1, hc2, hc4, hc5,
      mul_zero, mul_one, add_zero, zero_add] at h; exact h
  have h3 : b.repr a 3 = 0 := by
    have h := ha (x ^ 2)
    have hm : a * x ^ 2 = b.repr a 0 • x ^ 2 + b.repr a 3 • (x ^ 2 * y) := by
      conv_lhs => rw [hexp]
      rw [h5, h4]; simp only [add_mul, smul_mul_assoc, zero_smul, add_zero]
      rw [one_mul, show x * x ^ 2 = x ^ 3 by ring, show x ^ 2 * x ^ 2 = x ^ 3 * x by ring,
          hx3, zero_mul, smul_zero, smul_zero, add_zero, add_zero, mul_comm y]
    rw [hm] at h; simp only [map_add, map_smul, smul_eq_mul, hc2, hc5,
      mul_zero, mul_one, zero_add] at h; exact h
  have h2 : b.repr a 2 = 0 := by
    have h := ha y
    have hm : a * y = b.repr a 0 • y + b.repr a 1 • (x * y) + b.repr a 2 • (x ^ 2 * y) := by
      conv_lhs => rw [hexp]
      rw [h5, h4, h3]; simp only [add_mul, smul_mul_assoc, zero_smul, add_zero, one_mul]
    rw [hm] at h; simp only [map_add, map_smul, smul_eq_mul, hc3, hc4, hc5,
      mul_zero, mul_one, add_zero, zero_add] at h; exact h
  have h1 : b.repr a 1 = 0 := by
    have h := ha (x * y)
    have hm : a * (x * y) = b.repr a 0 • (x * y) + b.repr a 1 • (x ^ 2 * y) := by
      conv_lhs => rw [hexp]
      rw [h5, h4, h3, h2]; simp only [add_mul, smul_mul_assoc, zero_smul, add_zero]
      rw [one_mul, show x * (x * y) = x ^ 2 * y by ring]
    rw [hm] at h; simp only [map_add, map_smul, smul_eq_mul, hc4, hc5,
      mul_zero, mul_one, zero_add] at h; exact h
  have h0 : b.repr a 0 = 0 := by
    have h := ha (x ^ 2 * y)
    have hm : a * (x ^ 2 * y) = b.repr a 0 • (x ^ 2 * y) := by
      conv_lhs => rw [hexp]
      rw [h5, h4, h3, h2, h1]; simp only [zero_smul, add_zero, smul_mul_assoc, one_mul]
    rw [hm, map_smul, hc5, smul_eq_mul, mul_one] at h; exact h
  have _ := hy2
  exact b.repr.injective (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])

private lemma frob_of_A2 {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 6) K A) (x y : A) (hxy : x * y = 0) (hy4 : y ^ 4 = x ^ 2)
    (hb : b 0 = 1 ∧ b 1 = y ∧ b 2 = y ^ 2 ∧ b 3 = y ^ 3 ∧ b 4 = y ^ 4 ∧ b 5 = x) :
    IsFrobeniusAlgebra K A := by
  refine ⟨b.coord 4, fun a ha => ?_⟩
  have hco : ∀ i : Fin 6, b.coord 4 (b i) = if i = 4 then 1 else 0 := fun i => by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hc1 : b.coord 4 y = 0 := by rw [← hb.2.1, hco]; simp
  have hc2 : b.coord 4 (y ^ 2) = 0 := by rw [← hb.2.2.1, hco]; simp
  have hc3 : b.coord 4 (y ^ 3) = 0 := by rw [← hb.2.2.2.1, hco]; simp
  have hc4 : b.coord 4 (y ^ 4) = 1 := by rw [← hb.2.2.2.2.1, hco]; simp
  have hc5 : b.coord 4 x = 0 := by rw [← hb.2.2.2.2.2, hco]; simp
  have hexp : a = b.repr a 0 • 1 + b.repr a 1 • y + b.repr a 2 • y ^ 2 +
      b.repr a 3 • y ^ 3 + b.repr a 4 • y ^ 4 + b.repr a 5 • x := by
    have := (b.sum_repr a).symm; rw [Fin.sum_univ_six] at this
    simpa [hb, add_assoc] using this
  have hyk_x : ∀ k : ℕ, 1 ≤ k → y ^ k * x = 0 := fun k hk => by
    rw [show k = (k - 1) + 1 by omega, pow_add, pow_one, mul_assoc, mul_comm y x, hxy, mul_zero]
  have h4 : b.repr a 4 = 0 := by simpa using ha 1
  have h5 : b.repr a 5 = 0 := by
    have h := ha x
    have hm : a * x = b.repr a 0 • x + b.repr a 5 • y ^ 4 := by
      conv_lhs => rw [hexp]
      rw [h4]; simp only [add_mul, smul_mul_assoc, zero_smul, add_zero]
      rw [one_mul, mul_comm y x, hxy, hyk_x 2 (by omega), hyk_x 3 (by omega),
          smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero, ← sq, hy4]
    rw [hm] at h; simp only [map_add, map_smul, smul_eq_mul, hc5, hc4,
      mul_zero, mul_one, zero_add] at h; exact h
  have h3 : b.repr a 3 = 0 := by
    have h := ha y
    have hm : a * y = b.repr a 0 • y + b.repr a 1 • y ^ 2 + b.repr a 2 • y ^ 3 +
        b.repr a 3 • y ^ 4 := by
      conv_lhs => rw [hexp]
      rw [h4, h5]; simp only [add_mul, smul_mul_assoc, zero_smul, add_zero]
      rw [one_mul, ← sq, show y ^ 2 * y = y ^ 3 by ring, show y ^ 3 * y = y ^ 4 by ring]
    rw [hm] at h; simp only [map_add, map_smul, smul_eq_mul, hc1, hc2, hc3, hc4,
      mul_zero, mul_one, add_zero, zero_add] at h; exact h
  have h2 : b.repr a 2 = 0 := by
    have h := ha (y ^ 2)
    have hm : a * y ^ 2 = b.repr a 0 • y ^ 2 + b.repr a 1 • y ^ 3 + b.repr a 2 • y ^ 4 := by
      conv_lhs => rw [hexp]
      rw [h4, h5, h3]; simp only [add_mul, smul_mul_assoc, zero_smul, add_zero]
      rw [one_mul, show y * y ^ 2 = y ^ 3 by ring, show y ^ 2 * y ^ 2 = y ^ 4 by ring]
    rw [hm] at h; simp only [map_add, map_smul, smul_eq_mul, hc2, hc3, hc4,
      mul_zero, mul_one, add_zero, zero_add] at h; exact h
  have h1 : b.repr a 1 = 0 := by
    have h := ha (y ^ 3)
    have hm : a * y ^ 3 = b.repr a 0 • y ^ 3 + b.repr a 1 • y ^ 4 := by
      conv_lhs => rw [hexp]
      rw [h4, h5, h3, h2]; simp only [add_mul, smul_mul_assoc, zero_smul, add_zero]
      rw [one_mul, show y * y ^ 3 = y ^ 4 by ring]
    rw [hm] at h; simp only [map_add, map_smul, smul_eq_mul, hc3, hc4,
      mul_zero, mul_one, zero_add] at h; exact h
  have h0 : b.repr a 0 = 0 := by
    have h := ha (y ^ 4)
    have hm : a * y ^ 4 = b.repr a 0 • y ^ 4 := by
      conv_lhs => rw [hexp]
      rw [h4, h5, h3, h2, h1]; simp only [zero_smul, add_zero, smul_mul_assoc, one_mul]
    rw [hm, map_smul, hc4, smul_eq_mul, mul_one] at h; exact h
  exact b.repr.injective (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])

private lemma psi_A1_gen {K A : Type u} [Field K] [CommRing A] [Algebra K A] [Nontrivial A]
    [Module.Finite K A] (hfr6 : Module.finrank K A = 6) (eA : (K[X][X] ⧸ I1 K) ≃ₐ[K] A)
    (aug : A →ₐ[K] K) {m : ℕ} (hker : (RingHom.ker aug.toRingHom) ^ m = ⊥)
    (haug : ∀ p : K[X][X], aug (eA (Ideal.Quotient.mk (I1 K) p)) = evalXY 0 0 p) :
    ∀ n : ℕ, psiSeq K A n = syzRec (· + 1) 6 1 n := fun n => by
  obtain ⟨hreg1, hreg2⟩ := reg_A1 K
  refine psiSeq_eq_of_syz aug hker ?_
  rw [show syzRec (· + 1) 6 1 n =
      syzRec (· + 1) (Module.finrank K A) (Module.finrank K K) n by
        rw [hfr6, Module.finrank_self]]
  exact ci2_syzygy_finrank (K := K) (B := K) (D := A) 0 0
    (C (X ^ 3)) (X ^ 2) (C (X ^ 2)) 0 0 X
    (by rw [zero_mul, add_zero, map_zero, sub_zero, ← map_mul]; exact congrArg C (by ring))
    (by rw [zero_mul, zero_add, map_zero, map_zero, sub_zero, sq])
    hreg1 hreg2 eA.toRingEquiv (fun c => eA.commutes c) aug.toRingHom haug
    (RingHom.ker aug.toRingHom) hker
    (by
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
      · change aug (eA (Ideal.Quotient.mk (I1 K) _)) = 0; rw [haug]; simp [evalXY]
      · change aug (eA (Ideal.Quotient.mk (I1 K) _)) = 0; rw [haug]; simp [evalXY]
      · change aug (eA (Ideal.Quotient.mk (I1 K) _)) = 0
        rw [haug, Polynomial.C_pow, map_pow]; simp [evalXY]
      · change aug (eA (Ideal.Quotient.mk (I1 K) 0)) = 0; simp
      · change aug (eA (Ideal.Quotient.mk (I1 K) 0)) = 0; simp
      · change aug (eA (Ideal.Quotient.mk (I1 K) X)) = 0; rw [haug]; simp [evalXY]) n

private lemma psi_A2_gen {K A : Type u} [Field K] [CommRing A] [Algebra K A] [Nontrivial A]
    [Module.Finite K A] (hfr6 : Module.finrank K A = 6) (eA : (K[X][X] ⧸ I2 K) ≃ₐ[K] A)
    (aug : A →ₐ[K] K) {m : ℕ} (hker : (RingHom.ker aug.toRingHom) ^ m = ⊥)
    (haug : ∀ p : K[X][X], aug (eA (Ideal.Quotient.mk (I2 K) p)) = evalXY 0 0 p) :
    ∀ n : ℕ, psiSeq K A n = syzRec (· + 1) 6 1 n := fun n => by
  obtain ⟨hreg1, hreg2⟩ := reg_A2 K
  refine psiSeq_eq_of_syz aug hker ?_
  rw [show syzRec (· + 1) 6 1 n =
      syzRec (· + 1) (Module.finrank K A) (Module.finrank K K) n by
        rw [hfr6, Module.finrank_self]]
  exact ci2_syzygy_finrank (K := K) (B := K) (D := A) 0 0
    (C X * X) (X ^ 4 - C (X ^ 2)) X 0 (-(C X : K[X][X])) (X ^ 3)
    (by rw [zero_mul, add_zero, map_zero, sub_zero, mul_comm])
    (by
      let cx : K[X][X] := C X
      have hneg : (-cx) * cx = -(cx * cx) := neg_mul cx cx
      rw [map_zero, map_zero, sub_zero, sub_zero, hneg]
      dsimp only [cx]; rw [← map_mul, ← sq, ← pow_succ, sub_eq_neg_add])
    hreg1 hreg2 eA.toRingEquiv (fun c => eA.commutes c) aug.toRingHom haug
    (RingHom.ker aug.toRingHom) hker
    (by
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
      · change aug (eA (Ideal.Quotient.mk (I2 K) _)) = 0; rw [haug]; simp [evalXY]
      · change aug (eA (Ideal.Quotient.mk (I2 K) _)) = 0; rw [haug]; simp [evalXY]
      · change aug (eA (Ideal.Quotient.mk (I2 K) X)) = 0; rw [haug]; simp [evalXY]
      · change aug (eA (Ideal.Quotient.mk (I2 K) 0)) = 0; simp
      · change aug (eA (Ideal.Quotient.mk (I2 K) (-(C X : K[X][X])))) = 0
        rw [map_neg, map_neg, map_neg, haug]; simp [evalXY]
      · change aug (eA (Ideal.Quotient.mk (I2 K) (X ^ 3))) = 0
        rw [haug, map_pow]; simp [evalXY]) n

private lemma nil_of_x3_y2 {A : Type u} [CommRing A] {x y : A}
    (hx3 : x ^ 3 = 0) (hy2 : y ^ 2 = 0) : (Ideal.span ({x, y} : Set A)) ^ 4 = ⊥ :=
  span_xy_pow_zero (x := x) (y := y) (m := 4) fun i j hij => by
    by_cases hi : 3 ≤ i
    · rw [show i = 3 + (i - 3) by omega, pow_add, hx3, zero_mul, zero_mul]
    · rw [show j = 2 + (j - 2) by omega, pow_add, hy2, zero_mul, mul_zero]

private lemma nil_of_xy_y4 {A : Type u} [CommRing A] {x y : A}
    (hxy : x * y = 0) (hy4 : y ^ 4 = x ^ 2) :
    y ^ 5 = 0 ∧ (Ideal.span ({x, y} : Set A)) ^ 5 = ⊥ := by
  have hy5 : y ^ 5 = 0 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, pow_one, hy4, sq, mul_assoc, hxy, mul_zero]
  have hx3 : x ^ 3 = 0 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, ← hy4,
        show (4 : ℕ) = 1 + 3 from rfl, pow_add, pow_one, ← mul_assoc, hxy, zero_mul]
  refine ⟨hy5, span_xy_pow_zero (x := x) (y := y) (m := 5) fun i j hij => ?_⟩
  rcases i with _ | i
  · rw [show j = 5 by omega, hy5, mul_zero]
  · rcases j with _ | j
    · rw [show i + 1 = 3 + 2 by omega, pow_add, hx3, zero_mul, zero_mul]
    · rw [pow_succ x i, pow_succ' y j, mul_assoc (x ^ i), ← mul_assoc x y, hxy, zero_mul, mul_zero]

private lemma bq_A1_gen {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (eA : (K[X][X] ⧸ I1 K) ≃ₐ[K] A)
    (b : Module.Basis (Fin 6) K A)
    (hba : ∀ i : Fin 6, b i = (![1, eA (Ideal.Quotient.mk (I1 K) (C X)),
      eA (Ideal.Quotient.mk (I1 K) (C X)) ^ 2, eA (Ideal.Quotient.mk (I1 K) X),
      eA (Ideal.Quotient.mk (I1 K) (C X)) * eA (Ideal.Quotient.mk (I1 K) X),
      eA (Ideal.Quotient.mk (I1 K) (C X)) ^ 2 * eA (Ideal.Quotient.mk (I1 K) X)] : Fin 6 → A) i)
    (hb_coord : ∀ (p : K[X][X]) (i : Fin 6), b.repr (eA (Ideal.Quotient.mk (I1 K) p)) i =
      (![(p.coeff 0).coeff 0, (p.coeff 0).coeff 1, (p.coeff 0).coeff 2,
         (p.coeff 1).coeff 0, (p.coeff 1).coeff 1, (p.coeff 1).coeff 2] : Fin 6 → K) i) :
    IsBoundQuiverAlgebra K A := by
  let q : K[X][X] →ₐ[K] A := eA.toAlgHom.comp (Ideal.Quotient.mkₐ K (I1 K))
  have hq : Function.Surjective q := eA.surjective.comp Ideal.Quotient.mk_surjective
  let x : A := q (C X)
  let y : A := q X
  have hx3 : x ^ 3 = 0 := by
    have h0 : Ideal.Quotient.mk (I1 K) (C (X ^ 3)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    change (eA (Ideal.Quotient.mk (I1 K) (C X))) ^ 3 = 0
    rw [← map_pow, ← map_pow, ← Polynomial.C_pow, h0, map_zero]
  have hy2 : y ^ 2 = 0 := by
    have h0 : Ideal.Quotient.mk (I1 K) (X ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    change (eA (Ideal.Quotient.mk (I1 K) X)) ^ 2 = 0
    rw [← map_pow, ← map_pow, h0, map_zero]
  refine isBoundQuiver_of_two_gen x y 4 (by omega) (quot_two_gen_adjoin q hq)
    (nil_of_x3_y2 hx3 hy2) fun c₀ c₁ c₂ hmem => ?_
  have hle : (Ideal.span ({x, y} : Set A)) ^ 2 ≤ Ideal.span ({x ^ 2, x * y} : Set A) := by
    rw [sq, Ideal.span_mul_span]; refine Ideal.span_le.mpr ?_
    rintro _ ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩ <;> dsimp only
    · rw [← sq]; exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    · rw [mul_comm]; exact Ideal.subset_span (by simp)
    · rw [← sq, hy2]; exact Submodule.zero_mem _
  have hz' := hle hmem; rw [Ideal.mem_span_pair] at hz'; rcases hz' with ⟨u, v, heq0⟩
  obtain ⟨pu, rfl⟩ := hq u; obtain ⟨pv, rfl⟩ := hq v
  let w := algebraMap K A c₀ + c₁ • x + c₂ • y
  have hw : w = eA (Ideal.Quotient.mk (I1 K) (pu * C (X ^ 2) + pv * (C X * X))) := by
    refine heq0.symm.trans ?_
    change q pu * q (C X) ^ 2 + q pv * (q (C X) * q X) = q (pu * C (X ^ 2) + pv * (C X * X))
    rw [map_add, map_mul, map_mul, map_mul, Polynomial.C_pow, map_pow]
  have h1 : ∀ (r : K[X]) (k : ℕ), k < 2 → (r * X ^ 2).coeff k = 0 := fun r k hk => by
    rw [mul_comm]; simp [Polynomial.coeff_X_pow_mul', show ¬ (2 ≤ k) by omega]
  have h2 : ((pv * (C X * X)).coeff 0) = 0 := by
    rw [← mul_assoc, mul_comm _ X, Polynomial.coeff_X_mul_zero]
  have h3 : ((pv * (C X * X)).coeff 1).coeff 0 = 0 := by
    rw [mul_comm (C X : K[X][X]) X, ← mul_assoc, Polynomial.coeff_mul_C, mul_comm _ X,
        Polynomial.coeff_X_mul_zero]
  have hr0 : b.repr w 0 = 0 := by
    rw [hw, hb_coord]; simp only [Fin.isValue, Matrix.cons_val]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        h1 _ 0 (by omega), h2, Polynomial.coeff_zero, add_zero]
  have hr1 : b.repr w 1 = 0 := by
    rw [hw, hb_coord]; simp only [Fin.isValue, Matrix.cons_val]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        h1 _ 1 (by omega), h2, Polynomial.coeff_zero, add_zero]
  have hr3 : b.repr w 3 = 0 := by
    rw [hw, hb_coord]; simp only [Fin.isValue, Matrix.cons_val]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        h1 _ 0 (by omega), h3, add_zero]
  have hwe : w = c₀ • b 0 + c₁ • b 1 + c₂ • b 3 := by
    simp only [w, Algebra.algebraMap_eq_smul_one, hba 0, hba 1, hba 3]; rfl
  rw [hwe] at hr0 hr1 hr3
  exact ⟨by simpa using hr0, by simpa using hr1, by simpa using hr3⟩

private lemma bq_A2_gen {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (eA : (K[X][X] ⧸ I2 K) ≃ₐ[K] A)
    (b : Module.Basis (Fin 6) K A)
    (hba : ∀ i : Fin 6, b i = (![1, eA (Ideal.Quotient.mk (I2 K) X),
      eA (Ideal.Quotient.mk (I2 K) X) ^ 2, eA (Ideal.Quotient.mk (I2 K) X) ^ 3,
      eA (Ideal.Quotient.mk (I2 K) X) ^ 4, eA (Ideal.Quotient.mk (I2 K) (C X))] : Fin 6 → A) i)
    (hb_coord : ∀ (p : K[X][X]) (i : Fin 6), b.repr (eA (Ideal.Quotient.mk (I2 K) p)) i =
      (![(p.coeff 0).coeff 0, (p.coeff 1).coeff 0, (p.coeff 2).coeff 0,
         (p.coeff 3).coeff 0, (p.coeff 4).coeff 0 + (p.coeff 0).coeff 2, (p.coeff 0).coeff 1] :
        Fin 6 → K) i) :
    IsBoundQuiverAlgebra K A := by
  let q : K[X][X] →ₐ[K] A := eA.toAlgHom.comp (Ideal.Quotient.mkₐ K (I2 K))
  have hq : Function.Surjective q := eA.surjective.comp Ideal.Quotient.mk_surjective
  let x : A := q (C X)
  let y : A := q X
  have hxy : x * y = 0 := by
    have h0 : Ideal.Quotient.mk (I2 K) (C X * X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    change q (C X) * q X = 0; rw [← map_mul]; exact (congrArg eA h0).trans (map_zero eA)
  have hy4 : y ^ 4 = x ^ 2 := eq_of_sub_eq_zero (by
    have h0 : Ideal.Quotient.mk (I2 K) (X ^ 4 - C (X ^ 2)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    change q X ^ 4 - q (C X) ^ 2 = 0
    rw [← map_pow, ← map_pow, ← Polynomial.C_pow, ← map_sub]
    exact (congrArg eA h0).trans (map_zero eA))
  refine isBoundQuiver_of_two_gen x y 5 (by omega) (quot_two_gen_adjoin q hq)
    (nil_of_xy_y4 hxy hy4).2 fun c₀ c₁ c₂ hmem => ?_
  have hle : (Ideal.span ({x, y} : Set A)) ^ 2 ≤ Ideal.span ({x ^ 2, y ^ 2} : Set A) := by
    rw [sq, Ideal.span_mul_span]; refine Ideal.span_le.mpr ?_
    rintro _ ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩ <;> dsimp only
    · rw [← sq]; exact Ideal.subset_span (by simp)
    · rw [hxy]; exact Submodule.zero_mem _
    · rw [mul_comm, hxy]; exact Submodule.zero_mem _
    · rw [← sq]; exact Ideal.subset_span (by simp)
  have hz' := hle hmem; rw [Ideal.mem_span_pair] at hz'; rcases hz' with ⟨u, v, heq0⟩
  obtain ⟨pu, rfl⟩ := hq u; obtain ⟨pv, rfl⟩ := hq v
  let w := algebraMap K A c₀ + c₁ • x + c₂ • y
  have hw : w = eA (Ideal.Quotient.mk (I2 K) (pu * C (X ^ 2) + pv * X ^ 2)) := by
    refine heq0.symm.trans ?_
    change q pu * q (C X) ^ 2 + q pv * q X ^ 2 = q (pu * C (X ^ 2) + pv * X ^ 2)
    rw [map_add, map_mul, map_mul, Polynomial.C_pow, map_pow, map_pow]
  have h1 : ∀ (r : K[X]) (k : ℕ), k < 2 → (r * X ^ 2).coeff k = 0 := fun r k hk => by
    rw [mul_comm]; simp [Polynomial.coeff_X_pow_mul', show ¬ (2 ≤ k) by omega]
  have h2 : ∀ (k : ℕ), k < 2 → (pv * X ^ 2).coeff k = 0 := fun k hk => by
    rw [mul_comm]; simp [Polynomial.coeff_X_pow_mul', show ¬ (2 ≤ k) by omega]
  have hr0 : b.repr w 0 = 0 := by
    rw [hw, hb_coord]; simp only [Fin.isValue, Matrix.cons_val]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        h1 _ 0 (by omega), h2 0 (by omega), Polynomial.coeff_zero, add_zero]
  have hr1 : b.repr w 1 = 0 := by
    rw [hw, hb_coord]; simp only [Fin.isValue, Matrix.cons_val]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        h1 _ 0 (by omega), h2 1 (by omega), Polynomial.coeff_zero, add_zero]
  have hr5 : b.repr w 5 = 0 := by
    rw [hw, hb_coord]; simp only [Fin.isValue, Matrix.cons_val]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        h1 _ 1 (by omega), h2 0 (by omega), Polynomial.coeff_zero, add_zero]
  have hwe : w = c₀ • b 0 + c₁ • b 5 + c₂ • b 1 := by
    simp only [w, Algebra.algebraMap_eq_smul_one, hba 0, hba 1, hba 5]; rfl
  rw [hwe] at hr0 hr1 hr5
  exact ⟨by simpa using hr0, by simpa using hr5, by simpa using hr1⟩

private lemma ker_aug_of_basis6 {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 6) K A) (aug : A →ₐ[K] K) (x y : A) (hb0 : b 0 = 1)
    (hb1 : b 1 ∈ Ideal.span ({x, y} : Set A)) (hb2 : b 2 ∈ Ideal.span ({x, y} : Set A))
    (hb3 : b 3 ∈ Ideal.span ({x, y} : Set A)) (hb4 : b 4 ∈ Ideal.span ({x, y} : Set A))
    (hb5 : b 5 ∈ Ideal.span ({x, y} : Set A)) (hx : aug x = 0) (hy : aug y = 0) :
    RingHom.ker aug.toRingHom = Ideal.span ({x, y} : Set A) := by
  have hsub : Ideal.span ({x, y} : Set A) ≤ RingHom.ker aug.toRingHom := by
    rw [Ideal.span_le]; rintro _ (rfl | rfl); exact hx; exact hy
  refine le_antisymm (fun z hz => ?_) hsub
  have hrepr := (b.sum_repr z).symm
  have h1 : aug (b 1) = 0 := hsub hb1
  have h2 : aug (b 2) = 0 := hsub hb2
  have h3 : aug (b 3) = 0 := hsub hb3
  have h4 : aug (b 4) = 0 := hsub hb4
  have h5 : aug (b 5) = 0 := hsub hb5
  have haug0 : b.repr z 0 = 0 := by
    have ha := congrArg aug hrepr
    change aug z = 0 at hz
    rw [hz, map_sum, Fin.sum_univ_six] at ha
    simp only [map_smul, smul_eq_mul, hb0, map_one, mul_one, h1, h2, h3, h4, h5,
      mul_zero, add_zero] at ha
    exact ha.symm
  rw [hrepr, Fin.sum_univ_six, haug0, zero_smul, zero_add]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
    (Ideal.add_mem _ (ksmul_mem_ideal _ _ hb1) (ksmul_mem_ideal _ _ hb2))
    (ksmul_mem_ideal _ _ hb3)) (ksmul_mem_ideal _ _ hb4)) (ksmul_mem_ideal _ _ hb5)

private lemma props_A1_gen {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (eA : (K[X][X] ⧸ I1 K) ≃ₐ[K] A)
    (b : Module.Basis (Fin 6) K A)
    (hba : ∀ i : Fin 6, b i = (![1, eA (Ideal.Quotient.mk (I1 K) (C X)),
      eA (Ideal.Quotient.mk (I1 K) (C X)) ^ 2, eA (Ideal.Quotient.mk (I1 K) X),
      eA (Ideal.Quotient.mk (I1 K) (C X)) * eA (Ideal.Quotient.mk (I1 K) X),
      eA (Ideal.Quotient.mk (I1 K) (C X)) ^ 2 * eA (Ideal.Quotient.mk (I1 K) X)] : Fin 6 → A) i)
    (hb_coord : ∀ (p : K[X][X]) (i : Fin 6), b.repr (eA (Ideal.Quotient.mk (I1 K) p)) i =
      (![(p.coeff 0).coeff 0, (p.coeff 0).coeff 1, (p.coeff 0).coeff 2,
         (p.coeff 1).coeff 0, (p.coeff 1).coeff 1, (p.coeff 1).coeff 2] : Fin 6 → K) i) :
    InXK K A ∧
    (∀ n : ℕ, psiSeq K A n = syzRec (· + 1) 6 1 n) ∧
    (∀ n : ℕ, phiSeq K A n = syzRec (· + 1) 36 6 n) ∧
    (∀ z : A, z ^ 5 = 0 → z ^ 4 = 0) := by
  let x : A := eA (Ideal.Quotient.mk (I1 K) (C X))
  let y : A := eA (Ideal.Quotient.mk (I1 K) X)
  have hb_val : b 0 = 1 ∧ b 1 = x ∧ b 2 = x ^ 2 ∧ b 3 = y ∧ b 4 = x * y ∧ b 5 = x ^ 2 * y :=
    ⟨hba 0, hba 1, hba 2, hba 3, hba 4, hba 5⟩
  have _ : Module.Finite K A := Module.Finite.of_basis b
  have hfr6 : Module.finrank K A = 6 := by rw [Module.finrank_eq_card_basis b]; simp
  have _ : Nontrivial A := ⟨b 0, 0, fun h => zero_ne_one (α := K)
    (by simpa using (congrArg (fun z => b.repr z 0) h).symm)⟩
  have hx3 : x ^ 3 = 0 := by
    have h0 : Ideal.Quotient.mk (I1 K) (C (X ^ 3)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [show x ^ 3 = eA (Ideal.Quotient.mk (I1 K) (C (X ^ 3))) by
      dsimp only [x]; rw [Polynomial.C_pow, map_pow, map_pow], h0, map_zero]
  have hy2 : y ^ 2 = 0 := by
    have h0 : Ideal.Quotient.mk (I1 K) (X ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [show y ^ 2 = eA (Ideal.Quotient.mk (I1 K) (X ^ 2)) by simp only [y, ← map_pow],
        h0, map_zero]
  let aug0 : (K[X][X] ⧸ I1 K) →ₐ[K] K :=
    { toRingHom := Ideal.Quotient.lift (I1 K) (evalXY (0 : K) 0) fun p hp => by
        rw [I1, Ideal.mem_span_pair] at hp; rcases hp with ⟨u, v, rfl⟩
        have h1 : evalXY (0 : K) 0 (C (X ^ 3)) = 0 := by
          rw [Polynomial.C_pow, map_pow]; simp [evalXY]
        have h2 : evalXY (0 : K) 0 (X ^ 2) = 0 := by rw [map_pow]; simp [evalXY]
        rw [map_add, map_mul (evalXY 0 0) u, map_mul (evalXY 0 0) v, h1, h2,
            mul_zero, mul_zero, add_zero]
      commutes' := fun c => by change evalXY (0 : K) 0 (C (C c)) = c; simp [evalXY] }
  let aug : A →ₐ[K] K := aug0.comp eA.symm.toAlgHom
  have haug : ∀ p : K[X][X], aug (eA (Ideal.Quotient.mk (I1 K) p)) = evalXY 0 0 p := fun p => by
    change aug0 (eA.symm (eA (Ideal.Quotient.mk (I1 K) p))) = evalXY 0 0 p
    rw [eA.symm_apply_apply]; rfl
  have hxI : x ∈ Ideal.span ({x, y} : Set A) := Ideal.subset_span (Set.mem_insert _ _)
  have hyI : y ∈ Ideal.span ({x, y} : Set A) := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hker_aug : RingHom.ker aug.toRingHom = Ideal.span ({x, y} : Set A) :=
    ker_aug_of_basis6 b aug x y hb_val.1 (hb_val.2.1.symm ▸ hxI)
      (by rw [hb_val.2.2.1, sq]; exact Ideal.mul_mem_left _ _ hxI)
      (hb_val.2.2.2.1.symm ▸ hyI)
      (hb_val.2.2.2.2.1.symm ▸ Ideal.mul_mem_left _ _ hyI)
      (hb_val.2.2.2.2.2.symm ▸ Ideal.mul_mem_left _ _ hyI)
      (by change aug (eA _) = 0; rw [haug]; simp [evalXY])
      (by change aug (eA _) = 0; rw [haug]; simp [evalXY])
  have hker_nil : (RingHom.ker aug.toRingHom) ^ 4 = ⊥ := by
    rw [hker_aug]; exact nil_of_x3_y2 hx3 hy2
  obtain ⟨_, hidem, _, _, _⟩ := local_of_aug_nilpotent aug hker_nil
  refine ⟨⟨inferInstance, inferInstance, hidem, frob_of_A1 b x y hx3 hy2 hb_val,
           bq_A1_gen eA b hba hb_coord⟩,
    psi_A1_gen hfr6 eA aug hker_nil haug, phi_A1_gen b eA, fun z hz5 => ?_⟩
  have h0 : z ∈ RingHom.ker aug.toRingHom :=
    eq_zero_of_pow_eq_zero (n := 5) (by change (aug z) ^ 5 = 0; rw [← map_pow, hz5, map_zero])
  rw [← Ideal.mem_bot, ← hker_nil]; exact Ideal.pow_mem_pow h0 4

private lemma props_A2_gen {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (eA : (K[X][X] ⧸ I2 K) ≃ₐ[K] A)
    (b : Module.Basis (Fin 6) K A)
    (hba : ∀ i : Fin 6, b i = (![1, eA (Ideal.Quotient.mk (I2 K) X),
      eA (Ideal.Quotient.mk (I2 K) X) ^ 2, eA (Ideal.Quotient.mk (I2 K) X) ^ 3,
      eA (Ideal.Quotient.mk (I2 K) X) ^ 4, eA (Ideal.Quotient.mk (I2 K) (C X))] : Fin 6 → A) i)
    (hb_coord : ∀ (p : K[X][X]) (i : Fin 6), b.repr (eA (Ideal.Quotient.mk (I2 K) p)) i =
      (![(p.coeff 0).coeff 0, (p.coeff 1).coeff 0, (p.coeff 2).coeff 0,
         (p.coeff 3).coeff 0, (p.coeff 4).coeff 0 + (p.coeff 0).coeff 2, (p.coeff 0).coeff 1] :
        Fin 6 → K) i) :
    InXK K A ∧
    (∀ n : ℕ, psiSeq K A n = syzRec (· + 1) 6 1 n) ∧
    (∀ n : ℕ, phiSeq K A n = syzRec (· + 1) 36 6 n) ∧
    (∃ z : A, z ^ 5 = 0 ∧ z ^ 4 ≠ 0) := by
  let x : A := eA (Ideal.Quotient.mk (I2 K) (C X))
  let y : A := eA (Ideal.Quotient.mk (I2 K) X)
  have hb_val : b 0 = 1 ∧ b 1 = y ∧ b 2 = y ^ 2 ∧ b 3 = y ^ 3 ∧ b 4 = y ^ 4 ∧ b 5 = x :=
    ⟨hba 0, hba 1, hba 2, hba 3, hba 4, hba 5⟩
  have _ : Module.Finite K A := Module.Finite.of_basis b
  have hfr6 : Module.finrank K A = 6 := by rw [Module.finrank_eq_card_basis b]; simp
  have _ : Nontrivial A := ⟨b 0, 0, fun h => zero_ne_one (α := K)
    (by simpa using (congrArg (fun z => b.repr z 0) h).symm)⟩
  have hxy : x * y = 0 := by
    have h0 : Ideal.Quotient.mk (I2 K) (C X * X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [show x * y = eA (Ideal.Quotient.mk (I2 K) (C X * X)) by simp only [x, y, ← map_mul],
        h0, map_zero]
  have hy4 : y ^ 4 = x ^ 2 := eq_of_sub_eq_zero (by
    have h0 : Ideal.Quotient.mk (I2 K) (X ^ 4 - C (X ^ 2)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [show y ^ 4 - x ^ 2 = eA (Ideal.Quotient.mk (I2 K) (X ^ 4 - C (X ^ 2))) by
      dsimp only [x, y]; rw [map_sub, map_sub, map_pow, map_pow, Polynomial.C_pow,
        map_pow, map_pow], h0, map_zero])
  obtain ⟨hy5, hnil5⟩ := nil_of_xy_y4 hxy hy4
  let aug0 : (K[X][X] ⧸ I2 K) →ₐ[K] K :=
    { toRingHom := Ideal.Quotient.lift (I2 K) (evalXY (0 : K) 0) fun p hp => by
        rw [I2, Ideal.mem_span_pair] at hp; rcases hp with ⟨u, v, rfl⟩
        have h1 : evalXY (0 : K) 0 (C X * X) = 0 := by rw [map_mul]; simp [evalXY]
        have h2 : evalXY (0 : K) 0 (X ^ 4 - C (X ^ 2)) = 0 := by
          rw [map_sub, map_pow, Polynomial.C_pow, map_pow]; simp [evalXY]
        rw [map_add, map_mul (evalXY 0 0) u, map_mul (evalXY 0 0) v, h1, h2,
            mul_zero, mul_zero, add_zero]
      commutes' := fun c => by change evalXY (0 : K) 0 (C (C c)) = c; simp [evalXY] }
  let aug : A →ₐ[K] K := aug0.comp eA.symm.toAlgHom
  have haug : ∀ p : K[X][X], aug (eA (Ideal.Quotient.mk (I2 K) p)) = evalXY 0 0 p := fun p => by
    change aug0 (eA.symm (eA (Ideal.Quotient.mk (I2 K) p))) = evalXY 0 0 p
    rw [eA.symm_apply_apply]; rfl
  have hxI : x ∈ Ideal.span ({x, y} : Set A) := Ideal.subset_span (Set.mem_insert _ _)
  have hyI : y ∈ Ideal.span ({x, y} : Set A) := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hker_aug : RingHom.ker aug.toRingHom = Ideal.span ({x, y} : Set A) :=
    ker_aug_of_basis6 b aug x y hb_val.1 (hb_val.2.1.symm ▸ hyI)
      (by rw [hb_val.2.2.1, pow_succ]; exact Ideal.mul_mem_left _ _ hyI)
      (by rw [hb_val.2.2.2.1, pow_succ]; exact Ideal.mul_mem_left _ _ hyI)
      (by rw [hb_val.2.2.2.2.1, pow_succ]; exact Ideal.mul_mem_left _ _ hyI)
      (hb_val.2.2.2.2.2.symm ▸ hxI)
      (by change aug (eA _) = 0; rw [haug]; simp [evalXY])
      (by change aug (eA _) = 0; rw [haug]; simp [evalXY])
  have hker_nil : (RingHom.ker aug.toRingHom) ^ 5 = ⊥ := by rw [hker_aug]; exact hnil5
  obtain ⟨_, hidem, _, _, _⟩ := local_of_aug_nilpotent aug hker_nil
  refine ⟨⟨inferInstance, inferInstance, hidem, frob_of_A2 b x y hxy hy4 hb_val,
           bq_A2_gen eA b hba hb_coord⟩,
    psi_A2_gen hfr6 eA aug hker_nil haug, phi_A2_gen b eA, y, hy5, ?_⟩
  rw [← hb_val.2.2.2.2.1]; exact b.ne_zero 4

private theorem not_injective_every_field (K : Type u) [Field K] :
    ¬ PsiInjective K ∧ ¬ PhiInjective K ∧ ¬ ZetaInjective K := by
  obtain ⟨b1, hba1, hbc1⟩ := basisA1_spec K
  obtain ⟨b2, hba2, hbc2⟩ := basisA2_spec K
  obtain ⟨hX1, hpsi1, hphi1, hnil1⟩ :=
    props_A1_gen (K := K) (A := A1 K) AlgEquiv.refl b1 hba1 hbc1
  obtain ⟨hX2, hpsi2, hphi2, z, hz5, hz4⟩ :=
    props_A2_gen (K := K) (A := A2 K) AlgEquiv.refl b2 hba2 hbc2
  have hpsi_eq : psiSeq K (A1 K) = psiSeq K (A2 K) := funext fun n => (hpsi1 n).trans (hpsi2 n).symm
  have hphi_eq : phiSeq K (A1 K) = phiSeq K (A2 K) := funext fun n => (hphi1 n).trans (hphi2 n).symm
  have hnot_iso : ¬ Nonempty (A1 K ≃ₐ[K] A2 K) := by
    rintro ⟨e⟩
    have h5 : (e.symm z) ^ 5 = 0 := by rw [← map_pow, hz5, map_zero]
    have h4 : (e.symm z) ^ 4 = 0 := hnil1 (e.symm z) h5
    apply hz4
    apply e.symm.injective
    rw [map_pow, map_zero]; exact h4
  have hnot_zeta : ¬ ZetaInjective K := fun hz =>
    hnot_iso (hz (A1 K) (A2 K) hX1 hX2 (Prod.ext hpsi_eq hphi_eq))
  exact ⟨fun hp => hnot_iso (hp (A1 K) (A2 K) hX1 hX2 hpsi_eq),
         fun hq => hnot_iso (hq (A1 K) (A2 K) hX1 hX2 hphi_eq),
         hnot_zeta⟩

end Mo280138Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280138.main) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro (H1 | H2 | H3)
  · have _ : Fintype (ULift (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Equiv.ulift.symm
    exact (Mo280138Proof.not_injective_every_field (ULift (ZMod 2))).1 (H1 (ULift (ZMod 2)))
  · have _ : Fintype (ULift (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Equiv.ulift.symm
    exact (Mo280138Proof.not_injective_every_field (ULift (ZMod 2))).2.1 (H2 (ULift (ZMod 2)))
  · have _ : Fintype (ULift (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Equiv.ulift.symm
    exact (Mo280138Proof.not_injective_every_field (ULift (ZMod 2))).2.2 (H3 (ULift (ZMod 2)))
