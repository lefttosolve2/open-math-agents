import OMAStatements.S_mo_347126
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Proof of MathOverflow 347126: Injective hulls in mixed characteristic

We prove all four parts of `OMA.S_mo_347126.main`:
1. `ContDual R = Hom_cts(R, ℚ/ℤ)` is an injective `R`-module for every commutative Noetherian
   local ring `R` (via Baer's criterion, `Module.Injective ℤ QModZ`, and Artin–Rees
   `Ideal.exists_pow_inf_eq_pow_smul`) and is an essential extension of its `𝔪`-socle.
2. When `ResidueField R` is finite, the `𝔪`-socle of `ContDual R` is isomorphic to
   `ResidueField R` (proved via `ℤ`-injectivity of `ℚ/ℤ` to build a nonzero character and
   a finite-cardinality count over `ZMod (ringChar k)`), establishing `ContDual R` as the
   injective hull `E_R(k)`.
3. Canonical `σ`-semilinear left group action of `Aut(R)` on `ContDual R` preserving the
   `𝔪`-socle.
4. Concrete mixed-characteristic witness `R_p = ℤ_{(p)}` for every prime `p`: `CharZero R_p`,
   no ring hom `ResidueField R_p →+* R_p`, `ContDual R_p` is the injective hull `E_{R_p}(k)`,
   and evaluation at `1` identifies `ContDual R_p` with the Prüfer `p`-group in `ℚ/ℤ`.
-/

namespace OMA.P_mo_347126

open OMA.S_mo_347126

/-! ### Section 1: Divisibility and `ℤ`-injectivity of `QModZ = ℚ / ℤ` -/

private lemma qModZ_mk_eq_zero_iff (q : ℚ) :
    (QuotientAddGroup.mk q : QModZ) = 0 ↔ ∃ z : ℤ, (z : ℚ) = q := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by simpa using hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by simpa using hz⟩

private lemma qModZ_zsmul_mk (n : ℤ) (q : ℚ) :
    n • (QuotientAddGroup.mk q : QModZ) = QuotientAddGroup.mk ((n : ℚ) * q) := by
  have h := map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) n q
  change (QuotientAddGroup.mk (n • q) : QModZ) = n • (QuotientAddGroup.mk q : QModZ) at h
  rw [← h, zsmul_eq_mul]

private lemma qModZ_nsmul_mk (n : ℕ) (q : ℚ) :
    n • (QuotientAddGroup.mk q : QModZ) = QuotientAddGroup.mk ((n : ℚ) * q) := by
  have h := map_nsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) n q
  change (QuotientAddGroup.mk (n • q) : QModZ) = n • (QuotientAddGroup.mk q : QModZ) at h
  rw [← h, nsmul_eq_mul]

private lemma qModZ_injective_int : Module.Injective ℤ QModZ := by
  apply Module.Baer.injective
  intro I g
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal I
  by_cases ha0 : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      rw [ha, ha0, Ideal.submodule_span_eq, Ideal.span_singleton_zero] at hx
      exact hx
    subst hx0
    have h0 : (⟨0, hx⟩ : I) = 0 := rfl
    rw [h0]
    exact (map_zero g).symm
  · have haI : a ∈ I := by
      rw [ha, Ideal.submodule_span_eq]
      exact Ideal.subset_span rfl
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (g ⟨a, haI⟩)
    let w : QModZ := QuotientAddGroup.mk (q / (a : ℚ))
    let h : ℤ →ₗ[ℤ] QModZ := LinearMap.smulRight LinearMap.id w
    refine ⟨h, fun x hx => ?_⟩
    rw [ha, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hx
    obtain ⟨b, rfl⟩ := hx
    have hmul : (a * b : ℤ) = b * a := mul_comm a b
    have hmem : (⟨a * b, by rw [ha, Ideal.submodule_span_eq, Ideal.mem_span_singleton]; exact ⟨b, rfl⟩⟩ : I) =
        b • ⟨a, haI⟩ := by
      ext
      simp [hmul]
    rw [hmem, map_smul]
    change (a * b) • w = b • g ⟨a, haI⟩
    rw [hmul, mul_smul, ← hq]
    congr 1
    dsimp [w]
    rw [qModZ_zsmul_mk]
    have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
    rw [mul_div_cancel₀ q haq]

/-- Extending an additive homomorphism from a subgroup `H ≤ A` to `A` with values in `QModZ`. -/
private lemma exists_addMonoidHom_extend {A : Type} [AddCommGroup A]
    (H : AddSubgroup A) (f : H →+ QModZ) :
    ∃ F : A →+ QModZ, ∀ x : H, F x = f x := by
  have : Module.Injective ℤ QModZ := qModZ_injective_int
  let S : Submodule ℤ A := H.toIntSubmodule
  let fL : S →ₗ[ℤ] QModZ := f.toIntLinearMap
  obtain ⟨FL, hFL⟩ := Module.Injective.out (R := ℤ) S.subtype Subtype.val_injective fL
  refine ⟨FL.toAddMonoidHom, fun x => ?_⟩
  exact hFL x

/-! ### Section 2: Helper lemmas on `ContDual R` -/

private lemma contDual_ext {R : Type*} [CommRing R] [IsLocalRing R]
    {φ ψ : ContDual R} (h : ∀ x : R, φ.toAddMonoidHom x = ψ.toAddMonoidHom x) :
    φ = ψ := by
  cases φ; cases ψ
  congr 1
  ext x
  exact h x

private lemma contDual_smul_apply {R : Type*} [CommRing R] [IsLocalRing R]
    (r : R) (φ : ContDual R) (x : R) :
    (r • φ).toAddMonoidHom x = φ.toAddMonoidHom (r * x) := rfl

private lemma contDual_add_apply {R : Type*} [CommRing R] [IsLocalRing R]
    (φ ψ : ContDual R) (x : R) :
    (φ + ψ).toAddMonoidHom x = φ.toAddMonoidHom x + ψ.toAddMonoidHom x := rfl

private lemma contDual_zero_apply {R : Type*} [CommRing R] [IsLocalRing R] (x : R) :
    (0 : ContDual R).toAddMonoidHom x = 0 := rfl

private lemma contDual_autAction_apply {R : Type*} [CommRing R] [IsLocalRing R]
    (σ : R ≃+* R) (φ : ContDual R) (x : R) :
    (ContDual.autAction σ φ).toAddMonoidHom x = φ.toAddMonoidHom (σ.symm x) := rfl

/-! ### Section 3: Part (1) — Injectivity and essentiality over the `𝔪`-socle -/

private lemma contDual_injective (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Module.Injective R (ContDual R) := by
  apply Module.Baer.injective
  intro I g
  -- Extract a finite generating set `s` for `I`.
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  -- Choose a uniform continuity exponent `N` for `g` on all generators `a ∈ s`.
  have hex : ∀ a : s, ∃ n : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal R ^ n,
      (g ⟨a.1, hs ▸ Ideal.subset_span a.2⟩).toAddMonoidHom x = 0 := fun a =>
    (g ⟨a.1, hs ▸ Ideal.subset_span a.2⟩).continuous
  choose nfun hnfun using hex
  let N : ℕ := Finset.univ.sup nfun
  -- Show `(g ⟨x, hx⟩).toAddMonoidHom 1 = 0` for all `x ∈ 𝔪^N • I`.
  have hvan_prod_aux : ∀ x ∈ (IsLocalRing.maximalIdeal R ^ N) • I,
      ∃ hxI : x ∈ I, (g ⟨x, hxI⟩).toAddMonoidHom 1 = 0 := by
    intro x hx
    refine Submodule.smul_induction_on (p := fun x => ∃ hxI : x ∈ I, (g ⟨x, hxI⟩).toAddMonoidHom 1 = 0) hx ?_ ?_
    · intro r hr y hy
      have hxy : r * y ∈ I := I.mul_mem_left r hy
      refine ⟨hxy, ?_⟩
      -- Express `y ∈ I = Ideal.span s` as a finite linear combination of `s`.
      rw [← hs] at hy
      have hgen : ∀ y ∈ Ideal.span (s : Set R),
          ∀ r' : R, ∀ hr' : r' ∈ IsLocalRing.maximalIdeal R ^ N,
          ∀ hry : r' * y ∈ I, (g ⟨r' * y, hry⟩).toAddMonoidHom 1 = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem a ha =>
          intro r' hr' hra
          have haI : a ∈ I := hs ▸ Ideal.subset_span ha
          have heq : (⟨r' * a, hra⟩ : I) = r' • ⟨a, haI⟩ := by ext; rfl
          rw [heq, map_smul, contDual_smul_apply, mul_one]
          have hle : nfun ⟨a, ha⟩ ≤ N := Finset.le_sup (Finset.mem_univ (⟨a, ha⟩ : s))
          exact hnfun ⟨a, ha⟩ r' (Ideal.pow_le_pow_right hle hr')
        | zero =>
          intro r' _ h0
          have heq : (⟨r' * 0, h0⟩ : I) = 0 := by ext; simp
          rw [heq, map_zero, contDual_zero_apply]
        | add y₁ y₂ _ _ ih₁ ih₂ =>
          intro r' hr' hadd
          have hy₁ : y₁ ∈ I := hs ▸ ‹y₁ ∈ Ideal.span (s : Set R)›
          have hy₂ : y₂ ∈ I := hs ▸ ‹y₂ ∈ Ideal.span (s : Set R)›
          have h1 : r' * y₁ ∈ I := I.mul_mem_left r' hy₁
          have h2 : r' * y₂ ∈ I := I.mul_mem_left r' hy₂
          have heq : (⟨r' * (y₁ + y₂), hadd⟩ : I) = ⟨r' * y₁, h1⟩ + ⟨r' * y₂, h2⟩ := by
            ext; exact mul_add r' y₁ y₂
          rw [heq, map_add, contDual_add_apply, ih₁ r' hr' h1, ih₂ r' hr' h2, add_zero]
        | smul c y _ ih =>
          intro r' hr' hsmul
          have hyI : y ∈ I := hs ▸ ‹y ∈ Ideal.span (s : Set R)›
          have hrc : r' * c ∈ IsLocalRing.maximalIdeal R ^ N := Ideal.mul_mem_right c _ hr'
          have hrcy : (r' * c) * y ∈ I := I.mul_mem_left (r' * c) hyI
          have heq : (⟨r' * (c • y), hsmul⟩ : I) = ⟨(r' * c) * y, hrcy⟩ := by
            ext; change r' * (c * y) = (r' * c) * y; rw [mul_assoc]
          rw [heq]
          exact ih (r' * c) hrc hrcy
      exact hgen y hy r hr hxy
    · rintro x₁ x₂ ⟨hx₁I, ih₁⟩ ⟨hx₂I, ih₂⟩
      have hx : x₁ + x₂ ∈ I := I.add_mem hx₁I hx₂I
      refine ⟨hx, ?_⟩
      have heq : (⟨x₁ + x₂, hx⟩ : I) = ⟨x₁, hx₁I⟩ + ⟨x₂, hx₂I⟩ := by ext; rfl
      rw [heq, map_add, contDual_add_apply, ih₁, ih₂, add_zero]
  have hvan_prod : ∀ x ∈ (IsLocalRing.maximalIdeal R ^ N) • I,
      ∀ hxI : x ∈ I, (g ⟨x, hxI⟩).toAddMonoidHom 1 = 0 := fun x hx _ => (hvan_prod_aux x hx).2
  -- Apply Artin–Rees to `I ≤ R` with respect to `𝔪 = maximalIdeal R`.
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (I := IsLocalRing.maximalIdeal R) I
  have hAR : IsLocalRing.maximalIdeal R ^ (N + k) ⊓ I ≤ (IsLocalRing.maximalIdeal R ^ N) • I := by
    have h1 := hk (N + k) (Nat.le_add_left k N)
    rw [Nat.add_sub_cancel, smul_eq_mul, Ideal.mul_top] at h1
    rw [h1]
    exact Submodule.smul_mono le_rfl inf_le_right
  -- Define `f₀ : I →+ QModZ` by `f₀ x = (g x) 1`, vanishing on `I ⊓ 𝔪^(N+k)`.
  let f₀ : I →+ QModZ :=
    { toFun := fun x => (g x).toAddMonoidHom 1
      map_zero' := by rw [map_zero, contDual_zero_apply]
      map_add' := fun x y => by rw [map_add, contDual_add_apply] }
  have hf₀_van : ∀ x : I, (x : R) ∈ IsLocalRing.maximalIdeal R ^ (N + k) → f₀ x = 0 := by
    intro x hx
    exact hvan_prod x.1 (hAR ⟨hx, x.2⟩) x.2
  -- Push `f₀` to the subgroup `π(I) ≤ R / 𝔪^(N+k)`.
  let M := IsLocalRing.maximalIdeal R ^ (N + k)
  let π : R →+* R ⧸ M := Ideal.Quotient.mk M
  let H : AddSubgroup (R ⧸ M) := I.toAddSubgroup.map π.toAddMonoidHom
  have hdesc : ∀ y : H, ∃ x : I, π x.1 = y.1 := by
    rintro ⟨y, ⟨x, hxI, rfl⟩⟩
    exact ⟨⟨x, hxI⟩, rfl⟩
  choose lift hlift using hdesc
  have hlift_welldef : ∀ (x₁ x₂ : I), π x₁.1 = π x₂.1 → f₀ x₁ = f₀ x₂ := by
    intro x₁ x₂ hπ
    have hdiff : x₁.1 - x₂.1 ∈ M := by
      rw [← Ideal.Quotient.eq]
      exact hπ
    have hsub : f₀ (x₁ - x₂) = 0 := hf₀_van (x₁ - x₂) hdiff
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub
  let fbar : H →+ QModZ :=
    { toFun := fun y => f₀ (lift y)
      map_zero' := by
        have h0 : π (lift 0).1 = π (0 : I).1 := by
          rw [hlift 0]
          exact (map_zero π).symm
        rw [hlift_welldef (lift 0) 0 h0, map_zero]
      map_add' := fun y₁ y₂ => by
        have hadd : π (lift (y₁ + y₂)).1 = π ((lift y₁) + (lift y₂)).1 := by
          rw [hlift (y₁ + y₂)]
          change (y₁.1 + y₂.1) = π (lift y₁).1 + π (lift y₂).1
          rw [hlift y₁, hlift y₂]
        rw [hlift_welldef (lift (y₁ + y₂)) (lift y₁ + lift y₂) hadd, map_add] }
  -- Extend `fbar` to `Fbar : (R ⧸ M) →+ QModZ` using `ℤ`-injectivity of `QModZ`.
  obtain ⟨Fbar, hFbar⟩ := exists_addMonoidHom_extend H fbar
  -- Pull back along `π` to obtain `Φ : ContDual R`.
  let Φ : ContDual R :=
    { toAddMonoidHom := Fbar.comp π.toAddMonoidHom
      continuous := ⟨N + k, fun x hx => by
        change Fbar (π x) = 0
        have hπ0 : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
        rw [hπ0, map_zero]⟩ }
  refine ⟨LinearMap.smulRight LinearMap.id Φ, fun x hx => ?_⟩
  apply contDual_ext
  intro r
  change Fbar (π (x * r)) = (g ⟨x, hx⟩).toAddMonoidHom r
  have hxrI : x * r ∈ I := I.mul_mem_right r hx
  have hmemH : π (x * r) ∈ H := ⟨x * r, hxrI, rfl⟩
  have hval : Fbar (π (x * r)) = fbar ⟨π (x * r), hmemH⟩ := hFbar ⟨π (x * r), hmemH⟩
  rw [hval]
  change f₀ (lift ⟨π (x * r), hmemH⟩) = (g ⟨x, hx⟩).toAddMonoidHom r
  have hsame : π (lift ⟨π (x * r), hmemH⟩).1 = π (⟨x * r, hxrI⟩ : I).1 := hlift ⟨π (x * r), hmemH⟩
  rw [hlift_welldef _ ⟨x * r, hxrI⟩ hsame]
  change (g ⟨x * r, hxrI⟩).toAddMonoidHom 1 = (g ⟨x, hx⟩).toAddMonoidHom r
  have heq : (⟨x * r, hxrI⟩ : I) = r • ⟨x, hx⟩ := by
    ext
    exact mul_comm x r
  rw [heq, map_smul, contDual_smul_apply, mul_one]

private lemma contDual_essential_socle (R : Type) [CommRing R] [IsLocalRing R]
    (φ : ContDual R) (hφ : φ ≠ 0) :
    ∃ r : R, r • φ ≠ 0 ∧ ∀ m ∈ IsLocalRing.maximalIdeal R, m • (r • φ) = 0 := by
  classical
  have hex : ∃ n : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal R ^ n, x • φ = 0 := by
    obtain ⟨n, hn⟩ := φ.continuous
    refine ⟨n, fun x hx => contDual_ext fun y => ?_⟩
    rw [contDual_smul_apply, contDual_zero_apply]
    exact hn (x * y) (Ideal.mul_mem_right y _ hx)
  let n₀ := Nat.find hex
  have hn₀ : ∀ x ∈ IsLocalRing.maximalIdeal R ^ n₀, x • φ = 0 := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have heq0 : n₀ = 0 := Nat.eq_zero_of_not_pos h0
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R ^ n₀ := by
      rw [heq0, pow_zero, Ideal.one_eq_top]
      trivial
    have h1φ := hn₀ 1 h1
    rw [one_smul] at h1φ
    exact hφ h1φ
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn₀_pos)
  have hnotk : ¬ ∀ x ∈ IsLocalRing.maximalIdeal R ^ k, x • φ = 0 :=
    Nat.find_min hex (by omega)
  push Not at hnotk
  obtain ⟨r, hr_mem, hr_ne⟩ := hnotk
  refine ⟨r, hr_ne, fun m hm => ?_⟩
  rw [← mul_smul]
  have hmr : m * r ∈ IsLocalRing.maximalIdeal R ^ n₀ := by
    rw [hk, pow_succ']
    exact Ideal.mul_mem_mul hm hr_mem
  exact hn₀ (m * r) hmr

/-! ### Section 4: Part (2) — Finite residue field and the injective hull `E_R(k)` -/

/-- The `p`-torsion subgroup of `QModZ`. -/
private def qModZPTorsion (p : ℕ) : AddSubgroup QModZ where
  carrier := {z : QModZ | p • z = 0}
  zero_mem' := smul_zero p
  add_mem' := fun {a b} ha hb => by change p • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha => by change p • (-a) = 0; rw [smul_neg, ha, neg_zero]

/-- The `p`-torsion subgroup of `QModZ` is isomorphic to `ZMod p` for prime `p`. -/
private lemma qModZ_p_torsion_equiv (p : ℕ) [hp : Fact p.Prime] :
    ∃ e : ZMod p ≃+ qModZPTorsion p,
      ∀ a : ZMod p, (e a).1 = QuotientAddGroup.mk ((a.val : ℚ) / (p : ℚ)) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let toFun : ZMod p → qModZPTorsion p := fun a =>
    ⟨QuotientAddGroup.mk ((a.val : ℚ) / (p : ℚ)), by
      change p • (QuotientAddGroup.mk ((a.val : ℚ) / (p : ℚ)) : QModZ) = 0
      rw [qModZ_nsmul_mk, mul_div_cancel₀ _ hp_ne, qModZ_mk_eq_zero_iff]
      exact ⟨(a.val : ℤ), by simp⟩⟩
  have hadd : ∀ a b : ZMod p, toFun (a + b) = toFun a + toFun b := by
    intro a b
    apply Subtype.ext
    change QuotientAddGroup.mk (((a + b).val : ℚ) / (p : ℚ)) =
      QuotientAddGroup.mk ((a.val : ℚ) / (p : ℚ)) + QuotientAddGroup.mk ((b.val : ℚ) / (p : ℚ))
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    rw [AddSubgroup.mem_zmultiples_iff]
    have hmod : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
    have hdiv : (a.val + b.val) = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
      (Nat.div_add_mod (a.val + b.val) p).symm
    refine ⟨((a.val + b.val) / p : ℕ), ?_⟩
    rw [zsmul_eq_mul, mul_one]
    have hq : ((a.val + b.val : ℕ) : ℚ) = (p : ℚ) * (((a.val + b.val) / p : ℕ) : ℚ) +
        (((a + b).val : ℕ) : ℚ) := by
      rw [hmod]
      exact_mod_cast hdiv
    field_simp [hp_ne]
    rw [Int.cast_natCast]
    rw [Nat.cast_add] at hq
    linarith
  have hinj : Function.Injective toFun := by
    intro a b hab
    have hval : (QuotientAddGroup.mk ((a.val : ℚ) / (p : ℚ)) : QModZ) =
        QuotientAddGroup.mk ((b.val : ℚ) / (p : ℚ)) := congrArg Subtype.val hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hval
    obtain ⟨z, hz⟩ := hval
    rw [zsmul_eq_mul, mul_one] at hz
    have hmul : (z : ℚ) * (p : ℚ) = (b.val : ℚ) - (a.val : ℚ) := by
      have h1 : -(a.val : ℚ) / (p : ℚ) + (b.val : ℚ) / (p : ℚ) =
          ((b.val : ℚ) - (a.val : ℚ)) / (p : ℚ) := by ring
      have h2 : (z : ℚ) = ((b.val : ℚ) - (a.val : ℚ)) / (p : ℚ) := by
        calc (z : ℚ) = -((a.val : ℚ) / (p : ℚ)) + (b.val : ℚ) / (p : ℚ) := hz
          _ = -(a.val : ℚ) / (p : ℚ) + (b.val : ℚ) / (p : ℚ) := by rw [neg_div]
          _ = ((b.val : ℚ) - (a.val : ℚ)) / (p : ℚ) := h1
      rw [h2, div_mul_cancel₀ _ hp_ne]
    have hint : z * (p : ℤ) = (b.val : ℤ) - (a.val : ℤ) := by exact_mod_cast hmul
    have ha_lt : a.val < p := ZMod.val_lt a
    have hb_lt : b.val < p := ZMod.val_lt b
    have ha_lt' : (a.val : ℤ) < (p : ℤ) := by exact_mod_cast ha_lt
    have hb_lt' : (b.val : ℤ) < (p : ℤ) := by exact_mod_cast hb_lt
    have hz0 : z = 0 := by
      rcases lt_trichotomy z 0 with hlt | heq | hgt
      · nlinarith
      · exact heq
      · nlinarith
    rw [hz0, zero_mul] at hint
    have hba : (b.val : ℤ) = (a.val : ℤ) := by omega
    have hnat : a.val = b.val := by omega
    exact (ZMod.val_injective p) hnat
  have hsurj : Function.Surjective toFun := by
    rintro ⟨z, hz⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective z
    change p • (QuotientAddGroup.mk q : QModZ) = 0 at hz
    rw [qModZ_nsmul_mk, qModZ_mk_eq_zero_iff] at hz
    obtain ⟨m, hm⟩ := hz
    have hq : q = (m : ℚ) / (p : ℚ) := by
      rw [eq_div_iff hp_ne, mul_comm]
      exact hm.symm
    let a : ZMod p := (m : ZMod p)
    refine ⟨a, Subtype.ext ?_⟩
    change QuotientAddGroup.mk ((a.val : ℚ) / (p : ℚ)) = QuotientAddGroup.mk q
    rw [hq, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    have hcong : (a.val : ZMod p) = (m : ZMod p) := ZMod.natCast_zmod_val a
    have hdvd : (p : ℤ) ∣ m - (a.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hcong, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    have htq : (m : ℚ) - (a.val : ℚ) = (p : ℚ) * (t : ℚ) := by exact_mod_cast ht
    field_simp [hp_ne]
    linarith
  let f : ZMod p →+ qModZPTorsion p :=
    { toFun := toFun
      map_zero' := by
        apply Subtype.ext
        change QuotientAddGroup.mk (((0 : ZMod p).val : ℚ) / (p : ℚ)) = 0
        simp
      map_add' := hadd }
  exact ⟨AddEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩

private lemma ringChar_pos_of_fintype (k : Type*) [Field k] [Fintype k] : 0 < ringChar k := by
  by_contra h
  have h0 : ringChar k = 0 := Nat.eq_zero_of_not_pos h
  have hchar0 : CharP k 0 := h0 ▸ ringChar.charP k
  have : CharZero k := CharP.charP_to_charZero k
  have : Finite ℕ := Finite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  exact not_finite ℕ

/-- Constructing a nonzero additive character `k →+ QModZ` on a finite field `k`. -/
private lemma exists_nonzero_char_of_finite_field (k : Type) [Field k] [Fintype k] :
    ∃ ψ₀ : k →+ QModZ, ψ₀ 1 ≠ 0 := by
  have : NeZero (ringChar k) := ⟨Nat.ne_of_gt (ringChar_pos_of_fintype k)⟩
  have hp_prime : (ringChar k).Prime := (CharP.char_is_prime_of_pos k (ringChar k)).out
  let p := ringChar k
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  let S : AddSubgroup k := AddSubgroup.zmultiples (1 : k)
  have hdesc : ∀ x : S, ∃ z : ℤ, z • (1 : k) = x.1 := fun x =>
    AddSubgroup.mem_zmultiples_iff.mp x.2
  choose zfun hzfun using hdesc
  have hwelldef : ∀ (z₁ z₂ : ℤ), z₁ • (1 : k) = z₂ • (1 : k) →
      (QuotientAddGroup.mk ((z₁ : ℚ) / (p : ℚ)) : QModZ) =
        QuotientAddGroup.mk ((z₂ : ℚ) / (p : ℚ)) := by
    intro z₁ z₂ h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    have h0 : ((z₂ - z₁ : ℤ) : k) = 0 := by
      push_cast
      have h1 : (z₁ : k) = (z₂ : k) := by simpa using h
      rw [h1, sub_self]
    have hdvd : (p : ℤ) ∣ z₂ - z₁ := (CharP.intCast_eq_zero_iff k p (z₂ - z₁)).mp h0
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    have htq : (z₂ : ℚ) - (z₁ : ℚ) = (p : ℚ) * (t : ℚ) := by exact_mod_cast ht
    field_simp [hp_ne]
    linarith
  let α : S →+ QModZ :=
    { toFun := fun x => QuotientAddGroup.mk ((zfun x : ℚ) / (p : ℚ))
      map_zero' := by
        have h0 : zfun 0 • (1 : k) = (0 : ℤ) • (1 : k) := by
          rw [hzfun 0]; simp
        rw [hwelldef (zfun 0) 0 h0]
        simp
      map_add' := fun x y => by
        have hadd : zfun (x + y) • (1 : k) = (zfun x + zfun y) • (1 : k) := by
          rw [hzfun (x + y), add_smul, hzfun x, hzfun y]
          rfl
        rw [hwelldef (zfun (x + y)) (zfun x + zfun y) hadd]
        push_cast
        rw [add_div, QuotientAddGroup.mk_add] }
  obtain ⟨ψ₀, hψ₀⟩ := exists_addMonoidHom_extend S α
  refine ⟨ψ₀, ?_⟩
  have h1S : (1 : k) ∈ S := ⟨1, one_zsmul 1⟩
  rw [hψ₀ ⟨1, h1S⟩]
  change (QuotientAddGroup.mk ((zfun ⟨1, h1S⟩ : ℚ) / (p : ℚ)) : QModZ) ≠ 0
  have h1eq : zfun ⟨1, h1S⟩ • (1 : k) = (1 : ℤ) • (1 : k) := by
    rw [hzfun ⟨1, h1S⟩, one_zsmul]
  rw [hwelldef (zfun ⟨1, h1S⟩) 1 h1eq]
  intro hzero
  rw [qModZ_mk_eq_zero_iff] at hzero
  obtain ⟨z, hz⟩ := hzero
  have hmul : (z : ℚ) * (p : ℚ) = 1 := by
    rw [hz, div_mul_cancel₀ _ hp_ne]; simp
  have hint : z * (p : ℤ) = 1 := by exact_mod_cast hmul
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_prime.two_le
  rcases le_or_gt z 0 with hz0 | hz1 <;> nlinarith

private lemma contDual_finite_residue_hull
    (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Fintype (IsLocalRing.ResidueField R)] :
    Module.Injective R (ContDual R) ∧
    ∃ ι : IsLocalRing.ResidueField R →ₗ[R] ContDual R,
      Function.Injective ι ∧
      ∀ N : Submodule R (ContDual R), N ≠ ⊥ → (N ⊓ LinearMap.range ι) ≠ ⊥ := by
  classical
  refine ⟨contDual_injective R, ?_⟩
  let k := IsLocalRing.ResidueField R
  let π : R →+* k := IsLocalRing.residue R
  obtain ⟨ψ₀, hψ₀⟩ := exists_nonzero_char_of_finite_field k
  -- Build the `R`-linear embedding `ι : k →ₗ[R] ContDual R` via `c ↦ (r ↦ ψ₀ (c * π r))`.
  let ιFun : k → ContDual R := fun c =>
    { toAddMonoidHom :=
        { toFun := fun r => ψ₀ (c * π r)
          map_zero' := by simp
          map_add' := fun r₁ r₂ => by rw [map_add, mul_add, map_add] }
      continuous := ⟨1, fun x hx => by
        rw [pow_one] at hx
        have hπx : π x = 0 := (IsLocalRing.residue_eq_zero_iff x).mpr hx
        change ψ₀ (c * π x) = 0
        rw [hπx, mul_zero, map_zero]⟩ }
  let ι : k →ₗ[R] ContDual R :=
    { toFun := ιFun
      map_add' := fun c₁ c₂ => contDual_ext fun r => by
        change ψ₀ ((c₁ + c₂) * π r) = ψ₀ (c₁ * π r) + ψ₀ (c₂ * π r)
        rw [add_mul, map_add]
      map_smul' := fun r c => contDual_ext fun x => by
        change ψ₀ ((r • c) * π x) = ψ₀ (c * π (r * x))
        have hsmul : r • c = π r * c := rfl
        rw [hsmul, map_mul π]
        congr 1
        ring }
  have hι_inj : Function.Injective ι := by
    intro c₁ c₂ h
    by_contra hne
    have hdiff : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (c₁ - c₂)⁻¹
    have h0 : (ι (c₁ - c₂)).toAddMonoidHom r = 0 := by
      rw [map_sub, h, sub_self, contDual_zero_apply]
    change ψ₀ ((c₁ - c₂) * π r) = 0 at h0
    rw [hr, mul_inv_cancel₀ hdiff] at h0
    exact hψ₀ h0
  refine ⟨ι, hι_inj, fun N hN => ?_⟩
  -- Pick a nonzero `φ ∈ N` and scale into the `𝔪`-socle via Part (1).
  have hN_exists : ∃ φ ∈ N, φ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hN
    exact le_antisymm (fun x hx => (Submodule.mem_bot R).mpr (hall x hx)) bot_le
  obtain ⟨φ, hφN, hφ0⟩ := hN_exists
  obtain ⟨r, hrφ0, hrφ_soc⟩ := contDual_essential_socle R φ hφ0
  have hrφN : r • φ ∈ N := N.smul_mem r hφN
  -- Show that every element of the `𝔪`-socle lies in `LinearMap.range ι` by cardinality count.
  have hsoc_in_range : ∀ ψ : ContDual R,
      (∀ m ∈ IsLocalRing.maximalIdeal R, m • ψ = 0) → ψ ∈ LinearMap.range ι := by
    intro ψ hψ_soc
    -- Factor `ψ.toAddMonoidHom` through `π : R →+* k` as `ψbar : k →+ QModZ`.
    have hψ_van : ∀ m ∈ IsLocalRing.maximalIdeal R, ψ.toAddMonoidHom m = 0 := fun m hm => by
      have h1 := congrArg (fun ξ : ContDual R => ξ.toAddMonoidHom 1) (hψ_soc m hm)
      rw [contDual_smul_apply, mul_one, contDual_zero_apply] at h1
      exact h1
    choose sec hsec using IsLocalRing.residue_surjective (R := R)
    have hsec_wd : ∀ (r₁ r₂ : R), π r₁ = π r₂ → ψ.toAddMonoidHom r₁ = ψ.toAddMonoidHom r₂ := by
      intro r₁ r₂ hπ
      have hmem : r₁ - r₂ ∈ IsLocalRing.maximalIdeal R := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hπ, sub_self]
      have h0 := hψ_van (r₁ - r₂) hmem
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let ψbar : k →+ QModZ :=
      { toFun := fun x => ψ.toAddMonoidHom (sec x)
        map_zero' := by
          have h0 : π (sec 0) = π 0 := by rw [hsec 0, map_zero]
          rw [hsec_wd (sec 0) 0 h0, map_zero]
        map_add' := fun x y => by
          have hadd : π (sec (x + y)) = π (sec x + sec y) := by
            rw [hsec (x + y), map_add, hsec x, hsec y]
          rw [hsec_wd (sec (x + y)) (sec x + sec y) hadd, map_add] }
    have hψbar_comp : ∀ x : R, ψbar (π x) = ψ.toAddMonoidHom x := fun x =>
      hsec_wd (sec (π x)) x (hsec (π x))
    -- Set `p = ringChar k`, prime, and identify `k →+ T_p` with `k →ₗ[ZMod p] ZMod p`.
    let p := ringChar k
    have : NeZero p := ⟨Nat.ne_of_gt (ringChar_pos_of_fintype k)⟩
    have : Fact p.Prime := CharP.char_is_prime_of_pos k p
    have : CharP k p := ringChar.charP k
    let : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
    obtain ⟨eTp, _⟩ := qModZ_p_torsion_equiv p
    -- Every additive map `f : k →+ QModZ` lands in `qModZPTorsion p`.
    have hland : ∀ (f : k →+ QModZ) (x : k), p • f x = 0 := fun f x => by
      have hp0 : (p : k) = 0 := (CharP.cast_eq_zero_iff k p p).mpr dvd_rfl
      rw [← map_nsmul, nsmul_eq_mul, hp0, zero_mul, map_zero]
    -- Every additive map `k →+ ZMod p` is `ZMod p`-linear.
    let toDual : (k →+ QModZ) → (k →ₗ[ZMod p] ZMod p) := fun f =>
      { toFun := fun x => eTp.symm ⟨f x, hland f x⟩
        map_add' := fun x y => by
          have h1 : (⟨f (x + y), hland f (x + y)⟩ : qModZPTorsion p) =
              ⟨f x, hland f x⟩ + ⟨f y, hland f y⟩ := by
            apply Subtype.ext
            exact map_add f x y
          rw [h1, map_add]
        map_smul' := fun a x => by
          change eTp.symm ⟨f (a • x), _⟩ = a • eTp.symm ⟨f x, _⟩
          have ha : a = (a.val : ZMod p) := (ZMod.natCast_zmod_val a).symm
          conv_lhs => rw [ha]
          conv_rhs => rw [ha]
          have hsm : ((a.val : ZMod p) • x) = a.val • x := by
            rw [Algebra.smul_def, map_natCast, nsmul_eq_mul]
          have hsm2 : (a.val : ZMod p) • eTp.symm ⟨f x, hland f x⟩ =
              a.val • eTp.symm ⟨f x, hland f x⟩ := by
            rw [nsmul_eq_mul, smul_eq_mul]
          rw [hsm, hsm2, ← map_nsmul]
          congr 1
          apply Subtype.ext
          change f (a.val • x) = (a.val • (⟨f x, hland f x⟩ : qModZPTorsion p)).1
          rw [map_nsmul]
          rfl }
    -- The map `Φ : k → (k →ₗ[ZMod p] ZMod p)` given by `c ↦ toDual (x ↦ ψ₀ (c * x))` is injective.
    let Φ : k → (k →ₗ[ZMod p] ZMod p) := fun c =>
      toDual
        { toFun := fun x => ψ₀ (c * x)
          map_zero' := by simp
          map_add' := fun x y => by rw [mul_add, map_add] }
    have hΦ_inj : Function.Injective Φ := by
      intro c₁ c₂ h
      by_contra hne
      have hdiff : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
      have h1 := LinearMap.congr_fun h (c₁ - c₂)⁻¹
      have h2 : (⟨ψ₀ (c₁ * (c₁ - c₂)⁻¹), _⟩ : qModZPTorsion p) =
          ⟨ψ₀ (c₂ * (c₁ - c₂)⁻¹), _⟩ := eTp.symm.injective h1
      have h3 : ψ₀ (c₁ * (c₁ - c₂)⁻¹) = ψ₀ (c₂ * (c₁ - c₂)⁻¹) := congrArg Subtype.val h2
      have h4 : ψ₀ ((c₁ - c₂) * (c₁ - c₂)⁻¹) = 0 := by
        rw [sub_mul, map_sub, h3, sub_self]
      rw [mul_inv_cancel₀ hdiff] at h4
      exact hψ₀ h4
    -- Compare cardinalities: `|k →ₗ[ZMod p] ZMod p| = |k|` since `k` is a finite `ZMod p`-vector space.
    let : Fintype (k →ₗ[ZMod p] ZMod p) :=
      Fintype.ofInjective (fun f : k →ₗ[ZMod p] ZMod p => (f : k → ZMod p)) DFunLike.coe_injective
    have hcard_eq : Fintype.card (k →ₗ[ZMod p] ZMod p) = Fintype.card k := by
      have : Module.Finite (ZMod p) k := ⟨⟨Finset.univ, by ext x; simp⟩⟩
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := k)
      have h2 := Module.card_eq_pow_finrank (K := ZMod p) (V := k →ₗ[ZMod p] ZMod p)
      have hrank : Module.finrank (ZMod p) (k →ₗ[ZMod p] ZMod p) = Module.finrank (ZMod p) k := by
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      rw [h2, hrank, ← h1]
    have hΦ_surj : Function.Surjective Φ :=
      (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_eq.symm⟩ |>.2
    obtain ⟨c, hc⟩ := hΦ_surj (toDual ψbar)
    refine ⟨c, contDual_ext fun x => ?_⟩
    change ψ₀ (c * π x) = ψ.toAddMonoidHom x
    rw [← hψbar_comp x]
    have hx := LinearMap.congr_fun hc (π x)
    exact congrArg Subtype.val (eTp.symm.injective hx)
  have hrφ_range : r • φ ∈ LinearMap.range ι := hsoc_in_range (r • φ) hrφ_soc
  intro hbot
  have hmem : r • φ ∈ (⊥ : Submodule R (ContDual R)) := hbot ▸ ⟨hrφN, hrφ_range⟩
  exact hrφ0 ((Submodule.mem_bot R).mp hmem)

/-! ### Section 5: Part (3) — Canonical `Aut(R)`-action on `ContDual R` -/

private lemma contDual_autAction_properties (R : Type) [CommRing R] [IsLocalRing R] :
    (∀ φ : ContDual R, ContDual.autAction (RingEquiv.refl R) φ = φ) ∧
    (∀ (σ τ : R ≃+* R) (φ : ContDual R),
      ContDual.autAction (τ.trans σ) φ = ContDual.autAction σ (ContDual.autAction τ φ)) ∧
    (∀ (σ : R ≃+* R) (φ ψ : ContDual R),
      ContDual.autAction σ (φ + ψ) = ContDual.autAction σ φ + ContDual.autAction σ ψ) ∧
    (∀ (σ : R ≃+* R) (r : R) (φ : ContDual R),
      ContDual.autAction σ (r • φ) = σ r • ContDual.autAction σ φ) ∧
    (∀ (σ : R ≃+* R) (φ : ContDual R),
      (∀ m ∈ IsLocalRing.maximalIdeal R, m • φ = 0) →
      ∀ m ∈ IsLocalRing.maximalIdeal R, m • ContDual.autAction σ φ = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    exact contDual_ext fun _ => rfl
  · intro σ τ φ
    exact contDual_ext fun _ => rfl
  · intro σ φ ψ
    exact contDual_ext fun _ => rfl
  · intro σ r φ
    apply contDual_ext
    intro x
    rw [contDual_autAction_apply, contDual_smul_apply, contDual_smul_apply,
      contDual_autAction_apply, map_mul σ.symm, σ.symm_apply_apply]
  · intro σ φ hsoc m hm
    apply contDual_ext
    intro x
    rw [contDual_smul_apply, contDual_autAction_apply, map_mul σ.symm, contDual_zero_apply]
    have hsm : σ.symm m ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      have hu' : IsUnit (σ (σ.symm m)) := hu.map σ.toRingHom
      rw [σ.apply_symm_apply] at hu'
      exact (IsLocalRing.mem_maximalIdeal m).mp hm hu'
    have h0 := congrArg (fun ξ : ContDual R => ξ.toAddMonoidHom (σ.symm x)) (hsoc (σ.symm m) hsm)
    rw [contDual_smul_apply, contDual_zero_apply] at h0
    exact h0

/-! ### Section 6: Part (4) — Concrete mixed-characteristic witness `R_p = ℤ_{(p)}` -/

private lemma witness_Zp (p : ℕ) [hp : Fact p.Prime] :
    have : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp.out)
    let Rp := Localization.AtPrime (Ideal.span {(p : ℤ)})
    CharZero Rp ∧
    IsEmpty (IsLocalRing.ResidueField Rp →+* Rp) ∧
    Module.Injective Rp (ContDual Rp) ∧
    (∃ ι : IsLocalRing.ResidueField Rp →ₗ[Rp] ContDual Rp,
      Function.Injective ι ∧
      ∀ N : Submodule Rp (ContDual Rp), N ≠ ⊥ → (N ⊓ LinearMap.range ι) ≠ ⊥) ∧
    (∃ eval1 : ContDual Rp →+ QModZ,
      (∀ φ : ContDual Rp, eval1 φ = φ.toAddMonoidHom 1) ∧
      Function.Injective eval1 ∧
      ∀ z : QModZ, (∃ φ : ContDual Rp, eval1 φ = z) ↔ ∃ n : ℕ, (p ^ n) • z = 0) := by
  have hP_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  set P : Ideal ℤ := Ideal.span {(p : ℤ)}
  set Rp := Localization.AtPrime P
  -- 1. `CharZero Rp` since `ℤ →+* Rp` is injective.
  have hinj_Z : Function.Injective (algebraMap ℤ Rp) :=
    IsLocalization.injective Rp P.primeCompl_le_nonZeroDivisors
  have hCharZero : CharZero Rp := by
    refine ⟨fun m n hmn => ?_⟩
    have h1 : algebraMap ℤ Rp (m : ℤ) = algebraMap ℤ Rp (n : ℤ) := by
      simpa using hmn
    exact Int.ofNat.inj (hinj_Z h1)
  -- 2. `(p : Rp) ∈ maximalIdeal Rp` and `maximalIdeal Rp = Ideal.span {(p : Rp)}`.
  have hp_alg : algebraMap ℤ Rp (p : ℤ) = (p : Rp) := by
    rw [eq_intCast, Int.cast_natCast]
  have hmax_eq : IsLocalRing.maximalIdeal Rp = Ideal.span {(p : Rp)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
    rw [Ideal.map_span, Set.image_singleton, hp_alg]
  have hp_mem_max : (p : Rp) ∈ IsLocalRing.maximalIdeal Rp := by
    rw [hmax_eq]
    exact Ideal.subset_span rfl
  -- 3. `IsEmpty (ResidueField Rp →+* Rp)`.
  have hIsEmpty : IsEmpty (IsLocalRing.ResidueField Rp →+* Rp) := by
    refine ⟨fun f => ?_⟩
    have hp_res : (p : IsLocalRing.ResidueField Rp) = 0 := by
      have h1 : IsLocalRing.residue Rp (p : Rp) = 0 :=
        (IsLocalRing.residue_eq_zero_iff (p : Rp)).mpr hp_mem_max
      rwa [map_natCast] at h1
    have hfp : f (p : IsLocalRing.ResidueField Rp) = 0 := by
      rw [hp_res, map_zero]
    rw [map_natCast] at hfp
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hfp
  -- 4. `Rp` is Noetherian and `ResidueField Rp` is finite (surjected onto by `ZMod p`).
  have : IsNoetherianRing Rp := IsLocalization.isNoetherianRing P.primeCompl Rp inferInstance
  have hres_fin : Finite (IsLocalRing.ResidueField Rp) := by
    let g : ℤ →+* IsLocalRing.ResidueField Rp :=
      (IsLocalRing.residue Rp).comp (algebraMap ℤ Rp)
    have hgp : g (p : ℤ) = 0 := by
      rw [RingHom.comp_apply, hp_alg]
      exact (IsLocalRing.residue_eq_zero_iff (p : Rp)).mpr hp_mem_max
    have hsurj : Function.Surjective (Int.castRingHom (IsLocalRing.ResidueField Rp)) := by
      -- Actually `ZMod p →+* ResidueField Rp` is surjective.
      intro y
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
      have hndvd : ¬ (p : ℤ) ∣ s := by
        intro hdvd
        exact hs (Ideal.mem_span_singleton.mpr hdvd)
      have hcop : IsCoprime s (p : ℤ) :=
        ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hndvd).symm
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨u * a, ?_⟩
      have hunit : IsLocalRing.residue Rp (algebraMap ℤ Rp s) *
          IsLocalRing.residue Rp (algebraMap ℤ Rp u) = 1 := by
        rw [← map_mul, ← map_mul]
        have hsu : s * u = 1 - v * (p : ℤ) := by linarith
        rw [hsu, map_sub, map_one, map_mul, map_sub, map_one, map_mul]
        have hp0 : IsLocalRing.residue Rp (algebraMap ℤ Rp (p : ℤ)) = 0 := hgp
        rw [hp0, mul_zero, sub_zero]
      have hmk : IsLocalRing.residue Rp (IsLocalization.mk' Rp a ⟨s, hs⟩) *
          IsLocalRing.residue Rp (algebraMap ℤ Rp s) =
          IsLocalRing.residue Rp (algebraMap ℤ Rp a) := by
        rw [← map_mul, mul_comm]
        exact congrArg (IsLocalRing.residue Rp) (IsLocalization.mk'_spec' Rp a ⟨s, hs⟩)
      have hres_eq : IsLocalRing.residue Rp (IsLocalization.mk' Rp a ⟨s, hs⟩) =
          IsLocalRing.residue Rp (algebraMap ℤ Rp (u * a)) := by
        calc IsLocalRing.residue Rp (IsLocalization.mk' Rp a ⟨s, hs⟩)
            = IsLocalRing.residue Rp (IsLocalization.mk' Rp a ⟨s, hs⟩) * 1 := (mul_one _).symm
          _ = IsLocalRing.residue Rp (IsLocalization.mk' Rp a ⟨s, hs⟩) *
                (IsLocalRing.residue Rp (algebraMap ℤ Rp s) *
                  IsLocalRing.residue Rp (algebraMap ℤ Rp u)) := by rw [hunit]
          _ = (IsLocalRing.residue Rp (IsLocalization.mk' Rp a ⟨s, hs⟩) *
                IsLocalRing.residue Rp (algebraMap ℤ Rp s)) *
                IsLocalRing.residue Rp (algebraMap ℤ Rp u) := (mul_assoc _ _ _).symm
          _ = IsLocalRing.residue Rp (algebraMap ℤ Rp a) *
                IsLocalRing.residue Rp (algebraMap ℤ Rp u) := by rw [hmk]
          _ = IsLocalRing.residue Rp (algebraMap ℤ Rp (u * a)) := by
                rw [mul_comm, ← map_mul, ← map_mul]
      simpa using hres_eq.symm
    -- Factor through `ZMod p` via `ZMod.castHom`.
    have hp0 : ((p : ℕ) : IsLocalRing.ResidueField Rp) = 0 := by
      have h1 := hgp
      rw [RingHom.comp_apply, hp_alg, map_natCast] at h1
      exact h1
    have : CharP (IsLocalRing.ResidueField Rp) p := by
      refine ⟨fun m => ⟨fun hm => ?_, fun ⟨k, hk⟩ => by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩⟩
      by_contra hndvd
      have hcop : Nat.Coprime p m := hp.out.coprime_iff_not_dvd.mpr hndvd
      have hbez := Nat.gcd_eq_gcd_ab p m
      rw [hcop.gcd_eq_one] at hbez
      have h1 := congrArg (Int.cast : ℤ → IsLocalRing.ResidueField Rp) hbez
      push_cast at h1
      rw [hp0, hm, zero_mul, zero_mul, add_zero] at h1
      exact one_ne_zero h1
    let fZMod : ZMod p →+* IsLocalRing.ResidueField Rp := ZMod.castHom dvd_rfl _
    have hfZMod_surj : Function.Surjective fZMod := by
      intro y
      obtain ⟨z, rfl⟩ := hsurj y
      refine ⟨(z : ZMod p), ?_⟩
      simp [fZMod]
    exact Finite.of_surjective fZMod hfZMod_surj
  let : Fintype (IsLocalRing.ResidueField Rp) := Fintype.ofFinite _
  -- Apply Part (2) to `Rp`!
  obtain ⟨hInj, hHull⟩ := contDual_finite_residue_hull Rp
  -- 5. Evaluation at `1`: `eval1 : ContDual Rp →+ QModZ`.
  let eval1 : ContDual Rp →+ QModZ :=
    { toFun := fun φ => φ.toAddMonoidHom 1
      map_zero' := contDual_zero_apply 1
      map_add' := fun φ ψ => contDual_add_apply φ ψ 1 }
  have heval1_inj : Function.Injective eval1 := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ1
    apply contDual_ext
    intro x
    rw [contDual_zero_apply]
    obtain ⟨n, hn⟩ := φ.continuous
    obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
    have hndvd : ¬ (p : ℤ) ∣ s := fun hdvd => hs (Ideal.mem_span_singleton.mpr hdvd)
    have hcop : IsCoprime s ((p : ℤ) ^ n) :=
      (((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hndvd).symm).pow_right
    obtain ⟨u, v, huv⟩ := hcop
    set y : Rp := IsLocalization.mk' Rp a ⟨s, hs⟩
    have hy_decomp : y = algebraMap ℤ Rp (u * a) +
        (p : Rp) ^ n * (algebraMap ℤ Rp v * y) := by
      have h1 : algebraMap ℤ Rp (u * s + v * (p : ℤ) ^ n) * y = y := by
        rw [huv, map_one, one_mul]
      conv_lhs => rw [← h1]
      rw [map_add, map_mul, map_mul, add_mul, map_pow]
      have hsy : algebraMap ℤ Rp s * y = algebraMap ℤ Rp a :=
        IsLocalization.mk'_spec' Rp a ⟨s, hs⟩
      have hleft : algebraMap ℤ Rp u * algebraMap ℤ Rp s * y = algebraMap ℤ Rp (u * a) := by
        rw [mul_assoc, hsy, map_mul]
      have hright : algebraMap ℤ Rp v * (algebraMap ℤ Rp (p : ℤ)) ^ n * y =
          (p : Rp) ^ n * (algebraMap ℤ Rp v * y) := by
        have hp_eq : algebraMap ℤ Rp (p : ℤ) = (p : Rp) := by simp
        rw [hp_eq]
        ring
      rw [hleft, hright]
    rw [hy_decomp, map_add]
    have hpart1 : φ.toAddMonoidHom (algebraMap ℤ Rp (u * a)) = 0 := by
      have hzm : algebraMap ℤ Rp (u * a) = (u * a) • (1 : Rp) := by rw [zsmul_eq_mul, mul_one]; simp
      change φ.toAddMonoidHom 1 = 0 at hφ1
      rw [hzm, map_zsmul, hφ1, smul_zero]
    have hpart2 : φ.toAddMonoidHom ((p : Rp) ^ n * (algebraMap ℤ Rp v * y)) = 0 := by
      apply hn
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp_mem_max n)
    rw [hpart1, hpart2, add_zero]
  have heval1_range : ∀ z : QModZ, (∃ φ : ContDual Rp, eval1 φ = z) ↔ ∃ n : ℕ, (p ^ n) • z = 0 := by
    intro z
    constructor
    · rintro ⟨φ, rfl⟩
      obtain ⟨n, hn⟩ := φ.continuous
      refine ⟨n, ?_⟩
      change (p ^ n) • φ.toAddMonoidHom 1 = 0
      rw [← map_nsmul, nsmul_eq_mul, mul_one, Nat.cast_pow]
      exact hn ((p : Rp) ^ n) (Ideal.pow_mem_pow hp_mem_max n)
    · rintro ⟨n, hn⟩
      by_cases hn0 : n = 0
      · subst hn0
        rw [pow_zero, one_smul] at hn
        exact ⟨0, by rw [hn]; rfl⟩
      · have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
        have hunit : ∀ s : P.primeCompl, IsUnit ((Int.castRingHom (ZMod (p ^ n))) s.1) := by
          rintro ⟨s, hs⟩
          have hndvd : ¬ (p : ℤ) ∣ s := fun hdvd => hs (Ideal.mem_span_singleton.mpr hdvd)
          have hcop : IsCoprime s ((p : ℤ) ^ n) :=
            (((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hndvd).symm).pow_right
          obtain ⟨u, v, huv⟩ := hcop
          refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod (p ^ n)), ?_⟩
          have h1 : ((u * s + v * (p : ℤ) ^ n : ℤ) : ZMod (p ^ n)) = (1 : ZMod (p ^ n)) := by
            rw [huv]; simp
          have hpn0 : ((p : ZMod (p ^ n)) ^ n) = 0 := by
            rw [← Nat.cast_pow, ZMod.natCast_self]
          push_cast at h1
          rw [hpn0, mul_zero, add_zero, mul_comm] at h1
          simpa using h1
        let πn : Rp →+* ZMod (p ^ n) := IsLocalization.lift hunit
        let α : ZMod (p ^ n) →+ QModZ :=
          { toFun := fun c => c.val • z
            map_zero' := by simp
            map_add' := fun c₁ c₂ => by
              rw [ZMod.val_add]
              have hdiv : c₁.val + c₂.val = (p ^ n) * ((c₁.val + c₂.val) / (p ^ n)) +
                  (c₁.val + c₂.val) % (p ^ n) := (Nat.div_add_mod _ _).symm
              have h1 : (c₁.val + c₂.val) • z = ((c₁.val + c₂.val) % (p ^ n)) • z := by
                conv_lhs => rw [hdiv]
                rw [add_nsmul, mul_nsmul, hn, smul_zero, zero_add]
              rw [← h1, add_nsmul] }
        let φ : ContDual Rp :=
          { toAddMonoidHom := α.comp πn.toAddMonoidHom
            continuous := ⟨n, fun x hx => by
              change α (πn x) = 0
              have hpn : πn ((p : Rp) ^ n) = 0 := by
                rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
              have hmax_pow : IsLocalRing.maximalIdeal Rp ^ n = Ideal.span {(p : Rp) ^ n} := by
                rw [hmax_eq, Ideal.span_singleton_pow]
              rw [hmax_pow, Ideal.mem_span_singleton] at hx
              obtain ⟨c, rfl⟩ := hx
              rw [map_mul, hpn, zero_mul, map_zero]⟩ }
        refine ⟨φ, ?_⟩
        change α (πn 1) = z
        rw [map_one]
        change (1 : ZMod (p ^ n)).val • z = z
        have hgt1 : 1 < p ^ n := one_lt_pow₀ hp.out.one_lt hn0
        have : Fact (1 < p ^ n) := ⟨hgt1⟩
        rw [ZMod.val_one, one_smul]
  exact ⟨hCharZero, hIsEmpty, hInj, hHull, ⟨eval1, fun _ => rfl, heval1_inj, heval1_range⟩⟩

end OMA.P_mo_347126

theorem OMA.solution : type_of% @OMA.S_mo_347126.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ _
    exact ⟨OMA.P_mo_347126.contDual_injective R, OMA.P_mo_347126.contDual_essential_socle R⟩
  · intro R _ _ _ _
    exact OMA.P_mo_347126.contDual_finite_residue_hull R
  · intro R _ _
    exact OMA.P_mo_347126.contDual_autAction_properties R
  · intro p _
    exact OMA.P_mo_347126.witness_Zp p
