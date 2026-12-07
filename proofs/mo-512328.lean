import OMAStatements.S_mo_512328
import Mathlib

/-!
# Proof of Equivalence of (AR) and (AR*) for Almost Split Sequences

Proves `OMA.S_mo_512328.main` via Fitting's lemma on finite-dimensional
indecomposable right `A`-modules and pullback/pushout exact sequences.
-/

namespace OMA_mo_512328

open OMA.S_mo_512328

/-- If `A` is a finite-dimensional `k`-algebra, then `Aᵐᵒᵖ` is finite-dimensional over `k`. -/
lemma finite_op (k A : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A] :
    Module.Finite k Aᵐᵒᵖ := by
  let e : A ≃ₗ[k] Aᵐᵒᵖ :=
    { toFun := MulOpposite.op
      invFun := MulOpposite.unop
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => by
        change MulOpposite.op (r • a) = r • MulOpposite.op a
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.commutes]
        change MulOpposite.op (a * algebraMap k A r) = MulOpposite.op (algebraMap k A r) * MulOpposite.op a
        rw [MulOpposite.op_mul]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e

/-- If `A` is finite-dimensional over a field `k`, then `Aᵐᵒᵖ` is a left Noetherian ring. -/
lemma isNoetherianRing_op (k A : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A] :
    IsNoetherianRing Aᵐᵒᵖ := by
  have : Module.Finite k Aᵐᵒᵖ := finite_op k A
  have : IsNoetherian k Aᵐᵒᵖ := IsNoetherian.iff_fg.mpr inferInstance
  refine isNoetherianRing_iff.mpr ⟨fun I => ?_⟩
  have hfg : (I.restrictScalars k).FG := IsNoetherian.noetherian (I.restrictScalars k)
  rcases hfg with ⟨s, hs⟩
  refine ⟨s, le_antisymm ?_ ?_⟩
  · intro x hx
    exact Submodule.span_le.mpr (fun y hy => by
      have hy' : y ∈ I.restrictScalars k := hs ▸ Submodule.subset_span hy
      exact hy') hx
  · intro x hx
    have hx' : x ∈ Submodule.span k (s : Set Aᵐᵒᵖ) := by rw [hs]; exact hx
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span Aᵐᵒᵖ (s : Set Aᵐᵒᵖ))
      (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _)
      (fun _ _ _ _ hx1 hx2 => Submodule.add_mem _ hx1 hx2)
      (fun r y _ hy => by
        rw [Algebra.smul_def]
        exact Submodule.smul_mem _ (algebraMap k Aᵐᵒᵖ r) hy) hx'

/-- Any `Aᵐᵒᵖ`-submodule of a finitely generated right `A`-module is finitely generated
when `A` is finite-dimensional over `k`. -/
lemma submodule_finite (k A : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    {M : Type} [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
    (P : Submodule Aᵐᵒᵖ M) : Module.Finite Aᵐᵒᵖ P := by
  have : IsNoetherianRing Aᵐᵒᵖ := isNoetherianRing_op k A
  have : IsNoetherian Aᵐᵒᵖ M := isNoetherian_of_isNoetherianRing_of_finite Aᵐᵒᵖ M
  exact inferInstance

/-- Stabilization of a monotone chain of `k`-subspaces in a finite-dimensional `k`-vector space. -/
lemma chain_stabilizes {k M : Type} [Field k] [AddCommGroup M] [Module k M] [Module.Finite k M]
    (K : ℕ → Submodule k M) (hmono : ∀ n, K n ≤ K (n + 1)) :
    ∃ i ≤ Module.finrank k M, K i = K (i + 1) := by
  by_contra h
  push Not at h
  have hlt : ∀ i ≤ Module.finrank k M, Module.finrank k (K i) < Module.finrank k (K (i + 1)) := by
    intro i hi
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hmono i) (h i hi))
  have hle : ∀ i ≤ Module.finrank k M + 1, i ≤ Module.finrank k (K i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : j ≤ Module.finrank k M := Nat.le_of_succ_le_succ hj
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_succ_of_le hj')) (hlt j hj'))
  have hbound := hle (Module.finrank k M + 1) le_rfl
  have hmax : Module.finrank k (K (Module.finrank k M + 1)) ≤ Module.finrank k M :=
    Submodule.finrank_le (K (Module.finrank k M + 1))
  omega

/-- Fitting's lemma for an endomorphism of a finitely generated indecomposable right `A`-module
over a finite-dimensional `k`-algebra `A`: either it is bijective or nilpotent. -/
lemma fitting_bijective_or_nilpotent
    (k A : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    {M : Type} [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
    (hM : IsIndecomposable A M) (φ : M →ₗ[Aᵐᵒᵖ] M) :
    Function.Bijective φ ∨ ∃ n : ℕ, 0 < n ∧ φ ^ n = 0 := by
  letI : Module k M := Module.compHom M (algebraMap k Aᵐᵒᵖ)
  have : IsScalarTower k Aᵐᵒᵖ M :=
    { smul_assoc := fun r a m => by
        show (r • a) • m = algebraMap k Aᵐᵒᵖ r • (a • m)
        rw [Algebra.smul_def, mul_smul] }
  have : Module.Finite k Aᵐᵒᵖ := finite_op k A
  have : Module.Finite k M := Module.Finite.trans Aᵐᵒᵖ M
  let φk : M →ₗ[k] M :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun r m => by
        change φ (algebraMap k Aᵐᵒᵖ r • m) = algebraMap k Aᵐᵒᵖ r • φ m
        exact φ.map_smul _ _ }
  have hpow : ∀ n m, (φ ^ n) m = (φk ^ n) m := by
    intro n
    induction n with
    | zero => intro m; rfl
    | succ n ih =>
      intro m
      rw [pow_succ', pow_succ']
      change φ ((φ ^ n) m) = φk ((φk ^ n) m)
      rw [ih m]; rfl
  let Kk : ℕ → Submodule k M := fun n => LinearMap.ker (φk ^ n)
  have hmono : ∀ i, Kk i ≤ Kk (i + 1) := by
    intro i x hx
    change (φk ^ (i + 1)) x = 0
    change (φk ^ i) x = 0 at hx
    rw [pow_succ']
    change φk ((φk ^ i) x) = 0
    rw [hx, map_zero]
  obtain ⟨i, hi, heq⟩ := chain_stabilizes Kk hmono
  have hstab : ∀ d, Kk (i + d) = Kk i := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      apply le_antisymm
      · intro x hx
        have hx' : φk x ∈ Kk (i + d) := by
          change (φk ^ (i + d)) (φk x) = 0
          change ((φk ^ (i + d)) * φk) x = 0
          rw [← pow_succ]
          exact hx
        rw [ih] at hx'
        have hx1 : x ∈ Kk (i + 1) := by
          change (φk ^ (i + 1)) x = 0
          rw [pow_succ]
          exact hx'
        rwa [← heq] at hx1
      · rw [← ih]
        exact hmono (i + d)
  let n : ℕ := Module.finrank k M + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hKeq : Kk (2 * n) = Kk n := by
    have h1 : 2 * n = i + (2 * n - i) := by omega
    have h2 : n = i + (n - i) := by omega
    rw [h1, hstab, ← hstab (n - i), ← h2]
  let K : Submodule Aᵐᵒᵖ M := LinearMap.ker (φ ^ n)
  let I : Submodule Aᵐᵒᵖ M := LinearMap.range (φ ^ n)
  have hdisj : Disjoint K I := by
    rw [Submodule.disjoint_def]
    intro x hxK hxI
    rcases hxI with ⟨y, rfl⟩
    have hy2n : y ∈ Kk (2 * n) := by
      change (φk ^ (2 * n)) y = 0
      rw [two_mul, pow_add]
      change (φk ^ n) ((φk ^ n) y) = 0
      rw [← hpow, ← hpow]
      exact hxK
    rw [hKeq] at hy2n
    rw [hpow]
    exact hy2n
  have hsup : K ⊔ I = ⊤ := by
    have hdisjk : Disjoint (Kk n) (LinearMap.range (φk ^ n)) := by
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have hx1' : x ∈ K := by change (φ ^ n) x = 0; rw [hpow]; exact hx1
      have hx2' : x ∈ I := by
        rcases hx2 with ⟨y, hy⟩
        exact ⟨y, by rw [hpow]; exact hy⟩
      exact Submodule.disjoint_def.mp hdisj x hx1' hx2'
    have hrank_sum :
        Module.finrank k ↥(Kk n ⊔ LinearMap.range (φk ^ n)) = Module.finrank k M := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Kk n) (LinearMap.range (φk ^ n))
      rw [hdisjk.eq_bot] at h1
      have hb : Module.finrank k ↥(⊥ : Submodule k M) = 0 := by simp
      rw [hb, add_zero] at h1
      rw [h1, add_comm]
      exact LinearMap.finrank_range_add_finrank_ker (φk ^ n)
    have htopk : Kk n ⊔ LinearMap.range (φk ^ n) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hrank_sum
    rw [eq_top_iff]
    intro m _
    have hm : m ∈ Kk n ⊔ LinearMap.range (φk ^ n) := htopk ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hm with ⟨x, hx, y, hy, rfl⟩
    refine Submodule.mem_sup.mpr ⟨x, ?_, y, ?_, rfl⟩
    · change (φ ^ n) x = 0; rw [hpow]; exact hx
    · rcases hy with ⟨z, hz⟩; exact ⟨z, by rw [hpow]; exact hz⟩
  rcases hM.2 K I hsup hdisj with hKbot | hIbot
  · left
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot]
      rw [eq_bot_iff]
      intro x hx
      have hxK : x ∈ K := by
        change (φ ^ n) x = 0
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        rw [hm, pow_succ]
        change (φ ^ m) (φ x) = 0
        rw [hx, map_zero]
      rwa [hKbot] at hxK
    have hinjk : Function.Injective φk := hinj
    have hsurjk : Function.Surjective φk := LinearMap.surjective_of_injective hinjk
    exact ⟨hinj, hsurjk⟩
  · right
    refine ⟨n, hn_pos, ?_⟩
    ext m
    have hm : (φ ^ n) m ∈ I := ⟨m, rfl⟩
    rw [hIbot] at hm
    exact hm

/-- Factor a linear map `q : Y →ₗ[Aᵐᵒᵖ] M` vanishing on `range f = ker g` through a
surjective `g : Y →ₗ[Aᵐᵒᵖ] Z`. -/
lemma factor_through_epi {A X Y Z M : Type} [Ring A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Aᵐᵒᵖ Z]
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (hsurj : Function.Surjective g) (hex : LinearMap.range f = LinearMap.ker g)
    (q : Y →ₗ[Aᵐᵒᵖ] M) (hq : q.comp f = 0) :
    ∃ u : Z →ₗ[Aᵐᵒᵖ] M, u.comp g = q := by
  have hker : ∀ y, g y = 0 → q y = 0 := by
    intro y hy
    have hy' : y ∈ LinearMap.range f := hex ▸ hy
    rcases hy' with ⟨x, rfl⟩
    exact LinearMap.congr_fun hq x
  have hwd : ∀ y₁ y₂, g y₁ = g y₂ → q y₁ = q y₂ := by
    intro y₁ y₂ h
    have hd : g (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
    have hqd := hker (y₁ - y₂) hd
    rw [map_sub, sub_eq_zero] at hqd
    exact hqd
  choose sec hsec using hsurj
  refine ⟨{
    toFun := fun z => q (sec z)
    map_add' := fun z₁ z₂ => by
      rw [← map_add]
      apply hwd
      rw [map_add, hsec, hsec, hsec]
    map_smul' := fun r z => by
      rw [← map_smul]
      apply hwd
      rw [map_smul, hsec, hsec]
      rfl
  }, ?_⟩
  ext y
  exact hwd (sec (g y)) y (hsec (g y))

/-- Factor a linear map `q : M →ₗ[Aᵐᵒᵖ] Y` landing in `ker g = range f` through an
injective `f : X →ₗ[Aᵐᵒᵖ] Y`. -/
lemma factor_through_mono {A X Y Z M : Type} [Ring A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Aᵐᵒᵖ Z]
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (hinj : Function.Injective f) (hex : LinearMap.range f = LinearMap.ker g)
    (q : M →ₗ[Aᵐᵒᵖ] Y) (hq : g.comp q = 0) :
    ∃ v : M →ₗ[Aᵐᵒᵖ] X, f.comp v = q := by
  have hmem : ∀ m, ∃ x, f x = q m := by
    intro m
    have hm : q m ∈ LinearMap.ker g := LinearMap.congr_fun hq m
    rw [← hex] at hm
    exact hm
  choose v hv using hmem
  refine ⟨{
    toFun := v
    map_add' := fun m₁ m₂ => hinj (by rw [map_add, hv, hv, hv, map_add])
    map_smul' := fun r m => hinj (by rw [map_smul, hv, hv, map_smul]; rfl)
  }, ?_⟩
  ext m
  exact hv m

/-- In a short exact sequence `0 → X →[f] Y →[g] Z → 0`, a retraction of `f` yields
a section of `g`. -/
lemma splitEpi_of_splitMono {A X Y Z : Type} [Ring A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Aᵐᵒᵖ Z]
    {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (hex : IsShortExact f g) (hsplit : IsSplitMono f) :
    IsSplitEpi g := by
  rcases hsplit with ⟨r, hr⟩
  let q : Y →ₗ[Aᵐᵒᵖ] Y := LinearMap.id - f.comp r
  have hqf : q.comp f = 0 := by
    ext x
    change f x - f (r (f x)) = 0
    have hrx : r (f x) = x := LinearMap.congr_fun hr x
    rw [hrx, sub_self]
  obtain ⟨s, hs⟩ := factor_through_epi hex.2.1 hex.2.2 q hqf
  refine ⟨s, ?_⟩
  ext z
  obtain ⟨y, rfl⟩ := hex.2.1 z
  change g (s (g y)) = g y
  have hsy : s (g y) = y - f (r y) := LinearMap.congr_fun hs y
  rw [hsy, map_sub]
  have hgf : g (f (r y)) = 0 := by
    rw [← LinearMap.mem_ker, ← hex.2.2]
    exact ⟨r y, rfl⟩
  rw [hgf, sub_zero]

/-- In a short exact sequence `0 → X →[f] Y →[g] Z → 0`, a section of `g` yields
a retraction of `f`. -/
lemma splitMono_of_splitEpi {A X Y Z : Type} [Ring A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Aᵐᵒᵖ Z]
    {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (hex : IsShortExact f g) (hsplit : IsSplitEpi g) :
    IsSplitMono f := by
  rcases hsplit with ⟨s, hs⟩
  let q : Y →ₗ[Aᵐᵒᵖ] Y := LinearMap.id - s.comp g
  have hqg : g.comp q = 0 := by
    ext y
    change g (y - s (g y)) = 0
    rw [map_sub]
    have hgs : g (s (g y)) = g y := LinearMap.congr_fun hs (g y)
    rw [hgs, sub_self]
  obtain ⟨r, hr⟩ := factor_through_mono hex.1 hex.2.2 q hqg
  refine ⟨r, ?_⟩
  ext x
  apply hex.1
  have hrx : f (r (f x)) = f x - s (g (f x)) := LinearMap.congr_fun hr (f x)
  have hgf : g (f x) = 0 := by
    rw [← LinearMap.mem_ker, ← hex.2.2]
    exact ⟨x, rfl⟩
  change f (r (f x)) = f x
  rw [hrx, hgf, map_zero, sub_zero]

/-- Direction `(AR) → (AR*)` via pullback along `k : Z' → Z`. -/
lemma ar_implies_arStar
    (k A : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    {X Y Z : Type}
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y] [Module.Finite Aᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Aᵐᵒᵖ Z] [Module.Finite Aᵐᵒᵖ Z]
    {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (hex : IsShortExact f g) (hnonsplit : ¬ IsSplitEpi g)
    (hZ : IsIndecomposable A Z) (har : HasAR f) :
    HasARStar g := by
  intro Z' _ _ _ α hα
  let P : Submodule Aᵐᵒᵖ (Y × Z') :=
    LinearMap.ker (g.comp (LinearMap.fst Aᵐᵒᵖ Y Z') - α.comp (LinearMap.snd Aᵐᵒᵖ Y Z'))
  have : Module.Finite Aᵐᵒᵖ P := submodule_finite k A P
  let pY : P →ₗ[Aᵐᵒᵖ] Y := (LinearMap.fst Aᵐᵒᵖ Y Z').comp P.subtype
  let pZ' : P →ₗ[Aᵐᵒᵖ] Z' := (LinearMap.snd Aᵐᵒᵖ Y Z').comp P.subtype
  have hcomm : g.comp pY = α.comp pZ' := by
    ext ⟨⟨y, z'⟩, hmem⟩
    exact sub_eq_zero.mp hmem
  let ftilde : X →ₗ[Aᵐᵒᵖ] P :=
    { toFun := fun x => ⟨(f x, 0), by
        change g (f x) - α 0 = 0
        have hgf : g (f x) = 0 := by
          rw [← LinearMap.mem_ker, ← hex.2.2]; exact ⟨x, rfl⟩
        rw [hgf, map_zero, sub_zero]⟩
      map_add' := fun x₁ x₂ => Subtype.ext (Prod.ext (f.map_add x₁ x₂) (add_zero 0).symm)
      map_smul' := fun r x => Subtype.ext (Prod.ext (f.map_smul r x) (smul_zero r).symm) }
  have hpY_ftilde : pY.comp ftilde = f := by ext x; rfl
  have hpZ'_ftilde : pZ'.comp ftilde = 0 := by ext x; rfl
  have hex_pull : IsShortExact ftilde pZ' := by
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ h
      apply hex.1
      exact congrArg (fun p => p.1.1) h
    · intro z'
      obtain ⟨y, hy⟩ := hex.2.1 (α z')
      refine ⟨⟨(y, z'), ?_⟩, rfl⟩
      change g y - α z' = 0
      rw [hy, sub_self]
    · ext ⟨⟨y, z'⟩, hmem⟩
      constructor
      · rintro ⟨x, hx⟩
        exact (congrArg (fun p : ↥P => p.1.2) hx).symm
      · intro hz'
        have hz0 : z' = 0 := hz'
        have hgy : g y = 0 := by
          have hsub : g y - α z' = 0 := sub_eq_zero.mpr (sub_eq_zero.mp hmem)
          rw [hz0, map_zero, sub_zero] at hsub
          exact hsub
        have hy : y ∈ LinearMap.range f := hex.2.2 ▸ hgy
        rcases hy with ⟨x, rfl⟩
        exact ⟨x, Subtype.ext (Prod.ext rfl hz0.symm)⟩
  by_cases hsplit : IsSplitMono ftilde
  · obtain ⟨s, hs⟩ := splitEpi_of_splitMono hex_pull hsplit
    refine ⟨pY.comp s, ?_⟩
    rw [← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc, hs, LinearMap.comp_id]
  · obtain ⟨h', hh'⟩ := har P ftilde hsplit
    let q₁ : Y →ₗ[Aᵐᵒᵖ] Y := pY.comp h'
    let q₂ : Y →ₗ[Aᵐᵒᵖ] Z' := pZ'.comp h'
    have hq₁f : q₁.comp f = f := by
      calc q₁.comp f = pY.comp (h'.comp f) := LinearMap.comp_assoc _ _ _
        _ = pY.comp ftilde := by rw [hh']
        _ = f := hpY_ftilde
    have hq₂f : q₂.comp f = 0 := by
      calc q₂.comp f = pZ'.comp (h'.comp f) := LinearMap.comp_assoc _ _ _
        _ = pZ'.comp ftilde := by rw [hh']
        _ = 0 := hpZ'_ftilde
    obtain ⟨u, hu⟩ := factor_through_epi hex.2.1 hex.2.2 q₂ hq₂f
    let ψ : Z →ₗ[Aᵐᵒᵖ] Z := α.comp u
    have hψg : g.comp q₁ = ψ.comp g := by
      calc g.comp q₁ = (g.comp pY).comp h' := (LinearMap.comp_assoc _ _ _).symm
        _ = (α.comp pZ').comp h' := by rw [hcomm]
        _ = α.comp q₂ := LinearMap.comp_assoc _ _ _
        _ = α.comp (u.comp g) := by rw [hu]
        _ = ψ.comp g := (LinearMap.comp_assoc _ _ _).symm
    rcases fitting_bijective_or_nilpotent k A hZ ψ with hbij | ⟨n, _, hnil⟩
    · exfalso
      apply hα
      let ψequiv : Z ≃ₗ[Aᵐᵒᵖ] Z := LinearEquiv.ofBijective ψ hbij
      refine ⟨u.comp ψequiv.symm.toLinearMap, ?_⟩
      ext z
      change α (u (ψequiv.symm z)) = z
      change ψ (ψequiv.symm z) = z
      exact ψequiv.apply_symm_apply z
    · exfalso
      have hpow_f : ∀ m, (q₁ ^ m).comp f = f := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ]
          change ((q₁ ^ m).comp q₁).comp f = f
          rw [LinearMap.comp_assoc, hq₁f, ih]
      have hpow_g : ∀ m, g.comp (q₁ ^ m) = (ψ ^ m).comp g := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ']
          change g.comp (q₁.comp (q₁ ^ m)) = (ψ.comp (ψ ^ m)).comp g
          rw [← LinearMap.comp_assoc, hψg, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
      have hgn : g.comp (q₁ ^ n) = 0 := by
        rw [hpow_g n, hnil, LinearMap.zero_comp]
      obtain ⟨r, hr⟩ := factor_through_mono hex.1 hex.2.2 (q₁ ^ n) hgn
      apply hnonsplit
      refine splitEpi_of_splitMono hex ⟨r, ?_⟩
      ext x
      apply hex.1
      have h1 : f (r (f x)) = (q₁ ^ n) (f x) := LinearMap.congr_fun hr (f x)
      have h2 : (q₁ ^ n) (f x) = f x := LinearMap.congr_fun (hpow_f n) x
      exact h1.trans h2

/-- Direction `(AR*) → (AR)` via pushout along `h : X → X'`. -/
lemma arStar_implies_ar
    (k A : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    {X Y Z : Type}
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module Aᵐᵒᵖ Y] [Module.Finite Aᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Aᵐᵒᵖ Z] [Module.Finite Aᵐᵒᵖ Z]
    {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (hex : IsShortExact f g) (hnonsplit : ¬ IsSplitEpi g)
    (hX : IsIndecomposable A X) (harStar : HasARStar g) :
    HasAR f := by
  intro X' _ _ _ h hh
  let rel : X →ₗ[Aᵐᵒᵖ] (X' × Y) :=
    (LinearMap.inl Aᵐᵒᵖ X' Y).comp h - (LinearMap.inr Aᵐᵒᵖ X' Y).comp f
  let R : Submodule Aᵐᵒᵖ (X' × Y) := LinearMap.range rel
  let Q := (X' × Y) ⧸ R
  have : Module.Finite Aᵐᵒᵖ Q := Module.Finite.quotient Aᵐᵒᵖ R
  let iX' : X' →ₗ[Aᵐᵒᵖ] Q := R.mkQ.comp (LinearMap.inl Aᵐᵒᵖ X' Y)
  let iY : Y →ₗ[Aᵐᵒᵖ] Q := R.mkQ.comp (LinearMap.inr Aᵐᵒᵖ X' Y)
  have hcomm : iX'.comp h = iY.comp f := by
    ext x
    rw [← sub_eq_zero]
    change (Submodule.Quotient.mk (h x, (0 : Y)) : Q) - Submodule.Quotient.mk (0, f x) = 0
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    refine ⟨x, ?_⟩
    ext <;> simp [rel]
  let gpre : X' × Y →ₗ[Aᵐᵒᵖ] Z := g.comp (LinearMap.snd Aᵐᵒᵖ X' Y)
  have hR_le : R ≤ LinearMap.ker gpre := by
    rintro _ ⟨x, rfl⟩
    change g (0 - f x) = 0
    have hgf : g (f x) = 0 := by rw [← LinearMap.mem_ker, ← hex.2.2]; exact ⟨x, rfl⟩
    rw [zero_sub, map_neg, hgf, neg_zero]
  let gtilde : Q →ₗ[Aᵐᵒᵖ] Z := R.liftQ gpre hR_le
  have hgtilde_iX' : gtilde.comp iX' = 0 := by ext x'; exact map_zero g
  have hgtilde_iY : gtilde.comp iY = g := by ext y; rfl
  have hex_push : IsShortExact iX' gtilde := by
    refine ⟨?_, ?_, ?_⟩
    · intro x₁' x₂' hx
      have hsub : (x₁' - x₂', (0 : Y)) ∈ R := by
        rw [← Submodule.Quotient.mk_eq_zero]
        show R.mkQ (x₁' - x₂', (0 : Y)) = 0
        have hpair : (x₁' - x₂', (0 : Y)) = (x₁', 0) - (x₂', 0) := by ext <;> simp
        rw [hpair, map_sub]
        exact sub_eq_zero.mpr hx
      rcases hsub with ⟨x, hxR⟩
      have hfx : f x = 0 := by
        have h2 := congrArg Prod.snd hxR
        simp [rel] at h2
        exact h2
      have hx0 : x = 0 := hex.1 (hfx.trans (map_zero f).symm)
      have h1 := congrArg Prod.fst hxR
      simp [rel, hx0] at h1
      exact sub_eq_zero.mp h1.symm
    · intro z
      obtain ⟨y, hy⟩ := hex.2.1 z
      exact ⟨iY y, hy⟩
    · ext q
      induction q using Submodule.Quotient.induction_on with
      | H xy =>
        rcases xy with ⟨x', y⟩
        constructor
        · rintro ⟨x₁', hx₁'⟩
          rw [← hx₁']
          exact LinearMap.congr_fun hgtilde_iX' x₁'
        · intro hq
          have hgy : g y = 0 := hq
          have hy : y ∈ LinearMap.range f := hex.2.2 ▸ hgy
          rcases hy with ⟨x, rfl⟩
          refine ⟨x' + h x, ?_⟩
          rw [← sub_eq_zero]
          change (Submodule.Quotient.mk (x' + h x, (0 : Y)) : Q) - Submodule.Quotient.mk (x', f x) = 0
          rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
          refine ⟨x, ?_⟩
          ext <;> simp [rel]
  by_cases hsplit : IsSplitEpi gtilde
  · obtain ⟨r, hr⟩ := splitMono_of_splitEpi hex_push hsplit
    refine ⟨r.comp iY, ?_⟩
    rw [LinearMap.comp_assoc, ← hcomm, ← LinearMap.comp_assoc, hr, LinearMap.id_comp]
  · obtain ⟨α', hα'⟩ := harStar Q gtilde hsplit
    let q₁ : Y →ₗ[Aᵐᵒᵖ] Y := α'.comp iY
    let q₂ : X' →ₗ[Aᵐᵒᵖ] Y := α'.comp iX'
    have hgq₁ : g.comp q₁ = g := by
      calc g.comp q₁ = (g.comp α').comp iY := (LinearMap.comp_assoc _ _ _).symm
        _ = gtilde.comp iY := by rw [hα']
        _ = g := hgtilde_iY
    have hgq₂ : g.comp q₂ = 0 := by
      calc g.comp q₂ = (g.comp α').comp iX' := (LinearMap.comp_assoc _ _ _).symm
        _ = gtilde.comp iX' := by rw [hα']
        _ = 0 := hgtilde_iX'
    obtain ⟨v, hv⟩ := factor_through_mono hex.1 hex.2.2 q₂ hgq₂
    let φ : X →ₗ[Aᵐᵒᵖ] X := v.comp h
    have hq₁f : q₁.comp f = f.comp φ := by
      calc q₁.comp f = α'.comp (iY.comp f) := LinearMap.comp_assoc _ _ _
        _ = α'.comp (iX'.comp h) := by rw [hcomm]
        _ = q₂.comp h := (LinearMap.comp_assoc _ _ _).symm
        _ = (f.comp v).comp h := by rw [hv]
        _ = f.comp φ := LinearMap.comp_assoc _ _ _
    rcases fitting_bijective_or_nilpotent k A hX φ with hbij | ⟨n, _, hnil⟩
    · exfalso
      apply hh
      let φequiv : X ≃ₗ[Aᵐᵒᵖ] X := LinearEquiv.ofBijective φ hbij
      refine ⟨φequiv.symm.toLinearMap.comp v, ?_⟩
      ext x
      change φequiv.symm (v (h x)) = x
      change φequiv.symm (φ x) = x
      exact φequiv.symm_apply_apply x
    · exfalso
      have hpow_f : ∀ m, (q₁ ^ m).comp f = f.comp (φ ^ m) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ]
          change ((q₁ ^ m).comp q₁).comp f = f.comp ((φ ^ m).comp φ)
          rw [LinearMap.comp_assoc, hq₁f, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
      have hpow_g : ∀ m, g.comp (q₁ ^ m) = g := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ']
          change g.comp (q₁.comp (q₁ ^ m)) = g
          rw [← LinearMap.comp_assoc, hgq₁, ih]
      have hfn : (q₁ ^ n).comp f = 0 := by
        rw [hpow_f n, hnil, LinearMap.comp_zero]
      obtain ⟨s, hs⟩ := factor_through_epi hex.2.1 hex.2.2 (q₁ ^ n) hfn
      apply hnonsplit
      refine ⟨s, ?_⟩
      ext z
      obtain ⟨y, rfl⟩ := hex.2.1 z
      change g ((s ∘ₗ g) y) = g y
      rw [hs]
      exact LinearMap.congr_fun (hpow_g n) y

end OMA_mo_512328

theorem OMA.solution : type_of% @OMA.S_mo_512328.main := by
  intro k A _ _ _ _ _ X Y Z _ _ _ _ _ _ _ _ _ f g hex hnonsplit hX hZ
  exact ⟨OMA_mo_512328.ar_implies_arStar k A hex hnonsplit hZ,
    OMA_mo_512328.arStar_implies_ar k A hex hnonsplit hX⟩
