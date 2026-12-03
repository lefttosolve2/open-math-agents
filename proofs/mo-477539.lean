import OMAStatements.S_mo_477539
import Mathlib

namespace OMA.MO477539


open CategoryTheory Limits groupCohomology groupHomology

namespace TT

variable {k H : Type} [CommRing k] [CommGroup H] [Fintype H] [DecidableEq H]

lemma ex1 (A : Rep k H) (h : H)
    (c1 : ∀ x : A.V, A.ρ h x = x → ∃ y, A.ρ.norm y = x) :
    (Rep.FiniteCyclicGroup.normHomCompSub A h).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : A.ρ h x = x := by
    simpa [Rep.sub_hom, Rep.applyAsHom, sub_eq_zero] using hx
  obtain ⟨y, hy⟩ := c1 x hx'
  exact ⟨y, by simpa [Rep.norm] using hy⟩

lemma ex2 (A : Rep k H) (h : H)
    (c2 : ∀ x : A.V, A.ρ.norm x = 0 → ∃ y, A.ρ h y - y = x) :
    (Rep.FiniteCyclicGroup.subCompNormHom A h).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : A.ρ.norm x = 0 := by
    simpa [Rep.norm] using hx
  obtain ⟨y, hy⟩ := c2 x hx'
  exact ⟨y, by simpa [Rep.sub_hom, Rep.applyAsHom] using hy⟩

lemma tate_isZero (A : Rep k H) (h : H) (hg : ∀ x, x ∈ Subgroup.zpowers h)
    (c1 : ∀ x : A.V, A.ρ h x = x → ∃ y, A.ρ.norm y = x)
    (c2 : ∀ x : A.V, A.ρ.norm x = 0 → ∃ y, A.ρ h y - y = x) (n : ℤ) :
    IsZero (tateCohomology A n) := by
  have deg0 : IsZero (tateCohomology A 0) := by
    change IsZero ((tateComplex A).homology 0)
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' (tateComplex A) (-1) 0 1 (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    show ∀ x₂ : (inhomogeneousCochains A).X 0, (inhomogeneousCochains A).d 0 1 x₂ = 0 →
      ∃ x₁ : (inhomogeneousChains A).X 0, A.tateNorm x₁ = x₂
    intro x₂ hx₂
    obtain ⟨m, rfl⟩ : ∃ m, (cochainsIso₀ A).inv m = x₂ := ⟨(cochainsIso₀ A).hom x₂, by simp⟩
    have e := congrArg (fun f => ModuleCat.Hom.hom f m) (eq_d₀₁_comp_inv A)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
    rw [e] at hx₂
    have hd : d₀₁ A m = 0 := by
      have := congrArg (cochainsIso₁ A).hom hx₂
      simpa using this
    have hfix : A.ρ h m = m := by
      have := congrFun (congrArg (fun f => (f : H → A.V)) hd) h
      have h2 : A.ρ h m - m = 0 := by
        simp only [d₀₁_hom_apply] at this
        exact this
      exact sub_eq_zero.mp h2
    obtain ⟨y, hy⟩ := c1 m hfix
    refine ⟨(chainsIso₀ A).inv y, ?_⟩
    simp [Rep.tateNorm, hy]
  have degm1 : IsZero (tateCohomology A (-1)) := by
    change IsZero ((tateComplex A).homology (-1))
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' (tateComplex A) (-2) (-1) 0 (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    show ∀ x₂ : (inhomogeneousChains A).X 0, A.tateNorm x₂ = 0 →
      ∃ x₁ : (inhomogeneousChains A).X 1, (inhomogeneousChains A).d 1 0 x₁ = x₂
    intro x₂ hx₂
    obtain ⟨m, rfl⟩ : ∃ m, (chainsIso₀ A).inv m = x₂ := ⟨(chainsIso₀ A).hom x₂, by simp⟩
    have hN : A.ρ.norm m = 0 := by
      have := congrArg (cochainsIso₀ A).hom hx₂
      simpa [Rep.tateNorm, Rep.norm] using this
    obtain ⟨y, hy⟩ := c2 m hN
    refine ⟨(chainsIso₁ A).inv (Finsupp.single h⁻¹ y), ?_⟩
    have e := congrArg (fun f => ModuleCat.Hom.hom f (Finsupp.single h⁻¹ y)) (eq_d₁₀_comp_inv A)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
    rw [e, d₁₀_single, inv_inv, hy]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rcases m with _ | m
    · exact deg0
    · refine IsZero.of_iso ?_ ((TateCohomology.isoGroupCohomology (m+1)).app A)
      rcases Nat.even_or_odd (m+1) with he | ho
      · exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (ex1 A h c1))
          (Rep.FiniteCyclicGroup.groupCohomologyIsoEven A h hg (m+1) he)
      · exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (ex2 A h c2))
          (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A h hg (m+1) ho)
  · rcases m with _ | _ | m
    · simpa using deg0
    · simpa using degm1
    · refine IsZero.of_iso ?_ ((TateCohomology.isoGroupHomology (-((m+2 : ℕ) : ℤ)) (m+1)
        (by push_cast; ring)).app A)
      rcases Nat.even_or_odd (m+1) with he | ho
      · exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (ex2 A h c2))
          (Rep.FiniteCyclicGroup.groupHomologyIsoEven A h hg (m+1) he)
      · exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 (ex1 A h c1))
          (Rep.FiniteCyclicGroup.groupHomologyIsoOdd A h hg (m+1) ho)

end TT

namespace WW

noncomputable instance instM : Module ℤ_[2] (ZMod 2) := Module.compHom (ZMod 2) (PadicInt.toZMod (p := 2))

lemma smulZ (r : ℤ_[2]) (z : ZMod 2) : r • z = PadicInt.toZMod r * z := rfl

abbrev V := ℤ_[2] × ℤ_[2] × ZMod 2

noncomputable def σL : V →ₗ[ℤ_[2]] V where
  toFun x := (2 * x.2.1 - x.1, x.2.1, PadicInt.toZMod x.1 + x.2.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    refine Prod.ext (by ring) (Prod.ext rfl (by ring))
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smulZ, map_mul, RingHom.id_apply,
      Prod.smul_mk]
    refine Prod.ext (by ring) (Prod.ext rfl (by ring))

lemma toZ2 : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
  rw [map_ofNat]; decide

lemma σσ (x : V) : σL (σL x) = x := by
  obtain ⟨a, b, c⟩ := x
  simp only [σL, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_mul, toZ2, zero_mul, zero_sub]
  refine Prod.ext (by ring) (Prod.ext rfl ?_)
  show -PadicInt.toZMod a + (PadicInt.toZMod a + c) = c
  ring

abbrev G := Multiplicative (ZMod 2)

def s : G := Multiplicative.ofAdd 1

lemma G_cases (g : G) : g = 1 ∨ g = s := by
  revert g; decide

noncomputable def ρ : Representation ℤ_[2] G V where
  toFun g := if g = 1 then LinearMap.id else σL
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases G_cases g with rfl | rfl <;> rcases G_cases h with rfl | rfl
    · simp [Module.End.mul_eq_comp]
    · simp [s, Module.End.mul_eq_comp]
    · simp [s, Module.End.mul_eq_comp]
    · have : s * s = 1 := by decide
      rw [this, if_pos rfl, if_neg (by decide), Module.End.mul_eq_comp]
      ext x <;> simp [σσ]

lemma ρs (x : V) : ρ s x = σL x := by
  simp [ρ, show s ≠ 1 by decide]

lemma ρ1 (x : V) : ρ 1 x = x := by simp


lemma toZ_zero (a : ℤ_[2]) (h : PadicInt.toZMod a = 0) : ∃ k, a = 2 * k := by
  have : a ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by rw [← hk]; push_cast; ring⟩

lemma liftZ (c : ZMod 2) : PadicInt.toZMod ((c.val : ℕ) : ℤ_[2]) = c := by
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma two_ne : (2 : ℤ_[2]) ≠ 0 := two_ne_zero

lemma σL_apply (a b : ℤ_[2]) (c : ZMod 2) :
    σL (a, b, c) = (2 * b - a, b, PadicInt.toZMod a + c) := rfl

lemma c1' (x : V) (hx : σL x = x) : ∃ y, y + σL y = x := by
  obtain ⟨a, b, c⟩ := x
  rw [σL_apply] at hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, -, h3⟩ := hx
  have ha : PadicInt.toZMod a = 0 := by
    have := congrArg (· - c) h3; simpa using this
  obtain ⟨k, rfl⟩ := toZ_zero a ha
  have hb : b = 2 * k := by
    have : (2 : ℤ_[2]) * (b - 2 * k) = 0 := by linear_combination h1
    have := (mul_eq_zero.1 this).resolve_left two_ne
    linear_combination this
  subst hb
  refine ⟨(((c.val : ℕ) : ℤ_[2]), k, 0), ?_⟩
  rw [σL_apply, liftZ]
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma c2' (x : V) (hx : x + σL x = 0) : ∃ y, σL y - y = x := by
  obtain ⟨a, b, c⟩ := x
  rw [σL_apply] at hx
  simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at hx
  obtain ⟨-, h2, h3⟩ := hx
  have hb : b = 0 := by
    have : (2 : ℤ_[2]) * b = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left two_ne
  subst hb
  have ha : PadicInt.toZMod a = 0 := by
    have h2c : c + c = 0 := by ring_nf; exact (by decide : ∀ z : ZMod 2, z * 2 = 0) c
    linear_combination h3 - h2c
  obtain ⟨k, rfl⟩ := toZ_zero a ha
  refine ⟨(((c.val : ℕ) : ℤ_[2]), k + ((c.val : ℕ) : ℤ_[2]), 0), ?_⟩
  rw [σL_apply, liftZ]
  simp only [Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩


open CategoryTheory

lemma ct (H : Subgroup G) (n : ℤ) : letI := Fintype.ofFinite H;
    Limits.IsZero (tateCohomology (Rep.of (ρ.comp H.subtype)) n) := by
  letI := Fintype.ofFinite H
  classical
  by_cases hs : s ∈ H
  · have hall : ∀ g : G, g ∈ H := fun g => by
      rcases G_cases g with rfl | rfl
      · exact H.one_mem
      · exact hs
    have hN : ∀ x : V, (Rep.of (ρ.comp H.subtype)).ρ.norm x = x + σL x := by
      intro x
      rw [Representation.norm, LinearMap.sum_apply]
      refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ (fun g => ρ g x)
        (fun _ => rfl)).trans ?_
      rw [Fintype.sum_eq_add 1 s (by decide) (fun g hg => absurd (G_cases g) (by tauto))]
      rw [ρ1, ρs]
    refine TT.tate_isZero _ ⟨s, hs⟩ ?_ ?_ ?_ n
    · intro x
      rw [Subgroup.mem_zpowers_iff]
      rcases G_cases x.1 with h | h
      · exact ⟨0, Subtype.ext (by simp [h])⟩
      · exact ⟨1, Subtype.ext (by simp [h])⟩
    · intro x hx
      have hx' : σL x = x := by rw [← ρs]; exact hx
      obtain ⟨y, hy⟩ := c1' x hx'
      exact ⟨y, by rw [hN]; exact hy⟩
    · intro x hx
      rw [hN] at hx
      obtain ⟨y, hy⟩ := c2' x hx
      exact ⟨y, by rw [← hy]; rfl⟩
  · have hall : ∀ g : H, g = 1 := fun g => by
      rcases G_cases g.1 with h | h
      · exact Subtype.ext h
      · exact absurd (h ▸ g.2) hs
    haveI : Unique H := ⟨⟨1⟩, hall⟩
    have hN : ∀ x : V, (Rep.of (ρ.comp H.subtype)).ρ.norm x = x := by
      intro x
      rw [Representation.norm, LinearMap.sum_apply, Fintype.sum_unique]
      show (ρ ((default : H) : G)) x = x
      rw [show (default : H) = 1 from hall _]
      simp
    refine TT.tate_isZero _ 1 ?_ ?_ ?_ n
    · intro x
      rw [hall x]
      exact Subgroup.one_mem _
    · intro x _
      exact ⟨x, hN x⟩
    · intro x hx
      rw [hN] at hx
      exact ⟨0, by simp [hx]⟩


noncomputable def T : Submodule ℤ_[2] V :=
  Submodule.torsion' ℤ_[2] V (Submonoid.powers ((2 : ℕ) : ℤ_[2]))

lemma mem_T {x : V} (h : x ∈ T) : x.1 = 0 ∧ x.2.1 = 0 := by
  obtain ⟨⟨a, ⟨n, rfl⟩⟩, ha⟩ := (Submodule.mem_torsion'_iff _ _).1 h
  have hne : ((2 : ℕ) : ℤ_[2]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast two_ne)
  simp only [Submonoid.mk_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero] at ha
  exact ⟨(mul_eq_zero.1 ha.1).resolve_left hne, (mul_eq_zero.1 ha.2.1).resolve_left hne⟩

noncomputable def w : V := (0, 0, 1)

lemma two_smul_w : (2 : ℤ_[2]) • w = 0 := by
  simp only [w, Prod.smul_mk, smul_zero, smulZ, toZ2, zero_mul, Prod.mk_zero_zero]

lemma w_mem_T : w ∈ T := by
  refine (Submodule.mem_torsion'_iff _ _).2 ⟨⟨((2 : ℕ) : ℤ_[2]), ⟨1, pow_one _⟩⟩, ?_⟩
  simpa using two_smul_w

lemma w_ne : w ≠ 0 := by
  intro h
  have := congrArg (fun x : V => x.2.2) h
  simp [w] at this

lemma not_compl (F : Subrepresentation ρ) (hF : IsCompl T F.toSubmodule) : False := by
  have h1 : ((1 : ℤ_[2]), (0 : ℤ_[2]), (0 : ZMod 2)) ∈ T ⊔ F.toSubmodule := by
    rw [hF.sup_eq_top]; trivial
  obtain ⟨t, ht, f, hf, htf⟩ := Submodule.mem_sup.1 h1
  obtain ⟨t1, t2⟩ := mem_T ht
  have hfF : ρ s f - f + (2 : ℤ_[2]) • f ∈ F.toSubmodule :=
    F.toSubmodule.add_mem (F.toSubmodule.sub_mem (F.apply_mem_toSubmodule s hf) hf)
      (F.toSubmodule.smul_mem _ hf)
  have hw : ρ s f - f + (2 : ℤ_[2]) • f = w := by
    have hf' : f = (1, 0, 0) - t := by rw [← htf]; abel
    obtain ⟨a, b, c⟩ := t
    simp only at t1 t2
    subst t1 t2
    rw [ρs, hf', Prod.mk_sub_mk, σL_apply]
    simp only [Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, smulZ, toZ2, Prod.mk_add_mk, w,
      Prod.mk.injEq]
    refine ⟨by ring, by ring, ?_⟩
    simp
  have hmem : w ∈ T ⊓ F.toSubmodule := Submodule.mem_inf.2 ⟨w_mem_T, hw ▸ hfF⟩
  rw [hF.inf_eq_bot, Submodule.mem_bot] at hmem
  exact w_ne hmem

lemma range_eq (v : V) : Set.range (fun g => ρ g v) = {v, σL v} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rcases G_cases g with rfl | rfl
    · left; exact ρ1 v
    · right; exact ρs v
  · rintro (rfl | rfl)
    · exact ⟨1, ρ1 x⟩
    · exact ⟨s, ρs v⟩

lemma not_cyclic (v : V) (hv : Submodule.span ℤ_[2] (Set.range fun g => ρ g v) = ⊤) : False := by
  rw [range_eq] at hv
  have hu : ((1 : ℤ_[2]), (0 : ℤ_[2]), (0 : ZMod 2)) ∈ Submodule.span ℤ_[2] {v, σL v} := by
    rw [hv]; trivial
  have hy : ((0 : ℤ_[2]), (1 : ℤ_[2]), (0 : ZMod 2)) ∈ Submodule.span ℤ_[2] {v, σL v} := by
    rw [hv]; trivial
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 hu
  obtain ⟨c', d', hcd'⟩ := Submodule.mem_span_pair.1 hy
  obtain ⟨a1, a2, a3⟩ := v
  rw [σL_apply] at hcd hcd'
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hcd hcd'
  have e1 := congrArg PadicInt.toZMod hcd.1
  have e2 := congrArg PadicInt.toZMod hcd.2.1
  have e3 := congrArg PadicInt.toZMod hcd'.1
  have e4 := congrArg PadicInt.toZMod hcd'.2.1
  simp only [map_add, map_mul, map_sub, toZ2, map_one, map_zero, zero_mul, zero_sub] at e1 e2 e3 e4
  clear hcd hcd' hu hy hv
  generalize PadicInt.toZMod c = C at *
  generalize PadicInt.toZMod d = D at *
  generalize PadicInt.toZMod c' = C' at *
  generalize PadicInt.toZMod d' = D' at *
  generalize PadicInt.toZMod a1 = A1 at *
  generalize PadicInt.toZMod a2 = A2 at *
  revert C D C' D' A1 A2
  decide


lemma both {B C : Submodule ℤ_[2] V} (h : B ⊓ C = ⊥) {x : V} (hb : x ∈ B) (hc : x ∈ C) :
    x = 0 := by
  have : x ∈ B ⊓ C := ⟨hb, hc⟩
  rw [h] at this
  exact this

lemma uniq {B C : Submodule ℤ_[2] V} (h : B ⊓ C = ⊥) {b c : V} (hb : b ∈ B) (hc : c ∈ C)
    (hbc : b + c = 0) : c = 0 := by
  have hcb : c = -b := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, hbc]
  exact both h (hcb ▸ B.neg_mem hb) hc

lemma sq_cases (a : ℤ_[2]) (ha : PadicInt.toZMod a = 0) (h : a - a * a = 0) : a = 0 := by
  have : a * (1 - a) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · exact h1
  · have : a = 1 := by linear_combination -h1
    rw [this, map_one] at ha
    exact absurd ha (by decide)

lemma hz (B : Submodule ℤ_[2] V) (hw : w ∈ B) (c : ZMod 2) :
    ((0 : ℤ_[2]), (0 : ℤ_[2]), c) ∈ B := by
  have : ((0 : ℤ_[2]), (0 : ℤ_[2]), c) = ((c.val : ℕ) : ℤ_[2]) • w := by
    simp only [w, Prod.smul_mk, smul_zero, smulZ, liftZ, mul_one]
  rw [this]
  exact B.smul_mem _ hw

lemma core (B C : Subrepresentation ρ) (hBC : IsCompl B.toSubmodule C.toSubmodule)
    (hw : w ∈ B.toSubmodule) : C.toSubmodule = ⊥ := by
  have hinf := hBC.inf_eq_bot
  have hsup := hBC.sup_eq_top
  have hσB : ∀ x ∈ B.toSubmodule, σL x ∈ B.toSubmodule := fun x hx =>
    ρs x ▸ B.apply_mem_toSubmodule s hx
  have hσC : ∀ x ∈ C.toSubmodule, σL x ∈ C.toSubmodule := fun x hx =>
    ρs x ▸ C.apply_mem_toSubmodule s hx
  have hu : ((1 : ℤ_[2]), (0 : ℤ_[2]), (0 : ZMod 2)) ∈ B.toSubmodule := by
    have h1 : ((1 : ℤ_[2]), (0 : ℤ_[2]), (0 : ZMod 2)) ∈ B.toSubmodule ⊔ C.toSubmodule := by
      rw [hsup]; trivial
    obtain ⟨β, hβ, γ, hγ, hβγ⟩ := Submodule.mem_sup.1 h1
    have key : σL γ + γ = 0 := by
      refine uniq hinf (b := σL β + β - w)
        (B.toSubmodule.sub_mem (B.toSubmodule.add_mem (hσB β hβ) hβ) hw)
        (C.toSubmodule.add_mem (hσC γ hγ) hγ) ?_
      have : σL β + β - w + (σL γ + γ) = σL (β + γ) + (β + γ) - w := by rw [map_add]; abel
      rw [this, hβγ, σL_apply]
      simp only [w, Prod.mk_add_mk, Prod.mk_sub_mk, map_one, Prod.mk_eq_zero]
      refine ⟨by ring, by ring, by ring⟩
    have hβ' : β = (1, 0, 0) - γ := by rw [← hβγ]; abel
    obtain ⟨a1, a2, a3⟩ := γ
    rw [σL_apply] at key
    simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at key
    have ha2 : a2 = 0 := by
      have : (2 : ℤ_[2]) * a2 = 0 := by linear_combination key.2.1
      exact (mul_eq_zero.1 this).resolve_left two_ne
    have ha1 : PadicInt.toZMod a1 = 0 := by
      have h2c : a3 + a3 = 0 := by ring_nf; exact (by decide : ∀ z : ZMod 2, z * 2 = 0) a3
      linear_combination key.2.2 - h2c
    subst ha2
    have hx : (a1, (0:ℤ_[2]), a3) - a1 • (a1, (0:ℤ_[2]), a3) =
        a1 • β + ((0:ℤ_[2]), (0:ℤ_[2]), a3) := by
      rw [hβ']
      simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, smulZ, ha1, zero_mul,
        Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    have h0 := both hinf (hx ▸ B.toSubmodule.add_mem (B.toSubmodule.smul_mem a1 hβ)
      (hz _ hw a3)) (C.toSubmodule.sub_mem hγ (C.toSubmodule.smul_mem a1 hγ))
    simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, smulZ, ha1, zero_mul, sub_zero,
      Prod.mk_eq_zero] at h0
    have e1 := sq_cases a1 ha1 h0.1
    rw [hβ', e1, h0.2.2] at hβ
    simpa only [Prod.mk_sub_mk, sub_zero] using hβ
  have hy : ((0 : ℤ_[2]), (1 : ℤ_[2]), (0 : ZMod 2)) ∈ B.toSubmodule := by
    have h1 : ((0 : ℤ_[2]), (1 : ℤ_[2]), (0 : ZMod 2)) ∈ B.toSubmodule ⊔ C.toSubmodule := by
      rw [hsup]; trivial
    obtain ⟨β, hβ, γ, hγ, hβγ⟩ := Submodule.mem_sup.1 h1
    have key : σL γ - γ = 0 := by
      refine uniq hinf (b := σL β - β - (2 : ℤ_[2]) • ((1 : ℤ_[2]), (0 : ℤ_[2]), (0 : ZMod 2)))
        (B.toSubmodule.sub_mem (B.toSubmodule.sub_mem (hσB β hβ) hβ)
          (B.toSubmodule.smul_mem _ hu))
        (C.toSubmodule.sub_mem (hσC γ hγ) hγ) ?_
      have : σL β - β - (2 : ℤ_[2]) • ((1 : ℤ_[2]), (0 : ℤ_[2]), (0 : ZMod 2)) + (σL γ - γ) =
          σL (β + γ) - (β + γ) - (2 : ℤ_[2]) • ((1 : ℤ_[2]), (0 : ℤ_[2]), (0 : ZMod 2)) := by
        rw [map_add]; abel
      rw [this, hβγ, σL_apply]
      simp only [Prod.smul_mk, smul_eq_mul, smulZ, Prod.mk_sub_mk, map_zero, Prod.mk_eq_zero]
      refine ⟨by ring, by ring, by ring⟩
    have hβ' : β = (0, 1, 0) - γ := by rw [← hβγ]; abel
    obtain ⟨b1, b2, b3⟩ := γ
    rw [σL_apply] at key
    simp only [Prod.mk_sub_mk, Prod.mk_eq_zero] at key
    have hb1 : PadicInt.toZMod b1 = 0 := by linear_combination key.2.2
    have hb2 : b2 = b1 := by
      have : (2 : ℤ_[2]) * (b2 - b1) = 0 := by linear_combination key.1
      have := (mul_eq_zero.1 this).resolve_left two_ne
      linear_combination this
    subst hb2
    have hx : (b2, b2, b3) - b2 • (b2, b2, b3) =
        b2 • ((1 : ℤ_[2]), (0 : ℤ_[2]), (0 : ZMod 2)) + b2 • β + ((0:ℤ_[2]), (0:ℤ_[2]), b3) := by
      rw [hβ']
      simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul, smulZ, hb1, zero_mul,
        Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    have h0 := both hinf (hx ▸ B.toSubmodule.add_mem (B.toSubmodule.add_mem
      (B.toSubmodule.smul_mem b2 hu) (B.toSubmodule.smul_mem b2 hβ)) (hz _ hw b3))
      (C.toSubmodule.sub_mem hγ (C.toSubmodule.smul_mem b2 hγ))
    simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, smulZ, hb1, zero_mul, sub_zero,
      Prod.mk_eq_zero] at h0
    have e1 := sq_cases b2 hb1 h0.1
    rw [hβ', e1, h0.2.2] at hβ
    simpa only [Prod.mk_sub_mk, sub_zero] using hβ
  have hall : ∀ x : V, x ∈ B.toSubmodule := by
    rintro ⟨a, b, c⟩
    have : ((a, b, c) : V) = a • ((1 : ℤ_[2]), (0 : ℤ_[2]), (0 : ZMod 2)) +
        b • ((0 : ℤ_[2]), (1 : ℤ_[2]), (0 : ZMod 2)) + ((0 : ℤ_[2]), (0 : ℤ_[2]), c) := by
      simp only [Prod.smul_mk, smul_eq_mul, smulZ, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
        zero_add]
    rw [this]
    exact B.toSubmodule.add_mem (B.toSubmodule.add_mem (B.toSubmodule.smul_mem a hu)
      (B.toSubmodule.smul_mem b hy)) (hz _ hw c)
  rw [eq_bot_iff]
  intro x hx
  exact (Submodule.mem_bot _).2 (both hinf (hall x) hx)

lemma indec (B C : Subrepresentation ρ) (hBC : IsCompl B.toSubmodule C.toSubmodule) :
    B.toSubmodule = ⊥ ∨ C.toSubmodule = ⊥ := by
  have hinf := hBC.inf_eq_bot
  have h1 : w ∈ B.toSubmodule ⊔ C.toSubmodule := by rw [hBC.sup_eq_top]; trivial
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.1 h1
  have h2c : (2 : ℤ_[2]) • c = 0 := uniq hinf (B.toSubmodule.smul_mem 2 hb)
    (C.toSubmodule.smul_mem 2 hc) (by rw [← smul_add, hbc, two_smul_w])
  have h2b : (2 : ℤ_[2]) • b = 0 := uniq (B := C.toSubmodule) (C := B.toSubmodule) (by rw [inf_comm]; exact hinf) (C.toSubmodule.smul_mem 2 hc)
    (B.toSubmodule.smul_mem 2 hb) (by rw [← smul_add, add_comm, hbc, two_smul_w])
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_eq_zero] at h2b h2c
  have z1 := (mul_eq_zero.1 h2b.1).resolve_left two_ne
  have z2 := (mul_eq_zero.1 h2b.2.1).resolve_left two_ne
  have z3 := (mul_eq_zero.1 h2c.1).resolve_left two_ne
  have z4 := (mul_eq_zero.1 h2c.2.1).resolve_left two_ne
  subst z1 z2 z3 z4
  have h3 : b3 + c3 = 1 := by
    have := congrArg (fun x : V => x.2.2) hbc
    simpa [w] using this
  rcases (by decide : ∀ x y : ZMod 2, x + y = 1 → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)) b3 c3 h3
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; exact core B C hBC hb
  · left; exact core C B hBC.symm hc

end WW

end OMA.MO477539

theorem OMA.solution : type_of% @OMA.S_mo_477539.main := by
  have pg : IsPGroup 2 OMA.MO477539.WW.G := by
    refine IsPGroup.of_card (n := 1) ?_
    simp [Nat.card_eq_fintype_card]
  refine ⟨⟨2, inferInstance, OMA.MO477539.WW.G, inferInstance, inferInstance, pg,
    OMA.MO477539.WW.V, inferInstance, inferInstance, OMA.MO477539.WW.ρ, ?_, ?_, ?_⟩, ?_⟩
  · infer_instance
  · exact OMA.MO477539.WW.ct
  · rintro ⟨F, hF⟩
    exact OMA.MO477539.WW.not_compl F hF
  · intro hall
    obtain ⟨v, hv⟩ := hall 2 inferInstance OMA.MO477539.WW.G inferInstance inferInstance pg
      OMA.MO477539.WW.V inferInstance inferInstance OMA.MO477539.WW.ρ inferInstance
      OMA.MO477539.WW.ct ⟨inferInstance, OMA.MO477539.WW.indec⟩
    exact OMA.MO477539.WW.not_cyclic v hv
