import OMAStatements.S_mo_426154
import Mathlib

namespace Mo426154Disproof

open OMA.S_mo_426154 Filter Topology
open scoped BigOperators

noncomputable section

/-! ### Section 1: Basic projective, Zariski, and polynomial lemmas -/

lemma isHomogeneous_eval_smul {σ : Type*} {d : ℕ} {F : MvPolynomial σ ℂ}
    (hF : F.IsHomogeneous d) (c : ℂ) (v : σ → ℂ) :
    MvPolynomial.eval (c • v) F = c ^ d * MvPolynomial.eval v F := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_deg : (∑ i ∈ s.support, s i) = d := by
    have h : (Finsupp.weight 1) s = d := hF (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum] at h
    simpa using h
  have hprod : (∏ i ∈ s.support, (c * v i) ^ s i) =
      c ^ (∑ i ∈ s.support, s i) * ∏ i ∈ s.support, v i ^ s i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod, hs_deg]
  ring

lemma isHomogeneous_fin_sum {n d : ℕ} {F : MvPolynomial (Fin n) ℂ}
    (hF : F.IsHomogeneous d) {s : Fin n →₀ ℕ} (hs : s ∈ F.support) :
    (∑ i : Fin n, s i) = d := by
  have h : (Finsupp.weight 1) s = d := hF (MvPolynomial.mem_support_iff.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
  simpa using h

lemma isHomogeneous_eval₂Hom {σ τ : Type*} {df e : ℕ}
    {F : σ → MvPolynomial τ ℂ} (hF : ∀ j, (F j).IsHomogeneous df)
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous e) :
    (MvPolynomial.eval₂Hom MvPolynomial.C F P).IsHomogeneous (df * e) := by
  classical
  rw [P.as_sum, map_sum]
  rw [← MvPolynomial.mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have hs_deg : (∑ j ∈ s.support, s j) = e := by
    have h : (Finsupp.weight 1) s = e := hP (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum] at h
    simpa using h
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
  have hprod : (∏ j ∈ s.support, (F j) ^ s j).IsHomogeneous (∑ j ∈ s.support, df * s j) := by
    have : ∀ (t : Finset σ), (∏ j ∈ t, (F j) ^ s j).IsHomogeneous (∑ j ∈ t, df * s j) := by
      intro t; induction t using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one τ ℂ
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.sum_insert hat]
        exact ((hF a).pow (s a)).mul ih
    exact this s.support
  have hsum : (∑ j ∈ s.support, df * s j) = df * e := by
    rw [← Finset.mul_sum, hs_deg]
  rw [hsum] at hprod
  have hsm : (MvPolynomial.C (P.coeff s) * ∏ j ∈ s.support, (F j) ^ s j).IsHomogeneous
      (0 + df * e) := (MvPolynomial.isHomogeneous_C τ (P.coeff s)).mul ?_
  · simpa [MvPolynomial.eval₂Hom_X'] using hsm
  · exact hprod

lemma homogVanishes_iff {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) ℂ}
    (hF : F.IsHomogeneous d) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    homogVanishes F (Projectivization.mk ℂ v hv) ↔ MvPolynomial.eval v F = 0 := by
  refine ⟨fun h => h v hv rfl, fun h0 w hw hmk => ?_⟩
  rw [Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨c, rfl⟩ := hmk
  rw [Units.smul_def, isHomogeneous_eval_smul hF, h0, mul_zero]

lemma isZariskiClosed_univ (n : ℕ) : IsZariskiClosed (Set.univ : Set (ProjSpace n)) :=
  ⟨∅, fun _ h => h.elim, by ext x; simp⟩

lemma isZariskiClosed_single {n d : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (hF : F.IsHomogeneous d) :
    IsZariskiClosed {x : ProjSpace n | homogVanishes F x} :=
  ⟨{F}, fun G hG => by rw [Set.mem_singleton_iff.mp hG]; exact ⟨d, hF⟩, by ext x; simp⟩

lemma isZariskiClosed_empty (n : ℕ) : IsZariskiClosed (∅ : Set (ProjSpace n)) := by
  refine ⟨{1}, fun G hG => ?_, ?_⟩
  · rw [Set.mem_singleton_iff.mp hG]; exact ⟨0, MvPolynomial.isHomogeneous_one (Fin (n + 1)) ℂ⟩
  · ext x; simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff,
      forall_eq, false_iff]
    induction x using Projectivization.ind with | h v hv =>
    intro h; exact one_ne_zero (α := ℂ) (by simpa using h v hv rfl)

lemma isZariskiOpenIn_self {n : ℕ} (Z : Set (ProjSpace n)) : IsZariskiOpenIn Z Z :=
  ⟨Set.Subset.rfl, ∅, isZariskiClosed_empty n, by simp⟩

lemma isZariskiOpenIn_inter {n : ℕ} {Z U₁ U₂ : Set (ProjSpace n)}
    (h₁ : IsZariskiOpenIn Z U₁) (h₂ : IsZariskiOpenIn Z U₂) :
    IsZariskiOpenIn Z (U₁ ∩ U₂) := by
  obtain ⟨_, C₁, ⟨S₁, hS₁, rfl⟩, rfl⟩ := h₁
  obtain ⟨_, C₂, ⟨S₂, hS₂, rfl⟩, rfl⟩ := h₂
  refine ⟨fun _ hx => hx.1.1, {x | ∀ F ∈ S₁, homogVanishes F x} ∪
    {x | ∀ F ∈ S₂, homogVanishes F x}, ?_, by ext x; simp; tauto⟩
  refine ⟨{P | ∃ F₁ ∈ S₁, ∃ F₂ ∈ S₂, P = F₁ * F₂}, ?_, ?_⟩
  · rintro _ ⟨F₁, hF₁, F₂, hF₂, rfl⟩
    obtain ⟨d₁, hd₁⟩ := hS₁ F₁ hF₁
    obtain ⟨d₂, hd₂⟩ := hS₂ F₂ hF₂
    exact ⟨d₁ + d₂, hd₁.mul hd₂⟩
  · ext x
    induction x using Projectivization.ind with | h v hv =>
    simp only [Set.mem_union]
    constructor
    · rintro (h1 | h2) _ ⟨F₁, hF₁, F₂, hF₂, rfl⟩ w hw hmk
      · rw [map_mul, h1 F₁ hF₁ w hw hmk, zero_mul]
      · rw [map_mul, h2 F₂ hF₂ w hw hmk, mul_zero]
    · intro h
      by_contra hnot
      rw [not_or] at hnot
      obtain ⟨hnot1, hnot2⟩ := hnot
      change ¬ ∀ F ∈ S₁, homogVanishes F _ at hnot1
      change ¬ ∀ F ∈ S₂, homogVanishes F _ at hnot2
      push Not at hnot1 hnot2
      obtain ⟨F₁, hF₁, hn₁⟩ := hnot1
      obtain ⟨F₂, hF₂, hn₂⟩ := hnot2
      obtain ⟨d₁, hd₁⟩ := hS₁ F₁ hF₁
      obtain ⟨d₂, hd₂⟩ := hS₂ F₂ hF₂
      rw [homogVanishes_iff hd₁ hv] at hn₁
      rw [homogVanishes_iff hd₂ hv] at hn₂
      have hmul := h (F₁ * F₂) ⟨F₁, hF₁, F₂, hF₂, rfl⟩ v hv rfl
      rw [map_mul] at hmul
      exact mul_ne_zero hn₁ hn₂ hmul

lemma mvPoly_fin_eq_zero_of_eval_ne_zero : ∀ {n : ℕ} (F : MvPolynomial (Fin n) ℂ),
    (∀ v : Fin n → ℂ, (∀ i, v i ≠ 0) → MvPolynomial.eval v F = 0) → F = 0
  | 0, F, h => by
    rw [MvPolynomial.eq_C_of_isEmpty F]
    have h0 := h Fin.elim0 (fun i => Fin.elim0 i)
    rw [MvPolynomial.eq_C_of_isEmpty F, MvPolynomial.eval_C] at h0
    simp [h0]
  | n + 1, F, h => by
    apply (MvPolynomial.finSuccEquiv ℂ n).injective
    rw [map_zero]
    apply Polynomial.ext; intro d
    rw [Polynomial.coeff_zero]
    apply mvPoly_fin_eq_zero_of_eval_ne_zero
    intro u hu
    let P : Polynomial ℂ := Polynomial.map (MvPolynomial.eval u) (MvPolynomial.finSuccEquiv ℂ n F)
    have hP0 : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : ({z : ℂ | z ≠ 0}).Infinite := by
        convert Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ)); ext z; simp
      refine hinf.mono fun z hz => ?_
      change Polynomial.eval z P = 0
      have hev := MvPolynomial.eval_eq_eval_mv_eval' u z F
      have hcons : ∀ i : Fin (n + 1), (Fin.cons z u : Fin (n + 1) → ℂ) i ≠ 0 := by
        intro i; refine Fin.cases ?_ ?_ i
        · simpa using hz
        · intro j; simpa using hu j
      exact hev.symm.trans (h (Fin.cons z u) hcons)
    have hc := congr_arg (fun q : Polynomial ℂ => q.coeff d) hP0
    simpa [P, Polynomial.coeff_map] using hc

lemma mvPoly_eq_zero_of_eval_ne_zero {σ : Type} [Fintype σ] (F : MvPolynomial σ ℂ)
    (h : ∀ v : σ → ℂ, (∀ i, v i ≠ 0) → MvPolynomial.eval v F = 0) : F = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have h0 : MvPolynomial.rename e F = 0 := by
    apply mvPoly_fin_eq_zero_of_eval_ne_zero
    intro v hv
    rw [MvPolynomial.eval_rename]
    exact h (v ∘ e) (fun i => hv (e i))
  have hinj := MvPolynomial.rename_injective (R := ℂ) e e.injective
  apply hinj
  simpa using h0

lemma mvPoly_eq_zero_of_eval_all {σ : Type} [Fintype σ] (F : MvPolynomial σ ℂ)
    (h : ∀ v : σ → ℂ, MvPolynomial.eval v F = 0) : F = 0 :=
  mvPoly_eq_zero_of_eval_ne_zero F fun v _ => h v

lemma isZariskiIrreducible_univ (n : ℕ) :
    IsZariskiIrreducible (Set.univ : Set (ProjSpace n)) := by
  refine ⟨⟨Projectivization.mk ℂ (fun _ => 1) (fun h => one_ne_zero (congr_fun h 0)), trivial⟩, ?_⟩
  rintro C₁ C₂ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩ hcov
  by_contra hnot; rw [not_or] at hnot; rcases hnot with ⟨hnot1, hnot2⟩
  rw [Set.not_subset] at hnot1 hnot2
  obtain ⟨x₁, _, hx₁⟩ := hnot1
  obtain ⟨x₂, _, hx₂⟩ := hnot2
  change ¬ ∀ F ∈ S₁, homogVanishes F x₁ at hx₁
  change ¬ ∀ F ∈ S₂, homogVanishes F x₂ at hx₂
  push Not at hx₁ hx₂
  obtain ⟨F₁, hF₁, hn₁⟩ := hx₁
  obtain ⟨F₂, hF₂, hn₂⟩ := hx₂
  have hprod : F₁ * F₂ = 0 := by
    apply mvPoly_eq_zero_of_eval_ne_zero
    intro v hv
    have hv0 : v ≠ 0 := fun h => hv 0 (congr_fun h 0)
    rcases hcov (Set.mem_univ (Projectivization.mk ℂ v hv0)) with h1 | h2
    · rw [map_mul, h1 F₁ hF₁ v hv0 rfl, zero_mul]
    · rw [map_mul, h2 F₂ hF₂ v hv0 rfl, mul_zero]
  rcases mul_eq_zero.mp hprod with rfl | rfl
  · exact hn₁ fun _ _ _ => map_zero _
  · exact hn₂ fun _ _ _ => map_zero _

lemma isProjectiveVariety_univ (n : ℕ) :
    IsProjectiveVariety (Set.univ : Set (ProjSpace n)) :=
  ⟨isZariskiClosed_univ n, isZariskiIrreducible_univ n⟩

/-- Composition of regular morphisms of quasi-projective complex varieties is regular. -/
lemma isRegularMap_comp {m n r : ℕ} {X : Set (ProjSpace m)} {Y : Set (ProjSpace n)}
    {Z : Set (ProjSpace r)} {f : X → Y} {g : Y → Z}
    (hf : IsRegularMap X Y f) (hg : IsRegularMap Y Z g) :
    IsRegularMap X Z (g ∘ f) := by
  intro x
  obtain ⟨Uf, df, F, hUf_open, hxUf, hF_hom, hF_rep⟩ := hf x
  obtain ⟨Ug, dg, G, hUg_open, hfxUg, hG_hom, hG_rep⟩ := hg (f x)
  obtain ⟨_, Cg, ⟨Sg, hSg, rfl⟩, hUg_eq⟩ := hUg_open
  let sub : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin (m + 1)) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C F
  have hsub_hom : ∀ {e : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ},
      P.IsHomogeneous e → (sub P).IsHomogeneous (df * e) := by
    intro e P hP
    exact isHomogeneous_eval₂Hom hF_hom hP
  have hsub_eval : ∀ (v : Fin (m + 1) → ℂ) (P : MvPolynomial (Fin (n + 1)) ℂ),
      MvPolynomial.eval v (sub P) = MvPolynomial.eval (fun j => MvPolynomial.eval v (F j)) P := by
    intro v P
    induction P using MvPolynomial.induction_on with
    | C c => simp [sub]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp]; simp [sub]
  let Cpull : Set (ProjSpace m) := {u | ∀ P ∈ Sg, homogVanishes (sub P) u}
  have hCpull : IsZariskiClosed Cpull := by
    refine ⟨(fun P => sub P) '' Sg, ?_, ?_⟩
    · rintro _ ⟨P, hP, rfl⟩
      obtain ⟨e, he⟩ := hSg P hP
      exact ⟨df * e, hsub_hom he⟩
    · ext u; simp [Cpull]
  have hopen2 : IsZariskiOpenIn X (X \ Cpull) := ⟨Set.sdiff_subset, Cpull, hCpull, rfl⟩
  refine ⟨Uf ∩ (X \ Cpull), df * dg, fun l => sub (G l),
    isZariskiOpenIn_inter hUf_open hopen2, ?_, fun l => hsub_hom (hG_hom l), ?_⟩
  · refine ⟨hxUf, x.2, ?_⟩
    have hnotCg : (f x).1 ∉ {y | ∀ P ∈ Sg, homogVanishes P y} := by
      rw [hUg_eq] at hfxUg; exact hfxUg.2
    intro hmem; apply hnotCg; intro P hP
    obtain ⟨e, he⟩ := hSg P hP
    let v := x.1.rep; have hv : v ≠ 0 := x.1.rep_nonzero; have hmk : Projectivization.mk ℂ v hv = x.1 := x.1.mk_rep
    obtain ⟨hw, hfw⟩ := hF_rep x hxUf v hv hmk
    rw [← hfw, homogVanishes_iff he hw, ← hsub_eval]
    exact hmem P hP v hv hmk
  · intro u ⟨huUf, _, hunot⟩ v hv hmk
    obtain ⟨hw, hfw⟩ := hF_rep u huUf v hv hmk
    have hfuUg : (f u).1 ∈ Ug := by
      rw [hUg_eq]; refine ⟨(f u).2, fun hmem => hunot fun P hP => ?_⟩
      obtain ⟨e, he⟩ := hSg P hP
      rw [← hmk, homogVanishes_iff (hsub_hom he) hv, hsub_eval]
      exact hmem P hP _ hw hfw
    obtain ⟨hz, hgz⟩ := hG_rep (f u) hfuUg _ hw hfw
    have heq : (fun l => MvPolynomial.eval v (sub (G l))) =
        (fun l => MvPolynomial.eval (fun j => MvPolynomial.eval v (F j)) (G l)) :=
      funext fun l => hsub_eval v (G l)
    rw [heq]; exact ⟨hz, hgz⟩

def postcompMor {m n r : ℕ} {X : Set (ProjSpace m)} {Y : Set (ProjSpace n)}
    {YG : Set (ProjSpace r)} (π : Mor Y YG) : Mor X Y → Mor X YG :=
  fun f => ⟨π.1 ∘ f.1, isRegularMap_comp f.2 π.2⟩

lemma isPostcompMap_postcompMor {m n r : ℕ} {X : Set (ProjSpace m)} {Y : Set (ProjSpace n)}
    {YG : Set (ProjSpace r)} (π : Mor Y YG) :
    IsPostcompMap (X := X) π (postcompMor (X := X) π) :=
  fun _ _ => rfl

/-! ### Section 2: `X = 𝔸^1_ℂ ⊆ ℙ^1_ℂ = Xbar` is smooth, affine, with closure `ℙ^1_ℂ` -/

abbrev Xbar1 : Set (ProjSpace 1) := Set.univ
abbrev A1 : Set (ProjSpace 1) := stdAffineSpace 1

lemma a1Vec_ne_zero (t : ℂ) : (![1, t] : Fin 2 → ℂ) ≠ 0 :=
  fun h => one_ne_zero (congr_fun h 0)

def a1Pt (t : ℂ) : A1 :=
  ⟨Projectivization.mk ℂ ![1, t] (a1Vec_ne_zero t), fun h =>
    one_ne_zero (α := ℂ) (by simpa using h ![1, t] (a1Vec_ne_zero t) rfl)⟩

lemma a1_surj (x : A1) : ∃! t : ℂ, a1Pt t = x := by
  let v := x.1.rep; have hv : v ≠ 0 := x.1.rep_nonzero; have hmk : Projectivization.mk ℂ v hv = x.1 := x.1.mk_rep
  have hv0 : v 0 ≠ 0 := fun h0 => x.2 (by
    rw [← hmk, homogVanishes_iff (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)) hv]
    simpa using h0)
  refine ⟨(v 0)⁻¹ * v 1, ?_, fun t ht => ?_⟩
  · apply Subtype.ext
    dsimp [a1Pt]; rw [← hmk, Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 (v 0) hv0)⁻¹, ?_⟩
    ext i; fin_cases i
    · simp [Units.smul_def, inv_mul_cancel₀ hv0]
    · simp [Units.smul_def]
  · have h1 : Projectivization.mk ℂ ![1, t] (a1Vec_ne_zero t) = Projectivization.mk ℂ v hv :=
      (congr_arg Subtype.val ht).trans hmk.symm
    rw [Projectivization.mk_eq_mk_iff] at h1
    obtain ⟨c, hc⟩ := h1
    have hc0 : (c : ℂ) * v 0 = 1 := by simpa [Units.smul_def] using congr_fun hc 0
    have hc1 : (c : ℂ) * v 1 = t := by simpa [Units.smul_def] using congr_fun hc 1
    have hcv : (v 0)⁻¹ = (c : ℂ) := inv_eq_of_mul_eq_one_left hc0
    rw [← hc1, hcv]

lemma isZariskiOpenIn_A1 : IsZariskiOpenIn Xbar1 A1 := by
  refine ⟨Set.subset_univ _, {x | homogVanishes (MvPolynomial.X 0) x},
    isZariskiClosed_single _ (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)), ?_⟩
  ext x; simp [A1, stdAffineSpace, Xbar1]

lemma zariskiClosure_A1 : zariskiClosure A1 = Xbar1 := by
  refine Set.eq_univ_of_forall fun x => Set.mem_sInter.mpr ?_
  rintro Z ⟨⟨S, hS, rfl⟩, hsub⟩ F hF
  obtain ⟨d, hd⟩ := hS F hF
  have hF0 : F = 0 := by
    apply mvPoly_eq_zero_of_eval_ne_zero
    intro v hv
    have hv' : v = v 0 • ![1, (v 0)⁻¹ * v 1] := by
      ext i; fin_cases i
      · simp
      · simp [mul_inv_cancel_left₀ (hv 0)]
    rw [hv', isHomogeneous_eval_smul hd]
    have h0 := hsub (a1Pt ((v 0)⁻¹ * v 1)).2 F hF _ (a1Vec_ne_zero _) rfl
    rw [h0, mul_zero]
  subst hF0; intro _ _ _; exact map_zero _

lemma isProjectiveClosure_A1 : IsProjectiveClosure Xbar1 A1 :=
  ⟨isProjectiveVariety_univ 1, isZariskiOpenIn_A1, zariskiClosure_A1⟩

lemma isQuasiProjective_A1 : IsQuasiProjectiveVariety A1 := by
  refine ⟨⟨Xbar1, isZariskiClosed_univ 1, isZariskiOpenIn_A1⟩, ⟨a1Pt 0, (a1Pt 0).2⟩, ?_⟩
  intro C₁ C₂ hC₁ hC₂ hsub
  have hcl : ∀ C : Set (ProjSpace 1), IsZariskiClosed C → A1 ⊆ C → Xbar1 ⊆ C := by
    intro C hC hAC x _
    have hx : x ∈ zariskiClosure A1 := by rw [zariskiClosure_A1]; trivial
    exact Set.mem_sInter.mp hx C ⟨hC, hAC⟩
  have huniv : Xbar1 ⊆ C₁ ∪ C₂ := by
    obtain ⟨_, _, hclosedU⟩ : ∃ S, True ∧ IsZariskiClosed (C₁ ∪ C₂) := by
      obtain ⟨S₁, hS₁, rfl⟩ := hC₁
      obtain ⟨S₂, hS₂, rfl⟩ := hC₂
      refine ⟨(∅ : Set (MvPolynomial (Fin 2) ℂ)), by simp, ?_⟩
      have ho := isZariskiOpenIn_inter
        (Z := Set.univ) (U₁ := Set.univ \ {x | ∀ F ∈ S₁, homogVanishes F x})
        (U₂ := Set.univ \ {x | ∀ F ∈ S₂, homogVanishes F x})
        ⟨Set.subset_univ _, _, ⟨S₁, hS₁, rfl⟩, rfl⟩
        ⟨Set.subset_univ _, _, ⟨S₂, hS₂, rfl⟩, rfl⟩
      obtain ⟨_, C, hC, heq⟩ := ho
      have hCe : C = {x | ∀ F ∈ S₁, homogVanishes F x} ∪ {x | ∀ F ∈ S₂, homogVanishes F x} := by
        ext x; have hx := Set.ext_iff.mp heq x
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union] at hx ⊢
        exact ⟨fun h => Classical.byContradiction fun hn => by rw [not_or] at hn; exact (hx.mp hn) h,
          fun h => Classical.byContradiction fun hc => by rcases h with h1 | h2; exacts [(hx.mpr hc).1 h1, (hx.mpr hc).2 h2]⟩
      exact hCe ▸ hC
    exact hcl (C₁ ∪ C₂) hclosedU hsub
  rcases (isZariskiIrreducible_univ 1).2 C₁ C₂ hC₁ hC₂ huniv with h1 | h2
  · exact Or.inl ((Set.subset_univ A1).trans h1)
  · exact Or.inr ((Set.subset_univ A1).trans h2)

/-- Dimension of `ℂ[X_0, X_1]_d` is `d + 1`. -/
lemma finrank_binary_homog (d : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ d) = d + 1 := by
  let eFun : Fin (d + 1) → (Fin 2 →₀ ℕ) := fun i =>
    Finsupp.single 0 (d - i.1) + Finsupp.single 1 i.1
  have he_deg : ∀ i : Fin (d + 1),
      (MvPolynomial.monomial (eFun i) (1 : ℂ)) ∈
        MvPolynomial.homogeneousSubmodule (Fin 2) ℂ d := by
    intro i
    rw [MvPolynomial.mem_homogeneousSubmodule]
    intro s hs
    have hse : s = eFun i := by
      by_contra hne; exact hs (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
    have h0 : eFun i 0 = d - i.1 := by simp [eFun]
    have h1 : eFun i 1 = i.1 := by simp [eFun]
    rw [hse, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
    simp only [Pi.one_apply, smul_eq_mul, mul_one, h0, h1]
    omega
  let bVec : Fin (d + 1) → MvPolynomial.homogeneousSubmodule (Fin 2) ℂ d :=
    fun i => ⟨MvPolynomial.monomial (eFun i) 1, he_deg i⟩
  have he_inj : Function.Injective eFun := by
    intro i j hij
    have h1 : (eFun i) 1 = (eFun j) 1 := congr_arg (fun f => f 1) hij
    simp [eFun] at h1
    exact Fin.ext h1
  have hli : LinearIndependent ℂ bVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : MvPolynomial.coeff (eFun i)
        (∑ j : Fin (d + 1), c j • (bVec j).1) = 0 := by
      have hval : (∑ j : Fin (d + 1), c j • (bVec j).1) = 0 :=
        by simpa using congr_arg Subtype.val hc
      rw [hval, MvPolynomial.coeff_zero]
    simp only [bVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_monomial] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro j _ hji; rw [if_neg (fun h => hji (he_inj h)), mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range bVec) := by
    rintro ⟨F, hF⟩ _
    rw [MvPolynomial.mem_homogeneousSubmodule] at hF
    have hF_eq : F = ∑ s ∈ F.support, F.coeff s • MvPolynomial.monomial s (1 : ℂ) := by
      conv_lhs => rw [F.as_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hmem : ∀ s ∈ F.support, ∃ i : Fin (d + 1), eFun i = s := by
      intro s hs
      have hdeg : s 0 + s 1 = d := by
        have := hF (MvPolynomial.mem_support_iff.mp hs)
        have h0 := isHomogeneous_fin_sum hF hs
        rwa [Fin.sum_univ_two] at h0
      refine ⟨⟨s 1, by omega⟩, ?_⟩
      ext j; fin_cases j <;> (simp [eFun]; try omega)
    have hsub2 : (⟨F, hF⟩ : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ d) =
        ∑ s ∈ F.support.attach, F.coeff s.1 • bVec (hmem s.1 s.2).choose := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, bVec]
      calc F = ∑ s ∈ F.support, F.coeff s • MvPolynomial.monomial s (1 : ℂ) := hF_eq
        _ = ∑ s ∈ F.support.attach, F.coeff s.1 • MvPolynomial.monomial s.1 (1 : ℂ) :=
            (Finset.sum_attach F.support (fun s => F.coeff s • MvPolynomial.monomial s (1 : ℂ))).symm
        _ = ∑ s ∈ F.support.attach, F.coeff s.1 • MvPolynomial.monomial (eFun (hmem s.1 s.2).choose) 1 :=
            Finset.sum_congr rfl fun s _ => by rw [(hmem s.1 s.2).choose_spec]
    rw [hsub2]
    exact Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let bas : Module.Basis (Fin (d + 1)) ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ d) :=
    Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bas, Fintype.card_fin]

lemma hilbertFunc_P1 (k : ℕ) : hilbertFunc 1 Xbar1 k = k + 1 := by
  have hbot : homogVanishingSubmodule 1 Xbar1 k = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨F, hF⟩ hmem
    suffices F = 0 by exact Subtype.ext this
    apply mvPoly_eq_zero_of_eval_ne_zero
    intro v hv
    have hv0 : v ≠ 0 := fun h => hv 0 (congr_fun h 0)
    exact hmem _ trivial v hv0 rfl
  dsimp [hilbertFunc]
  rw [hbot, LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot _ rfl), finrank_binary_homog]

lemma isSmoothOfDim_A1 : IsSmoothOfDim A1 1 := by
  refine ⟨isQuasiProjective_A1, le_rfl, ?_, ?_⟩
  · refine ⟨Polynomial.X + 1, ?_, ?_, Filter.Eventually.of_forall fun k => ?_⟩
    · intro h
      have := congr_arg (Polynomial.eval (0 : ℚ)) h
      norm_num at this
    · compute_degree!
    · rw [zariskiClosure_A1, hilbertFunc_P1]
      simp [Nat.cast_add]
  · intro x hx
    obtain ⟨t, ht, _⟩ := a1_surj ⟨x, hx⟩
    have hvec : affineChartVec (0 : Fin 2) (fun _ : Fin 1 => t) = ![1, t] := by
      ext j; fin_cases j <;> rfl
    refine ⟨0, fun _ => t, hvec.symm ▸ a1Vec_ne_zero t, ?_,
      A1, 0, Fin.elim0, isZariskiOpenIn_A1, hx, ?_, ?_⟩
    · simpa [hvec, a1Pt] using congr_arg Subtype.val ht
    · intro u _ hW; simp [hW]
    · have hz : jacobianAt (Fin.elim0 : Fin 0 → MvPolynomial (Fin 1) ℂ) (fun _ => t) = 0 := by
        ext a; exact Fin.elim0 a
      rw [hz, Matrix.rank_zero]

lemma isRegularMap_id {m : ℕ} (X : Set (ProjSpace m)) : IsRegularMap X X id := by
  intro x
  refine ⟨X, 1, MvPolynomial.X, isZariskiOpenIn_self X, x.2,
    fun j => MvPolynomial.isHomogeneous_X ℂ j, fun u _ v hv hmk => ?_⟩
  have hev : (fun j => MvPolynomial.eval v (MvPolynomial.X j)) = v := funext fun j => by simp
  rw [hev]; exact ⟨hv, hmk⟩

lemma isAffineVariety_A1 : IsAffineVariety A1 := by
  refine ⟨1, Set.univ, isZariskiClosed_univ 1,
    ⟨fun x => ⟨x.1, trivial, x.2⟩, fun x => ?_⟩,
    ⟨fun z => ⟨z.1, z.2.2⟩, fun z => ?_⟩,
    fun x => rfl, fun z => rfl⟩
  · refine ⟨A1, 1, MvPolynomial.X, isZariskiOpenIn_self A1, x.2,
      fun j => MvPolynomial.isHomogeneous_X ℂ j, fun u _ v hv hmk => ?_⟩
    have hev : (fun j => MvPolynomial.eval v (MvPolynomial.X j)) = v := funext fun j => by simp
    rw [hev]; exact ⟨hv, hmk⟩
  · refine ⟨Set.univ ∩ A1, 1, MvPolynomial.X, isZariskiOpenIn_self _, z.2,
      fun j => MvPolynomial.isHomogeneous_X ℂ j, fun u _ v hv hmk => ?_⟩
    have hev : (fun j => MvPolynomial.eval v (MvPolynomial.X j)) = v := funext fun j => by simp
    rw [hev]; exact ⟨hv, hmk⟩

/-! ### Section 3: `Y = ℙ^1 × ℙ^1 ⊆ ℙ^3`, `G = S_2`, and quotient `π : Y → ℙ^2` -/

def quadPoly : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

lemma quadPoly_homog : quadPoly.IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sub ?_ ?_
  · exact (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 4)).mul (MvPolynomial.isHomogeneous_X ℂ 3)
  · exact (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 4)).mul (MvPolynomial.isHomogeneous_X ℂ 2)

def YQuad : Set (ProjSpace 3) := {y | homogVanishes quadPoly y}

lemma mem_YQuad_iff {w : Fin 4 → ℂ} (hw : w ≠ 0) :
    Projectivization.mk ℂ w hw ∈ YQuad ↔ w 0 * w 3 = w 1 * w 2 := by
  dsimp [YQuad]
  rw [homogVanishes_iff quadPoly_homog hw]
  simp [quadPoly, sub_eq_zero]

lemma segre11_surj {w : Fin 4 → ℂ} (hw : w ≠ 0) (hq : w 0 * w 3 = w 1 * w 2) :
    ∃ (a b : Fin 2 → ℂ), a ≠ 0 ∧ b ≠ 0 ∧
      w = ![a 0 * b 0, a 0 * b 1, a 1 * b 0, a 1 * b 1] := by
  by_cases h0 : w 0 ≠ 0
  · refine ⟨![1, w 2 * (w 0)⁻¹], ![w 0, w 1], fun h => one_ne_zero (congr_fun h 0),
      fun h => h0 (congr_fun h 0), ?_⟩
    ext i; fin_cases i <;> simp
    · simp [inv_mul_cancel_right₀ h0]
    · apply mul_left_cancel₀ h0
      calc w 0 * w 3 = w 1 * w 2 := hq
        _ = w 0 * (w 2 * (w 0)⁻¹ * w 1) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (w 0) (w 2), mul_inv_cancel_right₀ h0, mul_comm]
  · push Not at h0
    have h12 : w 1 * w 2 = 0 := by rw [← hq, h0, zero_mul]
    rcases mul_eq_zero.mp h12 with h1 | h2
    · refine ⟨![0, 1], ![w 2, w 3], fun h => one_ne_zero (congr_fun h 1), ?_, ?_⟩
      · intro h
        have h2 : w 2 = 0 := by simpa using congr_fun h 0
        have h3 : w 3 = 0 := by simpa using congr_fun h 1
        apply hw; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
      · ext i; fin_cases i <;> simp [h0, h1]
    · refine ⟨![w 1, w 3], ![0, 1], ?_, fun h => one_ne_zero (congr_fun h 1), ?_⟩
      · intro h
        have h1 : w 1 = 0 := by simpa using congr_fun h 0
        have h3 : w 3 = 0 := by simpa using congr_fun h 1
        apply hw; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
      · ext i; fin_cases i <;> simp [h0, h2]

lemma isProjectiveVariety_YQuad : IsProjectiveVariety YQuad := by
  refine ⟨isZariskiClosed_single quadPoly quadPoly_homog, ?_, ?_⟩
  · have hw : (![1, 0, 0, 0] : Fin 4 → ℂ) ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
    exact ⟨Projectivization.mk ℂ ![1, 0, 0, 0] hw, (mem_YQuad_iff hw).mpr (by simp)⟩
  · rintro C₁ C₂ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩ hcov
    by_contra hnot; rw [not_or] at hnot; rcases hnot with ⟨hnot1, hnot2⟩
    rw [Set.not_subset] at hnot1 hnot2
    obtain ⟨y₁, hy₁, hn₁⟩ := hnot1
    obtain ⟨y₂, hy₂, hn₂⟩ := hnot2
    change ¬ ∀ F ∈ S₁, homogVanishes F y₁ at hn₁
    change ¬ ∀ F ∈ S₂, homogVanishes F y₂ at hn₂
    push Not at hn₁ hn₂
    obtain ⟨F₁, hF₁, hnf₁⟩ := hn₁
    obtain ⟨F₂, hF₂, hnf₂⟩ := hn₂
    let pull : MvPolynomial (Fin 4) ℂ →+* MvPolynomial (Fin 4) ℂ :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        ![MvPolynomial.X 0 * MvPolynomial.X 2,
          MvPolynomial.X 0 * MvPolynomial.X 3,
          MvPolynomial.X 1 * MvPolynomial.X 2,
          MvPolynomial.X 1 * MvPolynomial.X 3]
    have hpull_eval : ∀ (P : MvPolynomial (Fin 4) ℂ) (u : Fin 4 → ℂ),
        MvPolynomial.eval u (pull P) =
          MvPolynomial.eval ![u 0 * u 2, u 0 * u 3, u 1 * u 2, u 1 * u 3] P := by
      intro P u
      induction P using MvPolynomial.induction_on with
      | C c => simp [pull]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j hp => fin_cases j <;> (simp only [map_mul, hp]; simp [pull])
    have hprod : pull F₁ * pull F₂ = 0 := by
      apply mvPoly_eq_zero_of_eval_ne_zero
      intro u hu
      let w : Fin 4 → ℂ := ![u 0 * u 2, u 0 * u 3, u 1 * u 2, u 1 * u 3]
      have hw : w ≠ 0 := fun h => mul_ne_zero (hu 0) (hu 2) (congr_fun h 0)
      have hy : Projectivization.mk ℂ w hw ∈ YQuad := (mem_YQuad_iff hw).mpr (by simp [w]; ring)
      rw [map_mul, hpull_eval, hpull_eval]
      rcases hcov hy with h1 | h2
      · rw [h1 F₁ hF₁ w hw rfl, zero_mul]
      · rw [h2 F₂ hF₂ w hw rfl, mul_zero]
    have hne : ∀ {P : MvPolynomial (Fin 4) ℂ} {y : ProjSpace 3},
        y ∈ YQuad → ¬ homogVanishes P y → pull P ≠ 0 := by
      intro P y hy hny hp0
      apply hny; intro w hw hmk; subst hmk
      obtain ⟨a, b, _, _, rfl⟩ := segre11_surj hw ((mem_YQuad_iff hw).mp hy)
      have := congr_arg (MvPolynomial.eval ![a 0, a 1, b 0, b 1]) hp0
      simpa [hpull_eval] using this
    exact mul_ne_zero (hne hy₁ hnf₁) (hne hy₂ hnf₂) hprod

def swapVec (w : Fin 4 → ℂ) : Fin 4 → ℂ := ![w 0, w 2, w 1, w 3]

lemma swapVec_swapVec (w : Fin 4 → ℂ) : swapVec (swapVec w) = w := by
  ext i; fin_cases i <;> rfl

lemma swapVec_ne_zero {w : Fin 4 → ℂ} (hw : w ≠ 0) : swapVec w ≠ 0 :=
  fun h => hw (by rw [← swapVec_swapVec w, h]; ext i; fin_cases i <;> rfl)

def swapY (y : YQuad) : YQuad :=
  ⟨Projectivization.mk ℂ (swapVec y.1.rep) (swapVec_ne_zero y.1.rep_nonzero), by
    have hy : y.1.rep 0 * y.1.rep 3 = y.1.rep 1 * y.1.rep 2 :=
      (mem_YQuad_iff y.1.rep_nonzero).mp (by simp [y.1.mk_rep])
    rw [mem_YQuad_iff]; simp [swapVec, hy, mul_comm]⟩

lemma swapY_mk {w : Fin 4 → ℂ} (hw : w ≠ 0) (hy : Projectivization.mk ℂ w hw ∈ YQuad) :
    (swapY ⟨Projectivization.mk ℂ w hw, hy⟩).1 =
      Projectivization.mk ℂ (swapVec w) (swapVec_ne_zero hw) := by
  dsimp [swapY]
  have hmk : Projectivization.mk ℂ (Projectivization.mk ℂ w hw).rep
      (Projectivization.mk ℂ w hw).rep_nonzero = Projectivization.mk ℂ w hw :=
    Projectivization.mk_rep _
  rw [Projectivization.mk_eq_mk_iff] at hmk ⊢
  obtain ⟨c, hc⟩ := hmk
  refine ⟨c, ?_⟩; ext i; fin_cases i <;> simpa [swapVec] using congr_fun hc _

lemma swapY_involutive : Function.Involutive swapY := by
  intro ⟨y, hy⟩
  induction y using Projectivization.ind with | h w hw =>
  apply Subtype.ext
  have h1 := swapY_mk hw hy
  have hy' : Projectivization.mk ℂ (swapVec w) (swapVec_ne_zero hw) ∈ YQuad := h1 ▸ (swapY ⟨_, hy⟩).2
  have heq : swapY ⟨Projectivization.mk ℂ w hw, hy⟩ = ⟨_, hy'⟩ := Subtype.ext h1
  rw [heq, swapY_mk]
  simp [swapVec_swapVec]

lemma isRegularMap_swapY : IsRegularMap YQuad YQuad swapY := by
  intro y
  let F : Fin 4 → MvPolynomial (Fin 4) ℂ :=
    ![MvPolynomial.X 0, MvPolynomial.X 2, MvPolynomial.X 1, MvPolynomial.X 3]
  refine ⟨YQuad, 1, F, isZariskiOpenIn_self YQuad, y.2,
    fun j => by fin_cases j <;> exact MvPolynomial.isHomogeneous_X ℂ _,
    fun ⟨u, hu⟩ _ w hw hmk => ?_⟩
  subst hmk
  have hev : (fun j => MvPolynomial.eval w (F j)) = swapVec w := by
    ext j; fin_cases j <;> simp [F, swapVec]
  rw [hev]
  exact ⟨swapVec_ne_zero hw, (swapY_mk hw hu).symm⟩

abbrev GSym : Type := Equiv.Perm (Fin 2)

def actGSym (g : GSym) : Mor YQuad YQuad :=
  if g 0 = 0 then ⟨id, isRegularMap_id YQuad⟩ else ⟨swapY, isRegularMap_swapY⟩

lemma perm_fin2_cases (g : Equiv.Perm (Fin 2)) :
    g = 1 ∨ g = Equiv.swap 0 1 := by
  have h0 : g 0 = 0 ∨ g 0 = 1 := by
    rcases g 0 with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have h1 : g 1 = 0 ∨ g 1 = 1 := by
    rcases g 1 with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hne : g 0 ≠ g 1 := g.injective.ne Fin.zero_ne_one
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd (h0.trans h1.symm) hne

lemma isAlgebraicAction_GSym : IsAlgebraicAction GSym YQuad actGSym := by
  refine ⟨fun y => by simp [actGSym], fun g₁ g₂ y => ?_⟩
  rcases perm_fin2_cases g₁ with rfl | rfl <;> rcases perm_fin2_cases g₂ with rfl | rfl
  · simp [actGSym]
  · simp [actGSym]
  · simp [actGSym]
  · have hss : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 :=
      Equiv.ext fun i => Equiv.swap_apply_self 0 1 i
    have hs0 : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by simp
    simp [actGSym, hss, swapY_involutive y]

abbrev P2 : Set (ProjSpace 2) := Set.univ

def piVec (w : Fin 4 → ℂ) : Fin 3 → ℂ := ![w 0, w 1 + w 2, w 3]

lemma piVec_ne_zero {w : Fin 4 → ℂ} (hw : w ≠ 0) (hq : w 0 * w 3 = w 1 * w 2) :
    piVec w ≠ 0 := by
  intro h
  have h0 : w 0 = 0 := congr_fun h 0
  have h12 : w 1 + w 2 = 0 := congr_fun h 1
  have h3 : w 3 = 0 := congr_fun h 2
  have hw2 : w 2 = -w 1 := eq_neg_of_add_eq_zero_right h12
  rw [h0, h3, zero_mul, hw2] at hq
  have hw1 : w 1 = 0 := by
    rcases mul_eq_zero.mp hq.symm with h1 | h1
    · exact h1
    · exact neg_eq_zero.mp h1
  apply hw; ext i; fin_cases i <;> simp [h0, hw1, hw2, h3]

def piFun (y : YQuad) : P2 :=
  ⟨Projectivization.mk ℂ (piVec y.1.rep)
    (piVec_ne_zero y.1.rep_nonzero
      ((mem_YQuad_iff y.1.rep_nonzero).mp (by simp [y.1.mk_rep]))),
   trivial⟩

lemma piFun_mk {w : Fin 4 → ℂ} (hw : w ≠ 0) (hy : Projectivization.mk ℂ w hw ∈ YQuad) :
    (piFun ⟨Projectivization.mk ℂ w hw, hy⟩).1 =
      Projectivization.mk ℂ (piVec w) (piVec_ne_zero hw ((mem_YQuad_iff hw).mp hy)) := by
  dsimp [piFun]
  have hmk : Projectivization.mk ℂ (Projectivization.mk ℂ w hw).rep
      (Projectivization.mk ℂ w hw).rep_nonzero = Projectivization.mk ℂ w hw :=
    Projectivization.mk_rep _
  rw [Projectivization.mk_eq_mk_iff] at hmk ⊢
  obtain ⟨c, hc⟩ := hmk
  refine ⟨c, ?_⟩
  ext i; fin_cases i <;> simp [piVec, ← congr_fun hc 0, ← congr_fun hc 1,
    ← congr_fun hc 2, ← congr_fun hc 3]

def piMor : Mor YQuad P2 :=
  ⟨piFun, fun y => by
    let F : Fin 3 → MvPolynomial (Fin 4) ℂ :=
      ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 2, MvPolynomial.X 3]
    refine ⟨YQuad, 1, F, isZariskiOpenIn_self YQuad, y.2, ?_, ?_⟩
    · intro j; fin_cases j
      · exact MvPolynomial.isHomogeneous_X ℂ 0
      · exact (MvPolynomial.isHomogeneous_X ℂ 1).add (MvPolynomial.isHomogeneous_X ℂ 2)
      · exact MvPolynomial.isHomogeneous_X ℂ 3
    · rintro ⟨u, hu⟩ _ w hw hmk; subst hmk
      have hev : (fun j => MvPolynomial.eval w (F j)) = piVec w := by
        ext j; fin_cases j <;> simp [F, piVec]
      rw [hev]
      exact ⟨piVec_ne_zero hw ((mem_YQuad_iff hw).mp hu), (piFun_mk hw hu).symm⟩⟩

lemma piMor_swap (y : YQuad) : piMor.1 (swapY y) = piMor.1 y := by
  rcases y with ⟨y, hy⟩
  induction y using Projectivization.ind with | h w hw =>
  apply Subtype.ext
  have h1 := swapY_mk hw hy
  have hy' : Projectivization.mk ℂ (swapVec w) (swapVec_ne_zero hw) ∈ YQuad :=
    h1 ▸ (swapY ⟨_, hy⟩).2
  have heq : swapY ⟨Projectivization.mk ℂ w hw, hy⟩ = ⟨_, hy'⟩ := Subtype.ext h1
  dsimp [piMor]; rw [heq, piFun_mk, piFun_mk]
  congr 1; ext i; fin_cases i <;> simp [piVec, swapVec, add_comm]

lemma piMor_surj (p : P2) : ∃ y : YQuad, piMor.1 y = p := by
  rcases p with ⟨p, _⟩
  induction p using Projectivization.ind with | h u hu =>
  have hquad_root : ∃ r : ℂ, r ^ 2 - u 1 * r + u 0 * u 2 = 0 := by
    let Q : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (u 1) * Polynomial.X +
      Polynomial.C (u 0 * u 2)
    have hdeg : Q.degree ≠ 0 := by
      have : Q.degree = 2 := by dsimp [Q]; compute_degree!
      rw [this]; norm_num
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hdeg
    exact ⟨r, by simpa [Q] using hr⟩
  obtain ⟨r, hr⟩ := hquad_root
  let w : Fin 4 → ℂ := ![u 0, r, u 1 - r, u 2]
  have hr' : r ^ 2 - u 1 * r + u 0 * u 2 = 0 := by
    simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] using hr
  have hq : w 0 * w 3 = w 1 * w 2 := by
    change u 0 * u 2 = r * (u 1 - r)
    linear_combination hr'
  have hw : w ≠ 0 := fun h => hu (by
    ext i; fin_cases i
    · simpa [w] using congr_fun h 0
    · have h1 : r = 0 := by simpa [w] using congr_fun h 1
      have h2 : u 1 - r = 0 := by simpa [w] using congr_fun h 2
      change u 1 = 0; linear_combination h1 + h2
    · simpa [w] using congr_fun h 3)
  have hy : Projectivization.mk ℂ w hw ∈ YQuad := (mem_YQuad_iff hw).mpr hq
  refine ⟨⟨Projectivization.mk ℂ w hw, hy⟩, Subtype.ext ?_⟩
  dsimp [piMor]; rw [piFun_mk]
  have hpi : piVec w = u := by ext i; fin_cases i <;> simp [piVec, w]
  simp [hpi]

lemma piMor_fibers {y₁ y₂ : YQuad} (h : piMor.1 y₁ = piMor.1 y₂) :
    y₁ = y₂ ∨ swapY y₁ = y₂ := by
  rcases y₁ with ⟨y₁, hy₁⟩; rcases y₂ with ⟨y₂, hy₂⟩
  induction y₁ using Projectivization.ind with | h w₁ hw₁ =>
  induction y₂ using Projectivization.ind with | h w₂ hw₂ =>
  have hq₁ := (mem_YQuad_iff hw₁).mp hy₁
  have hq₂ := (mem_YQuad_iff hw₂).mp hy₂
  have hval := congr_arg Subtype.val h
  dsimp [piMor] at hval
  rw [piFun_mk, piFun_mk, Projectivization.mk_eq_mk_iff] at hval
  obtain ⟨c, hc⟩ := hval
  have h0 : w₁ 0 = (c : ℂ) * w₂ 0 := by simpa [piVec, Units.smul_def] using (congr_fun hc 0).symm
  have h12 : w₁ 1 + w₁ 2 = (c : ℂ) * (w₂ 1 + w₂ 2) := by
    have h1' : (c : ℂ) * (w₂ 1 + w₂ 2) = w₁ 1 + w₁ 2 := by
      simpa [piVec, Units.smul_def, mul_add] using congr_fun hc 1
    exact h1'.symm
  have h3 : w₁ 3 = (c : ℂ) * w₂ 3 := by simpa [piVec, Units.smul_def] using (congr_fun hc 2).symm
  have hprod : w₁ 1 * w₁ 2 = ((c : ℂ) * w₂ 1) * ((c : ℂ) * w₂ 2) := by
    rw [← hq₁, h0, h3]
    calc (c : ℂ) * w₂ 0 * ((c : ℂ) * w₂ 3) = (c : ℂ) ^ 2 * (w₂ 0 * w₂ 3) := by ring
      _ = (c : ℂ) ^ 2 * (w₂ 1 * w₂ 2) := by rw [hq₂]
      _ = (c : ℂ) * w₂ 1 * ((c : ℂ) * w₂ 2) := by ring
  have hfac : (w₁ 1 - (c : ℂ) * w₂ 1) * (w₁ 1 - (c : ℂ) * w₂ 2) = 0 := by
    have hw12 : w₁ 2 = (c : ℂ) * (w₂ 1 + w₂ 2) - w₁ 1 := eq_sub_of_add_eq' h12
    rw [hw12] at hprod
    linear_combination -hprod
  rcases mul_eq_zero.mp hfac with ha | hb
  · left; apply Subtype.ext; rw [Projectivization.mk_eq_mk_iff]
    refine ⟨c, ?_⟩
    have ha' : w₁ 1 = (c : ℂ) * w₂ 1 := sub_eq_zero.mp ha
    have ha2 : w₁ 2 = (c : ℂ) * w₂ 2 := by linear_combination h12 - ha'
    ext i; fin_cases i <;> simp [Units.smul_def, h0, ha', ha2, h3]
  · right; apply Subtype.ext; rw [swapY_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨c, ?_⟩
    have hb' : w₁ 1 = (c : ℂ) * w₂ 2 := sub_eq_zero.mp hb
    have hb2 : w₁ 2 = (c : ℂ) * w₂ 1 := by linear_combination h12 - hb'
    ext i; fin_cases i <;> simp [swapVec, Units.smul_def, h0, hb', hb2, h3]

/-- Homogeneous descent of symmetric monomials `w_1^a w_2^b + w_1^b w_2^a` to `ℂ[U_0, U_1, U_2]`
along `w_0 w_3 = w_1 w_2`. -/
lemma sym_monomial_descent : ∀ (N : ℕ) (a b : ℕ), a + b = N →
    ∃ Q : MvPolynomial (Fin 3) ℂ, Q.IsHomogeneous N ∧
      ∀ w : Fin 4 → ℂ, w 0 * w 3 = w 1 * w 2 →
        MvPolynomial.eval (piVec w) Q = w 1 ^ a * w 2 ^ b + w 1 ^ b * w 2 ^ a := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b hab
    match a, b with
    | 0, 0 =>
      subst hab
      refine ⟨MvPolynomial.C 2, MvPolynomial.isHomogeneous_C _ _, fun w _ => by simp; norm_num⟩
    | 0, 1 =>
      subst hab
      refine ⟨MvPolynomial.X 1, MvPolynomial.isHomogeneous_X ℂ 1,
        fun w _ => by simp [piVec, add_comm]⟩
    | 1, 0 =>
      subst hab
      refine ⟨MvPolynomial.X 1, MvPolynomial.isHomogeneous_X ℂ 1, fun w _ => by simp [piVec]⟩
    | 0, k + 2 =>
      obtain ⟨Q1, hQ1, he1⟩ := ih (k + 1) (by omega) 0 (k + 1) (Nat.zero_add _)
      obtain ⟨Q0, hQ0, he0⟩ := ih k (by omega) 0 k (Nat.zero_add k)
      have hN : N = k + 2 := by omega
      subst hN
      refine ⟨MvPolynomial.X 1 * Q1 - MvPolynomial.X 0 * MvPolynomial.X 2 * Q0, ?_, ?_⟩
      · have hA : (MvPolynomial.X 1 * Q1).IsHomogeneous (k + 2) := by
          have hm := (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).mul hQ1; rwa [Nat.add_comm] at hm
        have hB : (MvPolynomial.X 0 * MvPolynomial.X 2 * Q0).IsHomogeneous (k + 2) := by
          have h02 := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul
            (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
          simpa [add_comm] using h02.mul hQ0
        exact hA.sub hB
      · intro w hq
        have he1w := he1 w hq; have he0w := he0 w hq
        simp only [piVec] at he1w he0w
        simp only [map_sub, map_mul, MvPolynomial.eval_X, piVec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, he1w, he0w, hq]
        ring
    | k + 2, 0 =>
      obtain ⟨Q, hQ, he⟩ := ih (k + 1) (by omega) 0 (k + 1) (Nat.zero_add _)
      obtain ⟨Q0, hQ0, he0⟩ := ih k (by omega) 0 k (Nat.zero_add k)
      have hN : N = k + 2 := by omega
      subst hN
      refine ⟨MvPolynomial.X 1 * Q - MvPolynomial.X 0 * MvPolynomial.X 2 * Q0, ?_, ?_⟩
      · have hA : (MvPolynomial.X 1 * Q).IsHomogeneous (k + 2) := by
          have hm := (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).mul hQ; rwa [Nat.add_comm] at hm
        have hB : (MvPolynomial.X 0 * MvPolynomial.X 2 * Q0).IsHomogeneous (k + 2) := by
          have h02 := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul
            (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
          simpa [add_comm] using h02.mul hQ0
        exact hA.sub hB
      · intro w hq
        have hew := he w hq; have he0w := he0 w hq
        simp only [piVec] at hew he0w
        simp only [map_sub, map_mul, MvPolynomial.eval_X, piVec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hew, he0w, hq]
        ring
    | a' + 1, b' + 1 =>
      obtain ⟨Q, hQ, he⟩ := ih (a' + b') (by omega) a' b' rfl
      have hN : N = a' + b' + 2 := by omega
      subst hN
      refine ⟨MvPolynomial.X 0 * MvPolynomial.X 2 * Q, ?_, ?_⟩
      · have h02 := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul
          (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3))
        simpa [add_comm, add_left_comm] using h02.mul hQ
      · intro w hq
        have hew := he w hq
        simp only [piVec] at hew
        simp only [map_mul, MvPolynomial.eval_X, piVec, Matrix.cons_val_zero,
          Matrix.cons_val, hew, hq]
        ring

/-- Every homogeneous polynomial `F ∈ ℂ[W_0, W_1, W_2, W_3]_D` symmetrizes `F(w) + F(swapVec w)`
on `Y` to a homogeneous polynomial `H ∈ ℂ[U_0, U_1, U_2]_D` of the same degree `D`. -/
lemma symmetrize_homog_descent {D : ℕ} (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous D) :
    ∃ H : MvPolynomial (Fin 3) ℂ, H.IsHomogeneous D ∧
      ∀ w : Fin 4 → ℂ, w 0 * w 3 = w 1 * w 2 →
        MvPolynomial.eval (piVec w) H =
          MvPolynomial.eval w F + MvPolynomial.eval (swapVec w) F := by
  classical
  have hterm : ∀ s : F.support, ∃ Hs : MvPolynomial (Fin 3) ℂ, Hs.IsHomogeneous D ∧
      ∀ w : Fin 4 → ℂ, w 0 * w 3 = w 1 * w 2 →
        MvPolynomial.eval (piVec w) Hs = F.coeff s.1 *
          (w 0 ^ s.1 0 * w 3 ^ s.1 3 *
            (w 1 ^ s.1 1 * w 2 ^ s.1 2 + w 1 ^ s.1 2 * w 2 ^ s.1 1)) := by
    intro ⟨s, hs⟩
    have hdeg : s 0 + s 1 + s 2 + s 3 = D := by
      have := hF (MvPolynomial.mem_support_iff.mp hs)
      have h0 := isHomogeneous_fin_sum hF hs
      rw [Fin.sum_univ_four] at h0
      linarith
    obtain ⟨Q, hQ, heQ⟩ := sym_monomial_descent (s 1 + s 2) (s 1) (s 2) rfl
    refine ⟨MvPolynomial.C (F.coeff s) *
      (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 2 ^ s 3 * Q), ?_, ?_⟩
    · have h0 := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow (s 0)
      have h2 := (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow (s 3)
      have htot : (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 2 ^ s 3 * Q).IsHomogeneous D := by
        have := (h0.mul h2).mul hQ
        convert this using 1; omega
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (F.coeff s)).mul htot
    · intro w hq
      have hew := heQ w hq; simp only [piVec] at hew; simp [map_mul, piVec, hew]
  refine ⟨∑ s ∈ F.support.attach, (hterm s).choose,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ => (hterm s).choose_spec.1, fun w hq => ?_⟩
  rw [map_sum, MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_attach F.support]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(hterm s).choose_spec.2 w hq]
  have hpr : ∀ v : Fin 4 → ℂ, (∏ i ∈ s.1.support, v i ^ s.1 i) =
      v 0 ^ s.1 0 * v 1 ^ s.1 1 * v 2 ^ s.1 2 * v 3 ^ s.1 3 := by
    intro v
    have : (∏ i ∈ s.1.support, v i ^ s.1 i) = ∏ i : Fin 4, v i ^ s.1 i :=
      Finsupp.prod_fintype s.1 (fun i e => v i ^ e) (fun _ => pow_zero _)
    rw [this, Fin.prod_univ_four]
  rw [hpr w, hpr (swapVec w)]
  simp only [swapVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma isQuotientVariety_symSq : IsQuotientVariety actGSym P2 piMor := by
  refine ⟨isProjectiveVariety_univ 2, ?_, ?_⟩
  · intro g y
    rcases perm_fin2_cases g with rfl | rfl
    · simp [actGSym]
    · have hs0 : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by simp
      simp [actGSym, piMor_swap]
  · intro k Z _ ψ hψ_inv
    have hψ_swap : ∀ y : YQuad, ψ.1 (swapY y) = ψ.1 y := by
      intro y
      have := hψ_inv (Equiv.swap 0 1) y
      have hs0 : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by simp
      simpa [actGSym, hs0] using this
    have hwell : ∀ y₁ y₂ : YQuad, piMor.1 y₁ = piMor.1 y₂ → ψ.1 y₁ = ψ.1 y₂ := by
      intro y₁ y₂ h
      rcases piMor_fibers h with rfl | rfl
      · rfl
      · exact (hψ_swap y₁).symm
    let φFun : P2 → Z := fun p => ψ.1 (piMor_surj p).choose
    have hφ_eq : ∀ y : YQuad, φFun (piMor.1 y) = ψ.1 y := fun y =>
      hwell _ y (piMor_surj (piMor.1 y)).choose_spec
    have hφ_reg : IsRegularMap P2 Z φFun := by
      intro p
      obtain ⟨y, rfl⟩ := piMor_surj p
      rcases y with ⟨y0, hy0⟩
      induction y0 using Projectivization.ind with | h w hw =>
      let y : YQuad := ⟨Projectivization.mk ℂ w hw, hy0⟩
      have hqw : w 0 * w 3 = w 1 * w 2 := (mem_YQuad_iff hw).mp hy0
      obtain ⟨Uy, d, F, ⟨_, Cy, ⟨Sy, hSy, rfl⟩, hUy_eq⟩, hyUy, hF_hom, hF_rep⟩ := ψ.2 y
      have hnotCy : y.1 ∉ {u | ∀ A ∈ Sy, homogVanishes A u} := by
        rw [hUy_eq] at hyUy; exact hyUy.2
      change ¬ ∀ F ∈ Sy, homogVanishes F _ at hnotCy; push Not at hnotCy
      obtain ⟨A, hA_mem, hA_nw⟩ := hnotCy
      obtain ⟨rA, hA_hom⟩ := hSy A hA_mem
      have hAw : MvPolynomial.eval w A ≠ 0 := fun h0 =>
        hA_nw ((homogVanishes_iff hA_hom hw).mpr h0)
      obtain ⟨hFw, hFw_mk⟩ := hF_rep y hyUy w hw rfl
      have hex_j : ∃ j₀ : Fin (k + 1), MvPolynomial.eval w (F j₀) ≠ 0 := by
        by_contra hall; push Not at hall; exact hFw (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex_j
      -- Pick homogeneous linear `M ∈ ℂ[W_0..W_3]_1` so `(A*M*F j₀)(w) + (A*M*F j₀)(swapVec w) ≠ 0`
      have hex_M : ∃ M : MvPolynomial (Fin 4) ℂ, M.IsHomogeneous 1 ∧
          MvPolynomial.eval w (A * M * F j₀) +
            MvPolynomial.eval (swapVec w) (A * M * F j₀) ≠ 0 := by
        by_cases hfix : swapVec w = w
        · have hex_i : ∃ i : Fin 4, w i ≠ 0 := by
            by_contra hall; push Not at hall; exact hw (funext hall)
          obtain ⟨i, hi⟩ := hex_i
          refine ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, ?_⟩
          rw [hfix, ← two_mul, map_mul, map_mul, MvPolynomial.eval_X]
          exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hAw hi) hj₀)
        · -- Since `swapVec w ≠ w`, `w 1 ≠ w 2`, so `M = w 1 • X 1 - w 2 • X 2` or `X 1 - X 2`?
          -- Take `M = (swapVec w 2) • X 2 - (swapVec w 1) • X 1 = w 1 • X 2 - w 2 • X 1`? No:
          -- `w 1 ≠ w 2`: if `w 1 + w 2 ≠ 0`, `M = w 1 • X 1 - w 2 • X 2` has
          -- `M(w) = w 1^2 - w 2^2 = (w 1 - w 2)(w 1 + w 2) ≠ 0` and `M(swapVec w) = 0`!
          -- Better: `M = X 1 - X 2` has `M(swapVec w) = -M(w)` so for `w 1 = -w 2 ≠ 0`,
          -- `swapVec w = ![w 0, -w 1, w 1, w 3]`: if `w 0 ≠ 0`, `M = w 1 • X 0 + w 0 • X 1` has
          -- `M(swapVec w) = 0` and `M(w) = 2 w 0 w 1 ≠ 0`! In general, `swapY y ≠ y` means
          -- `w` and `swapVec w` are linearly independent, so `∃ M` linear with `M(swapVec w) = 0, M(w) ≠ 0`!
          have hw12 : w 1 ≠ w 2 := fun h12 => hfix (by ext i; fin_cases i <;> simp [swapVec, h12])
          have hlin : ∃ c : Fin 4 → ℂ,
              (∑ i, c i * swapVec w i) = 0 ∧ (∑ i, c i * w i) ≠ 0 := by
            by_cases h0 : w 0 ≠ 0
            · refine ⟨![-w 2, w 0, 0, 0], by simp [Fin.sum_univ_four, swapVec]; ring, ?_⟩
              simp [Fin.sum_univ_four]
              intro heq; apply hw12
              apply mul_left_cancel₀ h0
              linear_combination heq
            · push Not at h0
              by_cases h3 : w 3 ≠ 0
              · refine ⟨![0, w 3, 0, -w 2], by simp [Fin.sum_univ_four, swapVec]; ring, ?_⟩
                simp [Fin.sum_univ_four]
                intro heq; apply hw12
                apply mul_left_cancel₀ h3
                linear_combination heq
              · push Not at h3
                have h12z : w 1 * w 2 = 0 := by rw [← hqw, h0, zero_mul]
                rcases mul_eq_zero.mp h12z with h1 | h2
                · have h2 : w 2 ≠ 0 := fun h2 => hw12 (h1.trans h2.symm)
                  exact ⟨![0, 0, 1, 0], by simp [Fin.sum_univ_four, swapVec, h1], by simp [Fin.sum_univ_four, h2]⟩
                · have h1 : w 1 ≠ 0 := fun h1 => hw12 (h1.trans h2.symm)
                  exact ⟨![0, 1, 0, 0], by simp [Fin.sum_univ_four, swapVec, h2], by simp [Fin.sum_univ_four, h1]⟩
          obtain ⟨c, hcs, hcw⟩ := hlin
          refine ⟨∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i,
            MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
              simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (c i)).mul
                (MvPolynomial.isHomogeneous_X ℂ i), ?_⟩
          have hMs : MvPolynomial.eval (swapVec w)
              (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) = 0 := by
            simpa [map_sum] using hcs
          have hMw : MvPolynomial.eval w
              (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X i) ≠ 0 := by
            simpa [map_sum] using hcw
          simp only [map_mul, hMs, mul_zero, zero_mul, add_zero]
          exact mul_ne_zero (mul_ne_zero hAw hMw) hj₀
      obtain ⟨M, hM_hom, hsum_ne⟩ := hex_M
      let D : ℕ := rA + 1 + d
      let Ft : Fin (k + 1) → MvPolynomial (Fin 4) ℂ := fun j => A * M * F j
      have hFt_hom : ∀ j, (Ft j).IsHomogeneous D := fun j =>
        (hA_hom.mul hM_hom).mul (hF_hom j)
      have hdesc : ∀ j : Fin (k + 1), ∃ H : MvPolynomial (Fin 3) ℂ, H.IsHomogeneous D ∧
          ∀ w' : Fin 4 → ℂ, w' 0 * w' 3 = w' 1 * w' 2 →
            MvPolynomial.eval (piVec w') H =
              MvPolynomial.eval w' (Ft j) + MvPolynomial.eval (swapVec w') (Ft j) :=
        fun j => symmetrize_homog_descent (Ft j) (hFt_hom j)
      let H : Fin (k + 1) → MvPolynomial (Fin 3) ℂ := fun j => (hdesc j).choose
      let V : Set (ProjSpace 2) := Set.univ \ {q | homogVanishes (H j₀) q}
      refine ⟨V, D, H,
        ⟨Set.subset_univ _, _, isZariskiClosed_single (H j₀) (hdesc j₀).choose_spec.1, rfl⟩,
        ?_, fun j => (hdesc j).choose_spec.1, ?_⟩
      · refine ⟨trivial, fun hvan => hsum_ne ?_⟩
        rw [← (hdesc j₀).choose_spec.2 w hqw]
        have hmk : (piMor.1 y).1 = Projectivization.mk ℂ (piVec w) (piVec_ne_zero hw hqw) :=
          piFun_mk hw hy0
        exact hvan (piVec w) (piVec_ne_zero hw hqw) hmk.symm
      · intro q ⟨_, hq_nvan⟩ u hu hmk_u
        obtain ⟨y', hy'q⟩ := piMor_surj q
        have hφq : φFun q = ψ.1 y' := by rw [← hy'q, hφ_eq]
        rcases y' with ⟨y'0, hy'0⟩
        induction y'0 using Projectivization.ind with | h w' hw' =>
        let y' : YQuad := ⟨Projectivization.mk ℂ w' hw', hy'0⟩
        have hqw' : w' 0 * w' 3 = w' 1 * w' 2 := (mem_YQuad_iff hw').mp hy'0
        have hu_rel : Projectivization.mk ℂ u hu =
            Projectivization.mk ℂ (piVec w') (piVec_ne_zero hw' hqw') :=
          hmk_u.trans ((congr_arg Subtype.val hy'q).symm.trans (piFun_mk hw' hy'0))
        rw [Projectivization.mk_eq_mk_iff] at hu_rel
        obtain ⟨cu, hcu⟩ := hu_rel
        have hHu_ne : MvPolynomial.eval u (H j₀) ≠ 0 := fun h0 =>
          hq_nvan (hmk_u ▸ (homogVanishes_iff (hdesc j₀).choose_spec.1 hu).mpr h0)
        have hH_scale : ∀ j, MvPolynomial.eval u (H j) =
            (cu : ℂ) ^ D * MvPolynomial.eval (piVec w') (H j) := fun j => by
          rw [← hcu, Units.smul_def, isHomogeneous_eval_smul (hdesc j).choose_spec.1]
        have hHw'_ne : MvPolynomial.eval (piVec w') (H j₀) ≠ 0 := fun h0 =>
          hHu_ne (by rw [hH_scale, h0, mul_zero])
        have hu_vec_ne : (fun j => MvPolynomial.eval u (H j)) ≠ 0 :=
          fun h => hHu_ne (congr_fun h j₀)
        have hw'_vec_ne : (fun j => MvPolynomial.eval (piVec w') (H j)) ≠ 0 :=
          fun h => hHw'_ne (congr_fun h j₀)
        refine ⟨hu_vec_ne, ?_⟩
        have hmk_eq : Projectivization.mk ℂ (fun j => MvPolynomial.eval u (H j)) hu_vec_ne =
            Projectivization.mk ℂ (fun j => MvPolynomial.eval (piVec w') (H j)) hw'_vec_ne := by
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨cu ^ D, funext fun j => by simpa [Units.smul_def] using (hH_scale j).symm⟩
        rw [hmk_eq, hφq]
        let rψ := (ψ.1 y').1.rep
        have hrψ_ne : rψ ≠ 0 := (ψ.1 y').1.rep_nonzero
        have hrψ_mk : Projectivization.mk ℂ rψ hrψ_ne = (ψ.1 y').1 := (ψ.1 y').1.mk_rep
        have hmem_line : ∀ (z : YQuad) (wz : Fin 4 → ℂ) (hwz : wz ≠ 0),
            Projectivization.mk ℂ wz hwz = z.1 → ψ.1 z = ψ.1 y' →
            ∃ lam : ℂ, (fun j => MvPolynomial.eval wz (Ft j)) = lam • rψ := by
          intro z wz hwz hmkz hψz
          by_cases hc0 : MvPolynomial.eval wz A * MvPolynomial.eval wz M = 0
          · exact ⟨0, funext fun j => by simp [Ft, map_mul, hc0]⟩
          · have hAwz : MvPolynomial.eval wz A ≠ 0 := left_ne_zero_of_mul hc0
            have hzUy : z.1 ∈ Uy := by
              rw [hUy_eq]; refine ⟨z.2, fun hC => hAwz (hC A hA_mem wz hwz hmkz)⟩
            obtain ⟨hFwz, hFwz_mk⟩ := hF_rep z hzUy wz hwz hmkz
            have hrelF : Projectivization.mk ℂ (fun j => MvPolynomial.eval wz (F j)) hFwz =
                Projectivization.mk ℂ rψ hrψ_ne := by
              rw [hFwz_mk, hψz, hrψ_mk]
            rw [Projectivization.mk_eq_mk_iff] at hrelF
            obtain ⟨cf, hcf⟩ := hrelF
            refine ⟨(MvPolynomial.eval wz A * MvPolynomial.eval wz M) * (cf : ℂ),
              funext fun j => ?_⟩
            have hcfj : MvPolynomial.eval wz (F j) = (cf : ℂ) * rψ j := by
              simpa [Units.smul_def] using (congr_fun hcf j).symm
            simp only [Ft, map_mul, hcfj, Pi.smul_apply, smul_eq_mul]; ring
        obtain ⟨l₁, hl₁⟩ := hmem_line y' w' hw' rfl rfl
        obtain ⟨l₂, hl₂⟩ := hmem_line (swapY y') (swapVec w') (swapVec_ne_zero hw')
          (swapY_mk hw' hy'0).symm (hψ_swap y')
        have hsum_eq : (fun j => MvPolynomial.eval (piVec w') (H j)) = (l₁ + l₂) • rψ := by
          have heq : (fun j => MvPolynomial.eval (piVec w') (H j)) =
              (fun j => MvPolynomial.eval w' (Ft j)) +
                (fun j => MvPolynomial.eval (swapVec w') (Ft j)) :=
            funext fun j => (hdesc j).choose_spec.2 w' hqw'
          rw [heq, hl₁, hl₂, add_smul]
        have hl_ne : l₁ + l₂ ≠ 0 := fun h0 => hw'_vec_ne (by rw [hsum_eq, h0, zero_smul])
        rw [← hrψ_mk, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (l₁ + l₂) hl_ne, by simpa [Units.smul_def] using hsum_eq.symm⟩
    refine ⟨⟨φFun, hφ_reg⟩, hφ_eq, fun φ' hφ' => ?_⟩
    apply Subtype.ext; ext p
    obtain ⟨y, rfl⟩ := piMor_surj p
    exact congr_arg Subtype.val ((hφ' y).trans (hφ_eq y).symm)

/-! ### Section 4: The counterexample sequence `g_i(t) = [1 : 2t : t^2 - t/(i+1)] → g_0(t)` -/

def diagFun (x : A1) : YQuad :=
  let t : ℂ := (a1_surj x).choose
  have hw : (![1, t, t, t ^ 2] : Fin 4 → ℂ) ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
  ⟨Projectivization.mk ℂ ![1, t, t, t ^ 2] hw, (mem_YQuad_iff hw).mpr (by simp; ring)⟩

def diagMor : Mor A1 YQuad :=
  ⟨diagFun, fun x => by
    let F : Fin 4 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]
    refine ⟨A1, 2, F, isZariskiOpenIn_self A1, x.2, ?_, ?_⟩
    · intro j; fin_cases j
      · exact (MvPolynomial.isHomogeneous_X ℂ 0).pow 2
      · exact (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1)
      · exact (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1)
      · exact (MvPolynomial.isHomogeneous_X ℂ 1).pow 2
    · intro u _ v hv hmk
      let t := (a1_surj u).choose
      have ht : a1Pt t = u := (a1_surj u).choose_spec.1
      have hrel : Projectivization.mk ℂ v hv =
          Projectivization.mk ℂ ![1, t] (a1Vec_ne_zero t) :=
        hmk.trans (by simpa [a1Pt] using (congr_arg Subtype.val ht).symm)
      rw [Projectivization.mk_eq_mk_iff] at hrel
      obtain ⟨c, hc⟩ := hrel
      have hv0 : v 0 = (c : ℂ) := by simpa [Units.smul_def] using congr_fun hc.symm 0
      have hv1 : v 1 = (c : ℂ) * t := by simpa [Units.smul_def] using congr_fun hc.symm 1
      have hne : (fun j => MvPolynomial.eval v (F j)) ≠ 0 := fun h =>
        pow_ne_zero 2 c.ne_zero (by simpa [F, hv0] using congr_fun h 0)
      refine ⟨hne, ?_⟩
      dsimp [diagFun]; rw [Projectivization.mk_eq_mk_iff]
      refine ⟨c ^ 2, ?_⟩
      ext j; fin_cases j <;> (simp [F, Units.smul_def, hv0, hv1]; try ring)⟩

def epsSeq (i : ℕ) : ℂ := ((i : ℂ) + 1)⁻¹

lemma epsSeq_ne_zero (i : ℕ) : epsSeq i ≠ 0 :=
  inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero i)

def gVec (a t : ℂ) : Fin 3 → ℂ := ![1, 2 * t, t ^ 2 - a * t]

lemma gVec_ne_zero (a t : ℂ) : gVec a t ≠ 0 :=
  fun h => one_ne_zero (congr_fun h 0)

def gMorAux (a : ℂ) : Mor A1 P2 :=
  ⟨fun x =>
    let t := (a1_surj x).choose
    ⟨Projectivization.mk ℂ (gVec a t) (gVec_ne_zero a t), trivial⟩,
   fun x => by
    let F : Fin 3 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.X 0 ^ 2,
        MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1,
        MvPolynomial.X 1 ^ 2 - MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 1]
    refine ⟨A1, 2, F, isZariskiOpenIn_self A1, x.2, ?_, ?_⟩
    · intro j; fin_cases j
      · exact (MvPolynomial.isHomogeneous_X ℂ 0).pow 2
      · have h1 := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).mul
          (MvPolynomial.isHomogeneous_X ℂ 1)
        have hm := (MvPolynomial.isHomogeneous_C (Fin 2) (2 : ℂ)).mul h1; rw [zero_add] at hm; simpa [F, mul_assoc] using hm
      · refine ((MvPolynomial.isHomogeneous_X ℂ 1).pow 2).sub ?_
        have h1 := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).mul
          (MvPolynomial.isHomogeneous_X ℂ 1)
        simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (Fin 2) a).mul h1
    · intro u _ v hv hmk
      let t := (a1_surj u).choose
      have ht : a1Pt t = u := (a1_surj u).choose_spec.1
      have hrel : Projectivization.mk ℂ v hv =
          Projectivization.mk ℂ ![1, t] (a1Vec_ne_zero t) :=
        hmk.trans (by simpa [a1Pt] using (congr_arg Subtype.val ht).symm)
      rw [Projectivization.mk_eq_mk_iff] at hrel
      obtain ⟨c, hc⟩ := hrel
      have hv0 : v 0 = (c : ℂ) := by simpa [Units.smul_def] using congr_fun hc.symm 0
      have hv1 : v 1 = (c : ℂ) * t := by simpa [Units.smul_def] using congr_fun hc.symm 1
      have hne : (fun j => MvPolynomial.eval v (F j)) ≠ 0 := fun h =>
        pow_ne_zero 2 c.ne_zero (by simpa [F, hv0] using congr_fun h 0)
      refine ⟨hne, ?_⟩
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨c ^ 2, ?_⟩
      ext j; fin_cases j <;> (simp [F, gVec, Units.smul_def, hv0, hv1]; try ring)⟩

def gSeq (i : ℕ) : Mor A1 P2 := gMorAux (epsSeq i)
def gLim : Mor A1 P2 := postcompMor piMor diagMor

lemma a1_coord_eq (t : ℂ) : (a1_surj (a1Pt t)).choose = t :=
  ((a1_surj (a1Pt t)).choose_spec.2 t rfl).symm

lemma gLim_apply (x : A1) :
    (gLim.1 x).1 = Projectivization.mk ℂ (gVec 0 (a1_surj x).choose)
      (gVec_ne_zero 0 (a1_surj x).choose) := by
  let t := (a1_surj x).choose
  dsimp [gLim, postcompMor, piMor, diagMor, diagFun]
  rw [piFun_mk]
  congr 1; ext j; fin_cases j <;> (simp [piVec, gVec]; try ring)

/-! ### Section 4A: Analytic convergence in `C(X^an, Y_G^an)` with compact-open topology -/

lemma continuous_a1Coord : Continuous (fun x : A1 => (a1_surj x).choose) := by
  let U0 : Set {v : Fin 2 → ℂ // v ≠ 0} := {v | v.1 0 ≠ 0}
  let mkMap : {v : Fin 2 → ℂ // v ≠ 0} → ProjSpace 1 :=
    fun v => Projectivization.mk ℂ v.1 v.2
  have hcont_chart : Continuous (fun v : U0 => (v.1.1 0)⁻¹ * v.1.1 1) := by
    refine Continuous.mul ?_ ?_
    · exact Continuous.inv₀
        ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val))
        (fun v => v.2)
    · exact (continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val)
  rw [continuous_def]
  intro W hW
  let preA : Set A1 := (fun x : A1 => (a1_surj x).choose) ⁻¹' W
  let preP : Set (ProjSpace 1) := {p | ∃ hp : p ∈ A1, (a1_surj ⟨p, hp⟩).choose ∈ W}
  change IsOpen preA
  have hpre_eq : preA = Subtype.val ⁻¹' preP := by ext ⟨p, hp⟩; simp [preA, preP]
  rw [hpre_eq]
  refine isOpen_induced ?_
  rw [isOpen_coinduced]
  have hU0_open : IsOpen U0 :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
  have hsub : mkMap ⁻¹' preP = Subtype.val '' ((fun v : U0 => (v.1.1 0)⁻¹ * v.1.1 1) ⁻¹' W) := by
    ext v
    constructor
    · rintro ⟨hp, hw⟩
      have hv0 : v ∈ U0 := fun h0 => hp (by
        dsimp [mkMap]
        rw [homogVanishes_iff (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)) v.2]
        simpa using h0)
      refine ⟨⟨v, hv0⟩, ?_, rfl⟩
      change (v.1 0)⁻¹ * v.1 1 ∈ W
      have hv0' : v.1 0 ≠ 0 := hv0
      have heq : a1Pt ((v.1 0)⁻¹ * v.1 1) = ⟨mkMap v, hp⟩ := by
        apply Subtype.ext; dsimp [a1Pt, mkMap]; rw [Projectivization.mk_eq_mk_iff]
        refine ⟨(Units.mk0 (v.1 0) hv0')⁻¹, ?_⟩
        ext i; fin_cases i
        · simp [Units.smul_def, inv_mul_cancel₀ hv0']
        · simp [Units.smul_def]
      have hc : (a1_surj ⟨mkMap v, hp⟩).choose = (v.1 0)⁻¹ * v.1 1 :=
        ((a1_surj ⟨mkMap v, hp⟩).choose_spec.2 _ heq).symm
      rwa [← hc]
    · rintro ⟨⟨u, hu0⟩, hw, rfl⟩
      have hv0 : u.1 0 ≠ 0 := hu0
      have hp : mkMap u ∈ A1 := fun h => hv0 (by simpa using h u.1 u.2 rfl)
      refine ⟨hp, ?_⟩
      have heq : a1Pt ((u.1 0)⁻¹ * u.1 1) = ⟨mkMap u, hp⟩ := by
        apply Subtype.ext; dsimp [a1Pt, mkMap]; rw [Projectivization.mk_eq_mk_iff]
        refine ⟨(Units.mk0 (u.1 0) hv0)⁻¹, ?_⟩
        ext i; fin_cases i
        · simp [Units.smul_def, inv_mul_cancel₀ hv0]
        · simp [Units.smul_def]
      have hc : (a1_surj ⟨mkMap u, hp⟩).choose = (u.1 0)⁻¹ * u.1 1 :=
        ((a1_surj ⟨mkMap u, hp⟩).choose_spec.2 _ heq).symm
      change (a1_surj ⟨mkMap u, hp⟩).choose ∈ W
      rw [hc]; exact hw
  rw [hsub]
  exact hU0_open.isOpenMap_subtype_val _ (hW.preimage hcont_chart)

def p2Chart : C(ℂ × ℂ, P2) :=
  ⟨fun z => ⟨Projectivization.mk ℂ ![1, z.1, z.2] (fun h => one_ne_zero (congr_fun h 0)), trivial⟩,
   by
    let liftMap : ℂ × ℂ → {v : Fin 3 → ℂ // v ≠ 0} :=
      fun z => ⟨![1, z.1, z.2], fun h => one_ne_zero (congr_fun h 0)⟩
    have hlift : Continuous liftMap := Continuous.subtype_mk
      (continuous_pi fun j => by
        fin_cases j
        · exact continuous_const
        · exact continuous_fst
        · exact continuous_snd) _
    exact Continuous.subtype_mk (continuous_coinduced_rng.comp hlift) _⟩

lemma analytic_tendsto_gSeq :
    ∃ (cfs : ℕ → C(A1, P2)) (cf : C(A1, P2)),
      (∀ (i : ℕ) (x : A1), cfs i x = (gSeq i).1 x) ∧
      (∀ x : A1, cf x = gLim.1 x) ∧
      Filter.Tendsto cfs Filter.atTop (nhds cf) := by
  let coordMap : C(A1, ℂ) := ⟨fun x => (a1_surj x).choose, continuous_a1Coord⟩
  let hMap : ℂ → C(A1, ℂ × ℂ) := fun a =>
    ⟨fun x => (2 * coordMap x, coordMap x ^ 2 - a * coordMap x),
     by fun_prop⟩
  refine ⟨fun i => p2Chart.comp (hMap (epsSeq i)), p2Chart.comp (hMap 0),
    fun i x => rfl,
    fun x => Subtype.ext (by dsimp [p2Chart, hMap, coordMap]; exact (gLim_apply x).symm), ?_⟩
  have hpost : Continuous (fun f : C(A1, ℂ × ℂ) => p2Chart.comp f) :=
    ContinuousMap.continuous_postcomp p2Chart
  refine (hpost.tendsto (hMap 0)).comp ?_
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := (hK.image coordMap.continuous).isBounded.subset_closedBall (0 : ℂ)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  filter_upwards [Filter.eventually_gt_atTop ⌈M / ε⌉₊] with i hi x hx
  have hxM : ‖coordMap x‖ ≤ M := by
    have h1 : ‖coordMap x‖ ≤ R := by
      simpa using hR ⟨x, hx, rfl⟩
    exact h1.trans (le_max_left R 1)
  have hdist : dist (hMap 0 x) (hMap (epsSeq i) x) = ‖epsSeq i‖ * ‖coordMap x‖ := by
    simp only [hMap, ContinuousMap.coe_mk, Prod.dist_eq, dist_self]
    have hd : dist (coordMap x ^ 2 - 0 * coordMap x)
        (coordMap x ^ 2 - epsSeq i * coordMap x) = ‖epsSeq i‖ * ‖coordMap x‖ := by
      rw [dist_eq_norm]
      have : (coordMap x ^ 2 - 0 * coordMap x) - (coordMap x ^ 2 - epsSeq i * coordMap x) =
          epsSeq i * coordMap x := by ring
      rw [this, norm_mul]
    rw [hd]; exact max_eq_right (by positivity)
  rw [hdist]
  have heps : ‖epsSeq i‖ = ((i : ℝ) + 1)⁻¹ := by
    have hcast : epsSeq i = (((i : ℝ) + 1 : ℝ) : ℂ)⁻¹ := by simp [epsSeq]
    rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heps]
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hMe : M / ε < (i : ℝ) + 1 := by
    have h1 : M / ε ≤ (⌈M / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈M / ε⌉₊ : ℝ) < (i : ℝ) := by exact_mod_cast hi
    linarith
  calc ((i : ℝ) + 1)⁻¹ * ‖coordMap x‖ ≤ ((i : ℝ) + 1)⁻¹ * M :=
        mul_le_mul_of_nonneg_left hxM (inv_nonneg.mpr hi_pos.le)
    _ = M / ((i : ℝ) + 1) := by ring
    _ < ε := by
        rw [div_lt_iff₀ hi_pos]
        have := (div_lt_iff₀ hε).mp hMe
        linarith

/-! ### Section 4B: Every `graphClosure (gSeq i)` in `ℙ^5(ℂ)` has projective degree `3` -/

lemma cubic_monomial_decomp : ∀ (k p q : ℕ), p + q = 3 * k →
    ∃ a b c e : ℕ, a + b + c + e = k ∧
      3 * a + 2 * b + c = p ∧ b + 2 * c + 3 * e = q := by
  intro k
  induction k with
  | zero =>
    intro p q hpq
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    exact ⟨0, 0, 0, 0, rfl, by omega, by omega⟩
  | succ k ih =>
    intro p q hpq
    by_cases hp3 : 3 ≤ p
    · obtain ⟨a, b, c, e, h1, h2, h3⟩ := ih (p - 3) q (by omega)
      exact ⟨a + 1, b, c, e, by omega, by omega, by omega⟩
    · by_cases hp2 : p = 2
      · obtain ⟨a, b, c, e, h1, h2, h3⟩ := ih 0 (q - 1) (by omega)
        exact ⟨a, b + 1, c, e, by omega, by omega, by omega⟩
      · by_cases hp1 : p = 1
        · obtain ⟨a, b, c, e, h1, h2, h3⟩ := ih 0 (q - 2) (by omega)
          exact ⟨a, b, c + 1, e, by omega, by omega, by omega⟩
        · have hp0 : p = 0 := by omega
          obtain ⟨a, b, c, e, h1, h2, h3⟩ := ih 0 (q - 3) (by omega)
          exact ⟨a, b, c, e + 1, by omega, by omega, by omega⟩

lemma segreVec_12 (v : Fin 2 → ℂ) (w : Fin 3 → ℂ) :
    segreVec v w = ![v 0 * w 0, v 0 * w 1, v 0 * w 2, v 1 * w 0, v 1 * w 1, v 1 * w 2] := by
  ext k; fin_cases k <;> rfl

lemma hasProjectiveDegree_gSeq (i : ℕ) :
    HasProjectiveDegree (graphClosure (gSeq i)) 3 := by
  let a : ℂ := epsSeq i
  let s : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  let t : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  let cub : Fin 6 → MvPolynomial (Fin 2) ℂ :=
    ![s ^ 3,
      MvPolynomial.C 2 * s ^ 2 * t,
      s * t ^ 2 - MvPolynomial.C a * s ^ 2 * t,
      s ^ 2 * t,
      MvPolynomial.C 2 * s * t ^ 2,
      t ^ 3 - MvPolynomial.C a * s * t ^ 2]
  have hcub_hom : ∀ j : Fin 6, (cub j).IsHomogeneous 3 := by
    have hs : s.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 0
    have ht : t.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 1
    have hs2t : (s ^ 2 * t).IsHomogeneous 3 := (hs.pow 2).mul ht
    have hst2 : (s * t ^ 2).IsHomogeneous 3 := by
      simpa using hs.mul (ht.pow 2)
    intro j; fin_cases j
    · exact hs.pow 3
    · have hm := (MvPolynomial.isHomogeneous_C (Fin 2) (2 : ℂ)).mul hs2t; rw [zero_add] at hm; simpa [cub, mul_assoc] using hm
    · refine hst2.sub ?_
      simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (Fin 2) a).mul hs2t
    · exact hs2t
    · have hm := (MvPolynomial.isHomogeneous_C (Fin 2) (2 : ℂ)).mul hst2; rw [zero_add] at hm; simpa [cub, mul_assoc] using hm
    · refine (ht.pow 3).sub ?_
      simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (Fin 2) a).mul hst2
  let pull : MvPolynomial (Fin 6) ℂ →+* MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C cub
  have hpull_hom : ∀ {k : ℕ} {F : MvPolynomial (Fin 6) ℂ},
      F.IsHomogeneous k → (pull F).IsHomogeneous (3 * k) :=
    fun hF => isHomogeneous_eval₂Hom hcub_hom hF
  have hpull_eval : ∀ (F : MvPolynomial (Fin 6) ℂ) (u : Fin 2 → ℂ),
      MvPolynomial.eval u (pull F) =
        MvPolynomial.eval (fun j => MvPolynomial.eval u (cub j)) F := by
    intro F u
    induction F using MvPolynomial.induction_on with
    | C c => simp [pull]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp]; simp [pull]
  have hcub_segre : ∀ z : ℂ,
      (fun j => MvPolynomial.eval ![1, z] (cub j)) = segreVec ![1, z] (gVec a z) := by
    intro z
    rw [segreVec_12]
    ext j; fin_cases j <;> simp [cub, s, t, gVec] <;> ring
  have hhilb : ∀ k : ℕ, hilbertFunc 5 (graphClosure (gSeq i)) k = 3 * k + 1 := by
    intro k
    let Φ : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ k →ₗ[ℂ]
        MvPolynomial.homogeneousSubmodule (Fin 2) ℂ (3 * k) :=
      { toFun := fun F => ⟨pull F.1, hpull_hom F.2⟩
        map_add' := fun F₁ F₂ => Subtype.ext (map_add pull F₁.1 F₂.1)
        map_smul' := fun c F₁ => Subtype.ext (by simp [pull, Algebra.smul_def]) }
    have hker : LinearMap.ker Φ = homogVanishingSubmodule 5 (graphClosure (gSeq i)) k := by
      ext ⟨F, hF⟩
      have hFh : F.IsHomogeneous k := hF
      simp only [LinearMap.mem_ker, Subtype.ext_iff]
      constructor
      · intro hp0
        let CF : Set (ProjSpace 5) := {z | homogVanishes F z}
        have hsub : graphClosure (gSeq i) ⊆ CF := by
          intro z hz
          refine Set.mem_sInter.mp hz CF ⟨isZariskiClosed_single F hFh, ?_⟩
          rintro _ ⟨x, v, hv, w, hw, hvw, hmkv, hmkw, rfl⟩
          let z0 : ℂ := (a1_surj x).choose
          have hx0 : a1Pt z0 = x := (a1_surj x).choose_spec.1
          have hrv : Projectivization.mk ℂ v hv =
              Projectivization.mk ℂ ![1, z0] (a1Vec_ne_zero z0) :=
            hmkv.trans (congr_arg Subtype.val hx0).symm
          have hrw : Projectivization.mk ℂ w hw =
              Projectivization.mk ℂ (gVec a z0) (gVec_ne_zero a z0) := hmkw
          rw [Projectivization.mk_eq_mk_iff] at hrv hrw
          obtain ⟨cv, hcv⟩ := hrv
          obtain ⟨cw, hcw⟩ := hrw
          have hseg_sm : segreVec v w =
              ((cv : ℂ) * (cw : ℂ)) • segreVec ![1, z0] (gVec a z0) := by
            rw [← hcv, ← hcw, segreVec_12, segreVec_12]
            ext j; fin_cases j <;> (simp [Units.smul_def]; ring)
          have hev1 : MvPolynomial.eval (segreVec ![1, z0] (gVec a z0)) F =
              MvPolynomial.eval ![1, z0] (pull F) := by
            rw [← hcub_segre, hpull_eval]
          change homogVanishes F _
          rw [homogVanishes_iff hFh hvw, hseg_sm, isHomogeneous_eval_smul hFh, hev1]
          change _ * MvPolynomial.eval ![1, z0] (pull F) = 0
          have hp0' : pull F = 0 := hp0; rw [hp0', map_zero _, mul_zero]
        exact fun z hz => hsub hz
      · intro hvan
        apply mvPoly_eq_zero_of_eval_ne_zero
        intro u hu
        let z0 : ℂ := (u 0)⁻¹ * u 1
        have hu_eq : u = u 0 • ![1, z0] := by
          ext j; fin_cases j
          · simp
          · simp [z0, mul_inv_cancel_left₀ (hu 0)]
        change MvPolynomial.eval u (pull F) = 0
        rw [hu_eq, isHomogeneous_eval_smul (hpull_hom hFh), hpull_eval, hcub_segre]
        have hseg_ne : segreVec ![1, z0] (gVec a z0) ≠ 0 := by
          rw [segreVec_12]; intro h; exact one_ne_zero (α := ℂ) (by simpa [gVec] using congr_fun h 0)
        have hmem_gr : Projectivization.mk ℂ (segreVec ![1, z0] (gVec a z0)) hseg_ne ∈
            graphClosure (gSeq i) := by
          refine Set.mem_sInter.mpr fun Z ⟨_, hZ⟩ => hZ ?_
          refine ⟨a1Pt z0, ![1, z0], a1Vec_ne_zero z0, gVec a z0, gVec_ne_zero a z0,
            hseg_ne, rfl, ?_, rfl⟩
          simp [gSeq, gMorAux, a, a1_coord_eq]
        have hv0' : MvPolynomial.eval (segreVec ![1, z0] (gVec a z0)) F = 0 := hvan _ hmem_gr _ hseg_ne rfl
        rw [hv0', mul_zero]
    have hsurj : Function.Surjective Φ := by
      let L0 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 0
      let L1 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 3
      let L2 : MvPolynomial (Fin 6) ℂ := MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.X 4
      let L3 : MvPolynomial (Fin 6) ℂ :=
        MvPolynomial.X 5 + MvPolynomial.C (a * 2⁻¹) * MvPolynomial.X 4
      have hL0 : L0.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 0
      have hL1 : L1.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 3
      have hL2 : L2.IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 6) (2⁻¹ : ℂ)).mul
          (MvPolynomial.isHomogeneous_X ℂ 4)
      have hL3 : L3.IsHomogeneous 1 := by
        refine (MvPolynomial.isHomogeneous_X ℂ 5).add ?_
        simpa using (MvPolynomial.isHomogeneous_C (Fin 6) (a * 2⁻¹)).mul
          (MvPolynomial.isHomogeneous_X ℂ 4)
      have hpL0 : pull L0 = s ^ 3 := by simp [pull, L0, cub]
      have hpL1 : pull L1 = s ^ 2 * t := by simp [pull, L1, cub]
      have hpL2 : pull L2 = s * t ^ 2 := by
        simp only [pull, L2, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', cub, Matrix.cons_val]
        calc MvPolynomial.C (2⁻¹ : ℂ) * (MvPolynomial.C 2 * s * t ^ 2)
            = (MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.C 2) * s * t ^ 2 := by ring
          _ = MvPolynomial.C ((2⁻¹ : ℂ) * 2) * s * t ^ 2 := by rw [← MvPolynomial.C_mul]
          _ = s * t ^ 2 := by norm_num
      have hpL3 : pull L3 = t ^ 3 := by
        have hca : (MvPolynomial.C (a * 2⁻¹) : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C 2 =
            MvPolynomial.C a := by
          rw [← MvPolynomial.C_mul]; congr 1; ring
        have hpl : pull L3 = (t ^ 3 - MvPolynomial.C a * s * t ^ 2) +
            (MvPolynomial.C (a * 2⁻¹) * MvPolynomial.C 2) * s * t ^ 2 := by
          simp only [pull, L3, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
            cub, Matrix.cons_val]; ring
        rw [hpl, hca]; ring
      rintro ⟨G, hG⟩
      have hGh : G.IsHomogeneous (3 * k) := hG
      have hmon : ∀ (p q : ℕ), p + q = 3 * k →
          ∃ M ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ k,
            pull M = s ^ p * t ^ q := by
        intro p q hpq
        obtain ⟨ca, cb, cc, ce, hsum, hp, hq⟩ := cubic_monomial_decomp k p q hpq
        refine ⟨L0 ^ ca * L1 ^ cb * L2 ^ cc * L3 ^ ce, ?_, ?_⟩
        · rw [MvPolynomial.mem_homogeneousSubmodule]
          have := (((hL0.pow ca).mul (hL1.pow cb)).mul (hL2.pow cc)).mul (hL3.pow ce)
          convert this using 1; omega
        · simp only [map_mul, map_pow, hpL0, hpL1, hpL2, hpL3]
          calc (s ^ 3) ^ ca * (s ^ 2 * t) ^ cb * (s * t ^ 2) ^ cc * (t ^ 3) ^ ce
              = s ^ (3 * ca + 2 * cb + cc) * t ^ (cb + 2 * cc + 3 * ce) := by ring
            _ = s ^ p * t ^ q := by rw [hp, hq]
      have hsp : ∀ u : G.support,
          ∃ Mu : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ k,
            Φ Mu = ⟨MvPolynomial.monomial u.1 (G.coeff u.1), by
              rw [MvPolynomial.mem_homogeneousSubmodule]
              intro s hs
              have hsu : s = u.1 := by
                by_contra hne; exact hs (by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)])
              rw [hsu]
              exact hGh (MvPolynomial.mem_support_iff.mp u.2)⟩ := by
        intro ⟨u, hu⟩
        have hdeg : u 0 + u 1 = 3 * k := by
          have := hGh (MvPolynomial.mem_support_iff.mp hu)
          have h0 := isHomogeneous_fin_sum hGh hu
          rwa [Fin.sum_univ_two] at h0
        obtain ⟨M, hM, hpM⟩ := hmon (u 0) (u 1) hdeg
        refine ⟨G.coeff u • ⟨M, hM⟩, Subtype.ext ?_⟩
        change pull (G.coeff u • M) = MvPolynomial.monomial u (G.coeff u)
        have hcc : pull (MvPolynomial.C (G.coeff u)) = MvPolynomial.C (G.coeff u) := by
          simp [pull]
        have hpr : u.prod (fun i e => (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) ^ e) =
            s ^ u 0 * t ^ u 1 := by
          rw [Finsupp.prod_fintype u _ (fun _ => pow_zero _), Fin.prod_univ_two]
        rw [Algebra.smul_def, map_mul, show pull ((algebraMap ℂ _) (G.coeff u)) = MvPolynomial.C (G.coeff u) from hcc, hpM, MvPolynomial.monomial_eq, hpr]
      refine ⟨∑ u ∈ G.support.attach, (hsp u).choose, ?_⟩
      rw [map_sum]
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, (hsp _).choose_spec]
      conv_rhs => rw [G.as_sum, ← Finset.sum_attach G.support]
    have heq_fin : hilbertFunc 5 (graphClosure (gSeq i)) k =
        Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ (3 * k)) := by
      dsimp [hilbertFunc]
      rw [← hker]
      exact LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective Φ hsurj)
    rw [heq_fin, finrank_binary_homog]
  refine ⟨3 * Polynomial.X + 1, Filter.Eventually.of_forall fun k => ?_, ?_⟩
  · rw [hhilb]; simp [Nat.cast_add, Nat.cast_mul]
  · have hdeg : (3 * Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
    have hlc : (3 * Polynomial.X + 1 : Polynomial ℚ).leadingCoeff = 3 := by
      rw [Polynomial.leadingCoeff, hdeg]
      have h3 : (3 : Polynomial ℚ) = Polynomial.C 3 := rfl
      have h1 : (1 : Polynomial ℚ) = Polynomial.C 1 := rfl
      rw [h3, h1, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        Polynomial.coeff_C_of_ne_zero one_ne_zero]
      norm_num
    rw [hdeg, hlc]; norm_num

lemma seqConverges_gSeq : SeqConverges A1 P2 gSeq gLim :=
  ⟨analytic_tendsto_gSeq, 3, fun i => ⟨3, le_rfl, hasProjectiveDegree_gSeq i⟩⟩

/-! ### Section 4C: No `gSeq i` lifts through `π : YQuad → P2` -/

lemma dehomog_poly (F : MvPolynomial (Fin 2) ℂ) :
    ∃ p : Polynomial ℂ, ∀ t : ℂ, p.eval t = MvPolynomial.eval ![1, t] F :=
  ⟨MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] F, fun t => by
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
    | mul_X f j hf => fin_cases j <;> (simp only [map_mul, Polynomial.eval_mul, hf]; simp)⟩

lemma zariskiOpen_A1_cofinite' {U : Set (ProjSpace 1)} (hU : IsZariskiOpenIn A1 U)
    {t₀ : ℂ} (ht₀ : (a1Pt t₀).1 ∈ U) :
    {t : ℂ | (a1Pt t).1 ∉ U}.Finite := by
  obtain ⟨_, C, ⟨S, hS, rfl⟩, rfl⟩ := hU
  have hnot : (a1Pt t₀).1 ∉ {x | ∀ F ∈ S, homogVanishes F x} := ht₀.2
  change ¬ ∀ F ∈ S, homogVanishes F _ at hnot; push Not at hnot
  obtain ⟨F, hFS, hnF⟩ := hnot
  obtain ⟨d, hd⟩ := hS F hFS
  obtain ⟨p, hp⟩ := dehomog_poly F
  have hp_ne : p ≠ 0 := fun hp0 => hnF ((homogVanishes_iff hd (a1Vec_ne_zero t₀)).mpr (by
    rw [← hp, hp0, Polynomial.eval_zero]))
  exact (p.roots.toFinset.finite_toSet).subset fun t ht => by
    have ht' : ∀ F ∈ S, homogVanishes F (a1Pt t).1 := by
      by_contra hnc; exact ht ⟨(a1Pt t).2, hnc⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
      Polynomial.IsRoot, hp]
    exact ht' F hFS ![1, t] (a1Vec_ne_zero t) rfl

lemma poly_eq_of_cofinite_eq {p q : Polynomial ℂ} {E : Set ℂ} (hE : E.Finite)
    (heq : ∀ t : ℂ, t ∉ E → p.eval t = q.eval t) : p = q := by
  by_contra hne
  have hsub : Eᶜ ⊆ ((p - q).roots.toFinset : Set ℂ) := fun t ht => by
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
      Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    exact heq t ht
  exact (Set.infinite_univ.sdiff hE) (((p - q).roots.toFinset.finite_toSet).subset
    (fun t ht => hsub ht.2))

lemma gSeq_not_in_range (i : ℕ) (f : Mor A1 YQuad) : postcompMor piMor f ≠ gSeq i := by
  intro heq
  let a : ℂ := epsSeq i
  have hpt : ∀ t : ℂ, (piMor.1 (f.1 (a1Pt t))).1 =
      Projectivization.mk ℂ (gVec a t) (gVec_ne_zero a t) := by
    intro t
    have := congr_arg (fun m : Mor A1 P2 => (m.1 (a1Pt t)).1) heq
    simpa [postcompMor, gSeq, gMorAux, a, a1_coord_eq] using this
  -- Every local homogeneous representation `F` of `f` has `F_0(1, t) ≠ 0` on its chart!
  have hloc : ∀ t₀ : ℂ, ∃ (E : Set ℂ) (p : Fin 4 → Polynomial ℂ),
      E.Finite ∧ t₀ ∉ E ∧
      ∀ t : ℂ, t ∉ E → (p 0).eval t ≠ 0 ∧
        ∃ hw : (fun j => (p j).eval t) ≠ 0,
          Projectivization.mk ℂ (fun j => (p j).eval t) hw = (f.1 (a1Pt t)).1 := by
    intro t₀
    obtain ⟨U, d, F, hU, ht₀, _, hrep⟩ := f.2 (a1Pt t₀)
    refine ⟨{t | (a1Pt t).1 ∉ U}, fun j => (dehomog_poly (F j)).choose,
      zariskiOpen_A1_cofinite' hU ht₀, fun h => h ht₀, fun t ht => ?_⟩
    have hpeq : (fun j => ((dehomog_poly (F j)).choose).eval t) =
        (fun j => MvPolynomial.eval ![1, t] (F j)) :=
      funext fun j => (dehomog_poly (F j)).choose_spec t
    have htU : (a1Pt t).1 ∈ U := by_contra fun hn => ht hn
    obtain ⟨hw, hmk⟩ := hrep (a1Pt t) htU ![1, t] (a1Vec_ne_zero t) rfl
    have hw' : (fun j => ((dehomog_poly (F j)).choose).eval t) ≠ 0 := hpeq.symm ▸ hw
    have hy : Projectivization.mk ℂ (fun j => MvPolynomial.eval ![1, t] (F j)) hw ∈ YQuad :=
      hmk.symm ▸ (f.1 (a1Pt t)).2
    have hfeq : f.1 (a1Pt t) = ⟨_, hy⟩ := Subtype.ext hmk.symm
    have hpi := hpt t
    rw [hfeq] at hpi; dsimp [piMor] at hpi
    rw [piFun_mk, Projectivization.mk_eq_mk_iff] at hpi
    obtain ⟨c, hc⟩ := hpi
    have hp0 : MvPolynomial.eval ![1, t] (F 0) ≠ 0 := by
      have h0 : MvPolynomial.eval ![1, t] (F 0) = (c : ℂ) := by
        simpa [piVec, gVec, Units.smul_def] using (congr_fun hc 0).symm
      rw [h0]; exact c.ne_zero
    refine ⟨by rwa [congr_fun hpeq 0], hw', ?_⟩
    rw [← hmk, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by simpa using hpeq.symm⟩
  -- Deduce global polynomials `P₁, P₂ ∈ ℂ[X]` with `(f (a1Pt t)) = [1 : P₁(t) : P₂(t) : P₁(t)P₂(t)]`!
  obtain ⟨E₀, p₀, hE₀, ht0_nmem, hp₀⟩ := hloc 0
  have hp00_ne : p₀ 0 ≠ 0 := fun h => (hp₀ 0 ht0_nmem).1 (by simp [h])
  have hdiv : ∀ j : Fin 4, ∃ P : Polynomial ℂ, p₀ j = P * p₀ 0 := by
    intro j
    let g := EuclideanDomain.gcd (p₀ 0) (p₀ j)
    have hg0 : g ∣ p₀ 0 := EuclideanDomain.gcd_dvd_left _ _
    have hgj : g ∣ p₀ j := EuclideanDomain.gcd_dvd_right _ _
    have hg_ne : g ≠ 0 := fun h => hp00_ne (by rw [h] at hg0; exact zero_dvd_iff.mp hg0)
    obtain ⟨s, hs⟩ := hg0
    obtain ⟨r, hr⟩ := hgj
    have hs_ne : s ≠ 0 := fun h => hp00_ne (by simp [hs, h])
    have hcop : IsCoprime s r := by
      refine ⟨EuclideanDomain.gcdA (p₀ 0) (p₀ j), EuclideanDomain.gcdB (p₀ 0) (p₀ j), ?_⟩
      apply mul_left_cancel₀ hg_ne
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (p₀ 0) (p₀ j)
      calc g * (EuclideanDomain.gcdA (p₀ 0) (p₀ j) * s + EuclideanDomain.gcdB (p₀ 0) (p₀ j) * r)
          = (g * s) * EuclideanDomain.gcdA (p₀ 0) (p₀ j) +
            (g * r) * EuclideanDomain.gcdB (p₀ 0) (p₀ j) := by ring
        _ = g := by rw [← hs, ← hr, ← hbez]
        _ = g * 1 := (mul_one g).symm
    have hs_deg : s.degree = 0 := by
      by_contra hnd
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root s hnd
      have hrz : r.eval z ≠ 0 := by
        obtain ⟨u, v, huv⟩ := hcop
        intro hr0
        have := congr_arg (Polynomial.eval z) huv
        simp [Polynomial.IsRoot.def.mp hz, hr0] at this
      obtain ⟨Ez, pz, hEz, hzn, hpz⟩ := hloc z
      have hpoly : r * pz 0 = s * pz j := by
        apply poly_eq_of_cofinite_eq (hE₀.union hEz)
        intro t ht
        have ht0 : t ∉ E₀ := fun h => ht (Or.inl h)
        have htz : t ∉ Ez := fun h => ht (Or.inr h)
        obtain ⟨hp0t, hw0, hmk0⟩ := hp₀ t ht0
        obtain ⟨_, hwz, hmkz⟩ := hpz t htz
        have hrel := hmk0.trans hmkz.symm
        rw [Projectivization.mk_eq_mk_iff] at hrel
        obtain ⟨c, hc⟩ := hrel
        have hc0 : (p₀ 0).eval t = (c : ℂ) * (pz 0).eval t := (congr_fun hc 0).symm
        have hcj : (p₀ j).eval t = (c : ℂ) * (pz j).eval t := (congr_fun hc j).symm
        have hgt : g.eval t ≠ 0 := fun hg0t => hp0t (by simp [hs, hg0t])
        apply mul_left_cancel₀ hgt
        have h1 : g.eval t * r.eval t = (p₀ j).eval t := by simp [hr]
        have h2 : g.eval t * s.eval t = (p₀ 0).eval t := by simp [hs]
        simp only [Polynomial.eval_mul]
        calc g.eval t * (r.eval t * (pz 0).eval t)
            = (g.eval t * r.eval t) * (pz 0).eval t := by ring
          _ = (c : ℂ) * (pz j).eval t * (pz 0).eval t := by rw [h1, hcj]
          _ = (g.eval t * s.eval t) * (pz j).eval t := by rw [h2, hc0]; ring
          _ = g.eval t * (s.eval t * (pz j).eval t) := by ring
      have hevz := congr_arg (Polynomial.eval z) hpoly
      simp only [Polynomial.eval_mul, Polynomial.IsRoot.def.mp hz, zero_mul] at hevz
      exact mul_ne_zero hrz (hpz z hzn).1 hevz
    have hc : s = Polynomial.C (s.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hs_deg
    let c : ℂ := s.coeff 0
    have hc_ne : c ≠ 0 := fun h => hs_ne (hc.trans (by rw [show s.coeff 0 = 0 from h, map_zero]))
    refine ⟨Polynomial.C c⁻¹ * r, ?_⟩
    rw [hr, hs, hc]
    calc g * r = Polynomial.C (c⁻¹ * c) * g * r := by simp [inv_mul_cancel₀ hc_ne]
      _ = Polynomial.C c⁻¹ * r * (g * Polynomial.C c) := by rw [Polynomial.C_mul]; ring
  obtain ⟨P₁, hP₁⟩ := hdiv 1
  obtain ⟨P₂, hP₂⟩ := hdiv 2
  obtain ⟨P₃, hP₃⟩ := hdiv 3
  have hsum : P₁ + P₂ = Polynomial.C 2 * Polynomial.X := by
    apply poly_eq_of_cofinite_eq hE₀
    intro t ht
    obtain ⟨hp0t, hw0, hmk0⟩ := hp₀ t ht
    have hy : Projectivization.mk ℂ (fun j => (p₀ j).eval t) hw0 ∈ YQuad :=
      hmk0.symm ▸ (f.1 (a1Pt t)).2
    have hfeq : f.1 (a1Pt t) = ⟨_, hy⟩ := Subtype.ext hmk0.symm
    have hpi := hpt t
    rw [hfeq] at hpi; dsimp [piMor] at hpi
    rw [piFun_mk, Projectivization.mk_eq_mk_iff] at hpi
    obtain ⟨c, hc⟩ := hpi
    have hc0 : (p₀ 0).eval t = (c : ℂ) := by simpa [piVec, gVec, Units.smul_def] using (congr_fun hc 0).symm
    have hc1 : (p₀ 1).eval t + (p₀ 2).eval t = (c : ℂ) * (2 * t) := by
      simpa [piVec, gVec, Units.smul_def] using (congr_fun hc 1).symm
    rw [hP₁, hP₂] at hc1
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, hc0] at hc1 ⊢
    apply mul_right_cancel₀ (hc0 ▸ hp0t : (c : ℂ) ≠ 0)
    linear_combination hc1
  have hprod : P₁ * P₂ = Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X := by
    apply poly_eq_of_cofinite_eq hE₀
    intro t ht
    obtain ⟨hp0t, hw0, hmk0⟩ := hp₀ t ht
    have hy : Projectivization.mk ℂ (fun j => (p₀ j).eval t) hw0 ∈ YQuad :=
      hmk0.symm ▸ (f.1 (a1Pt t)).2
    have hq := (mem_YQuad_iff hw0).mp hy
    have hfeq : f.1 (a1Pt t) = ⟨_, hy⟩ := Subtype.ext hmk0.symm
    have hpi := hpt t
    rw [hfeq] at hpi; dsimp [piMor] at hpi
    rw [piFun_mk, Projectivization.mk_eq_mk_iff] at hpi
    obtain ⟨c, hc⟩ := hpi
    have hc0 : (p₀ 0).eval t = (c : ℂ) := by simpa [piVec, gVec, Units.smul_def] using (congr_fun hc 0).symm
    have hc2 : (p₀ 3).eval t = (c : ℂ) * (t ^ 2 - a * t) := by
      simpa [piVec, gVec, Units.smul_def] using (congr_fun hc 2).symm
    rw [hP₁, hP₂, hP₃] at hq
    rw [hP₃] at hc2
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, hc0] at hq hc2 ⊢
    have hc_ne : (c : ℂ) ≠ 0 := hc0 ▸ hp0t
    have h3eq : P₃.eval t = t ^ 2 - a * t :=
      mul_right_cancel₀ hc_ne (by linear_combination hc2)
    have h12eq : P₁.eval t * P₂.eval t = P₃.eval t :=
      mul_right_cancel₀ (pow_ne_zero 2 hc_ne) (by linear_combination -hq)
    exact h12eq.trans h3eq
  have hdisc : (P₁ - P₂) ^ 2 = Polynomial.C (4 * a) * Polynomial.X := by
    calc (P₁ - P₂) ^ 2 = (P₁ + P₂) ^ 2 - Polynomial.C 4 * (P₁ * P₂) := by
          have h4 : (Polynomial.C 4 : Polynomial ℂ) = 4 := map_ofNat Polynomial.C 4
          rw [h4]; ring
      _ = (Polynomial.C 2 * Polynomial.X) ^ 2 -
          Polynomial.C 4 * (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X) := by
          rw [hsum, hprod]
      _ = Polynomial.C (4 * a) * Polynomial.X := by
          rw [map_mul Polynomial.C 4 a]
          have h2 : (Polynomial.C 2 : Polynomial ℂ) = 2 := map_ofNat Polynomial.C 2
          have h4 : (Polynomial.C 4 : Polynomial ℂ) = 4 := map_ofNat Polynomial.C 4
          rw [h2, h4]; ring
  have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) (epsSeq_ne_zero i)
  have hrhs_deg : (Polynomial.C (4 * a) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul h4a, Polynomial.natDegree_X]
  have hlhs_deg : ((P₁ - P₂) ^ 2).natDegree = 2 * (P₁ - P₂).natDegree :=
    Polynomial.natDegree_pow (P₁ - P₂) 2
  have hpar : 2 * (P₁ - P₂).natDegree = 1 := by rw [← hlhs_deg, hdisc, hrhs_deg]
  omega

/-! ### Section 5: Disproof of `OMA.S_mo_426154.main` -/

theorem disproof : ¬ (type_of% @OMA.S_mo_426154.main) := by
  intro hmain
  have hopen := hmain 1 3 2 Xbar1 A1 1 YQuad GSym actGSym P2 piMor (postcompMor piMor)
    isProjectiveClosure_A1 isSmoothOfDim_A1 isAffineVariety_A1 isProjectiveVariety_YQuad
    isAlgebraicAction_GSym isQuotientVariety_symSq (isPostcompMap_postcompMor piMor)
  let _ : TopologicalSpace (Mor A1 YQuad) := boundedDegreeTopology A1 YQuad
  let _ : TopologicalSpace (Mor A1 P2) := boundedDegreeTopology A1 P2
  have hrange_open : IsOpen (postcompMor piMor '' (Set.univ : Set (Mor A1 YQuad))) :=
    hopen Set.univ isOpen_univ
  have hgLim_mem : gLim ∈ postcompMor piMor '' (Set.univ : Set (Mor A1 YQuad)) :=
    ⟨diagMor, trivial, rfl⟩
  have hev : ∀ᶠ i : ℕ in Filter.atTop,
      gSeq i ∈ postcompMor piMor '' (Set.univ : Set (Mor A1 YQuad)) :=
    hrange_open gSeq gLim hgLim_mem seqConverges_gSeq
  obtain ⟨i, f, _, hfi⟩ := hev.exists
  exact gSeq_not_in_range i f hfi

end

end Mo426154Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426154.main) :=
  Mo426154Disproof.disproof
