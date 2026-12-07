import OMAStatements.S_mo_346266
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Units
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

namespace OMA.P_mo_346266

open OMA.S_mo_346266

/-! ## Section 1: Paths in finite acyclic quivers -/

section Paths

variable {V : Type} [Quiver.{0} V]

@[simp] lemma path_nil_comp {u v : V} (p : Quiver.Path u v) :
    (Quiver.Path.nil : Quiver.Path u u).comp p = p := by
  induction p with
  | nil => rfl
  | cons p a ih => simp [Quiver.Path.comp_cons, ih]

lemma path_split_at {u v : V} :
    ∀ (p : Quiver.Path u v) (k : ℕ), k ≤ p.length →
      ∃ (w : V) (p₁ : Quiver.Path u w) (p₂ : Quiver.Path w v),
        p₁.comp p₂ = p ∧ p₁.length = k
  | .nil, k, hk => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact ⟨u, .nil, .nil, rfl, rfl⟩
  | .cons p' a, k, hk => by
    simp only [Quiver.Path.length_cons] at hk
    by_cases hke : k = p'.length + 1
    · exact ⟨_, p'.cons a, .nil, rfl, hke.symm⟩
    · obtain ⟨w, p₁, p₂, hcomp, hlen⟩ := path_split_at p' k (by omega)
      exact ⟨w, p₁, p₂.cons a, by simpa [Quiver.Path.comp_cons] using congrArg (fun q => q.cons a) hcomp, hlen⟩

lemma path_cycle_of_eq {u w₁ w₂ : V} (p₁ : Quiver.Path u w₁) (p₂ : Quiver.Path w₁ w₂)
    (hw : w₁ = w₂) (hpos : 0 < p₂.length) (hA : IsAcyclic V) : False := by
  subst hw
  have := hA w₁ p₂
  omega

lemma path_length_lt_card [Fintype V] (hA : IsAcyclic V) {u v : V} (p : Quiver.Path u v) :
    p.length < Fintype.card V := by
  by_contra hge
  push Not at hge
  let sp : ∀ i : Fin (p.length + 1),
      ∃ (w : V) (p₁ : Quiver.Path u w) (p₂ : Quiver.Path w v),
        p₁.comp p₂ = p ∧ p₁.length = i.1 :=
    fun i => path_split_at p i.1 (Nat.lt_succ_iff.mp i.2)
  have hlt : Fintype.card V < Fintype.card (Fin (p.length + 1)) := by
    simp; omega
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (sp i).choose) hlt
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (le_of_not_gt hlt_ij) (Fin.val_ne_of_ne hij.symm))
  set wi := (sp i).choose
  set wj := (sp j).choose
  obtain ⟨pi₁, pi₂, hpi, hleni⟩ := (sp i).choose_spec
  obtain ⟨pj₁, pj₂, hpj, hlenj⟩ := (sp j).choose_spec
  obtain ⟨wm, q₁, q₂, hq, hlenq⟩ := path_split_at pj₁ i.1 (by omega)
  have hlen_pos : 0 < q₂.length := by
    have := congrArg Quiver.Path.length hq
    rw [Quiver.Path.length_comp] at this
    omega
  have hsame : q₁.comp (q₂.comp pj₂) = pi₁.comp pi₂ := by
    rw [← Quiver.Path.comp_assoc, hq, hpj, hpi]
  have hpref : ∀ {x₁ x₂ y : V} (a₁ : Quiver.Path u x₁) (b₁ : Quiver.Path x₁ y)
      (a₂ : Quiver.Path u x₂) (b₂ : Quiver.Path x₂ y),
      a₁.comp b₁ = a₂.comp b₂ → a₁.length = a₂.length → x₁ = x₂ := by
    intro x₁ x₂ y a₁ b₁ a₂ b₂ he hl
    induction b₁ with
    | nil =>
      cases b₂ with
      | nil => rfl
      | cons b₂' c =>
        have := congrArg Quiver.Path.length he
        simp [Quiver.Path.length_comp] at this
        omega
    | cons b₁' c₁ ih =>
      cases b₂ with
      | nil =>
        have := congrArg Quiver.Path.length he
        simp [Quiver.Path.length_comp] at this
        omega
      | cons b₂' c₂ =>
        simp only [Quiver.Path.comp_cons] at he
        obtain ⟨rfl, hp, _⟩ := Quiver.Path.cons.inj he
        exact ih b₂' (eq_of_heq hp)
  have hwm : wm = wi := hpref q₁ (q₂.comp pj₂) pi₁ pi₂ hsame (hlenq.trans hleni.symm)
  exact path_cycle_of_eq q₁ q₂ (hwm.trans hEq) hlen_pos hA

lemma finite_path_le [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] :
    ∀ (n : ℕ) (u v : V), Finite {p : Quiver.Path u v // p.length ≤ n}
  | 0, u, v => by
    refine Finite.of_injective
      (fun x : {p : Quiver.Path u v // p.length ≤ 0} => (⟨by
        cases p : x.1 with
        | nil => rfl
        | cons q a => have := x.2; rw [p] at this; simp at this⟩ : PLift (u = v))) ?_
    rintro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ _
    apply Subtype.ext
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => rfl
      | cons q a => simp at h₂
    | cons q a => simp at h₁
  | n + 1, u, v => by
    haveI : ∀ w : V, Finite {p : Quiver.Path u w // p.length ≤ n} :=
      fun w => finite_path_le n u w
    let g : PLift (u = v) ⊕ (Σ w : V, {p : Quiver.Path u w // p.length ≤ n} × (w ⟶ v)) →
        {p : Quiver.Path u v // p.length ≤ n + 1}
      | .inl ⟨h⟩ => ⟨h ▸ .nil, by subst h; simp⟩
      | .inr ⟨w, ⟨p, hp⟩, a⟩ => ⟨p.cons a, by simp [hp]⟩
    have : Finite (PLift (u = v) ⊕
        (Σ w : V, {p : Quiver.Path u w // p.length ≤ n} × (w ⟶ v))) := by
      have : ∀ w : V, Finite ({p : Quiver.Path u w // p.length ≤ n} × (w ⟶ v)) :=
        fun _ => Finite.instProd
      exact Finite.instSum
    refine Finite.of_surjective g ?_
    rintro ⟨p, hp⟩
    cases p with
    | nil => exact ⟨.inl ⟨rfl⟩, rfl⟩
    | cons q a =>
      simp only [Quiver.Path.length_cons, Nat.add_le_add_iff_right] at hp
      exact ⟨.inr ⟨_, ⟨q, hp⟩, a⟩, rfl⟩

lemma finite_path [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V) (u v : V) :
    Finite (Quiver.Path u v) := by
  haveI := finite_path_le (V := V) (Fintype.card V) u v
  exact Finite.of_injective
    (fun p : Quiver.Path u v => (⟨p, (path_length_lt_card hA p).le⟩ :
      {p : Quiver.Path u v // p.length ≤ Fintype.card V}))
    (fun _ _ h => congrArg Subtype.val h)

noncomputable def pathFintype [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hA : IsAcyclic V) (u v : V) : Fintype (Quiver.Path u v) :=
  @Fintype.ofFinite _ (finite_path hA u v)

/-- Decompose a path from the front: either `.nil` or `a.toPath.comp q`. -/
def pathHead {u : V} : ∀ {v : V}, Quiver.Path u v →
    PLift (u = v) ⊕ (Σ w : V, (u ⟶ w) × Quiver.Path w v)
  | _, .nil => .inl ⟨rfl⟩
  | _, .cons p c =>
    match pathHead p with
    | .inl ⟨h⟩ => .inr ⟨_, h ▸ c, .nil⟩
    | .inr ⟨w, a, q⟩ => .inr ⟨w, a, q.cons c⟩

def pathOfHead {u v : V} :
    PLift (u = v) ⊕ (Σ w : V, (u ⟶ w) × Quiver.Path w v) → Quiver.Path u v
  | .inl ⟨h⟩ => h ▸ .nil
  | .inr ⟨_, a, q⟩ => (Quiver.Hom.toPath a).comp q

lemma pathHead_toPath_comp {u w v : V} (a : u ⟶ w) :
    ∀ (q : Quiver.Path w v), pathHead ((Quiver.Hom.toPath a).comp q) = .inr ⟨w, a, q⟩
  | .nil => rfl
  | .cons q c => by
    simp only [Quiver.Path.comp_cons, pathHead, pathHead_toPath_comp a q]

lemma pathOfHead_pathHead {u : V} :
    ∀ {v : V} (p : Quiver.Path u v), pathOfHead (pathHead p) = p
  | _, .nil => rfl
  | _, .cons p c => by
    simp only [pathHead]
    have ih := pathOfHead_pathHead p
    cases hp : pathHead p with
    | inl h =>
      rcases h with ⟨rfl⟩
      rw [hp] at ih
      cases ih
      rfl
    | inr s =>
      rcases s with ⟨w, a, q⟩
      rw [hp] at ih
      simpa [pathOfHead, Quiver.Path.comp_cons] using congrArg (fun r => r.cons c) ih

lemma pathHead_pathOfHead {u v : V} :
    ∀ s : PLift (u = v) ⊕ (Σ w : V, (u ⟶ w) × Quiver.Path w v),
      pathHead (pathOfHead s) = s
  | .inl ⟨rfl⟩ => rfl
  | .inr ⟨w, a, q⟩ => pathHead_toPath_comp a q

def pathHeadEquiv (u v : V) :
    Quiver.Path u v ≃ PLift (u = v) ⊕ (Σ w : V, (u ⟶ w) × Quiver.Path w v) where
  toFun := pathHead
  invFun := pathOfHead
  left_inv := pathOfHead_pathHead
  right_inv := pathHead_pathOfHead

lemma toPath_comp_injective {u w v : V} (a : u ⟶ w) :
    Function.Injective (fun q : Quiver.Path w v => (Quiver.Hom.toPath a).comp q) := by
  intro q₁ q₂ h
  have := congrArg pathHead h
  rw [pathHead_toPath_comp, pathHead_toPath_comp] at this
  injection this with h'
  have h2 := eq_of_heq (Sigma.mk.inj h').2
  exact (Prod.mk.inj h2).2

lemma toPath_comp_sigma_eq {u w₁ w₂ v : V} {a₁ : u ⟶ w₁} {q₁ : Quiver.Path w₁ v}
    {a₂ : u ⟶ w₂} {q₂ : Quiver.Path w₂ v}
    (h : (Quiver.Hom.toPath a₁).comp q₁ = (Quiver.Hom.toPath a₂).comp q₂) :
    (⟨w₁, a₁, q₁⟩ : Σ w : V, (u ⟶ w) × Quiver.Path w v) = ⟨w₂, a₂, q₂⟩ := by
  have := congrArg pathHead h
  rw [pathHead_toPath_comp, pathHead_toPath_comp] at this
  exact Sum.inr.inj this

lemma toPath_comp_ne_nil {u w : V} (a : u ⟶ w) (q : Quiver.Path w u) :
    (Quiver.Hom.toPath a).comp q ≠ .nil := by
  intro h
  have := congrArg Quiver.Path.length h
  simp [Quiver.Path.length_comp] at this

lemma path_nil_unique (hA : IsAcyclic V) (v : V) (p : Quiver.Path v v) : p = .nil := by
  cases p with
  | nil => rfl
  | cons q a =>
    have := hA v (q.cons a)
    simp at this

lemma path_comp_left_of_eq {w u₁ u₂ v : V}
    (q₁ : Quiver.Path w u₁) (p₁ : Quiver.Path u₁ v)
    (q₂ : Quiver.Path w u₂) (p₂ : Quiver.Path u₂ v)
    (heq : q₁.comp p₁ = q₂.comp p₂) (hlen : p₁.length ≤ p₂.length) :
    ∃ r : Quiver.Path u₂ u₁, r.comp p₁ = p₂ ∧ q₂.comp r = q₁ := by
  induction p₁ with
  | nil => exact ⟨p₂, rfl, heq.symm⟩
  | cons p₁' c₁ ih =>
    cases p₂ with
    | nil => simp at hlen
    | cons p₂' c₂ =>
      simp only [Quiver.Path.length_cons, Nat.add_le_add_iff_right] at hlen
      simp only [Quiver.Path.comp_cons] at heq
      obtain ⟨rfl, hp, hc⟩ := Quiver.Path.cons.inj heq
      obtain rfl := eq_of_heq hc
      obtain ⟨r, hr₁, hr₂⟩ := ih p₂' (eq_of_heq hp) hlen
      exact ⟨r, by rw [← hr₁]; rfl, hr₂⟩

lemma path_comp_right_injective {w u v : V} (p : Quiver.Path u v) :
    Function.Injective (fun q : Quiver.Path w u => q.comp p) := by
  intro q₁ q₂ h
  induction p with
  | nil => exact h
  | cons p' c ih =>
    simp only [Quiver.Path.comp_cons] at h
    exact ih (eq_of_heq (Quiver.Path.cons.inj h).2.1)

lemma inArrow_wf [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V) :
    WellFounded (fun u v : V => Nonempty (u ⟶ v)) := by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  let rk : V → ℕ := fun v =>
    Finset.univ.sup fun w : V => Finset.univ.sup fun p : Quiver.Path w v => p.length
  refine Subrelation.wf (r := InvImage (· < ·) rk) ?_ (InvImage.wf rk wellFounded_lt)
  rintro u v ⟨a⟩
  change rk u < rk v
  have hle : ∀ (w : V) (p : Quiver.Path w u), p.length + 1 ≤ rk v := by
    intro w p
    have h1 : (p.cons a).length ≤ Finset.univ.sup fun q : Quiver.Path w v => q.length :=
      Finset.le_sup (f := fun q : Quiver.Path w v => q.length) (Finset.mem_univ (p.cons a))
    have h2 : (Finset.univ.sup fun q : Quiver.Path w v => q.length) ≤ rk v :=
      Finset.le_sup (f := fun w : V => Finset.univ.sup fun q : Quiver.Path w v => q.length)
        (Finset.mem_univ w)
    simpa using le_trans h1 h2
  have hpos : 1 ≤ rk v := hle u .nil
  suffices rk u + 1 ≤ rk v by omega
  suffices rk u ≤ rk v - 1 by omega
  refine Finset.sup_le fun w _ => Finset.sup_le fun p _ => ?_
  have := hle w p
  omega

end Paths

/-! ## Section 2: Representation category infrastructure -/

section RepBasic

variable {K : Type} [Field K] {V : Type} [Quiver.{0} V]

noncomputable instance instFunLikeNakayama {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    (M : Rep K V) (v : V) : FunLike ((nakayama M).obj v) (Hom M (projRep K V v)) K :=
  inferInstanceAs (FunLike (Module.Dual K (Hom M (projRep K V v))) (Hom M (projRep K V v)) K)

noncomputable instance instFunLikeInjRep {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    (v x : V) : FunLike ((injRep K V v).obj x) (Quiver.Path x v →₀ K) K :=
  inferInstanceAs (FunLike (Module.Dual K (Quiver.Path x v →₀ K)) (Quiver.Path x v →₀ K) K)

noncomputable instance instFunLikeProjRep {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    (v x : V) : FunLike ((projRep K V v).obj x) (Quiver.Path v x) K :=
  inferInstanceAs (FunLike (Quiver.Path v x →₀ K) (Quiver.Path v x) K)

noncomputable instance instLMCInjRep {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    (v x : V) : LinearMapClass ((injRep K V v).obj x) K (Quiver.Path x v →₀ K) K :=
  inferInstanceAs (LinearMapClass (Module.Dual K (Quiver.Path x v →₀ K)) K _ K)

noncomputable instance instFunLikeCoindHelper {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    (M : Rep K V) (v : V) : LinearMapClass ((nakayama M).obj v) K (Hom M (projRep K V v)) K :=
  inferInstanceAs (LinearMapClass (Module.Dual K (Hom M (projRep K V v))) K _ K)

lemma hom_ext {M N : Rep K V} {f g : Hom M N} (h : ∀ v, f.app v = g.app v) : f = g :=
  (Hom.mk.injEq _ _ _ _).mpr (funext h)

@[simp] lemma hom_id_app (M : Rep K V) (v : V) : (Hom.id M).app v = LinearMap.id := rfl
@[simp] lemma hom_comp_app {L M N : Rep K V} (g : Hom M N) (f : Hom L M) (v : V) :
    (g.comp f).app v = (g.app v).comp (f.app v) := rfl
@[simp] lemma hom_zero_app (M N : Rep K V) (v : V) : (0 : Hom M N).app v = 0 := rfl
@[simp] lemma hom_add_app {M N : Rep K V} (f g : Hom M N) (v : V) :
    (f + g).app v = f.app v + g.app v := rfl
@[simp] lemma hom_neg_app {M N : Rep K V} (f : Hom M N) (v : V) :
    (-f).app v = -f.app v := rfl
@[simp] lemma hom_sub_app {M N : Rep K V} (f g : Hom M N) (v : V) :
    (f - g).app v = f.app v - g.app v := sub_eq_add_neg (f.app v) (g.app v) ▸ rfl
@[simp] lemma hom_smul_app {M N : Rep K V} (c : K) (f : Hom M N) (v : V) :
    (c • f).app v = c • f.app v := rfl

lemma hom_comp_assoc {A B C D : Rep K V} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := hom_ext fun _ => rfl
@[simp] lemma hom_id_comp {M N : Rep K V} (f : Hom M N) : (Hom.id N).comp f = f :=
  hom_ext fun _ => rfl
@[simp] lemma hom_comp_id {M N : Rep K V} (f : Hom M N) : f.comp (Hom.id M) = f :=
  hom_ext fun _ => rfl
@[simp] lemma hom_comp_zero {L M N : Rep K V} (g : Hom M N) : g.comp (0 : Hom L M) = 0 :=
  hom_ext fun _ => LinearMap.comp_zero _
@[simp] lemma hom_zero_comp {L M N : Rep K V} (f : Hom L M) : (0 : Hom M N).comp f = 0 :=
  hom_ext fun _ => LinearMap.zero_comp _
lemma hom_comp_add {L M N : Rep K V} (g : Hom M N) (f₁ f₂ : Hom L M) :
    g.comp (f₁ + f₂) = g.comp f₁ + g.comp f₂ := (postcompLinear L g).map_add f₁ f₂
lemma hom_add_comp {L M N : Rep K V} (g₁ g₂ : Hom M N) (f : Hom L M) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := (precompLinear f N).map_add g₁ g₂
lemma hom_comp_sub {L M N : Rep K V} (g : Hom M N) (f₁ f₂ : Hom L M) :
    g.comp (f₁ - f₂) = g.comp f₁ - g.comp f₂ := (postcompLinear L g).map_sub f₁ f₂
lemma hom_sub_comp {L M N : Rep K V} (g₁ g₂ : Hom M N) (f : Hom L M) :
    (g₁ - g₂).comp f = g₁.comp f - g₂.comp f := (precompLinear f N).map_sub g₁ g₂
lemma hom_comp_neg {L M N : Rep K V} (g : Hom M N) (f : Hom L M) :
    g.comp (-f) = -(g.comp f) := (postcompLinear L g).map_neg f
lemma hom_neg_comp {L M N : Rep K V} (g : Hom M N) (f : Hom L M) :
    (-g).comp f = -(g.comp f) := (precompLinear f N).map_neg g

lemma hom_congr_app {M N : Rep K V} {f g : Hom M N} (h : f = g) (v : V) (x : M.obj v) :
    f.app v x = g.app v x := congrArg (fun k => k.app v x) h

lemma hom_nat_apply {M N : Rep K V} (f : Hom M N) {u v : V} (a : u ⟶ v) (x : M.obj u) :
    N.map a (f.app u x) = f.app v (M.map a x) :=
  LinearMap.congr_fun (f.naturality a) x

def pathMap (M : Rep K V) {u : V} : ∀ {v : V}, Quiver.Path u v → (M.obj u →ₗ[K] M.obj v)
  | _, .nil => LinearMap.id
  | _, .cons p a => (M.map a).comp (pathMap M p)

@[simp] lemma pathMap_nil (M : Rep K V) (u : V) : pathMap M (.nil : Quiver.Path u u) = .id := rfl
@[simp] lemma pathMap_cons (M : Rep K V) {u v w : V} (p : Quiver.Path u v) (a : v ⟶ w) :
    pathMap M (p.cons a) = (M.map a).comp (pathMap M p) := rfl
@[simp] lemma pathMap_toPath (M : Rep K V) {u v : V} (a : u ⟶ v) :
    pathMap M (Quiver.Hom.toPath a) = M.map a := rfl

lemma pathMap_comp (M : Rep K V) {u v w : V} (p : Quiver.Path u v) :
    ∀ (q : Quiver.Path v w), pathMap M (p.comp q) = (pathMap M q).comp (pathMap M p)
  | .nil => rfl
  | .cons q a => by simp [Quiver.Path.comp_cons, pathMap_comp M p q, LinearMap.comp_assoc]

lemma hom_nat_path {M N : Rep K V} (f : Hom M N) {u v : V} (p : Quiver.Path u v) (x : M.obj u) :
    pathMap N p (f.app u x) = f.app v (pathMap M p x) := by
  induction p with
  | nil => rfl
  | cons p a ih => simp [ih, hom_nat_apply]

def isoRefl (M : Rep K V) : RepIso M M := ⟨Hom.id M, Hom.id M, rfl, rfl⟩

def isoSymm {M N : Rep K V} (e : RepIso M N) : RepIso N M :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

def isoTrans {L M N : Rep K V} (e₁ : RepIso L M) (e₂ : RepIso M N) : RepIso L N where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  left_inv := by
    rw [hom_comp_assoc, ← hom_comp_assoc e₂.invHom, e₂.left_inv, hom_id_comp, e₁.left_inv]
  right_inv := by
    rw [hom_comp_assoc, ← hom_comp_assoc e₁.toHom, e₁.right_inv, hom_id_comp, e₂.right_inv]

def isoLinearEquiv {M N : Rep K V} (e : RepIso M N) (v : V) : M.obj v ≃ₗ[K] N.obj v :=
  LinearEquiv.ofLinear (e.toHom.app v) (e.invHom.app v)
    (by simpa using congrArg (fun f => f.app v) e.right_inv)
    (by simpa using congrArg (fun f => f.app v) e.left_inv)

def isoOfEquiv {M N : Rep K V} (e : ∀ v : V, M.obj v ≃ₗ[K] N.obj v)
    (hnat : ∀ {u v : V} (a : u ⟶ v) (x : M.obj u), N.map a (e u x) = e v (M.map a x)) :
    RepIso M N where
  toHom := ⟨fun v => (e v).toLinearMap, fun a => LinearMap.ext (hnat a)⟩
  invHom :=
    ⟨fun v => (e v).symm.toLinearMap, fun a => LinearMap.ext fun y =>
      (e _).injective (by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, ← hnat a])⟩
  left_inv := hom_ext fun v => LinearMap.ext fun x => (e v).symm_apply_apply x
  right_inv := hom_ext fun v => LinearMap.ext fun y => (e v).apply_symm_apply y

noncomputable def isoOfBijective {M N : Rep K V} (f : Hom M N)
    (hinj : f.Injective) (hsurj : f.Surjective) : RepIso M N :=
  isoOfEquiv (fun v => LinearEquiv.ofBijective (f.app v) ⟨hinj v, hsurj v⟩)
    (fun a x => hom_nat_apply f a x)

lemma iso_isZero_iff {M N : Rep K V} (e : RepIso M N) : M.IsZero ↔ N.IsZero :=
  ⟨fun h v => by have := h v; exact (isoLinearEquiv e v).symm.toEquiv.subsingleton,
   fun h v => by have := h v; exact (isoLinearEquiv e v).toEquiv.subsingleton⟩

lemma iso_isFiniteDim_iff {M N : Rep K V} (e : RepIso M N) : M.IsFiniteDim ↔ N.IsFiniteDim :=
  ⟨fun h v => haveI := h v; Module.Finite.equiv (isoLinearEquiv e v),
   fun h v => haveI := h v; Module.Finite.equiv (isoLinearEquiv e v).symm⟩

lemma iso_isProjective_iff {M N : Rep K V} (e : RepIso M N) : IsProjective M ↔ IsProjective N := by
  refine ⟨fun ⟨hfd, hp⟩ => ⟨(iso_isFiniteDim_iff e).1 hfd, fun A B p f hA hB hs => ?_⟩,
          fun ⟨hfd, hp⟩ => ⟨(iso_isFiniteDim_iff e).2 hfd, fun A B p f hA hB hs => ?_⟩⟩
  · obtain ⟨g, hg⟩ := hp p (f.comp e.toHom) hA hB hs
    exact ⟨g.comp e.invHom, by rw [← hom_comp_assoc, hg, hom_comp_assoc, e.right_inv, hom_comp_id]⟩
  · obtain ⟨g, hg⟩ := hp p (f.comp e.invHom) hA hB hs
    exact ⟨g.comp e.toHom, by rw [← hom_comp_assoc, hg, hom_comp_assoc, e.left_inv, hom_comp_id]⟩

lemma iso_isInjective_iff {M N : Rep K V} (e : RepIso M N) : IsInjective M ↔ IsInjective N := by
  refine ⟨fun ⟨hfd, hi⟩ => ⟨(iso_isFiniteDim_iff e).1 hfd, fun A B i f hA hB hinj => ?_⟩,
          fun ⟨hfd, hi⟩ => ⟨(iso_isFiniteDim_iff e).2 hfd, fun A B i f hA hB hinj => ?_⟩⟩
  · obtain ⟨g, hg⟩ := hi i (e.invHom.comp f) hA hB hinj
    exact ⟨e.toHom.comp g, by rw [hom_comp_assoc, hg, ← hom_comp_assoc, e.right_inv, hom_id_comp]⟩
  · obtain ⟨g, hg⟩ := hi i (e.toHom.comp f) hA hB hinj
    exact ⟨e.invHom.comp g, by rw [hom_comp_assoc, hg, ← hom_comp_assoc, e.left_inv, hom_id_comp]⟩

lemma hom_subsingleton_of_zero_left {M N : Rep K V} (hM : M.IsZero) : Subsingleton (Hom M N) :=
  ⟨fun f g => hom_ext fun v => LinearMap.ext fun x => by
    haveI := hM v; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

lemma hom_subsingleton_of_zero_right {M N : Rep K V} (hN : N.IsZero) : Subsingleton (Hom M N) :=
  ⟨fun f g => hom_ext fun v => LinearMap.ext fun x => by
    haveI := hN v; exact Subsingleton.elim _ _⟩

abbrev zeroRep (K : Type) [Field K] (V : Type) [Quiver.{0} V] : Rep K V where
  obj _ := PUnit
  map _ := 0

lemma zeroRep_isZero : (zeroRep K V).IsZero := fun _ => by dsimp [zeroRep]; infer_instance
lemma zeroRep_isFiniteDim : (zeroRep K V).IsFiniteDim := fun _ => by dsimp [zeroRep]; infer_instance

lemma isZero_iso {M N : Rep K V} (hM : M.IsZero) (hN : N.IsZero) : Nonempty (RepIso M N) :=
  ⟨⟨0, 0,
    @Subsingleton.elim _ (hom_subsingleton_of_zero_left hM) _ _,
    @Subsingleton.elim _ (hom_subsingleton_of_zero_left hN) _ _⟩⟩

lemma isProjective_of_isZero {M : Rep K V} (hM : M.IsZero) : IsProjective M :=
  ⟨fun v => by have : Subsingleton (M.obj v) := hM v; exact Module.Finite.of_surjective (0 : K →ₗ[K] M.obj v) fun _ => ⟨0, Subsingleton.elim _ _⟩,
   fun _ _ _ _ _ _ _ => ⟨0, @Subsingleton.elim _ (hom_subsingleton_of_zero_left hM) _ _⟩⟩

lemma isInjective_of_isZero {M : Rep K V} (hM : M.IsZero) : IsInjective M :=
  ⟨fun v => by have : Subsingleton (M.obj v) := hM v; exact Module.Finite.of_surjective (0 : K →ₗ[K] M.obj v) fun _ => ⟨0, Subsingleton.elim _ _⟩,
   fun _ _ _ _ _ _ _ => ⟨0, @Subsingleton.elim _ (hom_subsingleton_of_zero_right hM) _ _⟩⟩

/-- Finite product / direct sum of quiver representations. -/
abbrev piRep {ι : Type} (F : ι → Rep K V) : Rep K V where
  obj v := ∀ i : ι, (F i).obj v
  map a :=
    { toFun := fun g i => (F i).map a (g i)
      map_add' := fun g₁ g₂ => funext fun i => map_add ((F i).map a) (g₁ i) (g₂ i)
      map_smul' := fun c g => funext fun i => map_smul ((F i).map a) c (g i) }

def piProj {ι : Type} (F : ι → Rep K V) (i : ι) : Hom (piRep F) (F i) where
  app v := LinearMap.proj i
  naturality _ := rfl

noncomputable def piIncl {ι : Type} (F : ι → Rep K V) (i : ι) : Hom (F i) (piRep F) where
  app v := by classical exact LinearMap.single K (fun j => (F j).obj v) i
  naturality a := by
    classical
    refine LinearMap.ext fun x => funext fun j => ?_
    dsimp [piRep]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

def piLift {ι : Type} {M : Rep K V} {F : ι → Rep K V} (f : ∀ i, Hom M (F i)) :
    Hom M (piRep F) where
  app v := LinearMap.pi fun i => (f i).app v
  naturality a := LinearMap.ext fun x => funext fun i => hom_nat_apply (f i) a x

noncomputable def piDesc {ι : Type} [Fintype ι] {F : ι → Rep K V} {N : Rep K V}
    (f : ∀ i, Hom (F i) N) : Hom (piRep F) N :=
  ∑ i : ι, (f i).comp (piProj F i)

def piMap {ι : Type} {F G : ι → Rep K V} (f : ∀ i, Hom (F i) (G i)) :
    Hom (piRep F) (piRep G) :=
  piLift fun i => (f i).comp (piProj F i)

lemma piRep_isZero_iff {ι : Type} {F : ι → Rep K V} :
    (piRep F).IsZero ↔ ∀ i, (F i).IsZero :=
  ⟨fun h i v => by
    classical
    haveI := h v
    exact Function.Injective.subsingleton (f := Pi.single (M := fun j => (F j).obj v) i)
      (Pi.single_injective i),
   fun h v => by have := fun i => h i v; dsimp [piRep]; infer_instance⟩

lemma piRep_isFiniteDim {ι : Type} [Finite ι] {F : ι → Rep K V}
    (hF : ∀ i, (F i).IsFiniteDim) : (piRep F).IsFiniteDim :=
  fun v => by haveI := fun i => hF i v; exact Module.Finite.pi

lemma piRep_isProjective {ι : Type} [Fintype ι] {F : ι → Rep K V}
    (hF : ∀ i, IsProjective (F i)) : IsProjective (piRep F) := by
  refine ⟨piRep_isFiniteDim fun i => (hF i).1, fun A B p f hA hB hs => ?_⟩
  choose g hg using fun i => (hF i).2 p (f.comp (piIncl F i)) hA hB hs
  refine ⟨piDesc g, ?_⟩
  refine hom_ext fun v => LinearMap.ext fun x => ?_
  classical
  have hcomp : p.comp (piDesc g) = ∑ i : ι, (p.comp (g i)).comp (piProj F i) := by
    change (postcompLinear (piRep F) p) (∑ i : ι, (g i).comp (piProj F i)) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => (hom_comp_assoc _ _ _).symm
  have hfsum : f = ∑ i : ι, (f.comp (piIncl F i)).comp (piProj F i) := by
    refine hom_ext fun w => LinearMap.ext fun y => ?_
    have hy : y = ∑ i : ι, (piIncl F i).app w (y i) := funext fun j => by
      simp [piIncl, Finset.sum_apply, Pi.single_apply]
    have hsapp : ∀ (s : Finset ι) (φ : ι → Hom (piRep F) B),
        (∑ i ∈ s, φ i).app w = ∑ i ∈ s, (φ i).app w := fun s φ => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    conv_lhs => rw [hy, map_sum]
    rw [hsapp, LinearMap.sum_apply]; rfl
  have ht : p.comp (piDesc g) = f := by
    rw [hcomp]; conv_rhs => rw [hfsum]
    exact Finset.sum_congr rfl fun i _ => by rw [hg i]
  exact congrArg (fun k => k.app v x) ht

lemma piRep_isInjective {ι : Type} [Finite ι] {F : ι → Rep K V}
    (hF : ∀ i, IsInjective (F i)) : IsInjective (piRep F) := by
  refine ⟨piRep_isFiniteDim fun i => (hF i).1, fun A B i f hA hB hinj => ?_⟩
  choose g hg using fun j => (hF j).2 i ((piProj F j).comp f) hA hB hinj
  refine ⟨piLift g, hom_ext fun v => LinearMap.ext fun x => funext fun j => ?_⟩
  exact LinearMap.congr_fun (congrArg (fun h => h.app v) (hg j)) x

def piIso {ι : Type} {F G : ι → Rep K V} (e : ∀ i, RepIso (F i) (G i)) :
    RepIso (piRep F) (piRep G) where
  toHom := piMap fun i => (e i).toHom
  invHom := piMap fun i => (e i).invHom
  left_inv := hom_ext fun v => LinearMap.ext fun x => funext fun i =>
    LinearMap.congr_fun (congrArg (fun h => h.app v) (e i).left_inv) (x i)
  right_inv := hom_ext fun v => LinearMap.ext fun x => funext fun i =>
    LinearMap.congr_fun (congrArg (fun h => h.app v) (e i).right_inv) (x i)

def piReindexIso {ι₁ ι₂ : Type} (eqv : ι₁ ≃ ι₂) (F : ι₂ → Rep K V) :
    RepIso (piRep F) (piRep fun i : ι₁ => F (eqv i)) :=
  isoOfEquiv
    (fun v =>
      { toFun := fun g i => g (eqv i)
        invFun := fun g s => (eqv.apply_symm_apply s) ▸ g (eqv.symm s)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun g => funext fun s => by
          dsimp
          have : ∀ (s' : ι₂) (hs : s' = s), (hs ▸ g s' : (F s).obj v) = g s := by
            rintro _ rfl; rfl
          exact this (eqv (eqv.symm s)) (eqv.apply_symm_apply s)
        right_inv := fun g => funext fun i => by
          dsimp
          have : ∀ (i' : ι₁) (hi : i' = i) (hs : eqv i' = eqv i),
              (hs ▸ g i' : (F (eqv i)).obj v) = g i := by
            rintro _ rfl hs; cases hs; rfl
          exact this _ (eqv.symm_apply_apply i) (eqv.apply_symm_apply (eqv i)) })
    (fun a g => rfl)

def piSigmaIso {ι : Type} {κ : ι → Type} (F : ∀ i, κ i → Rep K V) :
    RepIso (piRep fun s : Σ i, κ i => F s.1 s.2) (piRep fun i => piRep (F i)) :=
  isoOfEquiv
    (fun v =>
      { toFun := fun g i j => g ⟨i, j⟩
        invFun := fun g s => g s.1 s.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ _ => rfl)

def piSumIso {ι₁ ι₂ : Type} (F₁ : ι₁ → Rep K V) (F₂ : ι₂ → Rep K V) :
    RepIso (directSum (piRep F₁) (piRep F₂)) (piRep (Sum.elim F₁ F₂)) :=
  isoOfEquiv
    (fun v =>
      { toFun := fun p s => Sum.casesOn s p.1 p.2
        invFun := fun g => (fun i => g (.inl i), fun j => g (.inr j))
        map_add' := fun _ _ => funext fun s => by cases s <;> rfl
        map_smul' := fun _ _ => funext fun s => by cases s <;> rfl
        left_inv := fun _ => rfl
        right_inv := fun g => funext fun s => by cases s <;> rfl })
    (fun _ _ => funext fun s => by cases s <;> rfl)

def directSumInl (A B : Rep K V) : Hom A (directSum A B) where
  app v := LinearMap.inl K (A.obj v) (B.obj v)
  naturality a := LinearMap.ext fun _ => Prod.ext rfl (map_zero (B.map a))

def directSumInr (A B : Rep K V) : Hom B (directSum A B) where
  app v := LinearMap.inr K (A.obj v) (B.obj v)
  naturality a := LinearMap.ext fun _ => Prod.ext (map_zero (A.map a)) rfl

def directSumFst (A B : Rep K V) : Hom (directSum A B) A where
  app v := LinearMap.fst K (A.obj v) (B.obj v)
  naturality _ := rfl

def directSumSnd (A B : Rep K V) : Hom (directSum A B) B where
  app v := LinearMap.snd K (A.obj v) (B.obj v)
  naturality _ := rfl

@[simp] lemma directSumInl_app (A B : Rep K V) (v : V) (a : A.obj v) :
    (directSumInl A B).app v a = (a, (0 : B.obj v)) := rfl
@[simp] lemma directSumInr_app (A B : Rep K V) (v : V) (b : B.obj v) :
    (directSumInr A B).app v b = ((0 : A.obj v), b) := rfl
@[simp] lemma directSumFst_app (A B : Rep K V) (v : V) (p : (directSum A B).obj v) :
    (directSumFst A B).app v p = p.1 := rfl
@[simp] lemma directSumSnd_app (A B : Rep K V) (v : V) (p : (directSum A B).obj v) :
    (directSumSnd A B).app v p = p.2 := rfl

def directSumIso {A₁ A₂ B₁ B₂ : Rep K V} (eA : RepIso A₁ A₂) (eB : RepIso B₁ B₂) :
    RepIso (directSum A₁ B₁) (directSum A₂ B₂) :=
  isoOfEquiv (fun v => (isoLinearEquiv eA v).prodCongr (isoLinearEquiv eB v))
    (fun a x => Prod.ext (hom_nat_apply eA.toHom a x.1) (hom_nat_apply eB.toHom a x.2))

def directSumBoolIso (A B : Rep K V) :
    RepIso (directSum A B) (piRep fun b : Bool => cond b A B) :=
  isoOfEquiv
    (fun v =>
      { toFun := fun p b => match b with | true => p.1 | false => p.2
        invFun := fun g => (g true, g false)
        map_add' := fun _ _ => funext fun b => by cases b <;> rfl
        map_smul' := fun _ _ => funext fun b => by cases b <;> rfl
        left_inv := fun _ => rfl
        right_inv := fun g => funext fun b => by cases b <;> rfl })
    (fun _ _ => funext fun b => by cases b <;> rfl)

lemma directSum_isFiniteDim {A B : Rep K V} (hA : A.IsFiniteDim) (hB : B.IsFiniteDim) :
    (directSum A B).IsFiniteDim :=
  (iso_isFiniteDim_iff (directSumBoolIso A B)).2
    (piRep_isFiniteDim fun b => by cases b <;> assumption)

lemma directSum_isProjective {A B : Rep K V} (hA : IsProjective A) (hB : IsProjective B) :
    IsProjective (directSum A B) :=
  (iso_isProjective_iff (directSumBoolIso A B)).2
    (piRep_isProjective fun b => by cases b <;> assumption)

lemma directSum_isInjective {A B : Rep K V} (hA : IsInjective A) (hB : IsInjective B) :
    IsInjective (directSum A B) :=
  (iso_isInjective_iff (directSumBoolIso A B)).2
    (piRep_isInjective fun b => by cases b <;> assumption)

lemma directSum_isZero_iff {A B : Rep K V} : (directSum A B).IsZero ↔ A.IsZero ∧ B.IsZero :=
  ⟨fun h => ⟨fun v => by
      have : Subsingleton (A.obj v × B.obj v) := h v
      exact Function.Injective.subsingleton (f := fun x : A.obj v => (x, (0 : B.obj v))) (fun _ _ h => (Prod.mk.inj h).1),
    fun v => by
      have : Subsingleton (A.obj v × B.obj v) := h v
      exact Function.Injective.subsingleton (f := fun y : B.obj v => ((0 : A.obj v), y)) (fun _ _ h => (Prod.mk.inj h).2)⟩,
   fun ⟨hA, hB⟩ v => by have := hA v; have := hB v; dsimp [directSum]; infer_instance⟩

def kerIncl {M N : Rep K V} (f : Hom M N) : Hom f.ker M where
  app v := (LinearMap.ker (f.app v)).subtype
  naturality _ := rfl

def cokerProj {M N : Rep K V} (f : Hom M N) : Hom N f.coker where
  app v := (LinearMap.range (f.app v)).mkQ
  naturality _ := rfl

abbrev imRep {M N : Rep K V} (f : Hom M N) : Rep K V where
  obj v := LinearMap.range (f.app v)
  map a :=
    (N.map a).restrict fun _ ⟨x, hx⟩ =>
      ⟨M.map a x, (hom_nat_apply f a x).symm.trans (congrArg (N.map a) hx)⟩

def imIncl {M N : Rep K V} (f : Hom M N) : Hom (imRep f) N where
  app v := (LinearMap.range (f.app v)).subtype
  naturality _ := rfl

def imProj {M N : Rep K V} (f : Hom M N) : Hom M (imRep f) where
  app v := (f.app v).rangeRestrict
  naturality a := LinearMap.ext fun x => Subtype.ext (hom_nat_apply f a x)

lemma ker_isFiniteDim {M N : Rep K V} (f : Hom M N) (hM : M.IsFiniteDim) : f.ker.IsFiniteDim :=
  fun v => letI := hM v; show Module.Finite K (LinearMap.ker (f.app v)) from inferInstance

lemma coker_isFiniteDim {M N : Rep K V} (f : Hom M N) (hN : N.IsFiniteDim) : f.coker.IsFiniteDim :=
  fun v => letI := hN v; Module.Finite.of_surjective (LinearMap.range (f.app v)).mkQ (Submodule.mkQ_surjective _)

lemma im_isFiniteDim {M N : Rep K V} (f : Hom M N) (hN : N.IsFiniteDim) : (imRep f).IsFiniteDim :=
  fun v => letI := hN v; show Module.Finite K (LinearMap.range (f.app v)) from inferInstance

lemma hom_finite [Finite V] {M N : Rep K V} (hM : M.IsFiniteDim) (hN : N.IsFiniteDim) :
    Module.Finite K (Hom M N) := by
  haveI := fun v => hM v
  haveI := fun v => hN v
  let emb : Hom M N →ₗ[K] ∀ v : V, M.obj v →ₗ[K] N.obj v :=
    { toFun := Hom.app, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective emb (fun _ _ h => hom_ext (congrFun h))

lemma shortExact_ker_im {M N : Rep K V} (f : Hom M N) :
    ShortExact (kerIncl f) (imProj f) :=
  ⟨fun _ => Subtype.val_injective,
   fun v => LinearMap.surjective_rangeRestrict (f.app v),
   fun v => by
     ext x
     refine ⟨by rintro ⟨⟨y, hy⟩, rfl⟩; exact Subtype.ext hy, fun hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩⟩⟩

lemma shortExact_im_coker {M N : Rep K V} (f : Hom M N) :
    ShortExact (imIncl f) (cokerProj f) :=
  ⟨fun _ => Subtype.val_injective,
   fun v => Submodule.mkQ_surjective _,
   fun v => by dsimp [imIncl, cokerProj]; exact (Submodule.range_subtype _).trans (Submodule.ker_mkQ _).symm⟩

noncomputable def kerIsoOfShortExact {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    (h : ShortExact f g) : RepIso L g.ker :=
  isoOfBijective
    ⟨fun v => (f.app v).codRestrict (LinearMap.ker (g.app v)) fun x => by
      rw [← h.2.2 v]; exact ⟨x, rfl⟩,
     fun a => LinearMap.ext fun x => Subtype.ext (hom_nat_apply f a x)⟩
    (fun v x y hxy => h.1 v (congrArg Subtype.val hxy))
    (fun v ⟨y, hy⟩ => by
      rw [← h.2.2 v] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩)

noncomputable def cokerIsoOfShortExact {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    (h : ShortExact f g) : RepIso f.coker N :=
  isoOfBijective
    ⟨fun v => (LinearMap.range (f.app v)).liftQ (g.app v) (by rw [h.2.2 v]),
     fun a => LinearMap.ext fun q => by
       obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
       exact hom_nat_apply g a x⟩
    (fun v q₁ q₂ hq => by
      obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
      obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
      refine eq_of_sub_eq_zero ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
      rw [h.2.2 v, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hq)
    (fun v y => by obtain ⟨x, rfl⟩ := h.2.1 v y; exact ⟨Submodule.Quotient.mk x, rfl⟩)

def kerIsoOfSquare {M₁ N₁ M₂ N₂ : Rep K V} {f₁ : Hom M₁ N₁} {f₂ : Hom M₂ N₂}
    (eM : RepIso M₁ M₂) (eN : RepIso N₁ N₂) (hcomm : eN.toHom.comp f₁ = f₂.comp eM.toHom) :
    RepIso f₁.ker f₂.ker where
  toHom :=
    ⟨fun v => (eM.toHom.app v).restrict fun x hx => by
      change f₂.app v (eM.toHom.app v x) = 0
      have t : eN.toHom.app v (f₁.app v x) = f₂.app v (eM.toHom.app v x) := hom_congr_app hcomm v x
      have hx0 : f₁.app v x = 0 := hx; rw [← t, hx0, map_zero],
     fun a => LinearMap.ext fun x => Subtype.ext (hom_nat_apply eM.toHom a x.1)⟩
  invHom :=
    ⟨fun v => (eM.invHom.app v).restrict fun x hx => by
      change f₁.app v (eM.invHom.app v x) = 0
      apply (isoLinearEquiv eN v).injective
      have t : eN.toHom.app v (f₁.app v (eM.invHom.app v x)) =
          f₂.app v (eM.toHom.app v (eM.invHom.app v x)) := hom_congr_app hcomm v (eM.invHom.app v x)
      have hx' : eM.toHom.app v (eM.invHom.app v x) = x := hom_congr_app eM.right_inv v x
      have hx0 : f₂.app v x = 0 := hx
      change eN.toHom.app v _ = eN.toHom.app v 0; rw [t, hx', hx0, map_zero],
     fun a => LinearMap.ext fun x => Subtype.ext (hom_nat_apply eM.invHom a x.1)⟩
  left_inv := hom_ext fun v => LinearMap.ext fun x => Subtype.ext <|
    hom_congr_app eM.left_inv v x.1
  right_inv := hom_ext fun v => LinearMap.ext fun x => Subtype.ext <|
    hom_congr_app eM.right_inv v x.1

def cokerIsoOfSquare {M₁ N₁ M₂ N₂ : Rep K V} {f₁ : Hom M₁ N₁} {f₂ : Hom M₂ N₂}
    (eM : RepIso M₁ M₂) (eN : RepIso N₁ N₂) (hcomm : eN.toHom.comp f₁ = f₂.comp eM.toHom) :
    RepIso f₁.coker f₂.coker where
  toHom :=
    ⟨fun v => Submodule.mapQ _ _ (eN.toHom.app v) fun _ ⟨x, hx⟩ =>
      ⟨eM.toHom.app v x, by
        have := hom_congr_app hcomm v x
        simpa [hx] using this.symm⟩,
     fun a => LinearMap.ext fun q => by
       obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
       exact congrArg Submodule.Quotient.mk (hom_nat_apply eN.toHom a y)⟩
  invHom :=
    ⟨fun v => Submodule.mapQ _ _ (eN.invHom.app v) fun _ ⟨x, hx⟩ =>
      ⟨eM.invHom.app v x, by
        apply (isoLinearEquiv eN v).injective
        have h0 : eN.toHom.app v (f₁.app v (eM.invHom.app v x)) =
            f₂.app v (eM.toHom.app v (eM.invHom.app v x)) :=
          hom_congr_app hcomm v (eM.invHom.app v x)
        have h1 : eM.toHom.app v (eM.invHom.app v x) = x :=
          hom_congr_app eM.right_inv v x
        have h2 : ∀ z, eN.toHom.app v (eN.invHom.app v z) = z := fun z =>
          hom_congr_app eN.right_inv v z
        change eN.toHom.app v _ = eN.toHom.app v _; rw [h0, h1, hx, h2]⟩,
     fun a => LinearMap.ext fun q => by
       obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
       exact congrArg Submodule.Quotient.mk (hom_nat_apply eN.invHom a y)⟩
  left_inv := hom_ext fun v => LinearMap.ext fun q => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    exact congrArg Submodule.Quotient.mk
      (hom_congr_app eN.left_inv v y)
  right_inv := hom_ext fun v => LinearMap.ext fun q => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    exact congrArg Submodule.Quotient.mk
      (hom_congr_app eN.right_inv v y)

noncomputable def splitOfSection {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    (h : ShortExact f g) (s : Hom N M) (hs : g.comp s = Hom.id N) :
    RepIso (directSum L N) M :=
  isoOfBijective (f.comp (directSumFst L N) + s.comp (directSumSnd L N))
    (fun v p₁ p₂ hp => by
      change f.app v p₁.1 + s.app v p₁.2 = f.app v p₂.1 + s.app v p₂.2 at hp
      have hg := congrArg (g.app v) hp
      have hgf : ∀ x, g.app v (f.app v x) = 0 := fun x =>
        (show f.app v x ∈ LinearMap.ker (g.app v) by rw [← h.2.2 v]; exact ⟨x, rfl⟩)
      have hgs : ∀ y, g.app v (s.app v y) = y := fun y =>
        hom_congr_app hs v y
      simp only [map_add, hgf, hgs, zero_add] at hg
      have hf : f.app v p₁.1 = f.app v p₂.1 := by rw [hg] at hp; exact add_right_cancel hp
      exact Prod.ext (h.1 v hf) hg)
    (fun v m => by
      have hgs : g.app v (s.app v (g.app v m)) = g.app v m := hom_congr_app hs v (g.app v m)
      have hm : m - s.app v (g.app v m) ∈ LinearMap.ker (g.app v) := by
        rw [LinearMap.mem_ker, map_sub, hgs, sub_self]
      rw [← h.2.2 v] at hm
      obtain ⟨l, hl⟩ := hm
      exact ⟨(l, g.app v m), by change f.app v l + s.app v (g.app v m) = m; rw [hl, sub_add_cancel]⟩)

noncomputable def splitOfRetraction {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    (h : ShortExact f g) (r : Hom M L) (hr : r.comp f = Hom.id L) :
    RepIso M (directSum L N) :=
  isoOfBijective
    ((directSumInl L N).comp r + (directSumInr L N).comp g)
    (fun v m₁ m₂ hm => by
      have heq : (r.app v m₁, g.app v m₁) = (r.app v m₂, g.app v m₂) :=
        Prod.ext (by simpa using (Prod.mk.inj hm).1) (by simpa using (Prod.mk.inj hm).2)
      have hgm : m₁ - m₂ ∈ LinearMap.ker (g.app v) := by
        simp [LinearMap.mem_ker, sub_eq_zero, (Prod.mk.inj heq).2]
      rw [← h.2.2 v] at hgm
      obtain ⟨l, hl⟩ := hgm
      have hrf := hom_congr_app hr v l
      simp only [hom_comp_app, LinearMap.comp_apply, hom_id_app, LinearMap.id_apply] at hrf
      have hl0 : l = 0 := by
        rw [← hrf, hl, map_sub, (Prod.mk.inj heq).1, sub_self]
      rw [hl0, map_zero] at hl
      exact sub_eq_zero.mp hl.symm)
    (fun v ⟨l, n⟩ => by
      obtain ⟨m, rfl⟩ := h.2.1 v n
      have hrf : ∀ x, r.app v (f.app v x) = x := fun x =>
        hom_congr_app hr v x
      have hgf : ∀ x, g.app v (f.app v x) = 0 := fun x =>
        (show f.app v x ∈ LinearMap.ker (g.app v) by rw [← h.2.2 v]; exact ⟨x, rfl⟩)
      refine ⟨m + f.app v (l - r.app v m), Prod.ext ?_ ?_⟩
      · change r.app v _ + 0 = l; rw [add_zero, map_add, hrf, add_sub_cancel]
      · change 0 + g.app v _ = g.app v m; rw [zero_add, map_add, hgf, add_zero])

lemma shortExact_of_split {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    {r : Hom M L} {s : Hom N M}
    (hrf : r.comp f = Hom.id L) (hgs : g.comp s = Hom.id N) (hgf : g.comp f = 0)
    (hsum : f.comp r + s.comp g = Hom.id M) : ShortExact f g := by
  refine ⟨fun v x y h => ?_, fun v y => ⟨s.app v y, ?_⟩, fun v => ?_⟩
  · have h1 : r.app v (f.app v x) = x := hom_congr_app hrf v x
    have h2 : r.app v (f.app v y) = y := hom_congr_app hrf v y
    exact h1.symm.trans ((congrArg (r.app v) h).trans h2)
  · exact hom_congr_app hgs v y
  · ext m
    refine ⟨?_, fun hm => ⟨r.app v m, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact hom_congr_app hgf v x
    · have := hom_congr_app hsum v m
      simp only [hom_add_app, hom_comp_app, hom_id_app, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [LinearMap.mem_ker.mp hm, map_zero, add_zero] at this
      exact this

lemma exists_split_data_of_proj {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    (h : ShortExact f g) (hM : M.IsFiniteDim) (hN : IsProjective N) :
    ∃ (r : Hom M L) (s : Hom N M),
      r.comp f = Hom.id L ∧ g.comp s = Hom.id N ∧ g.comp f = 0 ∧
        f.comp r + s.comp g = Hom.id M := by
  obtain ⟨s, hs⟩ := hN.2 g (Hom.id N) hM hN.1 h.2.1
  have hgf : g.comp f = 0 := hom_ext fun v => LinearMap.ext fun x =>
    (show f.app v x ∈ LinearMap.ker (g.app v) by rw [← h.2.2 v]; exact ⟨x, rfl⟩)
  let e := splitOfSection h s hs
  let r : Hom M L := (directSumFst L N).comp e.invHom
  have hef : e.toHom.comp (directSumInl L N) = f := hom_ext fun v => LinearMap.ext fun x => by
    change f.app v x + s.app v 0 = f.app v x; rw [map_zero, add_zero]
  have hes : e.toHom.comp (directSumInr L N) = s := hom_ext fun v => LinearMap.ext fun y => by
    change f.app v 0 + s.app v y = s.app v y; rw [map_zero, zero_add]
  have hge : (directSumSnd L N).comp e.invHom = g := by
    have : g.comp e.toHom = directSumSnd L N := hom_ext fun v => LinearMap.ext fun p => by
      have h1 : g.app v (f.app v p.1) = 0 := hom_congr_app hgf v p.1
      have h2 : g.app v (s.app v p.2) = p.2 := hom_congr_app hs v p.2
      change g.app v (f.app v p.1 + s.app v p.2) = p.2
      rw [map_add, h1, h2, zero_add]
    rw [← this, hom_comp_assoc, e.right_inv, hom_comp_id]
  refine ⟨r, s, ?_, hs, hgf, ?_⟩
  · rw [← hef, hom_comp_assoc, ← hom_comp_assoc e.invHom, e.left_inv, hom_id_comp]
    refine hom_ext fun _ => LinearMap.ext fun _ => rfl
  · have hid : (directSumInl L N).comp (directSumFst L N) +
        (directSumInr L N).comp (directSumSnd L N) = Hom.id (directSum L N) :=
      by refine hom_ext fun _ => LinearMap.ext fun p => Prod.ext (add_zero p.1) (zero_add p.2)
    calc f.comp r + s.comp g
        = e.toHom.comp (((directSumInl L N).comp (directSumFst L N) +
            (directSumInr L N).comp (directSumSnd L N)).comp e.invHom) := by
          dsimp [r]; rw [← hef, ← hes, ← hge]; simp only [hom_add_comp, hom_comp_add, hom_comp_assoc]
      _ = Hom.id M := by rw [hid, hom_id_comp, e.right_inv]

lemma exists_split_data_of_inj {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    (h : ShortExact f g) (hM : M.IsFiniteDim) (hL : IsInjective L) :
    ∃ (r : Hom M L) (s : Hom N M),
      r.comp f = Hom.id L ∧ g.comp s = Hom.id N ∧ g.comp f = 0 ∧
        f.comp r + s.comp g = Hom.id M := by
  obtain ⟨r, hr⟩ := hL.2 f (Hom.id L) hL.1 hM h.1
  have hgf : g.comp f = 0 := hom_ext fun v => LinearMap.ext fun x =>
    (show f.app v x ∈ LinearMap.ker (g.app v) by rw [← h.2.2 v]; exact ⟨x, rfl⟩)
  let e := splitOfRetraction h r hr
  let s : Hom N M := e.invHom.comp (directSumInr L N)
  have hre : (directSumFst L N).comp e.toHom = r := hom_ext fun _ => LinearMap.ext fun m => by dsimp [e, splitOfRetraction, isoOfBijective, isoOfEquiv]; exact add_zero _
  have hge : (directSumSnd L N).comp e.toHom = g := hom_ext fun _ => LinearMap.ext fun m => by dsimp [e, splitOfRetraction, isoOfBijective, isoOfEquiv]; exact zero_add _
  have hfe : e.invHom.comp (directSumInl L N) = f := by
    have : e.toHom.comp f = directSumInl L N := hom_ext fun v => LinearMap.ext fun x => by
      have h1 := hom_congr_app hr v x
      have h2 := hom_congr_app hgf v x
      simp only [hom_comp_app, LinearMap.comp_apply, hom_zero_app, LinearMap.zero_apply,
        hom_id_app, LinearMap.id_apply] at h1 h2
      dsimp [e, splitOfRetraction, isoOfBijective, isoOfEquiv]; exact Prod.ext ((add_zero _).trans h1) ((zero_add _).trans h2)
    rw [← this, ← hom_comp_assoc, e.left_inv, hom_id_comp]
  refine ⟨r, s, hr, ?_, hgf, ?_⟩
  · rw [← hge, hom_comp_assoc, ← hom_comp_assoc e.toHom, e.right_inv, hom_id_comp]
    refine hom_ext fun _ => LinearMap.ext fun _ => rfl
  · have hid : (directSumInl L N).comp (directSumFst L N) +
        (directSumInr L N).comp (directSumSnd L N) = Hom.id (directSum L N) :=
      by refine hom_ext fun _ => LinearMap.ext fun p => Prod.ext (add_zero p.1) (zero_add p.2)
    calc f.comp r + s.comp g
        = e.invHom.comp (((directSumInl L N).comp (directSumFst L N) +
            (directSumInr L N).comp (directSumSnd L N)).comp e.toHom) := by
          dsimp [s]; rw [← hre, ← hge, ← hfe]; simp only [hom_add_comp, hom_comp_add, hom_comp_assoc]
      _ = Hom.id M := by rw [hid, hom_id_comp, e.left_inv]

/-! ### Functoriality of `nakayama` and `invNakayama` and Schanuel uniqueness -/

lemma nakayamaMap_id (M : Rep K V) : nakayamaMap (Hom.id M) = Hom.id (nakayama M) :=
  hom_ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

lemma nakayamaMap_comp {L M N : Rep K V} (g : Hom M N) (f : Hom L M) :
    nakayamaMap (g.comp f) = (nakayamaMap g).comp (nakayamaMap f) :=
  hom_ext fun _ => LinearMap.ext fun (Λ : Module.Dual K _) => LinearMap.ext fun h =>
    congrArg (fun z => Λ z) (hom_comp_assoc h g f).symm

lemma nakayamaMap_zero (M N : Rep K V) : nakayamaMap (0 : Hom M N) = 0 :=
  hom_ext fun _ => LinearMap.ext fun (Λ : Module.Dual K _) => LinearMap.ext fun h => by
    change Λ (h.comp (0 : Hom M N)) = 0; rw [hom_comp_zero]; exact map_zero Λ

lemma nakayamaMap_add {M N : Rep K V} (f g : Hom M N) :
    nakayamaMap (f + g) = nakayamaMap f + nakayamaMap g :=
  hom_ext fun _ => LinearMap.ext fun (Λ : Module.Dual K _) => LinearMap.ext fun h => by
    change Λ (h.comp (f + g)) = Λ (h.comp f) + Λ (h.comp g)
    rw [hom_comp_add, map_add]

lemma nakayamaMap_neg {M N : Rep K V} (f : Hom M N) :
    nakayamaMap (-f) = -nakayamaMap f :=
  hom_ext fun _ => LinearMap.ext fun (Λ : Module.Dual K _) => LinearMap.ext fun h => by
    change Λ (h.comp (-f)) = -Λ (h.comp f)
    rw [hom_comp_neg, map_neg]

lemma invNakayamaMap_id (M : Rep K V) : invNakayamaMap (Hom.id M) = Hom.id (invNakayama M) :=
  hom_ext fun _ => LinearMap.ext fun _ => hom_id_comp _

lemma invNakayamaMap_comp {L M N : Rep K V} (g : Hom M N) (f : Hom L M) :
    invNakayamaMap (g.comp f) = (invNakayamaMap g).comp (invNakayamaMap f) :=
  hom_ext fun _ => LinearMap.ext fun h => hom_comp_assoc g f h

lemma invNakayamaMap_zero (M N : Rep K V) : invNakayamaMap (0 : Hom M N) = 0 :=
  hom_ext fun _ => LinearMap.ext fun _ => hom_zero_comp _

lemma invNakayamaMap_add {M N : Rep K V} (f g : Hom M N) :
    invNakayamaMap (f + g) = invNakayamaMap f + invNakayamaMap g :=
  hom_ext fun _ => LinearMap.ext fun h => hom_add_comp f g h

lemma invNakayamaMap_neg {M N : Rep K V} (f : Hom M N) :
    invNakayamaMap (-f) = -invNakayamaMap f :=
  hom_ext fun _ => LinearMap.ext fun h => hom_neg_comp f h

lemma schanuel_cone_proj {P₁ P₀ Q₁ Q₀ M : Rep K V}
    {f : Hom P₁ P₀} {g : Hom P₀ M} {f' : Hom Q₁ Q₀} {g' : Hom Q₀ M}
    (h : ShortExact f g) (h' : ShortExact f' g')
    (α : Hom P₀ Q₀) (β : Hom P₁ Q₁)
    (hα : g'.comp α = g) (hβ : f'.comp β = α.comp f) :
    ShortExact ((directSumInl P₀ Q₁).comp f + (directSumInr P₀ Q₁).comp β)
      (α.comp (directSumFst P₀ Q₁) - f'.comp (directSumSnd P₀ Q₁)) := by
  refine ⟨fun v x y hxy => h.1 v (by simpa using (Prod.mk.inj hxy).1), fun v q₀ => ?_, fun v => ?_⟩
  · obtain ⟨p₀, hp₀⟩ := h.2.1 v (g'.app v q₀)
    have hq : α.app v p₀ - q₀ ∈ LinearMap.ker (g'.app v) := by
      have := hom_congr_app hα v p₀
      simp only [hom_comp_app, LinearMap.comp_apply] at this
      simp [LinearMap.mem_ker, this, hp₀]
    rw [← h'.2.2 v] at hq
    obtain ⟨q₁, hq₁⟩ := hq
    exact ⟨(p₀, q₁), by
      simp only [hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply]
      change α.app v p₀ - f'.app v q₁ = q₀; rw [hq₁]; abel⟩
  · ext ⟨p₀, q₁⟩
    refine ⟨?_, fun hm => ?_⟩
    · rintro ⟨p₁, hp₁⟩
      have r1 : f.app v p₁ = p₀ := by simpa using (Prod.mk.inj hp₁).1
      have r2 : β.app v p₁ = q₁ := by simpa using (Prod.mk.inj hp₁).2
      subst r1; subst r2
      have t : f'.app v (β.app v p₁) = α.app v (f.app v p₁) := hom_congr_app hβ v p₁
      change ((α.comp (directSumFst P₀ Q₁) - f'.comp (directSumSnd P₀ Q₁)).app v)
        (f.app v p₁, β.app v p₁) = 0
      simp only [hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply]
      exact sub_eq_zero.mpr t.symm
    · change ((α.comp (directSumFst P₀ Q₁) - f'.comp (directSumSnd P₀ Q₁)).app v) (p₀, q₁) = 0 at hm
      simp only [hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply] at hm
      have hsub : α.app v p₀ = f'.app v q₁ := sub_eq_zero.mp hm
      have hp₀ : p₀ ∈ LinearMap.ker (g.app v) := by
        have h1 := hom_congr_app hα v p₀
        have h2 : g'.app v (f'.app v q₁) = 0 :=
          LinearMap.mem_ker.mp (by rw [← h'.2.2 v]; exact ⟨q₁, rfl⟩)
        simp only [hom_comp_app, LinearMap.comp_apply] at h1
        rw [LinearMap.mem_ker, ← h1, hsub, h2]
      rw [← h.2.2 v] at hp₀
      obtain ⟨p₁, rfl⟩ := hp₀
      have hfb := hom_congr_app hβ v p₁
      simp only [hom_comp_app, LinearMap.comp_apply] at hfb
      have hq : β.app v p₁ = q₁ := h'.1 v (hfb.trans hsub)
      exact ⟨p₁, Prod.ext (add_zero (f.app v p₁)) ((zero_add (β.app v p₁)).trans hq)⟩

lemma isARTranslate_unique {M N₁ N₂ : Rep K V}
    (h₁ : IsARTranslate M N₁) (h₂ : IsARTranslate M N₂) : Nonempty (RepIso N₁ N₂) := by
  obtain ⟨hM, _, P₁, P₀, f, g, hP₁, hP₀, hse, ⟨e₁⟩⟩ := h₁
  obtain ⟨_, _, Q₁, Q₀, f', g', hQ₁, hQ₀, hse', ⟨e₂⟩⟩ := h₂
  obtain ⟨α, hα⟩ := hP₀.2 g' g hQ₀.1 hM hse'.2.1
  have hmap : ∀ v (x : P₁.obj v), α.app v (f.app v x) ∈ LinearMap.range (f'.app v) := by
    intro v x
    rw [hse'.2.2 v, LinearMap.mem_ker]
    have h1 := hom_congr_app hα v (f.app v x)
    simp only [hom_comp_app, LinearMap.comp_apply] at h1
    rw [h1]
    exact LinearMap.mem_ker.mp (by rw [← hse.2.2 v]; exact ⟨x, rfl⟩)
  let af : Hom P₁ (imRep f') :=
    ⟨fun v => (α.app v ∘ₗ f.app v).codRestrict _ (hmap v),
     fun a => LinearMap.ext fun x => Subtype.ext <|
       (hom_nat_apply (α.comp f) a x)⟩
  obtain ⟨β, hβ0⟩ := hP₁.2 (imProj f') af hQ₁.1 (im_isFiniteDim f' hQ₀.1)
    (fun v => LinearMap.surjective_rangeRestrict _)
  have hβ : f'.comp β = α.comp f := hom_ext fun v => LinearMap.ext fun x =>
    congrArg Subtype.val (hom_congr_app hβ0 v x)
  have hcone := schanuel_cone_proj hse hse' α β hα hβ
  obtain ⟨r, s, hrf, hgs, hgf, hsum⟩ :=
    exists_split_data_of_proj hcone (directSum_isFiniteDim hP₀.1 hQ₁.1) hQ₀
  set u := (directSumInl P₀ Q₁).comp f + (directSumInr P₀ Q₁).comp β
  set w := α.comp (directSumFst P₀ Q₁) - f'.comp (directSumSnd P₀ Q₁)
  have hsplit_nu : ShortExact (nakayamaMap u) (nakayamaMap w) :=
    shortExact_of_split (r := nakayamaMap r) (s := nakayamaMap s)
      (by rw [← nakayamaMap_comp, hrf, nakayamaMap_id])
      (by rw [← nakayamaMap_comp, hgs, nakayamaMap_id])
      (by rw [← nakayamaMap_comp, hgf, nakayamaMap_zero])
      (by rw [← nakayamaMap_comp, ← nakayamaMap_comp, ← nakayamaMap_add, hsum, nakayamaMap_id])
  have hcomm_nu : (nakayamaMap f').comp (nakayamaMap β) = (nakayamaMap α).comp (nakayamaMap f) := by
    rw [← nakayamaMap_comp, ← nakayamaMap_comp, hβ]
  have hker : Nonempty (RepIso (nakayamaMap f).ker (nakayamaMap f').ker) := by
    refine ⟨isoOfBijective
      ⟨fun v => ((nakayamaMap β).app v).restrict fun x hx => by
        change (nakayamaMap f').app v ((nakayamaMap β).app v x) = 0
        have t : (nakayamaMap f').app v ((nakayamaMap β).app v x) =
            (nakayamaMap α).app v ((nakayamaMap f).app v x) := hom_congr_app hcomm_nu v x
        have hx0 : (nakayamaMap f).app v x = 0 := hx; rw [t, hx0, map_zero],
       fun a => LinearMap.ext fun x => Subtype.ext (hom_nat_apply (nakayamaMap β) a x.1)⟩
      (fun v ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hxy => Subtype.ext <| by
        have hbx : (nakayamaMap β).app v (x₁ - x₂) = 0 :=
          sub_eq_zero.mpr (congrArg Subtype.val hxy)
        have hfx : (nakayamaMap f).app v (x₁ - x₂) = 0 := by
          rw [map_sub, hx₁, hx₂, sub_self]
        have hux : (nakayamaMap u).app v (x₁ - x₂) = 0 := by
          simp only [u, nakayamaMap_add, nakayamaMap_comp, hom_add_app, hom_comp_app,
            LinearMap.add_apply, LinearMap.comp_apply, hfx, hbx, map_zero, add_zero]
        exact sub_eq_zero.mp (hsplit_nu.1 v (hux.trans (map_zero _).symm)))
      (fun v ⟨y, hy⟩ => by
        let z : (nakayama (directSum P₀ Q₁)).obj v :=
          (nakayamaMap (directSumInr P₀ Q₁)).app v y
        have hfst : (nakayamaMap (directSumFst P₀ Q₁)).app v z = 0 := by
          change ((nakayamaMap (directSumFst P₀ Q₁)).comp (nakayamaMap (directSumInr P₀ Q₁))).app v y = 0
          rw [← nakayamaMap_comp]
          have : (directSumFst P₀ Q₁).comp (directSumInr P₀ Q₁) = 0 := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
          rw [this, nakayamaMap_zero]; rfl
        have hsnd : (nakayamaMap (directSumSnd P₀ Q₁)).app v z = y := by
          change ((nakayamaMap (directSumSnd P₀ Q₁)).comp (nakayamaMap (directSumInr P₀ Q₁))).app v y = y
          rw [← nakayamaMap_comp]
          have : (directSumSnd P₀ Q₁).comp (directSumInr P₀ Q₁) = Hom.id Q₁ := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
          rw [this, nakayamaMap_id]; rfl
        have hfst_l : ∀ a, (nakayamaMap (directSumFst P₀ Q₁)).app v
            ((nakayamaMap (directSumInl P₀ Q₁)).app v a) = a := fun a => by
          change ((nakayamaMap (directSumFst P₀ Q₁)).comp (nakayamaMap (directSumInl P₀ Q₁))).app v a = a
          rw [← nakayamaMap_comp]
          have : (directSumFst P₀ Q₁).comp (directSumInl P₀ Q₁) = Hom.id P₀ := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
          rw [this, nakayamaMap_id]; rfl
        have hsnd_l : ∀ a, (nakayamaMap (directSumSnd P₀ Q₁)).app v
            ((nakayamaMap (directSumInl P₀ Q₁)).app v a) = 0 := fun a => by
          change ((nakayamaMap (directSumSnd P₀ Q₁)).comp (nakayamaMap (directSumInl P₀ Q₁))).app v a = 0
          rw [← nakayamaMap_comp]
          have : (directSumSnd P₀ Q₁).comp (directSumInl P₀ Q₁) = 0 := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
          rw [this, nakayamaMap_zero]; rfl
        have hwz : z ∈ LinearMap.ker ((nakayamaMap w).app v) := by
          rw [LinearMap.mem_ker]
          have hw_eq : nakayamaMap w =
              (nakayamaMap α).comp (nakayamaMap (directSumFst P₀ Q₁)) +
                -((nakayamaMap f').comp (nakayamaMap (directSumSnd P₀ Q₁))) := by
            simp only [w, sub_eq_add_neg, nakayamaMap_add, nakayamaMap_neg, nakayamaMap_comp]
          rw [hw_eq]
          simp [hfst, hsnd, (show (nakayamaMap f').app v y = 0 from hy)]
        rw [← hsplit_nu.2.2 v] at hwz
        obtain ⟨x, hx⟩ := hwz
        have hu_eq : (nakayamaMap u).app v x =
            (nakayamaMap (directSumInl P₀ Q₁)).app v ((nakayamaMap f).app v x) +
              (nakayamaMap (directSumInr P₀ Q₁)).app v ((nakayamaMap β).app v x) := by
          simp [u, nakayamaMap_add, nakayamaMap_comp]
        have hfst_r : ∀ b, (nakayamaMap (directSumFst P₀ Q₁)).app v
            ((nakayamaMap (directSumInr P₀ Q₁)).app v b) = 0 := fun b => by
          change ((nakayamaMap (directSumFst P₀ Q₁)).comp (nakayamaMap (directSumInr P₀ Q₁))).app v b = 0
          rw [← nakayamaMap_comp, (show (directSumFst P₀ Q₁).comp (directSumInr P₀ Q₁) = 0 from by refine hom_ext fun _ => LinearMap.ext fun _ => rfl), nakayamaMap_zero]; rfl
        have hsnd_r : ∀ b, (nakayamaMap (directSumSnd P₀ Q₁)).app v
            ((nakayamaMap (directSumInr P₀ Q₁)).app v b) = b := fun b => by
          change ((nakayamaMap (directSumSnd P₀ Q₁)).comp (nakayamaMap (directSumInr P₀ Q₁))).app v b = b
          rw [← nakayamaMap_comp, (show (directSumSnd P₀ Q₁).comp (directSumInr P₀ Q₁) = Hom.id Q₁ from by refine hom_ext fun _ => LinearMap.ext fun _ => rfl), nakayamaMap_id]; rfl
        have hfx : (nakayamaMap f).app v x = 0 := by
          have t := congrArg ((nakayamaMap (directSumFst P₀ Q₁)).app v) (hu_eq.symm.trans hx)
          rw [map_add, hfst_l, hfst_r, add_zero, hfst] at t; exact t
        have hbx : (nakayamaMap β).app v x = y := by
          have t := congrArg ((nakayamaMap (directSumSnd P₀ Q₁)).app v) (hu_eq.symm.trans hx)
          rw [map_add, hsnd_l, hsnd_r, zero_add, hsnd] at t; exact t
        exact ⟨⟨x, hfx⟩, Subtype.ext hbx⟩)⟩
  obtain ⟨ek⟩ := hker
  exact ⟨isoTrans e₁ (isoTrans ek (isoSymm e₂))⟩

lemma isInvARTranslate_unique {M N₁ N₂ : Rep K V}
    (h₁ : IsInvARTranslate M N₁) (h₂ : IsInvARTranslate M N₂) : Nonempty (RepIso N₁ N₂) := by
  obtain ⟨hM, _, I₀, I₁, f, g, hI₀, hI₁, hse, ⟨e₁⟩⟩ := h₁
  obtain ⟨_, _, J₀, J₁, f', g', hJ₀, hJ₁, hse', ⟨e₂⟩⟩ := h₂
  obtain ⟨α, hα⟩ := hJ₀.2 f f' hM hI₀.1 hse.1
  have hker : ∀ v, LinearMap.range (f.app v) ≤ LinearMap.ker ((g'.comp α).app v) := by
    rintro v _ ⟨x, rfl⟩
    have t : α.app v (f.app v x) = f'.app v x := hom_congr_app hα v x
    show g'.app v (α.app v (f.app v x)) = 0
    rw [t]
    exact show f'.app v x ∈ LinearMap.ker (g'.app v) by rw [← hse'.2.2 v]; exact ⟨x, rfl⟩
  let ga : Hom f.coker J₁ :=
    ⟨fun v => (LinearMap.range (f.app v)).liftQ ((g'.comp α).app v) (hker v),
     fun a => LinearMap.ext fun q => by
       obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
       exact hom_nat_apply (g'.comp α) a x⟩
  let ec := cokerIsoOfShortExact hse
  obtain ⟨β, hβ0⟩ := hJ₁.2 (Hom.id I₁) (ga.comp ec.invHom) hI₁.1 hI₁.1 (fun _ => Function.injective_id)
  have hβ : β.comp g = g'.comp α := hom_ext fun v => LinearMap.ext fun x => by
    have h1 := hom_congr_app hβ0 v (g.app v x)
    have h2 : ec.invHom.app v (g.app v x) = Submodule.Quotient.mk x := by
      apply (isoLinearEquiv ec v).injective
      change ec.toHom.app v (ec.invHom.app v (g.app v x)) = ec.toHom.app v (Submodule.Quotient.mk x)
      have := hom_congr_app ec.right_inv v (g.app v x)
      exact this
    have h1' : β.app v (g.app v x) = ga.app v (ec.invHom.app v (g.app v x)) := h1
    change β.app v (g.app v x) = g'.app v (α.app v x); rw [h1', h2]; rfl
  set u := (directSumInl J₀ I₁).comp α + (directSumInr J₀ I₁).comp g
  set w := g'.comp (directSumFst J₀ I₁) - β.comp (directSumSnd J₀ I₁)
  have hcone : ShortExact u w := by
    refine ⟨fun v x y hxy => ?_, fun v j₁ => ?_, fun v => ?_⟩
    · have hxy' : (α.app v x + 0, 0 + g.app v x) = (α.app v y + 0, 0 + g.app v y) := hxy
      have heq : (α.app v x, g.app v x) = (α.app v y, g.app v y) := by
        simpa only [add_zero, zero_add] using hxy'
      have hgx : x - y ∈ LinearMap.ker (g.app v) := by
        simp [LinearMap.mem_ker, sub_eq_zero, (Prod.mk.inj heq).2]
      rw [← hse.2.2 v] at hgx
      obtain ⟨m, hm⟩ := hgx
      have hfm : f'.app v m = 0 := by
        have := hom_congr_app hα v m
        simp only [hom_comp_app, LinearMap.comp_apply] at this
        rw [← this, hm, map_sub, (Prod.mk.inj heq).1, sub_self]
      rw [hse'.1 v (hfm.trans (map_zero _).symm), map_zero] at hm
      exact sub_eq_zero.mp hm.symm
    · obtain ⟨j₀, rfl⟩ := hse'.2.1 v j₁
      exact ⟨(j₀, 0), by
        simp only [w, hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply]
        change g'.app v j₀ - β.app v 0 = g'.app v j₀; rw [map_zero, sub_zero]⟩
    · ext ⟨j₀, i₁⟩
      refine ⟨?_, fun hm => ?_⟩
      · rintro ⟨i₀, hi₀⟩
        have r1 : α.app v i₀ = j₀ := by simpa using (Prod.mk.inj hi₀).1
        have r2 : g.app v i₀ = i₁ := by simpa using (Prod.mk.inj hi₀).2
        subst r1; subst r2
        have t : β.app v (g.app v i₀) = g'.app v (α.app v i₀) := hom_congr_app hβ v i₀
        change (w.app v) (α.app v i₀, g.app v i₀) = 0
        simp only [w, hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply]
        exact sub_eq_zero.mpr t.symm
      · change (w.app v) (j₀, i₁) = 0 at hm
        simp only [w, hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply] at hm
        have hsub : g'.app v j₀ = β.app v i₁ := sub_eq_zero.mp hm
        obtain ⟨i₀, rfl⟩ := hse.2.1 v i₁
        have hbg := hom_congr_app hβ v i₀
        simp only [hom_comp_app, LinearMap.comp_apply] at hbg
        have hj : j₀ - α.app v i₀ ∈ LinearMap.ker (g'.app v) := by
          simp [LinearMap.mem_ker, hsub, hbg]
        rw [← hse'.2.2 v] at hj
        obtain ⟨m, hm⟩ := hj
        have hfm := hom_congr_app hα v m
        have hgf : g.app v (f.app v m) = 0 := show f.app v m ∈ LinearMap.ker (g.app v) by rw [← hse.2.2 v]; exact ⟨m, rfl⟩
        simp only [hom_comp_app, LinearMap.comp_apply] at hfm
        refine ⟨i₀ + f.app v m, Prod.ext ?_ ?_⟩
        · exact show α.app v (i₀ + f.app v m) + 0 = j₀ by rw [add_zero, map_add, hfm, hm, add_sub_cancel]
        · exact show 0 + g.app v (i₀ + f.app v m) = g.app v i₀ by rw [zero_add, map_add, hgf, add_zero]
  obtain ⟨r, s, hrf, hgs, hgf, hsum⟩ :=
    exists_split_data_of_inj hcone (directSum_isFiniteDim hJ₀.1 hI₁.1) hI₀
  have hsplit_inv : ShortExact (invNakayamaMap u) (invNakayamaMap w) :=
    shortExact_of_split (r := invNakayamaMap r) (s := invNakayamaMap s)
      (by rw [← invNakayamaMap_comp, hrf, invNakayamaMap_id])
      (by rw [← invNakayamaMap_comp, hgs, invNakayamaMap_id])
      (by rw [← invNakayamaMap_comp, hgf, invNakayamaMap_zero])
      (by rw [← invNakayamaMap_comp, ← invNakayamaMap_comp, ← invNakayamaMap_add, hsum,
              invNakayamaMap_id])
  have hcomm_inv : (invNakayamaMap β).comp (invNakayamaMap g) =
      (invNakayamaMap g').comp (invNakayamaMap α) := by
    rw [← invNakayamaMap_comp, ← invNakayamaMap_comp, hβ]
  have hcok : Nonempty (RepIso (invNakayamaMap g).coker (invNakayamaMap g').coker) := by
    refine ⟨isoOfBijective
      ⟨fun v => Submodule.mapQ _ _ ((invNakayamaMap β).app v) fun _ ⟨x, hx⟩ =>
        ⟨(invNakayamaMap α).app v x, by
          have := hom_congr_app hcomm_inv v x
          simpa [hx] using this.symm⟩,
       fun a => LinearMap.ext fun q => by
         obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
         exact congrArg Submodule.Quotient.mk (hom_nat_apply (invNakayamaMap β) a y)⟩
      (fun v q₁ q₂ hq => by
        obtain ⟨y₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
        obtain ⟨y₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
        refine eq_of_sub_eq_zero ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
        have hq' : (Submodule.Quotient.mk ((invNakayamaMap β).app v (y₁ - y₂)) :
            ((invNakayamaMap g').coker).obj v) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr hq
        have hby : (invNakayamaMap β).app v (y₁ - y₂) ∈
            LinearMap.range ((invNakayamaMap g').app v) :=
          (Submodule.Quotient.mk_eq_zero _).mp hq'
        obtain ⟨j₀, hj₀⟩ := hby
        let z := (invNakayamaMap (directSumInl J₀ I₁)).app v j₀ +
          (invNakayamaMap (directSumInr J₀ I₁)).app v (y₁ - y₂)
        have hwz : z ∈ LinearMap.ker ((invNakayamaMap w).app v) := by
          rw [LinearMap.mem_ker]
          have hw_eq : invNakayamaMap w =
              (invNakayamaMap g').comp (invNakayamaMap (directSumFst J₀ I₁)) +
                -((invNakayamaMap β).comp (invNakayamaMap (directSumSnd J₀ I₁))) := by
            simp only [w, sub_eq_add_neg, invNakayamaMap_add, invNakayamaMap_neg,
              invNakayamaMap_comp]
          have h1 : (invNakayamaMap (directSumFst J₀ I₁)).app v z = j₀ := by
            simp only [z, map_add]
            change ((invNakayamaMap (directSumFst J₀ I₁)).comp
                (invNakayamaMap (directSumInl J₀ I₁))).app v j₀ +
              ((invNakayamaMap (directSumFst J₀ I₁)).comp
                (invNakayamaMap (directSumInr J₀ I₁))).app v (y₁ - y₂) = j₀
            rw [← invNakayamaMap_comp, ← invNakayamaMap_comp]
            have e1 : (directSumFst J₀ I₁).comp (directSumInl J₀ I₁) = Hom.id J₀ := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
            have e2 : (directSumFst J₀ I₁).comp (directSumInr J₀ I₁) = 0 := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
            rw [e1, e2, invNakayamaMap_id, invNakayamaMap_zero]; simp
          have h2 : (invNakayamaMap (directSumSnd J₀ I₁)).app v z = y₁ - y₂ := by
            simp only [z, map_add]
            change ((invNakayamaMap (directSumSnd J₀ I₁)).comp
                (invNakayamaMap (directSumInl J₀ I₁))).app v j₀ +
              ((invNakayamaMap (directSumSnd J₀ I₁)).comp
                (invNakayamaMap (directSumInr J₀ I₁))).app v (y₁ - y₂) = y₁ - y₂
            rw [← invNakayamaMap_comp, ← invNakayamaMap_comp]
            have e1 : (directSumSnd J₀ I₁).comp (directSumInl J₀ I₁) = 0 := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
            have e2 : (directSumSnd J₀ I₁).comp (directSumInr J₀ I₁) = Hom.id I₁ := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
            rw [e1, e2, invNakayamaMap_id, invNakayamaMap_zero]; simp
          rw [hw_eq]; simp [h1, h2, hj₀]
        rw [← hsplit_inv.2.2 v] at hwz
        obtain ⟨x, hx⟩ := hwz
        refine ⟨x, ?_⟩
        have := congrArg ((invNakayamaMap (directSumSnd J₀ I₁)).app v) hx
        have hL : (invNakayamaMap (directSumSnd J₀ I₁)).app v ((invNakayamaMap u).app v x) =
            (invNakayamaMap g).app v x := by
          change ((invNakayamaMap (directSumSnd J₀ I₁)).comp (invNakayamaMap u)).app v x = _
          rw [← invNakayamaMap_comp]
          have : (directSumSnd J₀ I₁).comp u = g := hom_ext fun _ => LinearMap.ext fun x => by dsimp [u]; exact zero_add _
          rw [this]
        have hR : (invNakayamaMap (directSumSnd J₀ I₁)).app v z = y₁ - y₂ := by
          simp only [z, map_add]
          change ((invNakayamaMap (directSumSnd J₀ I₁)).comp
              (invNakayamaMap (directSumInl J₀ I₁))).app v j₀ +
            ((invNakayamaMap (directSumSnd J₀ I₁)).comp
              (invNakayamaMap (directSumInr J₀ I₁))).app v (y₁ - y₂) = y₁ - y₂
          rw [← invNakayamaMap_comp, ← invNakayamaMap_comp]
          have e1 : (directSumSnd J₀ I₁).comp (directSumInl J₀ I₁) = 0 := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
          have e2 : (directSumSnd J₀ I₁).comp (directSumInr J₀ I₁) = Hom.id I₁ := by refine hom_ext fun _ => LinearMap.ext fun _ => rfl
          rw [e1, e2, invNakayamaMap_id, invNakayamaMap_zero]; simp
        exact hL.symm.trans (this.trans hR))
      (fun v q => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        obtain ⟨z, hz⟩ := hsplit_inv.2.1 v (-y)
        let j₀ := (invNakayamaMap (directSumFst J₀ I₁)).app v z
        let i₁ := (invNakayamaMap (directSumSnd J₀ I₁)).app v z
        have hwz : (invNakayamaMap g').app v j₀ - (invNakayamaMap β).app v i₁ = -y := by
          have hw_eq : invNakayamaMap w =
              (invNakayamaMap g').comp (invNakayamaMap (directSumFst J₀ I₁)) +
                -((invNakayamaMap β).comp (invNakayamaMap (directSumSnd J₀ I₁))) := by
            simp only [w, sub_eq_add_neg, invNakayamaMap_add, invNakayamaMap_neg,
              invNakayamaMap_comp]
          rw [hw_eq] at hz
          simpa [j₀, i₁, sub_eq_add_neg] using hz
        refine ⟨Submodule.Quotient.mk i₁, ?_⟩
        refine eq_of_sub_eq_zero ((Submodule.Quotient.mk_eq_zero _).mpr ⟨j₀, ?_⟩)
        have h' : (invNakayamaMap β).app v i₁ - (invNakayamaMap g').app v j₀ = y := by
          simpa [neg_sub] using congrArg Neg.neg hwz
        rw [← h']; abel)⟩
  obtain ⟨ec'⟩ := hcok
  exact ⟨isoTrans e₁ (isoTrans ec' (isoSymm e₂))⟩

end RepBasic
/-! ## Section 3: Free projectives, coinduced injectives, heredity, and Nakayama duality -/

section IndCoind

variable {K : Type} [Field K] {V : Type} [Quiver.{0} V]

/-- Free projective representation `KQ e_w ⊗_K W` generated by a `K`-module `W` at vertex `w`. -/
noncomputable abbrev ind (W : Type) [AddCommGroup W] [Module K W] (w : V) : Rep K V where
  obj x := Quiver.Path w x →₀ W
  map a := Finsupp.lmapDomain W K fun p => p.cons a

lemma ind_pathMap {W : Type} [AddCommGroup W] [Module K W] (w : V)
    {x y : V} (q : Quiver.Path x y) (p : Quiver.Path w x) (m : W) :
    pathMap (ind (K := K) (V := V) W w) q (Finsupp.single p m) = Finsupp.single (p.comp q) m := by
  induction q with
  | nil => rfl
  | cons q a ih =>
    simp only [pathMap_cons, LinearMap.comp_apply, ih, ind, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Quiver.Path.comp_cons]

noncomputable def indLift {W : Type} [AddCommGroup W] [Module K W] {w : V} {M : Rep K V}
    (g : W →ₗ[K] M.obj w) : Hom (ind (K := K) (V := V) W w) M where
  app x := Finsupp.lsum K fun p : Quiver.Path w x => (pathMap M p).comp g
  naturality a := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext fun m => ?_
    simp [ind]

@[simp] lemma indLift_single {W : Type} [AddCommGroup W] [Module K W] {w : V} {M : Rep K V}
    (g : W →ₗ[K] M.obj w) {x : V} (p : Quiver.Path w x) (m : W) :
    (indLift g).app x (Finsupp.single p m) = pathMap M p (g m) := by
  dsimp [indLift]; simp

lemma hom_from_ind_apply {W : Type} [AddCommGroup W] [Module K W] {w : V} {M : Rep K V}
    (f : Hom (ind (K := K) (V := V) W w) M) {x : V} (p : Quiver.Path w x) (m : W) :
    f.app x (Finsupp.single p m) = pathMap M p (f.app w (Finsupp.single .nil m)) := by
  have t := hom_nat_path f p (Finsupp.single .nil m)
  rw [ind_pathMap, path_nil_comp] at t; exact t.symm

lemma hom_from_ind_ext {W : Type} [AddCommGroup W] [Module K W] {w : V} {M : Rep K V}
    {f₁ f₂ : Hom (ind (K := K) (V := V) W w) M}
    (h : ∀ m : W, f₁.app w (Finsupp.single .nil m) = f₂.app w (Finsupp.single .nil m)) :
    f₁ = f₂ :=
  hom_ext fun x => Finsupp.lhom_ext' fun p => LinearMap.ext fun m =>
    (hom_from_ind_apply f₁ p m).trans ((congrArg (pathMap M p) (h m)).trans (hom_from_ind_apply f₂ p m).symm)

noncomputable def indMapLinear {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] (w : V) (φ : W₁ →ₗ[K] W₂) :
    Hom (ind (K := K) (V := V) W₁ w) (ind (K := K) (V := V) W₂ w) :=
  indLift ((Finsupp.lsingle (.nil : Quiver.Path w w)).comp φ)

@[simp] lemma indMapLinear_single {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] (w : V) (φ : W₁ →ₗ[K] W₂)
    {x : V} (p : Quiver.Path w x) (m : W₁) :
    (indMapLinear w φ).app x (Finsupp.single p m) = Finsupp.single p (φ m) := by
  dsimp [indMapLinear]; rw [indLift_single, LinearMap.comp_apply, Finsupp.lsingle_apply, ind_pathMap, path_nil_comp]

noncomputable def indPrecomp {W : Type} [AddCommGroup W] [Module K W]
    {u w : V} (a : u ⟶ w) : Hom (ind (K := K) (V := V) W w) (ind (K := K) (V := V) W u) :=
  indLift (Finsupp.lsingle (Quiver.Hom.toPath a))

@[simp] lemma indPrecomp_single {W : Type} [AddCommGroup W] [Module K W]
    {u w : V} (a : u ⟶ w) {x : V} (p : Quiver.Path w x) (m : W) :
    (indPrecomp (K := K) a).app x (Finsupp.single p m) =
      Finsupp.single ((Quiver.Hom.toPath a).comp p) m := by
  dsimp [indPrecomp]; rw [indLift_single, Finsupp.lsingle_apply, ind_pathMap]

lemma ind_isFiniteDim [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W] (w : V) :
    (ind (K := K) (V := V) W w).IsFiniteDim := fun x => by
  haveI : Finite (Quiver.Path w x) := finite_path hA w x
  change Module.Finite K (Quiver.Path w x →₀ W)
  infer_instance

lemma ind_isProjective [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W] (w : V) :
    IsProjective (ind (K := K) (V := V) W w) := by
  refine ⟨ind_isFiniteDim hA W w, fun A B p f _ _ hs => ?_⟩
  obtain ⟨s, hs'⟩ := LinearMap.exists_rightInverse_of_surjective (p.app w) (LinearMap.range_eq_top.mpr (hs w))
  refine ⟨indLift (s.comp ((f.app w).comp (Finsupp.lsingle .nil))), ?_⟩
  refine hom_from_ind_ext fun m => ?_
  change p.app w ((indLift (s.comp ((f.app w).comp (Finsupp.lsingle .nil)))).app w
    (Finsupp.single .nil m)) = f.app w (Finsupp.single .nil m)
  rw [indLift_single, pathMap_nil]
  exact LinearMap.congr_fun hs' (f.app w (Finsupp.single .nil m))

lemma projRep_eq_ind (v : V) : projRep K V v = ind (K := K) (V := V) K v := rfl

lemma projRep_isFiniteDim [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V) (v : V) :
    (projRep K V v).IsFiniteDim := ind_isFiniteDim hA K v

lemma projRep_isProjective [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V) (v : V) :
    IsProjective (projRep K V v) := ind_isProjective hA K v

noncomputable def indDecompProj {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (w : V) : ∃ n : ℕ, Nonempty (RepIso (ind (K := K) (V := V) W w)
      (piRep fun _ : Fin n => projRep K V w)) := by
  let n := Module.finrank K W
  let b : Module.Basis (Fin n) K W := Module.finBasis K W
  let e : W ≃ₗ[K] (Fin n → K) := b.equivFun
  refine ⟨n, ⟨isoOfEquiv
    (fun x =>
      { toFun := fun ξ i => ξ.mapRange (fun m => e m i) (by simp)
        invFun := fun g => ∑ i : Fin n, (g i).mapRange (fun c => c • b i) (by simp)
        map_add' := fun ξ₁ ξ₂ => funext fun i => Finsupp.mapRange_add (by simp) ξ₁ ξ₂
        map_smul' := fun c ξ => funext fun i => Finsupp.ext fun p => by
          change e (c • ξ p) i = c * e (ξ p) i; rw [map_smul]; rfl
        left_inv := fun ξ => Finsupp.ext fun p => by
          simp only [Finsupp.finset_sum_apply, Finsupp.mapRange_apply]
          exact b.sum_equivFun (ξ p)
        right_inv := fun g => funext fun i => Finsupp.ext fun p => by
          change e ((∑ j : Fin n, (g j).mapRange (fun c => c • b j) (by simp)) p) i = g i p
          rw [Finsupp.finset_sum_apply, map_sum, Finset.sum_apply]
          change (∑ j : Fin n, e ((g j p) • b j) i) = g i p
          simp only [map_smul, Pi.smul_apply, e,
            Module.Basis.equivFun_self, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] })
    (fun a ξ => funext fun i => symm <| by
      change Finsupp.mapRange (fun m => e m i) (by simp) ((ind W w).map a ξ) =
        (projRep K V w).map a (Finsupp.mapRange (fun m => e m i) (by simp) ξ)
      exact Finsupp.induction_linear ξ
        (by
          have h1 : (ind (K := K) W w).map a 0 = 0 := ((ind (K := K) W w).map a).map_zero
          have h2 : (projRep K V w).map a 0 = 0 := ((projRep K V w).map a).map_zero
          rw [h1, Finsupp.mapRange_zero, Finsupp.mapRange_zero]; exact h2.symm)
        (fun x y hx hy => by
          have h1 : (ind (K := K) W w).map a (x + y) =
              (ind (K := K) W w).map a x + (ind (K := K) W w).map a y :=
            ((ind (K := K) W w).map a).map_add x y
          have h2 := ((projRep K V w).map a).map_add
            (Finsupp.mapRange (fun m => e m i) (by simp) x)
            (Finsupp.mapRange (fun m => e m i) (by simp) y)
          exact (congrArg (Finsupp.mapRange (fun m => e m i) (by simp)) h1).trans
            ((Finsupp.mapRange_add (by simp) _ _).trans ((congrArg₂ (· + ·) hx hy).trans
              (h2.symm.trans (congrArg ((projRep K V w).map a)
                (Finsupp.mapRange_add (by simp) x y).symm)))))
        fun p m => by
          change Finsupp.mapRange (fun m => e m i) (by simp)
              (Finsupp.mapDomain (fun q => q.cons a) (Finsupp.single p m)) =
            Finsupp.mapDomain (fun q => q.cons a)
              (Finsupp.mapRange (fun m => e m i) (by simp) (Finsupp.single p m))
          rw [Finsupp.mapDomain_single, Finsupp.mapRange_single, Finsupp.mapRange_single,
            Finsupp.mapDomain_single])⟩⟩

/-- Coinduced injective representation `Hom_K(e_w KQ, W)` at vertex `w`. -/
noncomputable abbrev coind (W : Type) [AddCommGroup W] [Module K W] (w : V) : Rep K V where
  obj x := (Quiver.Path x w →₀ K) →ₗ[K] W
  map a :=
    { toFun := fun φ => φ.comp (Finsupp.lmapDomain K K fun p => (Quiver.Hom.toPath a).comp p)
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }

lemma coind_map_single {W : Type} [AddCommGroup W] [Module K W] (w : V)
    {x y : V} (a : x ⟶ y) (φ : (coind (K := K) (V := V) W w).obj x) (p : Quiver.Path y w) :
    (coind (K := K) (V := V) W w).map a φ (Finsupp.single p 1) =
      φ (Finsupp.single ((Quiver.Hom.toPath a).comp p) 1) := by
  simp [coind]

lemma coind_pathMap_single {W : Type} [AddCommGroup W] [Module K W] (w : V)
    {x y : V} (q : Quiver.Path x y) (φ : (coind (K := K) (V := V) W w).obj x)
    (p : Quiver.Path y w) :
    pathMap (coind (K := K) (V := V) W w) q φ (Finsupp.single p 1) =
      φ (Finsupp.single (q.comp p) 1) := by
  induction q with
  | nil => rw [path_nil_comp]; rfl
  | cons q a ih =>
    rw [pathMap_cons, LinearMap.comp_apply, coind_map_single, ih, ← Quiver.Path.comp_assoc]; rfl

lemma coind_elem_ext {W : Type} [AddCommGroup W] [Module K W] {w x : V}
    {φ₁ φ₂ : (coind (K := K) (V := V) W w).obj x}
    (h : ∀ p : Quiver.Path x w, φ₁ (Finsupp.single p 1) = φ₂ (Finsupp.single p 1)) :
    φ₁ = φ₂ :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring (h p)

noncomputable def coindMk {W : Type} [AddCommGroup W] [Module K W] {w x : V}
    (f : Quiver.Path x w → W) : (coind (K := K) (V := V) W w).obj x :=
  Finsupp.lsum K fun p => LinearMap.toSpanSingleton K W (f p)

@[simp] lemma coindMk_single {W : Type} [AddCommGroup W] [Module K W] {w x : V}
    (f : Quiver.Path x w → W) (p : Quiver.Path x w) :
    coindMk (K := K) f (Finsupp.single p 1) = f p := by
  simp [coindMk]

noncomputable def coindLift {W : Type} [AddCommGroup W] [Module K W] {w : V} {M : Rep K V}
    (g : M.obj w →ₗ[K] W) : Hom M (coind (K := K) (V := V) W w) where
  app x :=
    { toFun := fun m => coindMk fun p => g (pathMap M p m)
      map_add' := fun m₁ m₂ => coind_elem_ext fun p => by
        rw [coindMk_single, LinearMap.add_apply, coindMk_single, coindMk_single, map_add, map_add]
      map_smul' := fun c m => coind_elem_ext fun p => by
        rw [coindMk_single, RingHom.id_apply, LinearMap.smul_apply, coindMk_single, map_smul, map_smul] }
  naturality a := LinearMap.ext fun m => coind_elem_ext fun p => by
    change (coindMk fun q => g (pathMap M q m)) (Finsupp.mapDomain (fun q => a.toPath.comp q) (Finsupp.single p 1)) =
      (coindMk fun q => g (pathMap M q (M.map a m))) (Finsupp.single p 1)
    rw [Finsupp.mapDomain_single, coindMk_single,
      coindMk_single, pathMap_comp, LinearMap.comp_apply, pathMap_toPath]

lemma coind_isFiniteDim [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W] (w : V) :
    (coind (K := K) (V := V) W w).IsFiniteDim := fun x => by
  haveI : Finite (Quiver.Path x w) := finite_path hA x w
  haveI : Module.Finite K (Quiver.Path x w →₀ K) := inferInstance
  change Module.Finite K ((Quiver.Path x w →₀ K) →ₗ[K] W)
  infer_instance

lemma coind_isInjective [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W] (w : V) :
    IsInjective (coind (K := K) (V := V) W w) := by
  refine ⟨coind_isFiniteDim hA W w, fun A B i f _ _ hinj => ?_⟩
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (i.app w)
    (LinearMap.ker_eq_bot.mpr (hinj w))
  let ev : (coind (K := K) (V := V) W w).obj w →ₗ[K] W :=
    LinearMap.applyₗ (Finsupp.single (.nil : Quiver.Path w w) (1 : K))
  refine ⟨coindLift (ev.comp ((f.app w).comp r)), hom_ext fun x => LinearMap.ext fun a =>
    coind_elem_ext fun p => ?_⟩
  change (coindMk fun q => ev (f.app w (r (pathMap B q (i.app x a))))) (Finsupp.single p 1) =
    f.app x a (Finsupp.single p 1)
  rw [coindMk_single, hom_nat_path i p a]
  have hr' : r (i.app w (pathMap A p a)) = pathMap A p a := LinearMap.congr_fun hr (pathMap A p a)
  rw [hr']
  have hnat := congrArg (fun φ => φ (Finsupp.single .nil 1)) (hom_nat_path f p a)
  rw [coind_pathMap_single] at hnat; exact hnat.symm

lemma injRep_eq_coind (v : V) : injRep K V v = coind (K := K) (V := V) K v := rfl

lemma injRep_isFiniteDim [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V) (v : V) :
    (injRep K V v).IsFiniteDim := coind_isFiniteDim hA K v

lemma injRep_isInjective [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V) (v : V) :
    IsInjective (injRep K V v) := coind_isInjective hA K v

noncomputable def coindMapLinear {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] (w : V) (φ : W₁ →ₗ[K] W₂) :
    Hom (coind (K := K) (V := V) W₁ w) (coind (K := K) (V := V) W₂ w) where
  app x := LinearMap.llcomp K (Quiver.Path x w →₀ K) W₁ W₂ φ
  naturality _ := rfl

noncomputable def coindPostcomp {W : Type} [AddCommGroup W] [Module K W]
    {u w : V} (a : u ⟶ w) :
    Hom (coind (K := K) (V := V) W w) (coind (K := K) (V := V) W u) where
  app x :=
    { toFun := fun φ => φ.comp (Finsupp.lmapDomain K K fun p => p.cons a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality c := LinearMap.ext fun φ => coind_elem_ext fun p => by
    simp [coind, Quiver.Path.comp_cons]

/-! ### Heredity of `KQ`: subobjects of projectives are projective, quotients of injectives are injective -/

lemma subobject_of_free_decomp [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {ι : Type} {W : ι → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] {w : ι → V}
    {R : Rep K V} (hR : R.IsFiniteDim)
    (emb : Hom R (piRep fun j => ind (K := K) (V := V) (W j) (w j))) (hemb : emb.Injective) :
    ∃ (U : V → Type) (_ : ∀ v, AddCommGroup (U v)) (_ : ∀ v, Module K (U v))
      (_ : ∀ v, Module.Finite K (U v)),
      Nonempty (RepIso (piRep fun v : V => ind (K := K) (V := V) (U v) v) R) := by
  let rad : ∀ v : V, Submodule K (R.obj v) := fun v =>
    ⨆ (u : V) (a : u ⟶ v), LinearMap.range (R.map a)
  have hcomp : ∀ v : V, ∃ C : Submodule K (R.obj v), IsCompl (rad v) C :=
    fun v => Submodule.exists_isCompl (rad v)
  choose C hC using hcomp
  haveI : ∀ v, Module.Finite K (C v) := fun v => by haveI := hR v; infer_instance
  let F : Hom (piRep fun v : V => ind (K := K) (V := V) (C v) v) R :=
    piDesc fun v => indLift (C v).subtype
  have hF_surj : F.Surjective := fun v =>
    (inArrow_wf hA).induction (C := fun v => Function.Surjective (F.app v)) v fun v ih x => by
    have htop : (rad v ⊔ C v : Submodule K (R.obj v)) = ⊤ := (hC v).codisjoint.eq_top
    have hx : x ∈ rad v ⊔ C v := htop ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hx
    obtain ⟨r, hr, c, hc, rfl⟩ := hx
    have hrad_sub : rad v ≤ LinearMap.range (F.app v) := by
      refine iSup_le fun u => iSup_le fun a => ?_
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := ih u ⟨a⟩ y
      exact ⟨(piRep _).map a z, (hom_nat_apply F a z).symm⟩
    have hc_mem : c ∈ LinearMap.range (F.app v) := by
      classical
      refine ⟨(piIncl (fun t : V => ind (K := K) (V := V) (C t) t) v).app v
        (Finsupp.single .nil ⟨c, hc⟩), ?_⟩
      have hsapp : ∀ (s : Finset V) (φ : V → Hom (piRep fun t : V => ind (K := K) (V := V) (C t) t) R),
          (∑ t ∈ s, φ t).app v = ∑ t ∈ s, (φ t).app v := fun s φ => by
        induction s using Finset.induction_on with | empty => rfl | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      dsimp [F, piDesc]; rw [hsapp, LinearMap.sum_apply]
      have : (∑ t : V, (indLift (C t).subtype).app v
          ((piProj (fun t : V => ind (K := K) (V := V) (C t) t) t).app v
            ((piIncl (fun t : V => ind (K := K) (V := V) (C t) t) v).app v
              (Finsupp.single .nil ⟨c, hc⟩)))) = c := by
        rw [Finset.sum_eq_single v]
        · change (indLift (C v).subtype).app v (Pi.single v (Finsupp.single .nil ⟨c, hc⟩) v) = c
          rw [Pi.single_eq_same, indLift_single, pathMap_nil]; rfl
        · intro t _ htv
          dsimp [piProj, piIncl]
          rw [Pi.single_eq_of_ne htv, map_zero]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      exact this
    exact Submodule.add_mem _ (hrad_sub hr) hc_mem
  have hF_inj : F.Injective := by
    classical
    letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
    intro t
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    rw [LinearMap.mem_ker] at hg
    have hsum0 : ∑ v : V, ∑ p : Quiver.Path v t,
        pathMap R p ((g v p : C v) : R.obj v) = 0 := by
      have : F.app t g = ∑ v : V, ∑ p : Quiver.Path v t,
          pathMap R p ((g v p : C v) : R.obj v) := by
        have h1 : F.app t g = ∑ v : V, (indLift (C v).subtype).app t (g v) := by
          have : ∀ (s : Finset V) (φ : V → Hom (piRep fun v : V => ind (K := K) (V := V) (C v) v) R),
              (∑ v ∈ s, φ v).app t = ∑ v ∈ s, (φ v).app t := fun s φ => by
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih => simp [Finset.sum_insert ha, ih]
          dsimp [F, piDesc]; rw [this, LinearMap.sum_apply]; rfl
        rw [h1]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [indLift, Finsupp.lsum_apply, Finsupp.sum]
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        rw [Finsupp.notMem_support_iff.mp hp]; simp
      exact this.symm.trans hg
    by_contra hne
    have hex : ∃ n : ℕ, ∃ (v : V) (p : Quiver.Path v t), p.length = n ∧ g v p ≠ 0 := by
      have : ∃ (v : V) (p : Quiver.Path v t), g v p ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (funext fun v => Finsupp.ext fun p => hall v p)
      obtain ⟨v, p, hp⟩ := this
      exact ⟨p.length, v, p, rfl, hp⟩
    let n₀ := Nat.find hex
    obtain ⟨v₀, p₀, hlen₀, hne₀⟩ := Nat.find_spec hex
    have hmin : ∀ (v : V) (p : Quiver.Path v t), p.length < n₀ → g v p = 0 := by
      intro v p hlt
      by_contra hgp
      exact Nat.find_min hex hlt ⟨v, p, rfl, hgp⟩
    have hemb0 := congrArg (emb.app t) hsum0
    simp only [map_sum, map_zero, ← hom_nat_path emb] at hemb0
    let c₀ : R.obj v₀ := (g v₀ p₀ : R.obj v₀)
    have hc₀_ne : c₀ ≠ 0 := fun h => hne₀ (Subtype.ext h)
    let r₀ : R.obj v₀ := ∑ v : V, ∑ r : {r : Quiver.Path v v₀ // 0 < r.length},
      pathMap R r.1 (g v (r.1.comp p₀) : R.obj v)
    have hr₀_rad : r₀ ∈ rad v₀ := by
      refine Submodule.sum_mem _ fun v _ => Submodule.sum_mem _ fun ⟨r, hr⟩ _ => ?_
      cases r with
      | nil => exact absurd hr (lt_irrefl 0)
      | cons r' a =>
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem a ⟨pathMap R r' _, rfl⟩)
    have hcr : c₀ + r₀ = 0 := by
      apply hemb v₀
      rw [map_zero, map_add]
      refine funext fun j => Finsupp.ext fun q₀ => ?_
      have hcoord := congrArg (fun ξ => ξ j (q₀.comp p₀)) hemb0
      simp only [Pi.zero_apply, Finsupp.coe_zero, Finset.sum_apply, Finsupp.finset_sum_apply] at hcoord
      have hpm : ∀ {u y : V} (p : Quiver.Path u y) (ξ : Quiver.Path (w j) u →₀ W j)
          (s : Quiver.Path (w j) y),
          (pathMap (ind (K := K) (V := V) (W j) (w j)) p ξ) s =
            ∑ q : Quiver.Path (w j) u, if q.comp p = s then ξ q else 0 := by
        intro u y p ξ s
        refine Finsupp.induction_linear ξ (by simp) (fun a b ha hb => by
            simp [map_add, ha, hb, ← Finset.sum_add_distrib, ite_add_zero]) fun q m => ?_
        rw [ind_pathMap, Finsupp.single_apply]
        rw [Finset.sum_eq_single q]
        · simp
        · intro q' _ hq'
          split_ifs with h
          · simp [Finsupp.single_apply, hq'.symm]
          · rfl
        · intro hq; exact absurd (Finset.mem_univ q) hq
      have hpi : ∀ {u y : V} (sp : Quiver.Path u y)
          (η : (piRep fun j => ind (K := K) (V := V) (W j) (w j)).obj u),
          (pathMap (piRep fun j => ind (K := K) (V := V) (W j) (w j)) sp η) j =
            pathMap (ind (K := K) (V := V) (W j) (w j)) sp (η j) := by
        intro u y sp η
        induction sp with
        | nil => rfl
        | cons sp a ih =>
          rw [pathMap_cons, pathMap_cons, LinearMap.comp_apply, LinearMap.comp_apply, ← ih]; rfl
      have hsplit : ∀ v : V,
          (∑ r : Quiver.Path v v₀, emb.app v₀ (pathMap R r (g v (r.comp p₀) : R.obj v)) j q₀) =
          (if h : v = v₀ then emb.app v₀ (h ▸ (g v (h ▸ p₀) : R.obj v)) j q₀ else 0) +
          ∑ r : {r : Quiver.Path v v₀ // 0 < r.length},
            emb.app v₀ (pathMap R r.1 (g v (r.1.comp p₀) : R.obj v)) j q₀ := by
        intro v
        by_cases hv : v = v₀
        · subst hv
          have hnil : (.nil : Quiver.Path v v).comp p₀ = p₀ := by
            clear * -; induction p₀ with | nil => rfl | cons p a ih => simp [Quiver.Path.comp_cons, ih]
          rw [dif_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ (.nil : Quiver.Path v v))]
          refine congrArg₂ (· + ·) (by dsimp; rw [hnil]) ?_
          exact Finset.sum_bij
            (fun (r : Quiver.Path v v) (hr : r ∈ Finset.univ.erase (.nil : Quiver.Path v v)) =>
              (⟨r, by
                cases r with
                | nil => exact absurd rfl (Finset.mem_erase.mp hr).1
                | cons _ _ => exact Nat.succ_pos _⟩ : {r : Quiver.Path v v // 0 < r.length}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨r, hr⟩ _ => ⟨r, Finset.mem_erase.mpr
              ⟨fun h => by subst h; exact absurd hr (lt_irrefl 0), Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => by dsimp)
        · rw [dif_neg hv, zero_add]
          exact Finset.sum_bij
            (fun (r : Quiver.Path v v₀) (_ : r ∈ Finset.univ) =>
              (⟨r, by
                cases r with
                | nil => exact absurd rfl hv
                | cons _ _ => exact Nat.succ_pos _⟩ : {r : Quiver.Path v v₀ // 0 < r.length}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨r, hr⟩ _ => ⟨r, Finset.mem_univ _, rfl⟩)
            (fun _ _ => by dsimp)
      have htotal : (∑ v : V, ∑ r : Quiver.Path v v₀,
          emb.app v₀ (pathMap R r (g v (r.comp p₀) : R.obj v)) j q₀) = 0 := by
        have hpr : ∀ (v : V) (r : Quiver.Path v v₀),
            emb.app v₀ (pathMap R r (g v (r.comp p₀) : R.obj v)) j q₀ =
              (pathMap (ind (K := K) (V := V) (W j) (w j)) (r.comp p₀)
                (emb.app v (g v (r.comp p₀) : R.obj v) j)) (q₀.comp p₀) := by
          intro v r
          rw [← hom_nat_path emb r, hpi, hpm, hpm]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hqr : q.comp r = q₀
          · rw [if_pos hqr, if_pos (by rw [← Quiver.Path.comp_assoc, hqr])]
          · rw [if_neg hqr, if_neg fun h => hqr (path_comp_right_injective p₀
              (by change (q.comp r).comp p₀ = q₀.comp p₀; rwa [Quiver.Path.comp_assoc]))]
        simp_rw [hpr]
        have hcoord2 : (∑ v : V, ∑ p : Quiver.Path v t,
            (pathMap (piRep fun j => ind (K := K) (V := V) (W j) (w j)) p
              (emb.app v (g v p : R.obj v))) j (q₀.comp p₀)) = 0 := hcoord
        rw [← hcoord2]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp_rw [hpi]
        refine Finset.sum_bij_ne_zero (fun r _ _ => r.comp p₀)
          (fun _ _ _ => Finset.mem_univ _)
          (fun r₁ _ _ r₂ _ _ h => path_comp_right_injective p₀ h)
          (fun p _ hp => by
            by_cases hlt : p.length < p₀.length
            · have hg0 : (g v p : R.obj v) = 0 := congrArg Subtype.val (hmin v p (by omega))
              rw [hg0, map_zero] at hp
              have hz : (pathMap (ind (K := K) (V := V) (W j) (w j)) p (0 : Quiver.Path (w j) v →₀ W j))
                  (q₀.comp p₀) = 0 := by rw [map_zero]; rfl
              exact absurd hz hp
            · push Not at hlt
              rw [hpm] at hp
              obtain ⟨q, _, hqp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
              have heq : q.comp p = q₀.comp p₀ := by by_contra hne; rw [if_neg hne] at hqp; exact hqp rfl
              obtain ⟨r, hr, _⟩ := path_comp_left_of_eq q₀ p₀ q p heq.symm hlt
              refine ⟨r, Finset.mem_univ _, ?_, hr⟩
              subst hr; rwa [hpm])
          (fun _ _ _ => rfl)
      simp_rw [hsplit] at htotal
      rw [Finset.sum_add_distrib] at htotal
      have hfirst : (∑ v : V, if h : v = v₀ then
          emb.app v₀ (h ▸ (g v (h ▸ p₀) : R.obj v)) j q₀ else 0) =
          emb.app v₀ c₀ j q₀ := by
        rw [Finset.sum_eq_single v₀]
        · simp [c₀]
        · intro v _ hv; exact dif_neg hv
        · intro h; exact absurd (Finset.mem_univ v₀) h
      rw [hfirst] at htotal
      change emb.app v₀ c₀ j q₀ + emb.app v₀ r₀ j q₀ = 0
      simpa only [r₀, map_sum, Finset.sum_apply, Finsupp.finset_sum_apply] using htotal
    have hc₀_rad : c₀ ∈ rad v₀ := by
      have : c₀ = -r₀ := eq_neg_of_add_eq_zero_left hcr
      rw [this]; exact Submodule.neg_mem _ hr₀_rad
    have hbot : c₀ ∈ rad v₀ ⊓ C v₀ := ⟨hc₀_rad, (g v₀ p₀).2⟩
    rw [(hC v₀).disjoint.eq_bot, Submodule.mem_bot] at hbot
    exact hc₀_ne hbot
  exact ⟨fun v => C v, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance, ⟨isoOfBijective F hF_inj hF_surj⟩⟩

lemma proj_cover [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (M : Rep K V) :
    ∃ f : Hom (piRep fun v : V => ind (K := K) (V := V) (M.obj v) v) M, f.Surjective := by
  refine ⟨piDesc fun v => indLift LinearMap.id, fun v x => ?_⟩
  classical
  refine ⟨(piIncl (fun w : V => ind (K := K) (V := V) (M.obj w) w) v).app v
    (Finsupp.single .nil x), ?_⟩
  have hsum : ∀ (s : Finset V)
      (φ : V → Hom (piRep fun w : V => ind (K := K) (V := V) (M.obj w) w) M),
      (∑ w ∈ s, φ w).app v = ∑ w ∈ s, (φ w).app v := fun s φ => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [piDesc, hsum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single v]
  · change (indLift LinearMap.id).app v (Pi.single v (Finsupp.single .nil x) v) = x
    rw [Pi.single_eq_same, indLift_single, pathMap_nil]; rfl
  · intro w _ hw
    dsimp [piProj, piIncl]
    rw [Pi.single_eq_of_ne hw, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma decomp_proj_of_mono [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {R P : Rep K V} (hR : R.IsFiniteDim) (hP : IsProjective P)
    (i : Hom R P) (hi : i.Injective) :
    ∃ (k : ℕ) (vs : Fin k → V),
      Nonempty (RepIso R (piRep fun j : Fin k => projRep K V (vs j))) := by
  obtain ⟨π, hπ⟩ := proj_cover hA P
  obtain ⟨s, hs⟩ := hP.2 π (Hom.id P)
    (piRep_isFiniteDim fun v => letI := hP.1 v; ind_isFiniteDim hA (P.obj v) v) hP.1 hπ
  have hs_inj : s.Injective := fun v x y hxy =>
    (hom_congr_app hs v x).symm.trans ((congrArg (π.app v) hxy).trans (hom_congr_app hs v y))
  have hsi : (s.comp i).Injective := fun v => (hs_inj v).comp (hi v)
  obtain ⟨U, hUG, hUM, hUF, ⟨e⟩⟩ := subobject_of_free_decomp hA hR (s.comp i) hsi
  choose n hn using fun v => @indDecompProj K _ V _ (U v) (hUG v) (hUM v) (hUF v) v
  let e₁ : RepIso (piRep fun v : V => ind (K := K) (V := V) (U v) v)
      (piRep fun v : V => piRep fun _ : Fin (n v) => projRep K V v) :=
    piIso fun v => (hn v).some
  let e₂ := isoSymm (piSigmaIso fun (v : V) (_ : Fin (n v)) => projRep K V v)
  let eqv : Fin (Fintype.card (Σ v : V, Fin (n v))) ≃ (Σ v : V, Fin (n v)) :=
    (Fintype.equivFin _).symm
  let e₃ := piReindexIso eqv (fun s : Σ v : V, Fin (n v) => projRep K V s.1)
  exact ⟨_, fun j => (eqv j).1, ⟨isoTrans (isoSymm e) (isoTrans e₁ (isoTrans e₂ e₃))⟩⟩

lemma isProjective_of_mono [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {R P : Rep K V} (hR : R.IsFiniteDim) (hP : IsProjective P)
    (i : Hom R P) (hi : i.Injective) : IsProjective R := by
  obtain ⟨k, vs, ⟨e⟩⟩ := decomp_proj_of_mono hA hR hP i hi
  exact (iso_isProjective_iff e).2
    (piRep_isProjective fun j => projRep_isProjective (K := K) hA (vs j))

/-! ### Opposite-quiver `K`-linear duality for injective heredity -/

structure OpV (V : Type) where
  unop : V

instance instOpQuiver (V : Type) [Quiver.{0} V] : Quiver.{0} (OpV V) where
  Hom u v := v.unop ⟶ u.unop

lemma op_isAcyclic (hA : IsAcyclic V) : IsAcyclic (OpV V) := by
  intro ⟨v⟩ p
  have rev : ∀ {a b : OpV V} (q : Quiver.Path a b),
      ∃ r : Quiver.Path b.unop a.unop, r.length = q.length := by
    intro a b q
    induction q with
    | nil => exact ⟨.nil, rfl⟩
    | cons q c ih =>
      rename_i b d
      obtain ⟨r, hr⟩ := ih
      let c' : d.unop ⟶ b.unop := c
      have hlen : ∀ {x y z : V} (e : x ⟶ y) (s : Quiver.Path y z),
          ((Quiver.Hom.toPath e).comp s).length = s.length + 1 := by
        intro x y z e s; induction s with | nil => rfl | cons s d ih => simp [Quiver.Path.comp_cons, ih]
      exact ⟨(Quiver.Hom.toPath c').comp r, by rw [hlen, hr, Quiver.Path.length_cons]⟩
  obtain ⟨r, hr⟩ := rev p
  exact hr.symm.trans (hA v r)

noncomputable instance opFintype (V : Type) [Fintype V] : Fintype (OpV V) :=
  Fintype.ofEquiv V { toFun := OpV.mk, invFun := OpV.unop, left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl }

instance opHomFintype (V : Type) [Quiver.{0} V] [∀ u v : V, Fintype (u ⟶ v)]
    (u v : OpV V) : Fintype (u ⟶ v) :=
  inferInstanceAs (Fintype (v.unop ⟶ u.unop))

noncomputable abbrev dualToOp (M : Rep K V) : Rep K (OpV V) where
  obj v := Module.Dual K (M.obj v.unop)
  map a := LinearMap.dualMap (M.map a)

noncomputable def dualToOpHom {M N : Rep K V} (f : Hom M N) :
    Hom (dualToOp N) (dualToOp M) where
  app v := LinearMap.dualMap (f.app v.unop)
  naturality a := LinearMap.ext fun φ => LinearMap.ext fun x =>
    congrArg φ (hom_nat_apply f a x).symm

noncomputable abbrev dualFromOp (N : Rep K (OpV V)) : Rep K V where
  obj v := Module.Dual K (N.obj (OpV.mk v))
  map a := LinearMap.dualMap (N.map (a : OpV.mk _ ⟶ OpV.mk _))

noncomputable def dualFromOpHom {M N : Rep K (OpV V)} (f : Hom M N) :
    Hom (dualFromOp N) (dualFromOp M) where
  app v := LinearMap.dualMap (f.app (OpV.mk v))
  naturality a := LinearMap.ext fun φ => LinearMap.ext fun x =>
    congrArg φ (hom_nat_apply f (a : OpV.mk _ ⟶ OpV.mk _) x).symm

lemma dualToOp_isFiniteDim {M : Rep K V} (hM : M.IsFiniteDim) : (dualToOp M).IsFiniteDim :=
  fun v => by haveI := hM v.unop; infer_instance

lemma dualFromOp_isFiniteDim {N : Rep K (OpV V)} (hN : N.IsFiniteDim) :
    (dualFromOp N).IsFiniteDim :=
  fun v => by haveI := hN (OpV.mk v); infer_instance



lemma eval_injective_of_dual (K : Type) [Field K] {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    {x y : W} (h : ∀ φ : Module.Dual K W, φ x = φ y) : x = y :=
  (Module.evalEquiv K W).injective (LinearMap.ext h)

noncomputable def dualAdjToRight {I : Rep K V} (hI : I.IsFiniteDim) {B : Rep K (OpV V)}
    (f : Hom (dualToOp I) B) : Hom (dualFromOp B) I where
  app v :=
    haveI := hI v
    (Module.evalEquiv K (I.obj v)).symm.toLinearMap.comp
      ({ toFun := fun (b : Module.Dual K (B.obj (OpV.mk v))) =>
           ({ toFun := fun (φ : Module.Dual K (I.obj v)) => b (f.app (OpV.mk v) φ)
              map_add' := fun φ₁ φ₂ => by rw [map_add, map_add]
              map_smul' := fun c φ => by rw [map_smul, map_smul]; rfl } :
             Module.Dual K (Module.Dual K (I.obj v)))
         map_add' := fun _ _ => LinearMap.ext fun _ => rfl
         map_smul' := fun _ _ => LinearMap.ext fun _ => rfl } :
        Module.Dual K (B.obj (OpV.mk v)) →ₗ[K] Module.Dual K (Module.Dual K (I.obj v)))
  naturality {u v} a := LinearMap.ext fun b => by
    haveI := hI u; haveI := hI v
    refine eval_injective_of_dual K fun φ => ?_
    have h1 : ∀ (w : V) [Module.Finite K (I.obj w)]
        (Λ : Module.Dual K (Module.Dual K (I.obj w))) (ψ : Module.Dual K (I.obj w)),
        ψ ((Module.evalEquiv K (I.obj w)).symm Λ) = Λ ψ := fun w _ Λ ψ =>
      LinearMap.congr_fun ((Module.evalEquiv K (I.obj w)).apply_symm_apply Λ) ψ
    change ((I.map a).dualMap φ) ((Module.evalEquiv K (I.obj u)).symm _) =
      φ ((Module.evalEquiv K (I.obj v)).symm _)
    rw [h1 u, h1 v]
    exact congrArg b (hom_nat_apply f (a : OpV.mk v ⟶ OpV.mk u) φ).symm

lemma dualToOp_isProjective {I : Rep K V} (hI : IsInjective I) : IsProjective (dualToOp I) := by
  refine ⟨dualToOp_isFiniteDim hI.1, fun A B p f hA hB hs => ?_⟩
  have hinj : (dualFromOpHom p).Injective := fun v φ₁ φ₂ h =>
    LinearMap.ext fun x => by
      obtain ⟨a, rfl⟩ := hs (OpV.mk v) x
      exact LinearMap.congr_fun h a
  let f₀ : Hom (dualFromOp B) I := dualAdjToRight hI.1 f
  obtain ⟨g, hg⟩ := hI.2 (dualFromOpHom p) f₀
    (dualFromOp_isFiniteDim hB) (dualFromOp_isFiniteDim hA) hinj
  let g' : Hom (dualToOp I) A :=
    { app := fun w =>
        haveI := hA w
        (Module.evalEquiv K (A.obj w)).symm.toLinearMap.comp
          ({ toFun := fun (φ : Module.Dual K (I.obj w.unop)) =>
              ({ toFun := fun (a : Module.Dual K (A.obj w)) => φ (g.app w.unop a)
                 map_add' := fun a₁ a₂ => by simp
                 map_smul' := fun c a => by simp } : Module.Dual K (Module.Dual K (A.obj w)))
             map_add' := fun _ _ => LinearMap.ext fun _ => rfl
             map_smul' := fun _ _ => LinearMap.ext fun _ => rfl } :
            Module.Dual K (I.obj w.unop) →ₗ[K] Module.Dual K (Module.Dual K (A.obj w)))
      naturality := fun {w₁ w₂} c => LinearMap.ext fun φ => by
        haveI := hA w₁; haveI := hA w₂
        refine eval_injective_of_dual K fun a => ?_
        have h1 : ∀ (w : OpV V) [Module.Finite K (A.obj w)]
            (Λ : Module.Dual K (Module.Dual K (A.obj w))) (α : Module.Dual K (A.obj w)),
            α ((Module.evalEquiv K (A.obj w)).symm Λ) = Λ α := fun w _ Λ α =>
          LinearMap.congr_fun ((Module.evalEquiv K (A.obj w)).apply_symm_apply Λ) α
        change ((A.map c).dualMap a) ((Module.evalEquiv K (A.obj w₁)).symm _) =
          a ((Module.evalEquiv K (A.obj w₂)).symm _)
        rw [h1 w₁, h1 w₂]
        exact congrArg φ (hom_nat_apply g c a).symm }
  refine ⟨g', hom_ext fun w => LinearMap.ext fun φ => ?_⟩
  haveI := hA w; haveI := hB w; haveI := hI.1 w.unop
  refine eval_injective_of_dual K fun b => ?_
  have hA' : ∀ (Λ : Module.Dual K (Module.Dual K (A.obj w))) (α : Module.Dual K (A.obj w)),
      α ((Module.evalEquiv K (A.obj w)).symm Λ) = Λ α := fun Λ α =>
    LinearMap.congr_fun ((Module.evalEquiv K (A.obj w)).apply_symm_apply Λ) α
  have hI' : ∀ (Λ : Module.Dual K (Module.Dual K (I.obj w.unop)))
      (ψ : Module.Dual K (I.obj w.unop)),
      ψ ((Module.evalEquiv K (I.obj w.unop)).symm Λ) = Λ ψ := fun Λ ψ =>
    LinearMap.congr_fun ((Module.evalEquiv K (I.obj w.unop)).apply_symm_apply Λ) ψ
  change ((p.app w).dualMap b) ((Module.evalEquiv K (A.obj w)).symm _) = b (f.app w φ)
  rw [hA']
  have hgb := LinearMap.congr_fun (congrArg (fun k => k.app w.unop) hg) b
  change φ ((g.comp (dualFromOpHom p)).app w.unop b) = b (f.app w φ)
  rw [hgb]
  exact LinearMap.congr_fun ((Module.evalEquiv K (I.obj w.unop)).apply_symm_apply _) φ

lemma isInjective_of_dualToOp {J : Rep K V} (hJ : J.IsFiniteDim)
    (hP : IsProjective (dualToOp J)) : IsInjective J := by
  refine ⟨hJ, fun A B i f hA hB hinj => ?_⟩
  have hsurj : (dualToOpHom i).Surjective := fun w α => by
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (i.app w.unop)
      (LinearMap.ker_eq_bot.mpr (hinj w.unop))
    refine ⟨α.comp r, LinearMap.ext fun a => congrArg α ?_⟩
    exact LinearMap.congr_fun hr a
  obtain ⟨g', hg'⟩ := hP.2 (dualToOpHom i) (dualToOpHom f)
    (dualToOp_isFiniteDim hB) (dualToOp_isFiniteDim hA) hsurj
  let g : Hom B J :=
    { app := fun v =>
        haveI := hJ v
        (Module.evalEquiv K (J.obj v)).symm.toLinearMap.comp
          ({ toFun := fun (x : B.obj v) =>
              ({ toFun := fun (ψ : Module.Dual K (J.obj v)) => g'.app (OpV.mk v) ψ x
                 map_add' := fun ψ₁ ψ₂ => by rw [map_add]; rfl
                 map_smul' := fun c ψ => by rw [map_smul]; rfl } : Module.Dual K (Module.Dual K (J.obj v)))
             map_add' := fun x₁ x₂ => LinearMap.ext fun ψ => map_add (g'.app (OpV.mk v) ψ) x₁ x₂
             map_smul' := fun c x => LinearMap.ext fun ψ => map_smul (g'.app (OpV.mk v) ψ) c x } :
            B.obj v →ₗ[K] Module.Dual K (Module.Dual K (J.obj v)))
      naturality := fun {u v} a => LinearMap.ext fun x => by
        haveI := hJ u; haveI := hJ v
        refine eval_injective_of_dual K fun ψ => ?_
        have h1 : ∀ (w : V) [Module.Finite K (J.obj w)]
            (Λ : Module.Dual K (Module.Dual K (J.obj w))) (φ : Module.Dual K (J.obj w)),
            φ ((Module.evalEquiv K (J.obj w)).symm Λ) = Λ φ := fun w _ Λ φ =>
          LinearMap.congr_fun ((Module.evalEquiv K (J.obj w)).apply_symm_apply Λ) φ
        change ((J.map a).dualMap ψ) ((Module.evalEquiv K (J.obj u)).symm _) =
          ψ ((Module.evalEquiv K (J.obj v)).symm _)
        rw [h1 u, h1 v]
        exact LinearMap.congr_fun (hom_nat_apply g' (a : OpV.mk _ ⟶ OpV.mk _) ψ).symm x }
  refine ⟨g, hom_ext fun v => LinearMap.ext fun a => ?_⟩
  haveI := hJ v
  refine eval_injective_of_dual K fun ψ => ?_
  have h1 := LinearMap.congr_fun ((Module.evalEquiv K (J.obj v)).apply_symm_apply
    { toFun := fun φ => g'.app (OpV.mk v) φ (i.app v a)
      map_add' := fun ψ₁ ψ₂ => by rw [map_add]; rfl,
      map_smul' := fun c ψ => by rw [map_smul]; rfl }) ψ
  have h2 := LinearMap.congr_fun
    (LinearMap.congr_fun (congrArg (fun k => k.app (OpV.mk v)) hg') ψ) a
  exact h1.trans h2

lemma isInjective_of_epi [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {I J : Rep K V} (hI : IsInjective I) (hJ : J.IsFiniteDim)
    (π : Hom I J) (hπ : π.Surjective) : IsInjective J := by
  have hinj : (dualToOpHom π).Injective := fun w φ₁ φ₂ h =>
    LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := hπ w.unop y
      exact LinearMap.congr_fun h x
  exact isInjective_of_dualToOp hJ
    (isProjective_of_mono (op_isAcyclic hA) (dualToOp_isFiniteDim hJ)
      (dualToOp_isProjective hI) (dualToOpHom π) hinj)

/-! ### Canonical Nakayama isomorphisms on `ind` and `coind` -/

noncomputable def coindToNakayamaInd [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hA : IsAcyclic V) (W : Type) [AddCommGroup W] [Module K W] (w : V) :
    Hom (coind (K := K) (V := V) W w) (nakayama (ind (K := K) (V := V) W w)) := by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  exact
    { app := fun v =>
        { toFun := fun F =>
            { toFun := fun h =>
                ∑ p : Quiver.Path v w,
                  (h.app w (Finsupp.single .nil (F (Finsupp.single p 1)))) p
              map_add' := fun h₁ h₂ => by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => rfl
              map_smul' := fun c h => by
                rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => rfl }
          map_add' := fun F₁ F₂ => LinearMap.ext fun h => by
            change (∑ p : Quiver.Path v w,
              (h.app w (Finsupp.single .nil (F₁ (Finsupp.single p 1) + F₂ (Finsupp.single p 1)))) p) =
              (∑ p : Quiver.Path v w, (h.app w (Finsupp.single .nil (F₁ (Finsupp.single p 1)))) p) +
              (∑ p : Quiver.Path v w, (h.app w (Finsupp.single .nil (F₂ (Finsupp.single p 1)))) p)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => by rw [Finsupp.single_add, map_add]; rfl
          map_smul' := fun c F => LinearMap.ext fun h => by
            change (∑ p : Quiver.Path v w,
              (h.app w (Finsupp.single .nil (c • F (Finsupp.single p 1)))) p) =
              c * ∑ p : Quiver.Path v w, (h.app w (Finsupp.single .nil (F (Finsupp.single p 1)))) p
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by
              rw [← Finsupp.smul_single, map_smul]; rfl }
      naturality := fun {u v} a => LinearMap.ext fun F => LinearMap.ext fun h => by
        classical
        dsimp [nakayama, postcompLinear, projPrecomp, coind]
        have hmap : ∀ (ξ : Quiver.Path v w →₀ K) (p : Quiver.Path u w),
            (Finsupp.mapDomain (fun q : Quiver.Path v w => (Quiver.Hom.toPath a).comp q) ξ) p =
              ∑ q : Quiver.Path v w, if (Quiver.Hom.toPath a).comp q = p then ξ q else 0 := by
          intro ξ p
          refine Finsupp.induction_linear ξ
            (by simp only [Finsupp.mapDomain_zero, Finsupp.coe_zero, Pi.zero_apply, ite_self, Finset.sum_const_zero])
            (fun x y hx hy => by
              simp only [Finsupp.mapDomain_add, Finsupp.coe_add, Pi.add_apply, hx, hy,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp)
            fun q c => by
              rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finset.sum_eq_single q]
              · simp
              · intro q' _ hq'
                split_ifs with h1
                · exact Finsupp.single_eq_of_ne hq'
                · rfl
              · intro hq; exact absurd (Finset.mem_univ q) hq
        change (∑ p : Quiver.Path u w,
            (Finsupp.mapDomain (fun q : Quiver.Path v w => (Quiver.Hom.toPath a).comp q)
              (h.app w (Finsupp.single .nil (F (Finsupp.single p 1))))) p) =
          ∑ q : Quiver.Path v w,
            (h.app w (Finsupp.single .nil
              (F (Finsupp.mapDomain (fun q' : Quiver.Path v w => (Quiver.Hom.toPath a).comp q')
                (Finsupp.single q 1))))) q
        refine (Finset.sum_congr rfl fun p _ => hmap _ p).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single ((Quiver.Hom.toPath a).comp q)]
        · rw [if_pos rfl]
          exact congrArg (fun m => (h.app w (Finsupp.single .nil m)) q)
            (congrArg F Finsupp.mapDomain_single).symm
        · intro p _ hp; exact if_neg hp.symm
        · intro hp; exact absurd (Finset.mem_univ _) hp }

lemma coindToNakayamaInd_apply [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hA : IsAcyclic V) (W : Type) [AddCommGroup W] [Module K W] (w v : V)
    (F : (coind (K := K) (V := V) W w).obj v) (h : Hom (ind (K := K) (V := V) W w) (projRep K V v)) :
    letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
    (coindToNakayamaInd hA W w).app v F h =
      ∑ p : Quiver.Path v w, (h.app w (Finsupp.single .nil (F (Finsupp.single p 1)))) p := rfl

lemma coindToNakayamaInd_surj [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hA : IsAcyclic V) (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W] (w v : V) :
    Function.Surjective ((coindToNakayamaInd (K := K) hA W w).app v) := fun Λ => by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  classical
  let n := Module.finrank K W
  let b : Module.Basis (Fin n) K W := Module.finBasis K W
  let basisHom (p : Quiver.Path v w) (i : Fin n) : Hom (ind (K := K) (V := V) W w) (projRep K V v) :=
    indLift ((Finsupp.lsingle p : K →ₗ[K] (projRep K V v).obj w).comp (b.coord i))
  have hbasis_app : ∀ (p : Quiver.Path v w) (i : Fin n) (m : W),
      (basisHom p i).app w (Finsupp.single .nil m) = Finsupp.single p (b.repr m i) :=
    fun p i m =>
      (indLift_single (M := projRep K V v) ((Finsupp.lsingle p : K →ₗ[K] (projRep K V v).obj w).comp (b.coord i))
        .nil m).trans (by rw [pathMap_nil]; rfl)
  let F : (coind (K := K) (V := V) W w).obj v :=
    coindMk (K := K) fun p => ∑ i : Fin n, (Λ (basisHom p i)) • b i
  refine ⟨F, LinearMap.ext fun h => ?_⟩
  have hfs : ∀ {α : Type} (s : Finset α) (φ : α → (projRep K V v).obj w) (q : Quiver.Path v w),
      (∑ a ∈ s, φ a) q = ∑ a ∈ s, φ a q := fun s φ q => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hdecomp : h = ∑ p : Quiver.Path v w, ∑ i : Fin n,
      ((h.app w (Finsupp.single .nil (b i))) p) • basisHom p i := by
    refine hom_from_ind_ext fun m => ?_
    refine Finsupp.ext fun q => symm ?_
    have happ1 : ((∑ p : Quiver.Path v w, ∑ i : Fin n,
        ((h.app w (Finsupp.single .nil (b i))) p) • basisHom p i).app w
          (Finsupp.single .nil m)) q =
        ∑ p : Quiver.Path v w, ∑ i : Fin n,
          ((h.app w (Finsupp.single .nil (b i))) p) * (Finsupp.single p (b.repr m i) q) := by
      have hs1 : ∀ {α : Type} (s : Finset α)
          (ψ : α → Hom (ind (K := K) (V := V) W w) (projRep K V v)),
          ((∑ a ∈ s, ψ a).app w (Finsupp.single .nil m)) q =
            ∑ a ∈ s, ((ψ a).app w (Finsupp.single .nil m)) q := fun s ψ => by
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      refine (hs1 Finset.univ _).trans (Finset.sum_congr rfl fun p _ => ?_)
      refine (hs1 Finset.univ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      change (((h.app w (Finsupp.single .nil (b i))) p) •
        (basisHom p i).app w (Finsupp.single .nil m)) q = _
      rw [hbasis_app]; rfl
    refine happ1.trans ?_
    rw [Finset.sum_eq_single q]
    · conv_rhs => rw [← b.sum_repr m]
      rw [Finsupp.single_finset_sum, map_sum]
      refine ((hfs Finset.univ _ q).trans (Finset.sum_congr rfl fun i _ => ?_)).symm
      rw [← Finsupp.smul_single, map_smul]
      change (b.repr m i) * ((h.app w (Finsupp.single .nil (b i))) q) =
        ((h.app w (Finsupp.single .nil (b i))) q) * (Finsupp.single q (b.repr m i) q)
      rw [Finsupp.single_eq_same, mul_comm]
    · intro p _ hp
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finsupp.single_eq_of_ne' hp, mul_zero]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hΛ : Λ h = ∑ p : Quiver.Path v w, ∑ i : Fin n,
      ((h.app w (Finsupp.single .nil (b i))) p) * Λ (basisHom p i) := by
    conv_lhs => rw [hdecomp]
    rw [_root_.map_sum Λ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [_root_.map_sum Λ]
    exact Finset.sum_congr rfl fun i _ => _root_.map_smul Λ _ _
  refine (coindToNakayamaInd_apply hA W w v F h).trans ((Finset.sum_congr rfl fun p _ => ?_).trans hΛ.symm)
  have hFp : F (Finsupp.single p 1) = ∑ i : Fin n, (Λ (basisHom p i)) • b i :=
    coindMk_single _ p
  rw [hFp, Finsupp.single_finset_sum, _root_.map_sum (h.app w)]
  refine (hfs Finset.univ _ p).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finsupp.smul_single, _root_.map_smul (h.app w)]
  exact mul_comm (Λ (basisHom p i)) ((h.app w (Finsupp.single .nil (b i))) p)

noncomputable def nakayamaIndIso [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hA : IsAcyclic V) (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W] (w : V) :
    RepIso (coind (K := K) (V := V) W w) (nakayama (ind (K := K) (V := V) W w)) := by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  refine isoOfBijective (coindToNakayamaInd hA W w) (fun v F₁ F₂ h => ?_) (fun v Λ => ?_)
  · refine coind_elem_ext fun p₀ => eval_injective_of_dual K fun φ => ?_
    let hφ : Hom (ind (K := K) (V := V) W w) (projRep K V v) :=
      indLift ((Finsupp.lsingle p₀ : K →ₗ[K] (projRep K V v).obj w).comp φ)
    have h1 := LinearMap.congr_fun h hφ
    have hev : ∀ F : (coind (K := K) (V := V) W w).obj v,
        (coindToNakayamaInd hA W w).app v F hφ = φ (F (Finsupp.single p₀ 1)) := fun F => by
      rw [coindToNakayamaInd_apply, Finset.sum_eq_single p₀]
      · have hs := indLift_single (M := projRep K V v) ((Finsupp.lsingle p₀ : K →ₗ[K] (projRep K V v).obj w).comp φ)
            .nil (F (Finsupp.single p₀ 1))
        change (hφ.app w (Finsupp.single .nil (F (Finsupp.single p₀ 1)))) p₀ = _
        rw [hs, pathMap_nil]
        exact Finsupp.single_eq_same
      · intro p _ hp
        have hs := indLift_single (M := projRep K V v) ((Finsupp.lsingle p₀ : K →ₗ[K] (projRep K V v).obj w).comp φ)
            .nil (F (Finsupp.single p 1))
        change (hφ.app w (Finsupp.single .nil (F (Finsupp.single p 1)))) p = 0
        rw [hs, pathMap_nil]
        exact Finsupp.single_eq_of_ne hp
      · intro hp; exact absurd (Finset.mem_univ p₀) hp
    exact (hev F₁).symm.trans (h1.trans (hev F₂))
  · exact coindToNakayamaInd_surj hA W w v Λ

noncomputable def indToInvNakayamaCoind (W : Type) [AddCommGroup W] [Module K W] (w : V) :
    Hom (ind (K := K) (V := V) W w) (invNakayama (coind (K := K) (V := V) W w)) :=
  indLift
    { toFun := fun m =>
        { app := fun x =>
            { toFun := fun φ => coindMk (K := K) fun q => (φ (Finsupp.single q 1)) • m
              map_add' := fun (φ₁ φ₂ : Module.Dual K _) => coind_elem_ext fun q => by
                change (coindMk (K := K) fun r => ((φ₁ + φ₂) (Finsupp.single r 1)) • m) (Finsupp.single q 1) =
                  (coindMk (K := K) fun r => (φ₁ (Finsupp.single r 1)) • m) (Finsupp.single q 1) +
                  (coindMk (K := K) fun r => (φ₂ (Finsupp.single r 1)) • m) (Finsupp.single q 1)
                rw [coindMk_single, coindMk_single, coindMk_single, LinearMap.add_apply, add_smul]
              map_smul' := fun c (φ : Module.Dual K _) => coind_elem_ext fun q => by
                change (coindMk (K := K) fun r => ((c • φ) (Finsupp.single r 1)) • m) (Finsupp.single q 1) =
                  c • (coindMk (K := K) fun r => (φ (Finsupp.single r 1)) • m) (Finsupp.single q 1)
                rw [coindMk_single, coindMk_single, LinearMap.smul_apply, smul_eq_mul, mul_smul] }
          naturality := fun a => LinearMap.ext fun (φ : Module.Dual K _) => coind_elem_ext fun q => by
            change (coindMk (K := K) fun r => (φ (Finsupp.single r 1)) • m)
                (Finsupp.mapDomain (fun r => a.toPath.comp r) (Finsupp.single q 1)) =
              (coindMk (K := K) fun r =>
                (φ (Finsupp.mapDomain (fun s => a.toPath.comp s) (Finsupp.single r 1))) • m)
                (Finsupp.single q 1)
            rw [Finsupp.mapDomain_single, coindMk_single, coindMk_single, Finsupp.mapDomain_single] }
      map_add' := fun m₁ m₂ => hom_ext fun x => LinearMap.ext fun (φ : Module.Dual K _) =>
        coind_elem_ext fun q => by
          change (coindMk (K := K) fun r => (φ (Finsupp.single r 1)) • (m₁ + m₂)) (Finsupp.single q 1) =
            (coindMk (K := K) fun r => (φ (Finsupp.single r 1)) • m₁) (Finsupp.single q 1) +
            (coindMk (K := K) fun r => (φ (Finsupp.single r 1)) • m₂) (Finsupp.single q 1)
          rw [coindMk_single, coindMk_single, coindMk_single, smul_add]
      map_smul' := fun c m => hom_ext fun x => LinearMap.ext fun (φ : Module.Dual K _) =>
        coind_elem_ext fun q => by
          change (coindMk (K := K) fun r => (φ (Finsupp.single r 1)) • (c • m)) (Finsupp.single q 1) =
            c • (coindMk (K := K) fun r => (φ (Finsupp.single r 1)) • m) (Finsupp.single q 1)
          rw [coindMk_single, coindMk_single, smul_comm c] }

lemma indToInvNakayamaCoind_single {W : Type} [AddCommGroup W] [Module K W] (w : V)
    {v x : V} (p : Quiver.Path w v) (m : W) (φ : (injRep K V v).obj x) (q : Quiver.Path x w) :
    (((indToInvNakayamaCoind (K := K) W w).app v (Finsupp.single p m)).app x φ)
      (Finsupp.single q 1) = (φ (Finsupp.single (q.comp p) 1)) • m := by
  unfold indToInvNakayamaCoind
  rw [indLift_single]
  induction p with
  | nil =>
    rw [pathMap_nil, LinearMap.id_apply]
    change (coindMk (K := K) fun r => (φ (Finsupp.single r 1)) • m) (Finsupp.single q 1) = _
    rw [coindMk_single]; rfl
  | cons p a ih =>
    rw [pathMap_cons, LinearMap.comp_apply]
    refine (ih ((injPostcomp a).app x φ)).trans ?_
    change (φ (Finsupp.mapDomain (fun r => r.cons a) (Finsupp.single (q.comp p) 1))) • m = _
    rw [Finsupp.mapDomain_single]; rfl

noncomputable def invNakayamaCoindIso [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hA : IsAcyclic V) (W : Type) [AddCommGroup W] [Module K W] (w : V) :
    RepIso (ind (K := K) (V := V) W w) (invNakayama (coind (K := K) (V := V) W w)) := by
  classical
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  refine isoOfBijective (indToInvNakayamaCoind W w) (fun v ξ₁ ξ₂ h => ?_) (fun v ψ => ?_)
  · refine Finsupp.ext fun p₀ => ?_
    have hev : ∀ ξ : Quiver.Path w v →₀ W,
        (((indToInvNakayamaCoind W w).app v ξ).app w ((Finsupp.lapply (R := K) p₀ : (injRep K V v).obj w)))
          (Finsupp.single .nil 1) = ξ p₀ := fun ξ => by
      refine Finsupp.induction_linear ξ
        (by rw [map_zero]; rfl)
        (fun a b ha hb => by
          rw [map_add, Finsupp.coe_add, Pi.add_apply, ← ha, ← hb]; rfl)
        fun p m => ?_
      refine (indToInvNakayamaCoind_single (K := K) (W := W) w p m
        (Finsupp.lapply (R := K) p₀ : (injRep K V v).obj w) .nil).trans ?_
      have : (.nil : Quiver.Path w w).comp p = p := by
        clear * -; induction p with | nil => rfl | cons p a ih => simp [Quiver.Path.comp_cons, ih]
      rw [this]
      change (Finsupp.single p (1 : K) p₀) • m = Finsupp.single p m p₀
      simp [Finsupp.single_apply]
    exact (hev ξ₁).symm.trans (by rw [h]; exact hev ξ₂)
  · let ξ : Quiver.Path w v →₀ W :=
      ∑ p : Quiver.Path w v,
        Finsupp.single p ((ψ.app w (Finsupp.lapply (R := K) p : (injRep K V v).obj w)) (Finsupp.single .nil 1))
    refine ⟨ξ, hom_ext fun x => LinearMap.ext fun φ => coind_elem_ext fun q => ?_⟩
    have hnil : ∀ {a b : V} (p : Quiver.Path a b), (.nil : Quiver.Path a a).comp p = p := by
      intro a b p; induction p with | nil => rfl | cons p c ih => simp [Quiver.Path.comp_cons, ih]
    simp only [ξ, map_sum]
    have hsapp : ∀ (s : Finset (Quiver.Path w v))
        (f : Quiver.Path w v → Hom (injRep K V v) (coind (K := K) (V := V) W w)),
        (((∑ p ∈ s, f p).app x) φ) (Finsupp.single q 1) =
          ∑ p ∈ s, (((f p).app x) φ) (Finsupp.single q 1) := fun s f => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    refine (hsapp Finset.univ _).trans ?_
    refine (Finset.sum_congr rfl fun p _ =>
      indToInvNakayamaCoind_single (K := K) (W := W) w p _ φ q).trans ?_
    have hnat' : ((ψ.app x φ) (Finsupp.single q 1)) =
        (ψ.app w (pathMap (injRep K V v) q φ)) (Finsupp.single .nil 1) := by
      have h1 := congrArg (fun η => η (Finsupp.single .nil 1)) (hom_nat_path ψ q φ)
      rw [coind_pathMap_single] at h1; exact h1
    rw [hnat']
    have hφ : pathMap (injRep K V v) q φ =
        ∑ p : Quiver.Path w v, (φ (Finsupp.single (q.comp p) 1)) •
          (Finsupp.lapply (R := K) p : (injRep K V v).obj w) := by
      refine Finsupp.lhom_ext' fun p₀ => LinearMap.ext_ring ?_
      refine (coind_pathMap_single (K := K) (W := K) v q φ p₀).trans ?_
      have hls : (∑ p : Quiver.Path w v,
          (φ (Finsupp.single (q.comp p) 1)) •
            (Finsupp.lapply (R := K) p : (injRep K V v).obj w)) (Finsupp.single p₀ 1) =
          ∑ p : Quiver.Path w v,
            (φ (Finsupp.single (q.comp p) 1)) * (Finsupp.single p₀ (1 : K) p) := by
        rw [LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun p _ => rfl
      refine symm (hls.trans ?_)
      rw [Finset.sum_eq_single p₀]
      · rw [Finsupp.single_eq_same, mul_one]; rfl
      · intro p _ hp; rw [Finsupp.single_apply, if_neg hp.symm, mul_zero]
      · intro hp; exact absurd (Finset.mem_univ p₀) hp
    have hfsum : ∀ (s : Finset (Quiver.Path w v))
        (f : Quiver.Path w v → (coind (K := K) (V := V) W w).obj w),
        (∑ p ∈ s, f p) (Finsupp.single .nil 1) = ∑ p ∈ s, f p (Finsupp.single .nil 1) :=
      fun s f => by
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    have hms : (ψ.app w (pathMap (injRep K V v) q φ)) (Finsupp.single .nil 1) =
        (∑ p : Quiver.Path w v, ψ.app w
          ((φ (Finsupp.single (q.comp p) 1)) •
            (Finsupp.lapply (R := K) p : (injRep K V v).obj w))) (Finsupp.single .nil 1) :=
      congrArg (fun g => g (Finsupp.single .nil 1))
        ((congrArg (ψ.app w) hφ).trans (_root_.map_sum (ψ.app w) _ Finset.univ))
    refine symm (hms.trans ((hfsum Finset.univ _).trans (Finset.sum_congr rfl fun p _ => ?_)))
    exact congrArg (fun g => g (Finsupp.single .nil 1)) ((ψ.app w).map_smul _ _)

noncomputable def piNakayamaIso [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {ι : Type} [Fintype ι] (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, Module.Finite K (W i)] (w : ι → V) :
    RepIso (piRep fun i => coind (K := K) (V := V) (W i) (w i))
      (nakayama (piRep fun i => ind (K := K) (V := V) (W i) (w i))) :=
  isoTrans (piIso fun i => nakayamaIndIso hA (W i) (w i)) <|
    isoOfEquiv
      (fun v =>
        { toFun := fun g =>
            ∑ i : ι, (nakayamaMap (piIncl (fun j => ind (W j) (w j)) i)).app v (g i)
          invFun := fun Λ i =>
            (nakayamaMap (piProj (fun j => ind (W j) (w j)) i)).app v Λ
          map_add' := fun g₁ g₂ => by simp [Finset.sum_add_distrib]
          map_smul' := fun c g => by simp [Finset.smul_sum]
          left_inv := fun g => funext fun i => LinearMap.ext fun h => by
            classical
            dsimp only
            have hsum : ∀ (s : Finset ι)
                (ψ : ι → (nakayama (piRep fun j => ind (W j) (w j))).obj v),
                ((nakayamaMap (piProj (fun j => ind (W j) (w j)) i)).app v (∑ j ∈ s, ψ j)) h =
                  ∑ j ∈ s, ((nakayamaMap (piProj (fun j => ind (W j) (w j)) i)).app v (ψ j)) h :=
              fun s ψ => by
                induction s using Finset.induction_on with
                | empty => rfl
                | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ← ih]; rfl
            refine (hsum Finset.univ _).trans ?_
            rw [Finset.sum_eq_single i]
            · change g i ((h.comp (piProj (fun k => ind (W k) (w k)) i)).comp
                (piIncl (fun k => ind (W k) (w k)) i)) = g i h
              congr 1; refine hom_ext fun x => LinearMap.ext fun y => ?_
              dsimp [piProj, piIncl]; rw [Pi.single_eq_same]
            · intro j _ hji
              have h0 : ((h.comp (piProj (fun k => ind (W k) (w k)) i)).comp
                  (piIncl (fun k => ind (W k) (w k)) j)) = 0 :=
                hom_ext fun x => LinearMap.ext fun y => by
                  dsimp [piProj, piIncl]; rw [Pi.single_eq_of_ne' hji, map_zero]
              change g j ((h.comp (piProj (fun k => ind (W k) (w k)) i)).comp
                (piIncl (fun k => ind (W k) (w k)) j)) = 0
              rw [h0]; exact map_zero (g j)
            · intro hi; exact absurd (Finset.mem_univ i) hi
          right_inv := fun Λ => LinearMap.ext fun h => by
            classical
            dsimp only
            have hsum : ∀ (s : Finset ι)
                (ψ : ι → (nakayama (piRep fun j => ind (W j) (w j))).obj v),
                (∑ j ∈ s, ψ j) h = ∑ j ∈ s, ψ j h := fun s ψ => by
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
            refine (hsum Finset.univ _).trans ?_
            change (∑ i : ι, Λ ((h.comp (piIncl (fun k => ind (W k) (w k)) i)).comp
              (piProj (fun k => ind (W k) (w k)) i))) = Λ h
            rw [← map_sum]
            congr 1
            refine hom_ext fun x => LinearMap.ext fun y => ?_
            have hsapp : ∀ (s : Finset ι)
                (ψ : ι → Hom (piRep fun k => ind (W k) (w k)) (projRep K V v)),
                (∑ i ∈ s, ψ i).app x = ∑ i ∈ s, (ψ i).app x := fun s ψ => by
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih => simp [Finset.sum_insert ha, ih]
            rw [hsapp, LinearMap.sum_apply]
            have hy : y = ∑ i : ι, (piIncl (fun k => ind (W k) (w k)) i).app x (y i) := by
              ext j; simp [piIncl, Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hy, map_sum]
            rfl })
      (fun a g => by
        refine (_root_.map_sum ((nakayama (piRep fun j => ind (W j) (w j))).map a) _ _).trans ?_
        exact Finset.sum_congr rfl fun i _ =>
          (hom_nat_apply (nakayamaMap (piIncl (fun j => ind (W j) (w j)) i)) a (g i)).symm)

noncomputable def piInvNakayamaIso [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {ι : Type} [Fintype ι] (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (w : ι → V) :
    RepIso (piRep fun i => ind (K := K) (V := V) (W i) (w i))
      (invNakayama (piRep fun i => coind (K := K) (V := V) (W i) (w i))) :=
  isoTrans (piIso fun i => invNakayamaCoindIso hA (W i) (w i)) <|
    isoOfEquiv
      (fun v =>
        { toFun := fun g => piLift fun i => g i
          invFun := fun h i => (piProj (fun j => coind (W j) (w j)) i).comp h
          map_add' := fun _ _ => hom_ext fun _ => rfl
          map_smul' := fun _ _ => hom_ext fun _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => hom_ext fun _ => rfl })
      (fun _ _ => hom_ext fun _ => rfl)

end IndCoind
/-! ## Section 4: Standard resolutions and explicit functorial `τ`, `τ⁻`, `ν⁻¹` -/

section ARTranslate

variable {K : Type} [Field K] {V : Type} [Quiver.{0} V]

lemma piIncl_same {ι : Type} (F : ι → Rep K V) (i : ι) (x : V)
    (a : (F i).obj x) : (piIncl F i).app x a i = a :=
  @Pi.single_eq_same ι (fun k => (F k).obj x)
    (fun k => ((F k).addCommGroup x).toZero) (Classical.decEq ι) i a

lemma piIncl_ne {ι : Type} (F : ι → Rep K V) {i j : ι} (h : j ≠ i) (x : V)
    (a : (F i).obj x) : (piIncl F i).app x a j = 0 :=
  @Pi.single_eq_of_ne ι (fun k => (F k).obj x)
    (fun k => ((F k).addCommGroup x).toZero) (Classical.decEq ι) i j h a

lemma hom_sub_apply {A B : Rep K V} (f g : Hom A B) (x : V) (a : A.obj x) :
    (f - g).app x a = f.app x a - g.app x a := by
  simp only [hom_sub_app, LinearMap.sub_apply]

lemma mapRange_lmapDomain_comm {α β M₁ M₂ : Type} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (φ : M₁ →ₗ[K] M₂) (f : α → β) (ξ : α →₀ M₁) :
    Finsupp.mapRange.linearMap (α := β) φ (Finsupp.lmapDomain M₁ K f ξ) =
      Finsupp.lmapDomain M₂ K f (Finsupp.mapRange.linearMap (α := α) φ ξ) :=
  Finsupp.induction_linear ξ
    (by
      rw [(Finsupp.lmapDomain M₁ K f).map_zero,
        (Finsupp.mapRange.linearMap (α := β) φ).map_zero,
        (Finsupp.mapRange.linearMap (α := α) φ).map_zero,
        (Finsupp.lmapDomain M₂ K f).map_zero])
    (fun a b ha hb => by
      rw [(Finsupp.lmapDomain M₁ K f).map_add,
        (Finsupp.mapRange.linearMap (α := β) φ).map_add, ha, hb,
        (Finsupp.mapRange.linearMap (α := α) φ).map_add,
        (Finsupp.lmapDomain M₂ K f).map_add])
    fun p m => by
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

abbrev Arrow (V : Type) [Quiver.{0} V] := Σ u v : V, u ⟶ v

noncomputable instance arrowFintype [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] :
    Fintype (Arrow V) := inferInstance

/-! ### Standard injective coresolution `0 → M → I0 M → I1 M → 0` -/

noncomputable abbrev I0 (M : Rep K V) : Rep K V :=
  piRep fun w : V => coind (K := K) (V := V) (M.obj w) w

noncomputable abbrev I1 (M : Rep K V) : Rep K V :=
  piRep fun e : Arrow V => coind (K := K) (V := V) (M.obj e.2.1) e.1

noncomputable def etaM (M : Rep K V) : Hom M (I0 M) :=
  piLift fun w => coindLift LinearMap.id

noncomputable def cMap (M : Rep K V) : Hom (I0 M) (I1 M) :=
  piLift fun e =>
    (coindPostcomp e.2.2).comp (piProj (fun w => coind (M.obj w) w) e.2.1) -
      (coindMapLinear e.1 (M.map e.2.2)).comp (piProj (fun w => coind (M.obj w) w) e.1)

lemma cMap_apply_single (M : Rep K V) {x : V} (α : (I0 M).obj x)
    (e : Arrow V) (q : Quiver.Path x e.1) :
    (cMap M).app x α e (Finsupp.single q 1) =
      α e.2.1 (Finsupp.single (q.cons e.2.2) 1) - M.map e.2.2 (α e.1 (Finsupp.single q 1)) := by
  dsimp [cMap, piLift, piProj, coindPostcomp, coindMapLinear]
  simp

noncomputable def cMapLiftAux (M : Rep K V) {x : V} (β : (I1 M).obj x) :
    ∀ {w : V}, Quiver.Path x w → M.obj w
  | _, .nil => 0
  | _, .cons q a => M.map a (cMapLiftAux M β q) + β ⟨_, _, a⟩ (Finsupp.single q 1)

lemma shortExact_injRes (M : Rep K V) : ShortExact (etaM M) (cMap M) := by
  refine ⟨fun x m₁ m₂ h => ?_, fun x β => ?_, fun x => ?_⟩
  · have h1 : (etaM M).app x m₁ x (Finsupp.single (.nil : Quiver.Path x x) (1 : K)) =
        (etaM M).app x m₂ x (Finsupp.single (.nil : Quiver.Path x x) (1 : K)) :=
      congrArg (fun α => α x (Finsupp.single (.nil : Quiver.Path x x) (1 : K))) h
    change (coindMk fun p => pathMap M p m₁) (Finsupp.single .nil 1) =
      (coindMk fun p => pathMap M p m₂) (Finsupp.single .nil 1) at h1
    rwa [coindMk_single, coindMk_single, pathMap_nil, LinearMap.id_apply, LinearMap.id_apply] at h1
  · refine ⟨fun w => coindMk (K := K) fun p => cMapLiftAux M β p, funext fun e => coind_elem_ext fun q => ?_⟩
    rw [cMap_apply_single, coindMk_single, coindMk_single]
    simp [cMapLiftAux]
  · ext α
    refine ⟨?_, fun hα => ?_⟩
    · rintro ⟨m, rfl⟩
      rw [LinearMap.mem_ker]
      refine funext fun e => coind_elem_ext fun q => ?_
      rw [cMap_apply_single]
      change (coindMk (K := K) fun p => pathMap M p m) (Finsupp.single (q.cons e.2.2) 1) -
        M.map e.2.2 ((coindMk (K := K) fun p => pathMap M p m) (Finsupp.single q 1)) = 0
      rw [coindMk_single, coindMk_single, pathMap_cons, LinearMap.comp_apply, sub_self]
    · rw [LinearMap.mem_ker] at hα
      refine ⟨α x (Finsupp.single .nil 1), funext fun w => coind_elem_ext fun p => ?_⟩
      change (coindMk fun q => pathMap M q (α x (Finsupp.single .nil 1))) (Finsupp.single p 1) =
        α w (Finsupp.single p 1)
      rw [coindMk_single]
      induction p with
      | nil => rfl
      | cons q a ih =>
        have hstep := congrArg (fun γ => γ ⟨_, _, a⟩ (Finsupp.single q 1)) hα
        change (cMap M).app x α ⟨_, _, a⟩ (Finsupp.single q 1) = 0 at hstep
        rw [cMap_apply_single, sub_eq_zero] at hstep
        simp [ih, hstep]

/-! ### Standard projective resolution `0 → P1 M → P0 M → M → 0` -/

noncomputable abbrev P0 (M : Rep K V) : Rep K V :=
  piRep fun w : V => ind (K := K) (V := V) (M.obj w) w

noncomputable abbrev P1 (M : Rep K V) : Rep K V :=
  piRep fun e : Arrow V => ind (K := K) (V := V) (M.obj e.1) e.2.1

noncomputable def epsM [Fintype V] (M : Rep K V) : Hom (P0 M) M :=
  piDesc fun w => indLift LinearMap.id

noncomputable def dMap [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (M : Rep K V) :
    Hom (P1 M) (P0 M) :=
  piDesc fun e =>
    (piIncl (fun w => ind (M.obj w) w) e.1).comp (indPrecomp e.2.2) -
      (piIncl (fun w => ind (M.obj w) w) e.2.1).comp (indMapLinear e.2.1 (M.map e.2.2))

lemma sum_hom_app {ι : Type} {A B : Rep K V} (s : Finset ι) (φ : ι → Hom A B) (x : V) :
    (∑ i ∈ s, φ i).app x = ∑ i ∈ s, (φ i).app x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma dMap_apply [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq V] (M : Rep K V)
    {x : V} (ξ : (P1 M).obj x) (w : V) (p : Quiver.Path w x) :
    (dMap M).app x ξ w p =
      (match pathHead p with
       | .inl _ => 0
       | .inr ⟨z, a, q⟩ => ξ ⟨w, z, a⟩ q) -
      ∑ e : Arrow V,
        (if h : e.2.1 = w then
          Eq.rec (motive := fun u _ => M.obj u)
            (M.map e.2.2 (ξ e (Eq.rec (motive := fun u _ => Quiver.Path u x) p h.symm))) h
         else 0) := by
  classical
  dsimp [dMap, piDesc]
  rw [sum_hom_app, LinearMap.sum_apply]
  have hpi : ∀ (s : Finset (Arrow V)) (g : Arrow V → (P0 M).obj x),
      (∑ e ∈ s, g e) w p = ∑ e ∈ s, g e w p := fun s g => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hpi]
  have hsub_wp : ∀ (a b : (P0 M).obj x), (a - b) w p = a w p - b w p := fun _ _ => rfl
  simp only [hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply,
    hsub_wp, Finset.sum_sub_distrib, piProj, LinearMap.proj_apply]
  congr 1
  · have h1 : ∀ e : Arrow V,
        ((piIncl (fun t => ind (M.obj t) t) e.1).app x
          ((indPrecomp e.2.2).app x (ξ e))) w p =
        if h : e.1 = w then
          ((indPrecomp (K := K) (h ▸ e.2.2 : w ⟶ e.2.1)).app x
            (Eq.rec (motive := fun u _ => Quiver.Path e.2.1 x →₀ M.obj u) (ξ e) h)) p
        else 0 := by
      intro ⟨y, z, a⟩
      by_cases hy : y = w
      · subst hy; rw [dif_pos rfl]
        exact congrArg (fun ζ : Quiver.Path y x →₀ M.obj y => ζ p)
          (piIncl_same (fun t => ind (K := K) (M.obj t) t) y x _)
      · rw [dif_neg hy, piIncl_ne _ (Ne.symm hy)]; rfl
    refine (Finset.sum_congr rfl fun e _ => h1 e).trans ?_
    cases hp : pathHead p with
    | inl h =>
      rcases h with ⟨rfl⟩
      have hp0 : p = .nil := by
        have := pathOfHead_pathHead p; rw [hp] at this; exact this.symm
      subst hp0
      refine Finset.sum_eq_zero fun ⟨y, z, a⟩ _ => ?_
      split_ifs with hy
      · subst hy
        refine Finsupp.induction_linear (ξ ⟨y, z, a⟩) (by simp)
          (fun u v hu hv => by simp [map_add, hu, hv]) fun q m => ?_
        rw [indPrecomp_single, Finsupp.single_eq_of_ne (Ne.symm (toPath_comp_ne_nil a q))]
      · rfl
    | inr s =>
      rcases s with ⟨z₀, a₀, q₀⟩
      have hpe : p = (Quiver.Hom.toPath a₀).comp q₀ := by
        have := pathOfHead_pathHead p; rw [hp] at this; exact this.symm
      rw [Finset.sum_eq_single (⟨w, z₀, a₀⟩ : Arrow V)]
      · rw [dif_pos rfl, hpe]
        dsimp only
        have h0' : (((indPrecomp (K := K) (W := M.obj w) a₀).app x) 0)
            ((Quiver.Hom.toPath a₀).comp q₀) = (0 : Quiver.Path z₀ x →₀ M.obj w) q₀ := by
          rw [((indPrecomp (K := K) (W := M.obj w) a₀).app x).map_zero]; rfl
        refine Finsupp.induction_linear (ξ ⟨w, z₀, a₀⟩ : Quiver.Path z₀ x →₀ M.obj w) h0'
          (fun u v hu hv => by
            have ha' : (((indPrecomp (K := K) (W := M.obj w) a₀).app x) (u + v))
                ((Quiver.Hom.toPath a₀).comp q₀) =
              (((indPrecomp (K := K) (W := M.obj w) a₀).app x) u) ((Quiver.Hom.toPath a₀).comp q₀) +
              (((indPrecomp (K := K) (W := M.obj w) a₀).app x) v) ((Quiver.Hom.toPath a₀).comp q₀) := by
              rw [((indPrecomp (K := K) (W := M.obj w) a₀).app x).map_add]; rfl
            exact ha'.trans (congrArg₂ (· + ·) hu hv))
          fun q m => ?_
        rw [indPrecomp_single]
        change (Finsupp.single ((Quiver.Hom.toPath a₀).comp q) m)
            ((Quiver.Hom.toPath a₀).comp q₀) = (Finsupp.single q m) q₀
        by_cases hq : q = q₀
        · subst hq; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne' fun h => hq (toPath_comp_injective a₀ h),
            Finsupp.single_eq_of_ne' hq]
      · rintro ⟨y, z, a⟩ _ hne
        split_ifs with hy
        · subst hy
          rw [hpe]
          refine Finsupp.induction_linear (ξ ⟨y, z, a⟩) (by simp)
            (fun u v hu hv => by simp [map_add, hu, hv]) fun q m => ?_
          rw [indPrecomp_single, Finsupp.single_eq_of_ne]
          intro heq
          have hsig := toPath_comp_sigma_eq heq.symm
          obtain ⟨rfl, h2⟩ := Sigma.mk.inj hsig
          obtain ⟨rfl, _⟩ := Prod.mk.inj (eq_of_heq h2)
          exact hne rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_congr rfl fun ⟨y, z, a⟩ _ => ?_
    by_cases hz : z = w
    · subst hz
      rw [dif_pos rfl, piIncl_same]
      refine Finsupp.induction_linear (ξ ⟨y, z, a⟩ : Quiver.Path z x →₀ M.obj y)
        (by
          rw [((indMapLinear z (M.map a)).app x).map_zero]
          exact ((M.map a).map_zero).symm)
        (fun u v hu hv => by
          have ha' : (((indMapLinear z (M.map a)).app x) (u + v)) p =
              (((indMapLinear z (M.map a)).app x) u) p +
              (((indMapLinear z (M.map a)).app x) v) p := by
            rw [((indMapLinear z (M.map a)).app x).map_add]; rfl
          exact ha'.trans ((congrArg₂ (· + ·) hu hv).trans ((M.map a).map_add (u p) (v p)).symm))
        fun q m => by
          rw [indMapLinear_single]; simp only [Finsupp.single_apply]
          split_ifs <;> simp
    · rw [dif_neg hz, piIncl_ne _ (Ne.symm hz)]; exact Finsupp.zero_apply

lemma shortExact_projRes [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (M : Rep K V) : ShortExact (dMap M) (epsM M) := by
  classical
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  refine ⟨fun x ξ₁ ξ₂ h => ?_, fun x m => ?_, fun x => ?_⟩
  · have h0 : (dMap M).app x (ξ₁ - ξ₂) = 0 := by rw [map_sub, h, sub_self]
    set ξ := ξ₁ - ξ₂
    suffices ξ = 0 from sub_eq_zero.mp this
    have hstep : ∀ n : ℕ, ∀ (e : Arrow V) (q : Quiver.Path e.2.1 x),
        Fintype.card V - q.length ≤ n → ξ e q = 0 := by
      intro n
      induction n with
      | zero =>
        intro e q hle
        have := path_length_lt_card hA q; omega
      | succ n ih =>
        intro ⟨y, z, a⟩ q hle
        have hval := congrArg (fun η => η y ((Quiver.Hom.toPath a).comp q)) h0
        change (dMap M).app x ξ y ((Quiver.Hom.toPath a).comp q) = 0 at hval
        rw [dMap_apply, pathHead_toPath_comp] at hval
        have hsum0 : (∑ e : Arrow V,
            (if h : e.2.1 = y then
              Eq.rec (motive := fun u _ => M.obj u)
                (M.map e.2.2 (ξ e (Eq.rec (motive := fun u _ => Quiver.Path u x)
                  ((Quiver.Hom.toPath a).comp q) h.symm))) h
             else 0)) = 0 := by
          refine Finset.sum_eq_zero fun ⟨u, w, b⟩ _ => ?_
          split_ifs with hw
          · subst hw
            dsimp only
            have hlen : ((Quiver.Hom.toPath a).comp q).length = q.length + 1 := by
              clear * -; induction q with
              | nil => rfl
              | cons q c ih => simp [Quiver.Path.comp_cons, ih]
            have hlt := path_length_lt_card hA q
            rw [ih ⟨u, w, b⟩ ((Quiver.Hom.toPath a).comp q) (by omega), map_zero]
          · rfl
        rwa [hsum0, sub_zero] at hval
    exact funext fun e => Finsupp.ext fun q => hstep (Fintype.card V) e q (by omega)
  · refine ⟨(piIncl (fun w => ind (M.obj w) w) x).app x (Finsupp.single .nil m), ?_⟩
    dsimp [epsM, piDesc]
    rw [sum_hom_app, LinearMap.sum_apply, Finset.sum_eq_single x]
    · change (indLift LinearMap.id).app x (Pi.single x (Finsupp.single .nil m) x) = m
      rw [Pi.single_eq_same, indLift_single, pathMap_nil]; rfl
    · intro w _ hw
      dsimp [piProj, piIncl]; rw [Pi.single_eq_of_ne hw, map_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  · ext η
    refine ⟨?_, fun hη => ?_⟩
    · rintro ⟨ξ, rfl⟩
      rw [LinearMap.mem_ker]
      have hcomp : (epsM M).comp (dMap M) = 0 := by
        dsimp [dMap, piDesc]
        have hcs : ∀ (s : Finset (Arrow V)) (φ : Arrow V → Hom (P1 M) (P0 M)),
            (epsM M).comp (∑ e ∈ s, φ e) = ∑ e ∈ s, (epsM M).comp (φ e) := fun s φ => by
          induction s using Finset.induction_on with
          | empty => exact hom_comp_zero _
          | insert a s ha ih => rw [Finset.sum_insert ha, hom_comp_add, ih, Finset.sum_insert ha]
        rw [hcs]
        refine Finset.sum_eq_zero fun ⟨y, z, a⟩ _ => ?_
        rw [← hom_comp_assoc]
        suffices (epsM M).comp ((piIncl (fun w => ind (M.obj w) w) y).comp (indPrecomp a) -
            (piIncl (fun w => ind (M.obj w) w) z).comp (indMapLinear z (M.map a))) = 0 by
          rw [this, hom_zero_comp]
        rw [hom_comp_sub, sub_eq_zero, ← hom_comp_assoc, ← hom_comp_assoc]
        have heps : ∀ w : V, (epsM M).comp (piIncl (fun t => ind (M.obj t) t) w) =
            indLift LinearMap.id := fun w => hom_ext fun t => LinearMap.ext fun ζ => by
          dsimp [epsM, piDesc]
          rw [sum_hom_app, LinearMap.sum_apply, Finset.sum_eq_single w]
          · dsimp [piProj, piIncl]; rw [Pi.single_eq_same]
          · intro w' _ hw'; dsimp [piProj, piIncl]; rw [Pi.single_eq_of_ne hw', map_zero]
          · intro h; exact absurd (Finset.mem_univ w) h
        rw [heps y, heps z]
        refine hom_from_ind_ext fun m => by
          rw [hom_comp_app, hom_comp_app, LinearMap.comp_apply, LinearMap.comp_apply,
            indPrecomp_single, indMapLinear_single, indLift_single, indLift_single]
          simp [pathMap_toPath]
      exact LinearMap.congr_fun (congrArg (fun k => k.app x) hcomp) ξ
    · have hred : ∀ (n : ℕ) {w : V} (p : Quiver.Path w x), p.length = n →
          ∀ m : M.obj w,
            (piIncl (fun t => ind (M.obj t) t) w).app x (Finsupp.single p m) -
              (piIncl (fun t => ind (M.obj t) t) x).app x (Finsupp.single .nil (pathMap M p m)) ∈
            LinearMap.range ((dMap M).app x) := by
        intro n
        induction n with
        | zero =>
          intro w p hp m
          cases p with
          | nil => simp
          | cons q a => simp at hp
        | succ n ih =>
          intro w p hp m
          cases hph : pathHead p with
          | inl h =>
            rcases h with ⟨rfl⟩
            have h0 : p = .nil := by
              have t := pathOfHead_pathHead p; rw [hph] at t; exact t.symm
            subst h0; exact absurd hp (Nat.zero_ne_add_one n)
          | inr s =>
            rcases s with ⟨z, a, q⟩
            have hpe : p = (Quiver.Hom.toPath a).comp q := by
              have := pathOfHead_pathHead p; rw [hph] at this; exact this.symm
            subst hpe
            have hql : q.length = n := by
              have : ((Quiver.Hom.toPath a).comp q).length = q.length + 1 := by
                clear * -; induction q with | nil => rfl | cons q c ih => simp [Quiver.Path.comp_cons, ih]
              omega
            have h1 : (piIncl (fun t => ind (M.obj t) t) w).app x
                  (Finsupp.single ((Quiver.Hom.toPath a).comp q) m) -
                (piIncl (fun t => ind (M.obj t) t) z).app x
                  (Finsupp.single q (M.map a m)) ∈ LinearMap.range ((dMap M).app x) := by
              refine ⟨(piIncl (fun e : Arrow V => ind (M.obj e.1) e.2.1) ⟨w, z, a⟩).app x
                (Finsupp.single q m), ?_⟩
              dsimp [dMap, piDesc]
              rw [sum_hom_app, LinearMap.sum_apply, Finset.sum_eq_single (⟨w, z, a⟩ : Arrow V)]
              · simp only [hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply]
                have hps : (piProj (fun e : Arrow V => ind (K := K) (M.obj e.1) e.2.1) ⟨w, z, a⟩).app x
                    ((piIncl (fun e : Arrow V => ind (K := K) (M.obj e.1) e.2.1) ⟨w, z, a⟩).app x
                      (Finsupp.single q m)) = Finsupp.single q m :=
                  piIncl_same _ _ _ _
                rw [hps, indPrecomp_single, indMapLinear_single]
              · intro e _ he
                simp only [hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply]
                have hps : (piProj (fun e : Arrow V => ind (K := K) (M.obj e.1) e.2.1) e).app x
                    ((piIncl (fun e : Arrow V => ind (K := K) (M.obj e.1) e.2.1) ⟨w, z, a⟩).app x
                      (Finsupp.single q m)) = 0 :=
                  piIncl_ne _ he _ _
                rw [hps, map_zero, map_zero, map_zero, map_zero, sub_self]
              · intro h; exact absurd (Finset.mem_univ _) h
            have h2 := ih q hql (M.map a m)
            rw [pathMap_comp, LinearMap.comp_apply, pathMap_toPath]
            simpa using Submodule.add_mem _ h1 h2
      have hdecomp : η = ∑ w : V, ∑ p : Quiver.Path w x,
          (piIncl (fun t => ind (M.obj t) t) w).app x (Finsupp.single p (η w p)) := by
        ext w₀ p₀
        simp only [Finset.sum_apply, Finsupp.finset_sum_apply]
        rw [Finset.sum_eq_single w₀]
        · simp [piIncl, Finsupp.single_apply]
        · intro w _ hw; simp [piIncl, Pi.single_eq_of_ne hw.symm]
        · intro h; exact absurd (Finset.mem_univ w₀) h
      have heps0 : (∑ w : V, ∑ p : Quiver.Path w x, pathMap M p (η w p)) = 0 := by
        have := LinearMap.mem_ker.mp hη
        rw [hdecomp, map_sum] at this
        simp only [map_sum] at this
        convert this using 2 with w _
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp [epsM, piDesc]
        rw [sum_hom_app, LinearMap.sum_apply, Finset.sum_eq_single w]
        · dsimp [piProj, piIncl]; rw [Pi.single_eq_same, indLift_single]; rfl
        · intro w' _ hw'
          dsimp [piProj, piIncl]; rw [Pi.single_eq_of_ne hw', map_zero]
        · intro h; exact absurd (Finset.mem_univ w) h
      have hmem := Submodule.sum_mem (LinearMap.range ((dMap M).app x)) fun w (_ : w ∈ Finset.univ) =>
        Submodule.sum_mem (LinearMap.range ((dMap M).app x)) fun p (_ : p ∈ Finset.univ) =>
          hred p.length p rfl (η w p)
      simp only [Finset.sum_sub_distrib] at hmem
      have hsub2 : (∑ w : V, ∑ p : Quiver.Path w x,
          (piIncl (fun t => ind (K := K) (M.obj t) t) x).app x (Finsupp.single .nil (pathMap M p (η w p)))) = 0 := by
        let ix := (piIncl (fun t => ind (K := K) (M.obj t) t) x).app x
        have hinner : ∀ w : V, (∑ p : Quiver.Path w x,
            ix (Finsupp.single .nil (pathMap M p (η w p)))) =
            ix (Finsupp.single .nil (∑ p : Quiver.Path w x, pathMap M p (η w p))) := fun w => by
          rw [Finsupp.single_finset_sum]
          exact (_root_.map_sum ix _ Finset.univ).symm
        refine (Finset.sum_congr rfl fun w _ => hinner w).trans ?_
        refine (_root_.map_sum ix _ Finset.univ).symm.trans ?_
        rw [← Finsupp.single_finset_sum, heps0, Finsupp.single_zero]
        exact ix.map_zero
      rw [hsub2, sub_zero, ← hdecomp] at hmem
      exact hmem

/-! ### Explicit `phiMap`, `tauInv`, `nuInv`, and `psiMap`, `tau` -/

noncomputable abbrev Q1 (M : Rep K V) : Rep K V :=
  piRep fun e : Arrow V => ind (K := K) (V := V) (M.obj e.2.1) e.1

noncomputable abbrev J0 (M : Rep K V) : Rep K V :=
  piRep fun e : Arrow V => coind (K := K) (V := V) (M.obj e.1) e.2.1

noncomputable def phiMap (M : Rep K V) : Hom (P0 M) (Q1 M) :=
  piLift fun e =>
    (indPrecomp e.2.2).comp (piProj (fun w => ind (M.obj w) w) e.2.1) -
      (indMapLinear e.1 (M.map e.2.2)).comp (piProj (fun w => ind (M.obj w) w) e.1)

noncomputable def psiMap [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (M : Rep K V) :
    Hom (J0 M) (I0 M) :=
  piDesc fun e =>
    (piIncl (fun w => coind (M.obj w) w) e.1).comp (coindPostcomp e.2.2) -
      (piIncl (fun w => coind (M.obj w) w) e.2.1).comp (coindMapLinear e.2.1 (M.map e.2.2))

noncomputable def tauInv (M : Rep K V) : Rep K V := (phiMap M).coker
noncomputable def nuInv (M : Rep K V) : Rep K V := (phiMap M).ker

noncomputable def tau [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (M : Rep K V) : Rep K V :=
  (psiMap M).ker

noncomputable def P0Map {M N : Rep K V} (f : Hom M N) : Hom (P0 M) (P0 N) :=
  piMap fun w => indMapLinear w (f.app w)

noncomputable def Q1Map {M N : Rep K V} (f : Hom M N) : Hom (Q1 M) (Q1 N) :=
  piMap fun e => indMapLinear e.1 (f.app e.2.1)

noncomputable def I0Map {M N : Rep K V} (f : Hom M N) : Hom (I0 M) (I0 N) :=
  piMap fun w => coindMapLinear w (f.app w)

noncomputable def I1Map {M N : Rep K V} (f : Hom M N) : Hom (I1 M) (I1 N) :=
  piMap fun e => coindMapLinear e.1 (f.app e.2.1)

@[simp] lemma P0Map_app {M N : Rep K V} (f : Hom M N) (x : V) (ξ : (P0 M).obj x) (w : V) :
    (P0Map f).app x ξ w = (indMapLinear w (f.app w)).app x (ξ w) := rfl

@[simp] lemma Q1Map_app {M N : Rep K V} (f : Hom M N) (x : V) (ξ : (Q1 M).obj x) (e : Arrow V) :
    (Q1Map f).app x ξ e = (indMapLinear e.1 (f.app e.2.1)).app x (ξ e) := rfl

@[simp] lemma phiMap_app (M : Rep K V) (x : V) (ξ : (P0 M).obj x) (e : Arrow V) :
    (phiMap M).app x ξ e =
      (indPrecomp e.2.2).app x (ξ e.2.1) - (indMapLinear e.1 (M.map e.2.2)).app x (ξ e.1) := by
  simp only [phiMap, piLift, hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply,
    piProj, LinearMap.proj_apply]; rfl

lemma indMapLinear_id {W : Type} [AddCommGroup W] [Module K W] (w x : V) :
    (indMapLinear (K := K) (V := V) w (LinearMap.id : W →ₗ[K] W)).app x = LinearMap.id :=
  Finsupp.lhom_ext' fun p => LinearMap.ext fun m => by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]; rw [indMapLinear_single]; rfl

lemma indMapLinear_zero {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] (w x : V) :
    (indMapLinear (K := K) (V := V) w (0 : W₁ →ₗ[K] W₂)).app x = 0 :=
  Finsupp.lhom_ext' fun p => LinearMap.ext fun m => by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    rw [indMapLinear_single, LinearMap.zero_apply, Finsupp.single_zero]

lemma indMapLinear_comp_apply {W₁ W₂ W₃ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] [AddCommGroup W₃] [Module K W₃]
    (w x : V) (g : W₂ →ₗ[K] W₃) (f : W₁ →ₗ[K] W₂) (ξ : Quiver.Path w x →₀ W₁) :
    (indMapLinear (K := K) (V := V) w g).app x ((indMapLinear w f).app x ξ) =
      (indMapLinear w (g.comp f)).app x ξ :=
  Finsupp.induction_linear ξ (by rw [map_zero, map_zero, map_zero])
    (fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb])
    fun p m => by rw [indMapLinear_single, indMapLinear_single, indMapLinear_single]; rfl

lemma indMapLinear_eq_mapRange {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] (w x : V) (φ : W₁ →ₗ[K] W₂) :
    (indMapLinear (K := K) (V := V) w φ).app x =
      Finsupp.mapRange.linearMap (α := Quiver.Path w x) φ :=
  Finsupp.lhom_ext' fun p => LinearMap.ext fun m => by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [indMapLinear_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]

lemma indMapLinear_add_apply {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] (w x : V) (f g : W₁ →ₗ[K] W₂) (ξ : Quiver.Path w x →₀ W₁) :
    (indMapLinear (K := K) (V := V) w (f + g)).app x ξ =
      (indMapLinear w f).app x ξ + (indMapLinear w g).app x ξ := by
  simp only [indMapLinear_eq_mapRange]; exact Finsupp.ext fun p => rfl

lemma indMapLinear_sub_apply {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] (w x : V) (f g : W₁ →ₗ[K] W₂) (ξ : Quiver.Path w x →₀ W₁) :
    (indMapLinear (K := K) (V := V) w (f - g)).app x ξ =
      (indMapLinear w f).app x ξ - (indMapLinear w g).app x ξ := by
  simp only [indMapLinear_eq_mapRange]; exact Finsupp.ext fun p => rfl

lemma indMapLinear_smul_apply {W₁ W₂ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] (w x : V) (c : K) (f : W₁ →ₗ[K] W₂) (ξ : Quiver.Path w x →₀ W₁) :
    (indMapLinear (K := K) (V := V) w (c • f)).app x ξ =
      c • (indMapLinear w f).app x ξ := by
  simp only [indMapLinear_eq_mapRange]; exact Finsupp.ext fun p => rfl

lemma phiMap_nat {M N : Rep K V} (f : Hom M N) :
    (Q1Map f).comp (phiMap M) = (phiMap N).comp (P0Map f) := by
  refine hom_ext fun x => LinearMap.ext fun ξ => funext fun e => ?_
  change (indMapLinear e.1 (f.app e.2.1)).app x ((phiMap M).app x ξ e) =
    (phiMap N).app x ((P0Map f).app x ξ) e
  rw [phiMap_app, phiMap_app, map_sub, P0Map_app, P0Map_app]
  congr 1
  · refine Finsupp.induction_linear (ξ e.2.1) (by rw [map_zero, map_zero, map_zero, map_zero])
      (fun a b ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb])
      fun p m => by rw [indPrecomp_single, indMapLinear_single, indMapLinear_single, indPrecomp_single]
  · rw [indMapLinear_comp_apply, indMapLinear_comp_apply, f.naturality e.2.2]

lemma cMap_nat {M N : Rep K V} (f : Hom M N) :
    (I1Map f).comp (cMap M) = (cMap N).comp (I0Map f) := by
  refine hom_ext fun x => LinearMap.ext fun α => funext fun e => coind_elem_ext fun q => ?_
  dsimp [I1Map, I0Map, piMap, piLift, piProj]
  change f.app e.2.1 ((cMap M).app x α e (Finsupp.single q 1)) =
    (cMap N).app x (fun w => (f.app w).comp (α w)) e (Finsupp.single q 1)
  rw [cMap_apply_single, cMap_apply_single, map_sub]
  simp [hom_nat_apply f e.2.2]

lemma etaM_nat {M N : Rep K V} (f : Hom M N) :
    (I0Map f).comp (etaM M) = (etaM N).comp f :=
  hom_ext fun x => LinearMap.ext fun m => funext fun w => coind_elem_ext fun p => by
    change f.app w ((coindMk fun q => pathMap M q m) (Finsupp.single p 1)) =
      (coindMk fun q => pathMap N q (f.app x m)) (Finsupp.single p 1)
    rw [coindMk_single, coindMk_single, hom_nat_path f p m]

noncomputable def tauInvMap {M N : Rep K V} (f : Hom M N) : Hom (tauInv M) (tauInv N) where
  app x := Submodule.mapQ _ _ ((Q1Map f).app x) fun _ ⟨ξ, hξ⟩ =>
    ⟨(P0Map f).app x ξ, by
      have := LinearMap.congr_fun (congrArg (fun k => k.app x) (phiMap_nat f)) ξ
      simpa [hξ] using this.symm⟩
  naturality a := LinearMap.ext fun q => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    exact congrArg Submodule.Quotient.mk (hom_nat_apply (Q1Map f) a y)

noncomputable def nuInvMap {M N : Rep K V} (f : Hom M N) : Hom (nuInv M) (nuInv N) where
  app x := ((P0Map f).app x).restrict fun ξ hξ => by
    change (phiMap N).app x ((P0Map f).app x ξ) = 0
    have := LinearMap.congr_fun (congrArg (fun k => k.app x) (phiMap_nat f)) ξ
    simp only [hom_comp_app, LinearMap.comp_apply] at this
    rw [← this, hξ, map_zero]
  naturality a := LinearMap.ext fun ξ => Subtype.ext (hom_nat_apply (P0Map f) a ξ.1)

lemma tauInvMap_id (M : Rep K V) : tauInvMap (Hom.id M) = Hom.id (tauInv M) :=
  hom_ext fun x => LinearMap.ext fun q => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.Quotient.mk ((Q1Map (Hom.id M)).app x y) = Submodule.Quotient.mk y
    congr 1; funext e; rw [Q1Map_app, hom_id_app, indMapLinear_id]; rfl

lemma tauInvMap_comp {L M N : Rep K V} (g : Hom M N) (f : Hom L M) :
    tauInvMap (g.comp f) = (tauInvMap g).comp (tauInvMap f) :=
  hom_ext fun x => LinearMap.ext fun q => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.Quotient.mk ((Q1Map (g.comp f)).app x y) =
      Submodule.Quotient.mk ((Q1Map g).app x ((Q1Map f).app x y))
    congr 1; funext e; rw [Q1Map_app, Q1Map_app, Q1Map_app, indMapLinear_comp_apply, hom_comp_app]

lemma tauInvMap_zero (M N : Rep K V) : tauInvMap (0 : Hom M N) = 0 :=
  hom_ext fun x => LinearMap.ext fun q => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.Quotient.mk ((Q1Map (0 : Hom M N)).app x y) = 0
    have : (Q1Map (0 : Hom M N)).app x y = 0 := funext fun e => by
      rw [Q1Map_app, hom_zero_app, indMapLinear_zero]; rfl
    rw [this]; rfl

noncomputable def tauInvIso {M N : Rep K V} (e : RepIso M N) : RepIso (tauInv M) (tauInv N) where
  toHom := tauInvMap e.toHom
  invHom := tauInvMap e.invHom
  left_inv := by rw [← tauInvMap_comp, e.left_inv, tauInvMap_id]
  right_inv := by rw [← tauInvMap_comp, e.right_inv, tauInvMap_id]

noncomputable def iterTauInvIso : ∀ (n : ℕ) {M N : Rep K V}, RepIso M N →
    RepIso ((tauInv^[n]) M) ((tauInv^[n]) N)
  | 0, _, _, e => e
  | n + 1, _, _, e => iterTauInvIso n (tauInvIso e)

noncomputable def nuInvIso {M N : Rep K V} (e : RepIso M N) : RepIso (nuInv M) (nuInv N) :=
  kerIsoOfSquare
    ⟨P0Map e.toHom, P0Map e.invHom,
      hom_ext fun x => LinearMap.ext fun ξ => funext fun w => by
        change (indMapLinear w (e.invHom.app w)).app x ((indMapLinear w (e.toHom.app w)).app x (ξ w)) = ξ w
        rw [indMapLinear_comp_apply, ← hom_comp_app, e.left_inv, hom_id_app, indMapLinear_id]; rfl,
      hom_ext fun x => LinearMap.ext fun ξ => funext fun w => by
        change (indMapLinear w (e.toHom.app w)).app x ((indMapLinear w (e.invHom.app w)).app x (ξ w)) = ξ w
        rw [indMapLinear_comp_apply, ← hom_comp_app, e.right_inv, hom_id_app, indMapLinear_id]; rfl⟩
    ⟨Q1Map e.toHom, Q1Map e.invHom,
      hom_ext fun x => LinearMap.ext fun ξ => funext fun a => by
        change (indMapLinear a.1 (e.invHom.app a.2.1)).app x ((indMapLinear a.1 (e.toHom.app a.2.1)).app x (ξ a)) = ξ a
        rw [indMapLinear_comp_apply, ← hom_comp_app, e.left_inv, hom_id_app, indMapLinear_id]; rfl,
      hom_ext fun x => LinearMap.ext fun ξ => funext fun a => by
        change (indMapLinear a.1 (e.toHom.app a.2.1)).app x ((indMapLinear a.1 (e.invHom.app a.2.1)).app x (ξ a)) = ξ a
        rw [indMapLinear_comp_apply, ← hom_comp_app, e.right_inv, hom_id_app, indMapLinear_id]; rfl⟩
    (phiMap_nat e.toHom)

/-! ### Commutative squares linking `phiMap` to `invNakayamaMap (cMap M)` and `psiMap` to `nakayamaMap (dMap M)` -/

lemma invNakayama_cMap_comm [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (M : Rep K V) :
    (piInvNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)).toHom.comp (phiMap M) =
      (invNakayamaMap (cMap M)).comp
        (piInvNakayamaIso (K := K) hA (fun w : V => M.obj w) id).toHom := by
  refine hom_ext fun v => LinearMap.ext fun ξ => hom_ext fun x => LinearMap.ext fun φ =>
    funext fun e => coind_elem_ext fun q => ?_
  dsimp [piInvNakayamaIso, isoTrans, isoOfEquiv, piIso, piMap, piLift, piProj,
    invNakayamaCoindIso, isoOfBijective, invNakayamaMap, postcompLinear]
  change (((indToInvNakayamaCoind (M.obj e.2.1) e.1).app v ((phiMap M).app v ξ e)).app x φ)
      (Finsupp.single q 1) =
    (cMap M).app x (fun w => ((indToInvNakayamaCoind (M.obj w) w).app v (ξ w)).app x φ) e
      (Finsupp.single q 1)
  rw [cMap_apply_single, phiMap_app,
    _root_.map_sub ((indToInvNakayamaCoind (M.obj e.2.1) e.1).app v)]
  have hsub_ev : ∀ (g₁ g₂ : Hom (injRep K V v) (coind (K := K) (V := V) (M.obj e.2.1) e.1)),
      ((g₁ - g₂).app x φ) (Finsupp.single q 1) =
        (g₁.app x φ) (Finsupp.single q 1) - (g₂.app x φ) (Finsupp.single q 1) := fun g₁ g₂ => by
    rw [hom_sub_apply]; rfl
  refine (hsub_ev _ _).trans ?_
  congr 1
  · refine Finsupp.induction_linear (ξ e.2.1)
      (by rw [map_zero, map_zero]; rfl)
      (fun a b ha hb => by
        rw [_root_.map_add ((indPrecomp e.2.2).app v),
          _root_.map_add ((indToInvNakayamaCoind (M.obj e.2.1) e.1).app v),
          _root_.map_add ((indToInvNakayamaCoind (M.obj e.2.1) e.2.1).app v)]
        exact congrArg₂ (· + ·) ha hb) fun r m => ?_
    rw [indPrecomp_single, indToInvNakayamaCoind_single (K := K) (W := M.obj e.2.1),
      indToInvNakayamaCoind_single (K := K) (W := M.obj e.2.1)]
    have : (q.cons e.2.2).comp r = q.comp ((Quiver.Hom.toPath e.2.2).comp r) := by
      clear * -; induction r with
      | nil => rfl
      | cons r c ih => simp [Quiver.Path.comp_cons, ih]
    rw [this]
  · refine Finsupp.induction_linear (ξ e.1)
      (by rw [map_zero, map_zero]; exact (map_zero (M.map e.2.2)).symm)
      (fun a b ha hb => by
        rw [_root_.map_add ((indMapLinear e.1 (M.map e.2.2)).app v),
          _root_.map_add ((indToInvNakayamaCoind (M.obj e.2.1) e.1).app v),
          _root_.map_add ((indToInvNakayamaCoind (M.obj e.1) e.1).app v)]
        exact (congrArg₂ (· + ·) ha hb).trans (_root_.map_add (M.map e.2.2) _ _).symm) fun r m => ?_
    rw [indMapLinear_single, indToInvNakayamaCoind_single (K := K) (W := M.obj e.2.1),
      indToInvNakayamaCoind_single (K := K) (W := M.obj e.1), map_smul]

lemma nakayama_phiMap_comm [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (M : Rep K V) (hM : M.IsFiniteDim) :
    haveI := fun w => hM w
    (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)).toHom.comp (cMap M) =
      (nakayamaMap (phiMap M)).comp
        (piNakayamaIso (K := K) hA (fun w : V => M.obj w) id).toHom := by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  haveI := fun w => hM w
  refine hom_ext fun v => LinearMap.ext fun α => LinearMap.ext fun h => ?_
  dsimp [piNakayamaIso, isoTrans, isoOfEquiv, piIso, piMap, piLift, piProj,
    nakayamaIndIso, isoOfBijective, coindToNakayamaInd, nakayamaMap, precompLinear]
  simp only [LinearMap.sum_apply, LinearMap.dualMap_apply, precompLinear]
  have hlhs : ∀ e : Arrow V,
      (∑ q : Quiver.Path v e.1,
        ((h.comp (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e)).app e.1
          (Finsupp.single .nil ((cMap M).app v α e (Finsupp.single q 1)))) q) =
      (∑ q : Quiver.Path v e.1,
        ((h.comp (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e)).app e.2.1
          (Finsupp.single (Quiver.Hom.toPath e.2.2)
            (α e.2.1 (Finsupp.single (q.cons e.2.2) 1)))) (q.cons e.2.2)) -
      (∑ q : Quiver.Path v e.1,
        ((h.comp (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e)).app e.1
          (Finsupp.single .nil (M.map e.2.2 (α e.1 (Finsupp.single q 1))))) q) := by
    intro e
    have hstep : ∀ q : Quiver.Path v e.1,
        ((h.comp (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e)).app e.1
          (Finsupp.single .nil (((cMap M).app v α e) (Finsupp.single q 1)))) q =
        ((h.comp (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e)).app e.1
          (Finsupp.single .nil (α e.2.1 (Finsupp.single (q.cons e.2.2) 1)))) q -
        ((h.comp (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e)).app e.1
          (Finsupp.single .nil (M.map e.2.2 (α e.1 (Finsupp.single q 1))))) q := fun q => by
      rw [cMap_apply_single, Finsupp.single_sub, map_sub]; rfl
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    set g := h.comp (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e)
    set m := α e.2.1 (Finsupp.single (q.cons e.2.2) 1)
    have hnat := hom_nat_apply g e.2.2 (Finsupp.single .nil m)
    have hcons : ∀ ζ : Quiver.Path v e.1 →₀ K,
        (Finsupp.mapDomain (fun p : Quiver.Path v e.1 => p.cons e.2.2) ζ) (q.cons e.2.2) = ζ q :=
      fun ζ => Finsupp.induction_linear ζ (by simp)
        (fun a b ha hb => by simp [Finsupp.mapDomain_add, ha, hb]) fun q' c => by
          classical
          rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
          by_cases hq : q' = q
          · subst hq; simp
          · rw [if_neg hq, if_neg fun hc => hq (eq_of_heq (Quiver.Path.cons.inj hc).2.1)]
    have hnat' : ((projRep K V v).map e.2.2 (g.app e.1 (Finsupp.single .nil m))) (q.cons e.2.2) =
        (g.app e.2.1 (Finsupp.single (Quiver.Hom.toPath e.2.2) m)) (q.cons e.2.2) := by
      have hmc : (ind (K := K) (M.obj e.2.1) e.1).map e.2.2 (Finsupp.single .nil m) =
          Finsupp.single (Quiver.Hom.toPath e.2.2) m := Finsupp.mapDomain_single
      have t := congrArg (fun ξ : (projRep K V v).obj e.2.1 => ξ (q.cons e.2.2)) hnat
      rw [hmc] at t; exact t
    exact (hcons (g.app e.1 (Finsupp.single .nil m))).symm.trans hnat'
  have hns0 : ∀ (s : Finset (Arrow V)) (ψ : Arrow V → (nakayama (Q1 M)).obj v),
      (∑ e ∈ s, ψ e) h = ∑ e ∈ s, ψ e h := fun s ψ => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  refine (hns0 Finset.univ _).trans ?_
  refine (Finset.sum_congr rfl fun e _ => hlhs e).trans ?_
  rw [Finset.sum_sub_distrib]
  -- Direct expansion of h on Q1:
  classical
  have hQ1 : ∀ (w : V) (η : (Q1 M).obj w),
      h.app w η = ∑ e : Arrow V, h.app w ((piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e).app w (η e)) := by
    intro w η
    have : η = ∑ e : Arrow V, (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e).app w (η e) := by
      ext e'; simp [piIncl, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this, map_sum]
  let t1 : ∀ (e : Arrow V), Quiver.Path v e.2.1 → K := fun e q =>
    (h.app e.2.1 ((piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e).app e.2.1
      (Finsupp.single (Quiver.Hom.toPath e.2.2) (α e.2.1 (Finsupp.single q 1))))) q
  let t2 : ∀ (e : Arrow V), Quiver.Path v e.1 → K := fun e q =>
    (h.app e.1 ((piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e).app e.1
      (Finsupp.single .nil (M.map e.2.2 (α e.1 (Finsupp.single q 1)))))) q
  have hexp : ∀ (w : V) (p : Quiver.Path v w),
      (h.app w ((phiMap M).app w ((piIncl (fun t => ind (M.obj t) t) w).app w
        (Finsupp.single .nil (α w (Finsupp.single p 1)))))) p =
      (∑ e : {e : Arrow V // e.2.1 = w}, t1 e.1 (e.2.symm ▸ p)) -
      (∑ e : {e : Arrow V // e.1 = w}, t2 e.1 (e.2.symm ▸ p)) := by
    intro w p
    have hsum_ev : ∀ (s : Finset (Arrow V)) (g : Arrow V → (projRep K V v).obj w),
        (∑ e ∈ s, g e) p = ∑ e ∈ s, g e p := fun s g => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    refine (congrArg (fun ξ : (projRep K V v).obj w => ξ p) (hQ1 w _)).trans
      ((hsum_ev Finset.univ _).trans ?_)
    have hterm : ∀ e : Arrow V,
        (h.app w ((piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e).app w
          ((phiMap M).app w ((piIncl (fun t => ind (M.obj t) t) w).app w
            (Finsupp.single .nil (α w (Finsupp.single p 1)))) e))) p =
        (if h2 : e.2.1 = w then t1 e (h2.symm ▸ p) else 0) -
        (if h1 : e.1 = w then t2 e (h1.symm ▸ p) else 0) := by
      intro ⟨y, z, c⟩
      let ξw : (P0 M).obj w := (piIncl (fun t => ind (M.obj t) t) w).app w
        (Finsupp.single .nil (α w (Finsupp.single p 1)))
      have hphi_e : ((phiMap M).app w ξw) ⟨y, z, c⟩ =
          (indPrecomp (K := K) c).app w (ξw z) -
          (indMapLinear y (M.map c)).app w (ξw y) :=
        hom_sub_apply ((indPrecomp c).comp (piProj (fun t => ind (M.obj t) t) z))
          ((indMapLinear y (M.map c)).comp (piProj (fun t => ind (M.obj t) t) y)) w ξw
      rw [hphi_e, map_sub, map_sub]
      change (h.app w ((piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) ⟨y, z, c⟩).app w
          ((indPrecomp (K := K) c).app w (ξw z)))) p -
        (h.app w ((piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) ⟨y, z, c⟩).app w
          ((indMapLinear y (M.map c)).app w (ξw y)))) p = _
      congr 1
      · by_cases hz : z = w
        · subst hz
          have hξ : ξw z = Finsupp.single .nil (α z (Finsupp.single p 1)) :=
            piIncl_same (fun t => ind (M.obj t) t) z z _
          rw [hξ, indPrecomp_single, dif_pos rfl]; rfl
        · have hξ : ξw z = 0 := piIncl_ne (fun t => ind (M.obj t) t) hz w _
          rw [hξ, map_zero, map_zero, map_zero, dif_neg hz]; rfl
      · by_cases hy : y = w
        · subst hy
          have hξ : ξw y = Finsupp.single .nil (α y (Finsupp.single p 1)) :=
            piIncl_same (fun t => ind (M.obj t) t) y y _
          rw [hξ, indMapLinear_single, dif_pos rfl]
        · have hξ : ξw y = 0 := piIncl_ne (fun t => ind (M.obj t) t) hy w _
          rw [hξ, map_zero, map_zero, map_zero, dif_neg hy]; rfl
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    · symm
      refine Finset.sum_bij_ne_zero (fun e _ _ => e.1) (fun _ _ _ => Finset.mem_univ _)
        (fun _ _ _ _ _ _ he => Subtype.ext he)
        (fun e _ hp => by
          by_cases h2 : e.2.1 = w
          · rw [dif_pos h2] at hp; exact ⟨⟨e, h2⟩, Finset.mem_univ _, hp, rfl⟩
          · rw [dif_neg h2] at hp; exact absurd rfl hp)
        (fun e _ _ => by rw [dif_pos e.2])
    · symm
      refine Finset.sum_bij_ne_zero (fun e _ _ => e.1) (fun _ _ _ => Finset.mem_univ _)
        (fun _ _ _ _ _ _ he => Subtype.ext he)
        (fun e _ hp => by
          by_cases h1 : e.1 = w
          · rw [dif_pos h1] at hp; exact ⟨⟨e, h1⟩, Finset.mem_univ _, hp, rfl⟩
          · rw [dif_neg h1] at hp; exact absurd rfl hp)
        (fun e _ _ => by rw [dif_pos e.2])
  have hnsV : ∀ (s : Finset V) (ψ : V → (nakayama (P0 M)).obj v),
      (∑ w ∈ s, ψ w) (h.comp (phiMap M)) = ∑ w ∈ s, ψ w (h.comp (phiMap M)) := fun s ψ => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  refine (Eq.trans ?_ (hnsV Finset.univ _).symm)
  change _ - _ = ∑ w : V, ∑ p : Quiver.Path v w,
    (h.app w ((phiMap M).app w ((piIncl (fun t => ind (M.obj t) t) w).app w
      (Finsupp.single .nil (α w (Finsupp.single p 1)))))) p
  simp_rw [hexp, Finset.sum_sub_distrib]
  congr 1
  · have hswap : (∑ w : V, ∑ p : Quiver.Path v w,
        ∑ e : {e : Arrow V // e.2.1 = w}, t1 e.1 (e.2.symm ▸ p)) =
      ∑ e : Arrow V, ∑ p : Quiver.Path v e.2.1,
        (h.app e.2.1 ((piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e).app e.2.1
          (Finsupp.single (Quiver.Hom.toPath e.2.2) (α e.2.1 (Finsupp.single p 1))))) p := by
      refine (Finset.sum_congr rfl fun w _ => Finset.sum_comm).trans ?_
      refine (Finset.sum_sigma (Finset.univ : Finset V)
        (fun w => (Finset.univ : Finset {e : Arrow V // e.2.1 = w}))
        (fun s => ∑ p : Quiver.Path v s.1, t1 s.2.1 (s.2.2.symm ▸ p))).symm.trans ?_
      refine Finset.sum_bij (fun s _ => s.2.1) (fun _ _ => Finset.mem_univ _)
        (fun ⟨w₁, e₁, h₁⟩ _ ⟨w₂, e₂, h₂⟩ _ he => by
          dsimp at he; subst he; subst h₁; subst h₂; rfl)
        (fun e _ => ⟨⟨e.2.1, ⟨e, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨w, e, hw⟩ _ => by subst hw; rfl)
    rw [hswap]
    refine Finset.sum_congr rfl fun ⟨y, z, c⟩ _ => ?_
    refine Finset.sum_bij_ne_zero
      (fun (q : Quiver.Path v y) _ _ => q.cons c)
      (fun _ _ _ => Finset.mem_univ _)
      (fun q₁ _ _ q₂ _ _ hq => eq_of_heq (Quiver.Path.cons.inj hq).2.1)
      (fun p _ hp => by
        set g := h.comp (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) ⟨y, z, c⟩)
        set m := α z (Finsupp.single p 1)
        have hmc : (ind (K := K) (M.obj z) y).map c (Finsupp.single .nil m) =
            Finsupp.single (Quiver.Hom.toPath c) m := Finsupp.mapDomain_single
        have hnat : (g.app z (Finsupp.single (Quiver.Hom.toPath c) m)) p =
            ((projRep K V v).map c (g.app y (Finsupp.single .nil m))) p :=
          (congrArg (fun ζ => (g.app z ζ) p) hmc).symm.trans
            (congrArg (fun ξ => ξ p) (hom_nat_apply g c (Finsupp.single .nil m)).symm)
        have hexq : ∃ q : Quiver.Path v y, q.cons c = p := by
          by_contra hno
          have h0 : ∀ ξ : Quiver.Path v y →₀ K, ((projRep K V v).map c ξ) p = 0 := fun ξ =>
            Finsupp.induction_linear ξ
              (congrArg (fun ζ : Quiver.Path v z →₀ K => ζ p) (((projRep K V v).map c).map_zero))
              (fun a b ha hb =>
                (congrArg (fun ζ : Quiver.Path v z →₀ K => ζ p)
                  (((projRep K V v).map c).map_add a b)).trans
                  ((congrArg₂ (· + ·) ha hb).trans (add_zero 0)))
              fun q r =>
                (congrArg (fun ζ : Quiver.Path v z →₀ K => ζ p)
                  (Finsupp.mapDomain_single : ((projRep K V v).map c) (Finsupp.single q r) =
                    Finsupp.single (q.cons c) r)).trans
                  (Finsupp.single_eq_of_ne (fun hc => hno ⟨q, hc.symm⟩))
          exact hp (hnat.trans (h0 _))
        obtain ⟨q, rfl⟩ := hexq
        exact ⟨q, Finset.mem_univ _, hp, rfl⟩)
      (fun _ _ _ => rfl)
  · have hswap : (∑ w : V, ∑ p : Quiver.Path v w,
        ∑ e : {e : Arrow V // e.1 = w}, t2 e.1 (e.2.symm ▸ p)) =
      ∑ e : Arrow V, ∑ q : Quiver.Path v e.1,
        (h.app e.1 ((piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e).app e.1
          (Finsupp.single .nil (M.map e.2.2 (α e.1 (Finsupp.single q 1)))))) q := by
      refine (Finset.sum_congr rfl fun w _ => Finset.sum_comm).trans ?_
      refine (Finset.sum_sigma (Finset.univ : Finset V)
        (fun w => (Finset.univ : Finset {e : Arrow V // e.1 = w}))
        (fun s => ∑ p : Quiver.Path v s.1, t2 s.2.1 (s.2.2.symm ▸ p))).symm.trans ?_
      refine Finset.sum_bij (fun s _ => s.2.1) (fun _ _ => Finset.mem_univ _)
        (fun ⟨w₁, e₁, h₁⟩ _ ⟨w₂, e₂, h₂⟩ _ he => by
          dsimp at he; subst he; subst h₁; subst h₂; rfl)
        (fun e _ => ⟨⟨e.1, ⟨e, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨w, e, hw⟩ _ => by subst hw; rfl)
    exact hswap.symm

lemma nakayama_dMap_arrow [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hA : IsAcyclic V) (M : Rep K V) [∀ w, Module.Finite K (M.obj w)] (e : Arrow V) :
    (piNakayamaIso (K := K) hA (fun w : V => M.obj w) id).toHom.comp
      ((piIncl (fun w => coind (M.obj w) w) e.1).comp (coindPostcomp e.2.2) -
        (piIncl (fun w => coind (M.obj w) w) e.2.1).comp (coindMapLinear e.2.1 (M.map e.2.2))) =
    (nakayamaMap ((piIncl (fun w => ind (M.obj w) w) e.1).comp (indPrecomp e.2.2) -
        (piIncl (fun w => ind (M.obj w) w) e.2.1).comp (indMapLinear e.2.1 (M.map e.2.2)))).comp
      (nakayamaIndIso hA (M.obj e.1) e.2.1).toHom := by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  classical
  rcases e with ⟨y, z, c⟩
  refine hom_ext fun u => LinearMap.ext fun F => LinearMap.ext fun g => ?_
  have hcomp_incl : ∀ (w : V) (G : (coind (M.obj w) w).obj u),
      (piNakayamaIso (K := K) hA (fun t : V => M.obj t) id).toHom.app u
        ((piIncl (fun t => coind (M.obj t) t) w).app u G) g =
      (coindToNakayamaInd hA (M.obj w) w).app u G
        (g.comp (piIncl (fun t => ind (M.obj t) t) w)) := by
    intro w G
    have hns : ∀ {A : Rep K V} {α : Type} (s : Finset α) (ψ : α → (nakayama A).obj u)
        (k : Hom A (projRep K V u)), (∑ a ∈ s, ψ a) k = ∑ a ∈ s, ψ a k := fun s ψ k => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    change (∑ t : V, (nakayamaMap (piIncl (fun s => ind (M.obj s) s) t)).app u
      ((nakayamaIndIso hA (M.obj t) t).toHom.app u
        ((piIncl (fun s => coind (M.obj s) s) w).app u G t))) g = _
    have hps_eq : (piIncl (fun s => coind (K := K) (M.obj s) s) w).app u G w = G :=
      piIncl_same _ _ _ _
    have hps_ne : ∀ t, t ≠ w → (piIncl (fun s => coind (K := K) (M.obj s) s) w).app u G t = 0 :=
      fun t htw => piIncl_ne _ htw _ _
    refine (hns Finset.univ _ g).trans ?_
    rw [Finset.sum_eq_single w]
    · rw [hps_eq]; rfl
    · intro t _ htw
      rw [hps_ne t htw, map_zero, map_zero]; rfl
    · intro hw; exact absurd (Finset.mem_univ w) hw
  simp only [hom_comp_app, hom_sub_app, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  change (((piNakayamaIso hA (fun t => M.obj t) id).toHom.app u)
      (((piIncl (fun t => coind (M.obj t) t) y).app u) ((coindPostcomp c).app u F))) g -
    (((piNakayamaIso hA (fun t => M.obj t) id).toHom.app u)
      (((piIncl (fun t => coind (M.obj t) t) z).app u) ((coindMapLinear z (M.map c)).app u F))) g = _
  rw [hcomp_incl y, hcomp_incl z]
  change _ - _ =
    (coindToNakayamaInd hA (M.obj y) z).app u F
      (g.comp ((piIncl (fun w => ind (M.obj w) w) y).comp (indPrecomp c) -
        (piIncl (fun w => ind (M.obj w) w) z).comp (indMapLinear z (M.map c))))
  rw [hom_comp_sub, map_sub]
  congr 1
  · dsimp [coindToNakayamaInd, coindPostcomp]
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    set gy := g.comp (piIncl (fun w => ind (M.obj w) w) y)
    have hterm : ∀ q : Quiver.Path u y,
        (gy.app y (Finsupp.single .nil (F (Finsupp.single (q.cons c) 1)))) q =
        (gy.app z (Finsupp.single (Quiver.Hom.toPath c)
          (F (Finsupp.single (q.cons c) 1)))) (q.cons c) := fun q => by
      set m := F (Finsupp.single (q.cons c) 1)
      have hmapc : (ind (K := K) (M.obj y) y).map c (Finsupp.single .nil m) =
          Finsupp.single (Quiver.Hom.toPath c) m := Finsupp.mapDomain_single
      have hnat : ((projRep K V u).map c (gy.app y (Finsupp.single .nil m))) (q.cons c) =
          (gy.app z (Finsupp.single (Quiver.Hom.toPath c) m)) (q.cons c) := by
        have h := congrArg (fun ξ : (projRep K V u).obj z => ξ (q.cons c))
          (hom_nat_apply gy c (Finsupp.single .nil m))
        rw [hmapc] at h; exact h
      have hcons : ∀ ζ : Quiver.Path u y →₀ K,
          ((projRep K V u).map c ζ) (q.cons c) = ζ q := fun ζ =>
        Finsupp.induction_linear ζ
          (congrArg (fun ξ : Quiver.Path u z →₀ K => ξ (q.cons c))
            (((projRep K V u).map c).map_zero))
          (fun a b ha hb =>
            (congrArg (fun ξ : Quiver.Path u z →₀ K => ξ (q.cons c))
              (((projRep K V u).map c).map_add a b)).trans (congrArg₂ (· + ·) ha hb))
          fun q' r => by
            have hm : ((projRep K V u).map c) (Finsupp.single q' r) =
                Finsupp.single (q'.cons c) r := Finsupp.mapDomain_single
            refine (congrArg (fun ξ : Quiver.Path u z →₀ K => ξ (q.cons c)) hm).trans ?_
            change (Finsupp.single (q'.cons c) r) (q.cons c) = (Finsupp.single q' r) q
            by_cases hq : q' = q
            · subst hq; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
            · rw [Finsupp.single_eq_of_ne' hq,
                Finsupp.single_eq_of_ne' fun hc => hq (eq_of_heq (Quiver.Path.cons.inj hc).2.1)]
      exact (hcons _).symm.trans hnat
    have hFc : ∀ q : Quiver.Path u y,
        (F ∘ₗ Finsupp.lmapDomain K K (fun p : Quiver.Path u y => p.cons c))
          (Finsupp.single q 1) = F (Finsupp.single (q.cons c) 1) := fun q =>
      congrArg F Finsupp.mapDomain_single
    have hrc : ∀ p : Quiver.Path u z,
        ((g.comp ((piIncl (fun t => ind (M.obj t) t) y).comp (indPrecomp c))).app z
          (Finsupp.single .nil (F (Finsupp.single p 1)))) p =
        (gy.app z (Finsupp.single (Quiver.Hom.toPath c) (F (Finsupp.single p 1)))) p :=
      fun p => congrArg (fun ξ => (gy.app z ξ) p)
        (indPrecomp_single (K := K) c (.nil : Quiver.Path z z) (F (Finsupp.single p 1)))
    have hbij : (∑ q : Quiver.Path u y,
          (gy.app z (Finsupp.single (Quiver.Hom.toPath c)
            (F (Finsupp.single (q.cons c) 1)))) (q.cons c)) =
        ∑ p : Quiver.Path u z,
          (gy.app z (Finsupp.single (Quiver.Hom.toPath c) (F (Finsupp.single p 1)))) p :=
      Finset.sum_bij_ne_zero (fun q _ _ => q.cons c) (fun _ _ _ => Finset.mem_univ _)
        (fun q₁ _ _ q₂ _ _ hq => eq_of_heq (Quiver.Path.cons.inj hq).2.1)
        (fun p _ hp => by
          set m := F (Finsupp.single p 1)
          have hmapc : (ind (K := K) (M.obj y) y).map c (Finsupp.single .nil m) =
              Finsupp.single (Quiver.Hom.toPath c) m := Finsupp.mapDomain_single
          have hnat : (gy.app z (Finsupp.single (Quiver.Hom.toPath c) m)) p =
              ((projRep K V u).map c (gy.app y (Finsupp.single .nil m))) p := by
            have h := congrArg (fun ξ : (projRep K V u).obj z => ξ p)
              (hom_nat_apply gy c (Finsupp.single .nil m))
            rw [hmapc] at h; exact h.symm
          have hex : ∃ q : Quiver.Path u y, q.cons c = p := by
            by_contra hno
            have h0 : ∀ ξ : Quiver.Path u y →₀ K, ((projRep K V u).map c ξ) p = 0 := fun ξ =>
              Finsupp.induction_linear ξ
                (congrArg (fun ζ : Quiver.Path u z →₀ K => ζ p) (((projRep K V u).map c).map_zero))
                (fun a b ha hb =>
                  (congrArg (fun ζ : Quiver.Path u z →₀ K => ζ p)
                    (((projRep K V u).map c).map_add a b)).trans
                    ((congrArg₂ (· + ·) ha hb).trans (add_zero 0)))
                fun q r =>
                  (congrArg (fun ζ : Quiver.Path u z →₀ K => ζ p)
                    (Finsupp.mapDomain_single : ((projRep K V u).map c) (Finsupp.single q r) =
                      Finsupp.single (q.cons c) r)).trans
                    (Finsupp.single_eq_of_ne (fun hc => hno ⟨q, hc.symm⟩))
            exact hp (hnat.trans (h0 _))
          obtain ⟨q, rfl⟩ := hex
          exact ⟨q, Finset.mem_univ _, hp, rfl⟩)
        (fun _ _ _ => rfl)
    exact (Finset.sum_congr rfl fun q _ =>
      (congrArg (fun m => (gy.app y (Finsupp.single .nil m)) q) (hFc q)).trans (hterm q)).trans
      (hbij.trans (Finset.sum_congr rfl fun p _ => (hrc p).symm))
  · change (∑ p : Quiver.Path u z,
        (g.app z ((piIncl (fun w => ind (M.obj w) w) z).app z
          (Finsupp.single .nil (M.map c (F (Finsupp.single p 1)))))) p) =
      (∑ p : Quiver.Path u z,
        (g.app z ((piIncl (fun w => ind (M.obj w) w) z).app z
          ((indMapLinear z (M.map c)).app z (Finsupp.single .nil (F (Finsupp.single p 1)))))) p)
    exact Finset.sum_congr rfl fun p _ => by rw [indMapLinear_single]

lemma nakayama_dMap_comm [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (M : Rep K V) (hM : M.IsFiniteDim) :
    haveI := fun w => hM w
    (piNakayamaIso (K := K) hA (fun w : V => M.obj w) id).toHom.comp (psiMap M) =
      (nakayamaMap (dMap M)).comp
        (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.1) (fun e => e.2.1)).toHom := by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  haveI := fun w => hM w
  classical
  refine hom_ext fun v => LinearMap.ext fun β => LinearMap.ext fun h => ?_
  have hlin := fun e : Arrow V => nakayama_dMap_arrow hA M e
  -- Sum over e : Arrow V
  dsimp [psiMap, dMap, piDesc]
  have hL : (piNakayamaIso (K := K) hA (fun w : V => M.obj w) id).toHom.comp
      (∑ e : Arrow V,
        ((piIncl (fun w => coind (M.obj w) w) e.1).comp (coindPostcomp e.2.2) -
          (piIncl (fun w => coind (M.obj w) w) e.2.1).comp (coindMapLinear e.2.1 (M.map e.2.2))).comp
        (piProj (fun a : Arrow V => coind (M.obj a.1) a.2.1) e)) =
      ∑ e : Arrow V,
        (nakayamaMap (((piIncl (fun w => ind (M.obj w) w) e.1).comp (indPrecomp e.2.2) -
          (piIncl (fun w => ind (M.obj w) w) e.2.1).comp (indMapLinear e.2.1 (M.map e.2.2))).comp
          (piProj (fun a : Arrow V => ind (M.obj a.1) a.2.1) e))).comp
        (piNakayamaIso (K := K) hA (fun a : Arrow V => M.obj a.1) (fun a => a.2.1)).toHom := by
    have hcs : ∀ {A B C : Rep K V} (k : Hom B C) (s : Finset (Arrow V)) (φ : Arrow V → Hom A B),
        k.comp (∑ e ∈ s, φ e) = ∑ e ∈ s, k.comp (φ e) := fun k s φ => by
      induction s using Finset.induction_on with
      | empty => exact hom_comp_zero k
      | insert a s ha ih => rw [Finset.sum_insert ha, hom_comp_add, ih, Finset.sum_insert ha]
    rw [hcs]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hom_comp_assoc, hlin e, nakayamaMap_comp, hom_comp_assoc, hom_comp_assoc]
    congr 1
    refine hom_ext fun u => LinearMap.ext fun γ => LinearMap.ext fun g => ?_
    have hns : ∀ (s : Finset (Arrow V))
        (ψ : Arrow V → (nakayama (piRep fun a : Arrow V => ind (M.obj a.1) a.2.1)).obj u),
        ((nakayamaMap (piProj (fun a : Arrow V => ind (M.obj a.1) a.2.1) e)).app u (∑ a ∈ s, ψ a)) g =
          ∑ a ∈ s, ((nakayamaMap (piProj (fun a : Arrow V => ind (M.obj a.1) a.2.1) e)).app u (ψ a)) g :=
      fun s ψ => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ← ih]; rfl
    refine symm ?_
    change ((nakayamaMap (piProj (fun a : Arrow V => ind (M.obj a.1) a.2.1) e)).app u
      (∑ e' : Arrow V, (nakayamaMap (piIncl (fun a : Arrow V => ind (M.obj a.1) a.2.1) e')).app u
        ((nakayamaIndIso hA (M.obj e'.1) e'.2.1).toHom.app u (γ e')))) g = _
    refine (hns Finset.univ _).trans ?_
    rw [Finset.sum_eq_single e]
    · change ((nakayamaIndIso hA (M.obj e.1) e.2.1).toHom.app u (γ e))
        ((g.comp (piProj (fun a : Arrow V => ind (M.obj a.1) a.2.1) e)).comp
          (piIncl (fun a : Arrow V => ind (M.obj a.1) a.2.1) e)) = _
      congr 1; exact hom_ext fun w => LinearMap.ext fun y => by
        change g.app w (((piIncl (fun a : Arrow V => ind (M.obj a.1) a.2.1) e).app w y) e) =
          g.app w y
        rw [piIncl_same]
    · intro e' _ he'
      have : (g.comp (piProj (fun a : Arrow V => ind (M.obj a.1) a.2.1) e)).comp
          (piIncl (fun a : Arrow V => ind (M.obj a.1) a.2.1) e') = 0 :=
        hom_ext fun w => LinearMap.ext fun y => by
          change g.app w (((piIncl (fun a : Arrow V => ind (M.obj a.1) a.2.1) e').app w y) e) = 0
          rw [piIncl_ne (fun a : Arrow V => ind (M.obj a.1) a.2.1) he'.symm w y, map_zero]
      change ((nakayamaIndIso hA (M.obj e'.1) e'.2.1).toHom.app u (γ e'))
        ((g.comp (piProj (fun a : Arrow V => ind (M.obj a.1) a.2.1) e)).comp
          (piIncl (fun a : Arrow V => ind (M.obj a.1) a.2.1) e')) = 0
      rw [this, map_zero]
    · intro he; exact absurd (Finset.mem_univ e) he
  have hnak_sum : ∀ (s : Finset (Arrow V)) (φ : Arrow V → Hom (P1 M) (P0 M)),
      nakayamaMap (∑ e ∈ s, φ e) = ∑ e ∈ s, nakayamaMap (φ e) := fun s φ => by
    induction s using Finset.induction_on with
    | empty => exact nakayamaMap_zero _ _
    | insert a s ha ih => rw [Finset.sum_insert ha, nakayamaMap_add, ih, Finset.sum_insert ha]
  have hsc : ∀ {A B C : Rep K V} (k : Hom A B) (s : Finset (Arrow V)) (φ : Arrow V → Hom B C),
      (∑ e ∈ s, φ e).comp k = ∑ e ∈ s, (φ e).comp k := fun k s φ => by
    induction s using Finset.induction_on with
    | empty => exact hom_zero_comp k
    | insert a s ha ih => rw [Finset.sum_insert ha, hom_add_comp, ih, Finset.sum_insert ha]
  have hL' : (piNakayamaIso (K := K) hA (fun w : V => M.obj w) id).toHom.comp (psiMap M) =
      (nakayamaMap (dMap M)).comp
        (piNakayamaIso (K := K) hA (fun a : Arrow V => M.obj a.1) (fun a => a.2.1)).toHom := by
    dsimp only [psiMap, dMap, piDesc]; rw [hnak_sum, hsc]; exact hL
  exact congrArg (fun k => (k.app v β) h) hL'

lemma piInvNakayamaIso_toHom_apply [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {ι : Type} [Fintype ι] (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (u : ι → V) (v : V) (ξ : (piRep fun i => ind (K := K) (W i) (u i)).obj v)
    (x : V) (φ : (injRep K V v).obj x) :
    (((piInvNakayamaIso (K := K) hA W u).toHom.app v ξ).app x φ) =
      fun i => ((indToInvNakayamaCoind (W i) (u i)).app v (ξ i)).app x φ := rfl

lemma invNakayama_psiMap_apply [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (M : Rep K V) (v x w : V) (ξ : (P1 M).obj v) (φ : (injRep K V v).obj x)
    (q : Quiver.Path x w) :
    (((indToInvNakayamaCoind (M.obj w) w).app v ((dMap M).app v ξ w)).app x φ)
      (Finsupp.single q 1) =
    ((psiMap M).app x (fun e => ((indToInvNakayamaCoind (M.obj e.1) e.2.1).app v (ξ e)).app x φ) w)
      (Finsupp.single q 1) := by
  classical
  have hsum_pi : ∀ (s : Finset (Arrow V)) (g : Arrow V → (I0 M).obj x),
      (∑ e ∈ s, g e) w = ∑ e ∈ s, g e w := fun s g => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  dsimp [dMap, psiMap, piDesc]
  have hsum_pi2 : ∀ (s : Finset (Arrow V)) (g : Arrow V → (P0 M).obj v),
      (∑ e ∈ s, g e) w = ∑ e ∈ s, g e w := fun s g => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [sum_hom_app, LinearMap.sum_apply, hsum_pi, hsum_pi2, map_sum]
  have hsapp : ∀ (s : Finset (Arrow V))
      (g : Arrow V → Hom (injRep K V v) (coind (K := K) (V := V) (M.obj w) w)),
      (((∑ e ∈ s, g e).app x) φ) (Finsupp.single q 1) =
        ∑ e ∈ s, (((g e).app x) φ) (Finsupp.single q 1) := fun s g => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  refine (hsapp Finset.univ _).trans (Finset.sum_congr rfl fun ⟨y, z, c⟩ _ => ?_)
  simp only [hom_sub_app, hom_comp_app, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    piProj, LinearMap.proj_apply]
  have hse : ∀ (g₁ g₂ : Hom (injRep K V v) (coind (K := K) (V := V) (M.obj w) w)),
      ((g₁ - g₂).app x φ) (Finsupp.single q 1) =
        (g₁.app x φ) (Finsupp.single q 1) - (g₂.app x φ) (Finsupp.single q 1) := fun g₁ g₂ => by
    rw [hom_sub_apply]; rfl
  have hpi_sub : ∀ (a b : (P0 M).obj v), (a - b) w = a w - b w := fun _ _ => rfl
  rw [hpi_sub, _root_.map_sub ((indToInvNakayamaCoind (M.obj w) w).app v)]
  refine (hse _ _).trans ?_
  congr 1
  · by_cases hy : y = w
    · subst hy
      simp only [piIncl, LinearMap.single_apply, Pi.single_eq_same]
      refine Finsupp.induction_linear (ξ ⟨y, z, c⟩)
        (by rw [map_zero, map_zero]; rfl)
        (fun a b ha hb => by
          rw [_root_.map_add ((indPrecomp c).app v),
            _root_.map_add ((indToInvNakayamaCoind (M.obj y) y).app v),
            _root_.map_add ((indToInvNakayamaCoind (M.obj y) z).app v)]
          exact congrArg₂ (· + ·) ha hb) fun r m => ?_
      rw [indPrecomp_single, indToInvNakayamaCoind_single (K := K) (W := M.obj y)]
      change _ = (((indToInvNakayamaCoind (M.obj y) z).app v (Finsupp.single r m)).app x φ)
        (Finsupp.mapDomain (fun s : Quiver.Path x y => s.cons c) (Finsupp.single q 1))
      rw [Finsupp.mapDomain_single, indToInvNakayamaCoind_single (K := K) (W := M.obj y)]
      have : (q.cons c).comp r = q.comp ((Quiver.Hom.toPath c).comp r) := by
        clear * -; induction r with
        | nil => rfl
        | cons r b ih => simp [Quiver.Path.comp_cons, ih]
      rw [this]
    · simp only [piIncl, LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hy), map_zero]; rfl
  · by_cases hz : z = w
    · subst hz
      simp only [piIncl, LinearMap.single_apply, Pi.single_eq_same]
      refine Finsupp.induction_linear (ξ ⟨y, z, c⟩)
        (by rw [map_zero, map_zero]; exact (map_zero (M.map c)).symm)
        (fun a b ha hb => by
          rw [_root_.map_add ((indMapLinear z (M.map c)).app v),
            _root_.map_add ((indToInvNakayamaCoind (M.obj z) z).app v),
            _root_.map_add ((indToInvNakayamaCoind (M.obj y) z).app v)]
          exact (congrArg₂ (· + ·) ha hb).trans (_root_.map_add (M.map c) _ _).symm) fun r m => ?_
      rw [indMapLinear_single, indToInvNakayamaCoind_single (K := K) (W := M.obj z)]
      refine symm ?_
      change M.map c ((((indToInvNakayamaCoind (M.obj y) z).app v (Finsupp.single r m)).app x φ)
        (Finsupp.single q 1)) = _
      rw [indToInvNakayamaCoind_single (K := K) (W := M.obj y), map_smul]
    · simp only [piIncl, LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hz), map_zero]; rfl

/-! ### Basic properties of `tau`, `tauInv`, `nuInv` -/

section WithFintype

variable [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]


lemma invNakayama_psiMap_comm [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    (M : Rep K V) :
    (piInvNakayamaIso (K := K) hA (fun w : V => M.obj w) id).toHom.comp (dMap M) =
      (invNakayamaMap (psiMap M)).comp
        (piInvNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.1) (fun e => e.2.1)).toHom :=
  hom_ext fun v => LinearMap.ext fun ξ => hom_ext fun x => LinearMap.ext fun φ =>
    funext fun w => coind_elem_ext fun q => by
      have h1 := congrArg (fun f : (I0 M).obj x => (f w) (Finsupp.single q 1))
        (piInvNakayamaIso_toHom_apply (K := K) hA (fun t : V => M.obj t) id v
          ((dMap M).app v ξ) x φ)
      have h2 := congrArg (fun f : (J0 M).obj x => ((psiMap M).app x f w) (Finsupp.single q 1))
        (piInvNakayamaIso_toHom_apply (K := K) hA (fun e : Arrow V => M.obj e.1)
          (fun e => e.2.1) v ξ x φ)
      exact h1.trans ((invNakayama_psiMap_apply hA M v x w ξ φ q).trans h2.symm)
lemma P0_isProjective (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    IsProjective (P0 M) :=
  piRep_isProjective fun w => by have := hM w; exact ind_isProjective hA (M.obj w) w

lemma P1_isProjective (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    IsProjective (P1 M) :=
  piRep_isProjective fun e => by have := hM e.1; exact ind_isProjective hA (M.obj e.1) e.2.1

lemma Q1_isProjective (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    IsProjective (Q1 M) :=
  piRep_isProjective fun e => by have := hM e.2.1; exact ind_isProjective hA (M.obj e.2.1) e.1

lemma I0_isInjective (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    IsInjective (I0 M) :=
  piRep_isInjective fun w => by have := hM w; exact coind_isInjective hA (M.obj w) w

lemma I1_isInjective (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    IsInjective (I1 M) :=
  piRep_isInjective fun e => by have := hM e.2.1; exact coind_isInjective hA (M.obj e.2.1) e.1

lemma J0_isInjective (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    IsInjective (J0 M) :=
  piRep_isInjective fun e => by have := hM e.1; exact coind_isInjective hA (M.obj e.1) e.2.1

lemma tauInv_isFiniteDim (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    (tauInv M).IsFiniteDim :=
  coker_isFiniteDim (phiMap M) (Q1_isProjective hA hM).1

lemma iter_tauInv_isFiniteDim (hA : IsAcyclic V) :
    ∀ (n : ℕ) {M : Rep K V}, M.IsFiniteDim → ((tauInv^[n]) M).IsFiniteDim
  | 0, _, hM => hM
  | n + 1, _, hM => iter_tauInv_isFiniteDim hA n (tauInv_isFiniteDim hA hM)

lemma tau_isFiniteDim (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    (tau M).IsFiniteDim :=
  ker_isFiniteDim (psiMap M) (J0_isInjective hA hM).1

lemma iter_tau_isFiniteDim (hA : IsAcyclic V) :
    ∀ (n : ℕ) {M : Rep K V}, M.IsFiniteDim → ((tau^[n]) M).IsFiniteDim
  | 0, _, hM => hM
  | n + 1, _, hM => iter_tau_isFiniteDim hA n (tau_isFiniteDim hA hM)

lemma isInvARTranslate_tauInv (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    IsInvARTranslate M (tauInv M) :=
  ⟨hM, tauInv_isFiniteDim hA hM, I0 M, I1 M, etaM M, cMap M,
   I0_isInjective hA hM, I1_isInjective hA hM, shortExact_injRes M,
   ⟨cokerIsoOfSquare (piInvNakayamaIso (K := K) hA (fun w => M.obj w) id)
      (piInvNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1))
      (invNakayama_cMap_comm hA M)⟩⟩

lemma isARTranslate_tau (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    IsARTranslate M (tau M) := by
  haveI := fun w => hM w
  exact ⟨hM, tau_isFiniteDim hA hM, P1 M, P0 M, dMap M, epsM M,
    P1_isProjective hA hM, P0_isProjective hA hM, shortExact_projRes hA M,
    ⟨kerIsoOfSquare (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.1) (fun e => e.2.1))
      (piNakayamaIso (K := K) hA (fun w => M.obj w) id) (nakayama_dMap_comm hA M hM)⟩⟩

lemma isARTranslate_iff_iso_tau (hA : IsAcyclic V) {M N : Rep K V} (hM : M.IsFiniteDim) :
    IsARTranslate M N ↔ Nonempty (RepIso N (tau M)) :=
  ⟨fun h => isARTranslate_unique h (isARTranslate_tau hA hM),
   fun ⟨e⟩ => by
     obtain ⟨_, hτ, P₁, P₀, f, g, hP₁, hP₀, hse, ⟨e₀⟩⟩ := isARTranslate_tau hA hM
     exact ⟨hM, (iso_isFiniteDim_iff e).2 hτ, P₁, P₀, f, g, hP₁, hP₀, hse, ⟨isoTrans e e₀⟩⟩⟩

lemma isInvARTranslate_iff_iso_tauInv (hA : IsAcyclic V) {M N : Rep K V} (hM : M.IsFiniteDim) :
    IsInvARTranslate M N ↔ Nonempty (RepIso N (tauInv M)) :=
  ⟨fun h => isInvARTranslate_unique h (isInvARTranslate_tauInv hA hM),
   fun ⟨e⟩ => by
     obtain ⟨_, hτ, I₀, I₁, f, g, hI₀, hI₁, hse, ⟨e₀⟩⟩ := isInvARTranslate_tauInv hA hM
     exact ⟨hM, (iso_isFiniteDim_iff e).2 hτ, I₀, I₁, f, g, hI₀, hI₁, hse, ⟨isoTrans e e₀⟩⟩⟩

noncomputable def tauIso (hA : IsAcyclic V) {M N : Rep K V} (hM : M.IsFiniteDim)
    (e : RepIso M N) : RepIso (tau M) (tau N) := by
  have hN : N.IsFiniteDim := (iso_isFiniteDim_iff e).1 hM
  have hex : Nonempty (RepIso (tau M) (tau N)) := by
    obtain ⟨_, hτ, P₁, P₀, f, g, hP₁, hP₀, hse, ⟨e₀⟩⟩ := isARTranslate_tau hA hM
    have hse' : ShortExact f (e.toHom.comp g) :=
    ⟨hse.1, fun v y => by
       obtain ⟨x, hx⟩ := hse.2.1 v (e.invHom.app v y)
       exact ⟨x, by
         change e.toHom.app v (g.app v x) = y
         rw [hx]; exact LinearMap.congr_fun (congrArg (fun k => k.app v) e.right_inv) y⟩,
     fun v => by
       rw [hse.2.2 v]
       ext x; simp only [LinearMap.mem_ker, hom_comp_app, LinearMap.comp_apply]
       exact ⟨fun h => by rw [h, map_zero],
              fun h => (isoLinearEquiv e v).injective (h.trans (map_zero _).symm)⟩⟩
    exact isARTranslate_unique ⟨hN, hτ, P₁, P₀, f, e.toHom.comp g, hP₁, hP₀, hse', ⟨e₀⟩⟩
      (isARTranslate_tau hA hN)
  exact hex.some

lemma isIterInvARTranslate_tauInv (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    ∀ n : ℕ, IsIterInvARTranslate n M ((tauInv^[n]) M)
  | 0 => ⟨hM, hM, ⟨isoRefl M⟩⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact ⟨(tauInv^[n]) M, isIterInvARTranslate_tauInv hA hM n,
      isInvARTranslate_tauInv hA (iter_tauInv_isFiniteDim hA n hM)⟩

lemma isIterARTranslate_iff (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim) :
    ∀ (n : ℕ) (N : Rep K V), IsIterARTranslate n M N ↔ Nonempty (RepIso N ((tau^[n]) M))
  | 0, N => ⟨fun ⟨_, _, ⟨e⟩⟩ => ⟨isoSymm e⟩,
             fun ⟨e⟩ => ⟨hM, (iso_isFiniteDim_iff e).2 hM, ⟨isoSymm e⟩⟩⟩
  | n + 1, N => by
    rw [Function.iterate_succ_apply']
    refine ⟨fun ⟨L, hL, hLN⟩ => ?_, fun ⟨e⟩ => ?_⟩
    · obtain ⟨eL⟩ := (isIterARTranslate_iff hA hM n L).1 hL
      have hLfd : L.IsFiniteDim := (iso_isFiniteDim_iff eL).2 (iter_tau_isFiniteDim hA n hM)
      obtain ⟨eN⟩ := (isARTranslate_iff_iso_tau hA hLfd).1 hLN
      exact ⟨isoTrans eN (tauIso hA hLfd eL)⟩
    · refine ⟨(tau^[n]) M, (isIterARTranslate_iff hA hM n _).2 ⟨isoRefl _⟩, ?_⟩
      exact (isARTranslate_iff_iso_tau hA (iter_tau_isFiniteDim hA n hM)).2 ⟨e⟩

lemma tau_zero_of_isProjective (hA : IsAcyclic V) {P : Rep K V} (hP : IsProjective P) :
    (tau P).IsZero := by
  have htriv : IsARTranslate P (zeroRep K V) := by
    refine ⟨hP.1, zeroRep_isFiniteDim, zeroRep K V, P, 0, Hom.id P,
      isProjective_of_isZero zeroRep_isZero, hP,
      ⟨fun v x y _ => by dsimp [zeroRep] at x y; exact Subsingleton.elim x y,
       fun _ y => ⟨y, rfl⟩,
       fun v => by
         ext x; simp only [hom_zero_app, hom_id_app, LinearMap.range_zero, Submodule.mem_bot,
           LinearMap.mem_ker, LinearMap.id_apply]⟩,
      isZero_iso zeroRep_isZero fun v => ?_⟩
    dsimp [Hom.ker]
    refine ⟨fun ⟨(x : Module.Dual K _), _⟩ ⟨(y : Module.Dual K _), _⟩ => Subtype.ext ?_⟩
    exact LinearMap.ext fun h => by
      haveI := hom_subsingleton_of_zero_left (N := projRep K V v) zeroRep_isZero
      rw [Subsingleton.elim h 0, map_zero x, map_zero y]
  obtain ⟨e⟩ := isARTranslate_unique htriv (isARTranslate_tau hA hP.1)
  exact (iso_isZero_iff e).1 zeroRep_isZero

lemma tauInv_zero_of_isInjective (hA : IsAcyclic V) {I : Rep K V} (hI : IsInjective I) :
    (tauInv I).IsZero := by
  have htriv : IsInvARTranslate I (zeroRep K V) := by
    refine ⟨hI.1, zeroRep_isFiniteDim, I, zeroRep K V, Hom.id I, 0,
      hI, isInjective_of_isZero zeroRep_isZero,
      ⟨fun _ => Function.injective_id,
       fun v y => ⟨0, by dsimp [zeroRep] at y; exact Subsingleton.elim _ _⟩,
       fun v => by ext x; simp⟩,
      isZero_iso zeroRep_isZero fun v => ?_⟩
    dsimp [Hom.coker]
    haveI : Subsingleton ((invNakayama (zeroRep K V)).obj v) :=
      hom_subsingleton_of_zero_right zeroRep_isZero
    infer_instance
  obtain ⟨e⟩ := isInvARTranslate_unique htriv (isInvARTranslate_tauInv hA hI.1)
  exact (iso_isZero_iff e).1 zeroRep_isZero

lemma tau_zero_of_isZero (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsZero) : (tau M).IsZero :=
  tau_zero_of_isProjective hA (isProjective_of_isZero hM)

lemma tauInv_zero_of_isZero (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsZero) :
    (tauInv M).IsZero :=
  tauInv_zero_of_isInjective hA (isInjective_of_isZero hM)

noncomputable def nuInvEquivInvNakayama (hA : IsAcyclic V) (M : Rep K V) :
    RepIso (nuInv M) (invNakayama M) := by
  have h1 : RepIso (nuInv M) (invNakayamaMap (cMap M)).ker :=
    kerIsoOfSquare (piInvNakayamaIso (K := K) hA (fun w => M.obj w) id)
      (piInvNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1))
      (invNakayama_cMap_comm hA M)
  have hse := shortExact_injRes M
  have h2 : RepIso (invNakayama M) (invNakayamaMap (cMap M)).ker :=
    isoOfBijective
      ⟨fun v => ((invNakayamaMap (etaM M)).app v).codRestrict _ fun (g : Hom (injRep K V v) M) => by
        change (cMap M).comp ((etaM M).comp g) = 0
        rw [← hom_comp_assoc]
        have : (cMap M).comp (etaM M) = 0 := hom_ext fun x => LinearMap.ext fun m =>
          show (cMap M).app x ((etaM M).app x m) = 0 from
            LinearMap.mem_ker.mp (by rw [← hse.2.2 x]; exact ⟨m, rfl⟩)
        rw [this, hom_zero_comp],
       fun a => LinearMap.ext fun g => Subtype.ext (hom_nat_apply (invNakayamaMap (etaM M)) a g)⟩
      (fun v g₁ g₂ hg => hom_ext fun x => LinearMap.ext fun φ =>
        hse.1 x (LinearMap.congr_fun (congrArg (fun k => k.app x) (congrArg Subtype.val hg)) φ))
      (fun v ⟨(h : Hom (injRep K V v) (I0 M)), hh⟩ => by
        have hmem : ∀ x (φ : (injRep K V v).obj x),
            h.app x φ ∈ LinearMap.range ((etaM M).app x) := fun x φ => by
          rw [hse.2.2 x, LinearMap.mem_ker]
          exact LinearMap.congr_fun (congrArg (fun k => k.app x) hh) φ
        let g : Hom (injRep K V v) M :=
          { app := fun x =>
              { toFun := fun φ => (hmem x φ).choose
                map_add' := fun φ₁ φ₂ => hse.1 x <| by
                  rw [(hmem x (φ₁ + φ₂)).choose_spec, map_add, map_add, (hmem x φ₁).choose_spec,
                    (hmem x φ₂).choose_spec]
                map_smul' := fun c φ => hse.1 x <| by
                  rw [RingHom.id_apply, (hmem x (c • φ)).choose_spec, map_smul, map_smul,
                    (hmem x φ).choose_spec] }
            naturality := fun a => LinearMap.ext fun φ => hse.1 _ <| by
              simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
              rw [← hom_nat_apply (etaM M) a, (hmem _ _).choose_spec, (hmem _ _).choose_spec,
                hom_nat_apply h a] }
        exact ⟨g, Subtype.ext (hom_ext fun x => LinearMap.ext fun φ => (hmem x φ).choose_spec)⟩)
  exact isoTrans h1 (isoSymm h2)

lemma nuInv_isZero_iff (hA : IsAcyclic V) (M : Rep K V) :
    (nuInv M).IsZero ↔ ∀ v : V, Subsingleton (Hom (injRep K V v) M) :=
  iso_isZero_iff (nuInvEquivInvNakayama hA M)

lemma phiMap_injective_of_nuInv_zero {M : Rep K V} (h : (nuInv M).IsZero) :
    (phiMap M).Injective := fun v =>
  LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun x hx => by
    haveI : Subsingleton (LinearMap.ker ((phiMap M).app v)) := h v
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker _) 0)

lemma nuInv_zero_of_phiMap_injective {M : Rep K V} (h : (phiMap M).Injective) :
    (nuInv M).IsZero := fun v => by
  dsimp [nuInv, Hom.ker]
  exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (h v (hx.trans hy.symm))⟩

/-! ### Direct sum compatibility and snake lemma for `phiMap` -/

noncomputable def indPiIso {ι : Type} [Fintype ι] (W : ι → Type)
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] (w : V) :
    RepIso (ind (K := K) (V := V) (∀ i, W i) w)
      (piRep fun i => ind (K := K) (V := V) (W i) w) :=
  isoOfEquiv
    (fun x =>
      { toFun := fun ξ i => ξ.mapRange (fun g => g i) rfl
        invFun := fun η => ∑ i : ι, (η i).mapRange
          (fun m => by classical exact Pi.single i m) (by classical simp)
        map_add' := fun a b => funext fun i => Finsupp.mapRange_add (fun _ _ => rfl) a b
        map_smul' := fun c a => funext fun i => Finsupp.ext fun p => rfl
        left_inv := fun ξ => Finsupp.ext fun p => funext fun j => by
          classical simp [Finsupp.finset_sum_apply, Pi.single_apply]
        right_inv := fun η => funext fun j => Finsupp.ext fun p => by
          classical simp [Finsupp.finset_sum_apply, Pi.single_apply] })
    (fun a ξ => funext fun i => by
      let φ : (∀ j, W j) →ₗ[K] W i := LinearMap.proj i
      exact (mapRange_lmapDomain_comm φ (fun p => p.cons a) ξ).symm)

noncomputable def tauInvPiIso {ι : Type} [Fintype ι] (F : ι → Rep K V) :
    RepIso (tauInv (piRep F)) (piRep fun i => tauInv (F i)) := by
  let eP : RepIso (P0 (piRep F)) (piRep fun i => P0 (F i)) :=
    isoOfEquiv
      (fun x =>
        { toFun := fun ξ i w => (ξ w).mapRange (fun g => g i) rfl
          invFun := fun η w => ∑ i : ι, (η i w).mapRange
            (fun m => by classical exact Pi.single i m) (by classical simp)
          map_add' := fun a b => funext fun i => funext fun w => Finsupp.mapRange_add (fun _ _ => rfl) _ _
          map_smul' := fun c a => funext fun i => funext fun w => Finsupp.ext fun _ => rfl
          left_inv := fun ξ => funext fun w => Finsupp.ext fun p => funext fun j => by
            classical simp [Finsupp.finset_sum_apply, Pi.single_apply]
          right_inv := fun η => funext fun j => funext fun w => Finsupp.ext fun p => by
            classical simp [Finsupp.finset_sum_apply, Pi.single_apply] })
      (fun a ξ => funext fun i => funext fun w =>
        (mapRange_lmapDomain_comm (LinearMap.proj (R := K) (φ := fun j => (F j).obj w) i)
          (fun p => p.cons a) (ξ w)).symm)
  let eQ : RepIso (Q1 (piRep F)) (piRep fun i => Q1 (F i)) :=
    isoOfEquiv
      (fun x =>
        { toFun := fun ξ i e => (ξ e).mapRange (fun g => g i) rfl
          invFun := fun η e => ∑ i : ι, (η i e).mapRange
            (fun m => by classical exact Pi.single i m) (by classical simp)
          map_add' := fun a b => funext fun i => funext fun e => Finsupp.mapRange_add (fun _ _ => rfl) _ _
          map_smul' := fun c a => funext fun i => funext fun e => Finsupp.ext fun _ => rfl
          left_inv := fun ξ => funext fun e => Finsupp.ext fun p => funext fun j => by
            classical simp [Finsupp.finset_sum_apply, Pi.single_apply]
          right_inv := fun η => funext fun j => funext fun e => Finsupp.ext fun p => by
            classical simp [Finsupp.finset_sum_apply, Pi.single_apply] })
      (fun a ξ => funext fun i => funext fun e =>
        (mapRange_lmapDomain_comm (LinearMap.proj (R := K) (φ := fun j => (F j).obj e.2.1) i)
          (fun p => p.cons a) (ξ e)).symm)
  have hcomm : eQ.toHom.comp (phiMap (piRep F)) = (piMap fun i => phiMap (F i)).comp eP.toHom := by
    refine hom_ext fun x => LinearMap.ext fun ξ => funext fun i => funext fun e => ?_
    change ((phiMap (piRep F)).app x ξ e).mapRange (fun g => g i) rfl =
      (phiMap (F i)).app x (fun w => (ξ w).mapRange (fun g => g i) rfl) e
    rw [phiMap_app, phiMap_app, Finsupp.mapRange_sub (fun _ _ => rfl)]
    congr 1
    · refine Finsupp.induction_linear (ξ e.2.1)
        (by rw [map_zero, Finsupp.mapRange_zero, Finsupp.mapRange_zero, map_zero])
        (fun a b ha hb => by
          rw [map_add, Finsupp.mapRange_add (fun _ _ => rfl),
            Finsupp.mapRange_add (fun _ _ => rfl), map_add, ha, hb])
        fun p g => by rw [indPrecomp_single, Finsupp.mapRange_single, Finsupp.mapRange_single, indPrecomp_single]
    · refine Finsupp.induction_linear (ξ e.1)
        (by rw [map_zero, Finsupp.mapRange_zero, Finsupp.mapRange_zero, map_zero])
        (fun a b ha hb => by
          rw [map_add, Finsupp.mapRange_add (fun _ _ => rfl),
            Finsupp.mapRange_add (fun _ _ => rfl), map_add, ha, hb])
        fun p g => by rw [indMapLinear_single, Finsupp.mapRange_single, Finsupp.mapRange_single, indMapLinear_single]; rfl
  refine isoTrans (cokerIsoOfSquare eP eQ hcomm) ?_
  exact isoOfBijective
    ⟨fun x => Submodule.liftQ _ (LinearMap.pi fun i =>
        (cokerProj (phiMap (F i))).app x ∘ₗ LinearMap.proj i)
        (by rintro _ ⟨η, rfl⟩; exact funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr ⟨η i, rfl⟩),
     fun a => LinearMap.ext fun q => by
       obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
       exact funext fun i => rfl⟩
    (fun x q₁ q₂ hq => by
      obtain ⟨y₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
      obtain ⟨y₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
      change (fun i => Submodule.Quotient.mk (y₁ i)) = (fun i => Submodule.Quotient.mk (y₂ i)) at hq
      have hi : ∀ i, ∃ z, (phiMap (F i)).app x z = y₁ i - y₂ i := fun i =>
        (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr (congrFun hq i))
      choose z hz using hi
      exact eq_of_sub_eq_zero ((Submodule.Quotient.mk_eq_zero _).mpr ⟨z, funext hz⟩))
    (fun x g => by
      choose y hy using fun i => Submodule.mkQ_surjective _ (g i)
      exact ⟨Submodule.Quotient.mk y, funext hy⟩)

noncomputable def iterTauInvPiIso {ι : Type} [Fintype ι] :
    ∀ (n : ℕ) (F : ι → Rep K V),
      RepIso ((tauInv^[n]) (piRep F)) (piRep fun i => (tauInv^[n]) (F i))
  | 0, F => isoRefl (piRep F)
  | n + 1, F => by
    simp only [Function.iterate_succ_apply']
    exact isoTrans (tauInvIso (iterTauInvPiIso n F)) (tauInvPiIso _)

noncomputable def tauInvDirectSumIso (A B : Rep K V) :
    RepIso (tauInv (directSum A B)) (directSum (tauInv A) (tauInv B)) :=
  isoTrans (tauInvIso (directSumBoolIso A B)) <|
    isoTrans (tauInvPiIso _) <|
      isoSymm (isoTrans (directSumBoolIso (tauInv A) (tauInv B))
        (piIso fun b => by cases b <;> exact isoRefl _))

noncomputable def piNakayamaGenIso {ι : Type} [Fintype ι] (G : ι → Rep K V) :
    RepIso (piRep fun i => nakayama (G i)) (nakayama (piRep G)) := by
  classical
  exact
    isoOfEquiv
      (fun v =>
        { toFun := fun g => ∑ i : ι, (nakayamaMap (piIncl G i)).app v (g i)
          invFun := fun Λ i => (nakayamaMap (piProj G i)).app v Λ
          map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
          map_smul' := fun _ _ => by simp [Finset.smul_sum]
          left_inv := fun g => funext fun i => LinearMap.ext fun h => by
            dsimp only
            have hns : ∀ (s : Finset ι) (ψ : ι → (nakayama (piRep G)).obj v),
                ((nakayamaMap (piProj G i)).app v (∑ j ∈ s, ψ j)) h =
                  ∑ j ∈ s, ((nakayamaMap (piProj G i)).app v (ψ j)) h := fun s ψ => by
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ← ih]; rfl
            refine (hns Finset.univ _).trans ?_
            rw [Finset.sum_eq_single i]
            · change g i ((h.comp (piProj G i)).comp (piIncl G i)) = g i h
              congr 1; exact hom_ext fun _ => LinearMap.ext fun y =>
                congrArg (h.app _) (piIncl_same G i _ y)
            · intro j _ hji
              have h0 : (h.comp (piProj G i)).comp (piIncl G j) = 0 :=
                hom_ext fun _ => LinearMap.ext fun y => by
                  change h.app _ ((piIncl G j).app _ y i) = 0
                  rw [piIncl_ne G hji.symm, map_zero]
              change g j ((h.comp (piProj G i)).comp (piIncl G j)) = 0
              rw [h0]; exact map_zero (g j)
            · intro hi; exact absurd (Finset.mem_univ i) hi
          right_inv := fun Λ => LinearMap.ext fun h => by
            dsimp only
            have hns : ∀ (s : Finset ι) (ψ : ι → (nakayama (piRep G)).obj v),
                (∑ j ∈ s, ψ j) h = ∑ j ∈ s, ψ j h := fun s ψ => by
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
            refine (hns Finset.univ _).trans ?_
            change (∑ i : ι, Λ ((h.comp (piIncl G i)).comp (piProj G i))) = Λ h
            rw [← map_sum]; congr 1
            refine hom_ext fun x => LinearMap.ext fun y => ?_
            rw [sum_hom_app, LinearMap.sum_apply]
            have hy : y = ∑ i : ι, (piIncl G i).app x (y i) :=
              funext fun j => symm <| by
                have hps : ∀ (s : Finset ι) (φ : ι → (piRep G).obj x),
                    (∑ i ∈ s, φ i) j = ∑ i ∈ s, φ i j := fun s φ => by
                  induction s using Finset.induction_on with
                  | empty => rfl
                  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
                rw [hps, Finset.sum_eq_single j]
                · exact piIncl_same G j x (y j)
                · intro i _ hi; exact piIncl_ne G hi.symm x (y i)
                · intro hj; exact absurd (Finset.mem_univ j) hj
            conv_rhs => rw [hy, map_sum]
            exact Finset.sum_congr rfl fun _ _ => rfl })
      (fun a g => by
        refine (_root_.map_sum ((nakayama (piRep G)).map a) _ _).trans ?_
        exact Finset.sum_congr rfl fun i _ => (hom_nat_apply (nakayamaMap (piIncl G i)) a (g i)).symm)

noncomputable def tauPiIso (hA : IsAcyclic V) {ι : Type} [Fintype ι] (F : ι → Rep K V)
    (hF : ∀ i, (F i).IsFiniteDim) :
    RepIso (tau (piRep F)) (piRep fun i => tau (F i)) := by
  have htr : IsARTranslate (piRep F) (piRep fun i => tau (F i)) := by
    refine ⟨piRep_isFiniteDim hF, piRep_isFiniteDim fun i => tau_isFiniteDim hA (hF i),
      piRep fun i => P1 (F i), piRep fun i => P0 (F i),
      piMap fun i => dMap (F i), piMap fun i => epsM (F i),
      piRep_isProjective fun i => P1_isProjective hA (hF i),
      piRep_isProjective fun i => P0_isProjective hA (hF i),
      ⟨fun v x y h => funext fun i => (shortExact_projRes hA (F i)).1 v (congrFun h i),
       fun v y => by
         choose x hx using fun i => (shortExact_projRes hA (F i)).2.1 v (y i)
         exact ⟨x, funext hx⟩,
       fun v => by
         ext x
         refine ⟨by rintro ⟨z, rfl⟩; refine funext fun i =>
                     LinearMap.mem_ker.mp (by rw [← (shortExact_projRes hA (F i)).2.2 v]; exact ⟨z i, rfl⟩),
                 fun hx => by
                   have hi : ∀ i, ∃ z, (dMap (F i)).app v z = x i := fun i => by
                     change x i ∈ LinearMap.range _; rw [(shortExact_projRes hA (F i)).2.2 v]; exact congrFun hx i
                   choose z hz using hi
                   exact ⟨z, funext hz⟩⟩⟩, ?_⟩
    -- Show piRep (tau ∘ F) ≅ ker (nakayamaMap (piMap dMap))
    classical
    let eN := fun G : ι → Rep K V => piNakayamaGenIso G
    have hcomm : (eN fun i => P0 (F i)).toHom.comp (piMap fun i => nakayamaMap (dMap (F i))) =
        (nakayamaMap (piMap fun i => dMap (F i))).comp (eN fun i => P1 (F i)).toHom := by
      refine hom_ext fun v => LinearMap.ext fun g => LinearMap.ext fun h => ?_
      have hns : ∀ {H : ι → Rep K V} (s : Finset ι) (ψ : ι → (nakayama (piRep H)).obj v)
          (k : Hom (piRep H) (projRep K V v)), (∑ j ∈ s, ψ j) k = ∑ j ∈ s, ψ j k := fun s ψ k => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      change (∑ i : ι, (nakayamaMap (piIncl (fun j => P0 (F j)) i)).app v
          ((nakayamaMap (dMap (F i))).app v (g i))) h =
        ((nakayamaMap (piMap fun j => dMap (F j))).app v
          (∑ i : ι, (nakayamaMap (piIncl (fun j => P1 (F j)) i)).app v (g i))) h
      rw [map_sum, hns Finset.univ, hns Finset.univ]
      refine Finset.sum_congr rfl fun i _ => congrArg (fun z => g i z) ?_
      change (h.comp (piIncl (fun j => P0 (F j)) i)).comp (dMap (F i)) =
        (h.comp (piMap fun j => dMap (F j))).comp (piIncl (fun j => P1 (F j)) i)
      refine hom_ext fun x => LinearMap.ext fun y => congrArg (h.app x) (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj; dsimp [piIncl, piMap, piLift, piProj]; rw [Pi.single_eq_same, Pi.single_eq_same]
      · dsimp [piIncl, piMap, piLift, piProj]; rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
    let ek1 : RepIso (piRep fun i => (nakayamaMap (dMap (F i))).ker)
        (piMap fun i => nakayamaMap (dMap (F i))).ker :=
      isoOfEquiv
        (fun v =>
          { toFun := fun g => ⟨fun i => (g i).1, funext fun i => (g i).2⟩
            invFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl })
        (fun _ _ => rfl)
    let ek0 : RepIso (piRep fun i => tau (F i))
        (piRep fun i => (nakayamaMap (dMap (F i))).ker) :=
      piIso fun i =>
        haveI := fun w => hF i w
        kerIsoOfSquare (piNakayamaIso (K := K) hA (fun e : Arrow V => (F i).obj e.1) (fun e => e.2.1))
          (piNakayamaIso (K := K) hA (fun w => (F i).obj w) id) (nakayama_dMap_comm hA (F i) (hF i))
    exact ⟨isoTrans ek0 (isoTrans ek1 (kerIsoOfSquare (eN _) (eN _) hcomm))⟩
  exact (isARTranslate_unique (isARTranslate_tau hA (piRep_isFiniteDim hF)) htr).some

noncomputable def tauDirectSumIso (hA : IsAcyclic V) {A B : Rep K V}
    (hAfd : A.IsFiniteDim) (hBfd : B.IsFiniteDim) :
    RepIso (tau (directSum A B)) (directSum (tau A) (tau B)) :=
  isoTrans (tauIso hA (directSum_isFiniteDim hAfd hBfd) (directSumBoolIso A B)) <|
    isoTrans (tauPiIso hA _ fun b => by cases b <;> assumption) <|
      isoTrans (piIso fun b => by cases b <;> exact isoRefl _) (isoSymm (directSumBoolIso (tau A) (tau B)))

lemma finsupp_shortExact {α W₁ W₂ W₃ : Type} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] [AddCommGroup W₃] [Module K W₃]
    {f : W₁ →ₗ[K] W₂} {g : W₂ →ₗ[K] W₃}
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) :
    Function.Injective (Finsupp.mapRange.linearMap (α := α) f) ∧
    Function.Surjective (Finsupp.mapRange.linearMap (α := α) g) ∧
    LinearMap.range (Finsupp.mapRange.linearMap (α := α) f) =
      LinearMap.ker (Finsupp.mapRange.linearMap (α := α) g) := by
  refine ⟨fun a b h => Finsupp.ext fun p => hf (by simpa using Finsupp.ext_iff.mp h p),
          fun c => ?_, ?_⟩
  · classical
    choose s hs using hg
    refine ⟨c.support.sum fun p => Finsupp.single p (s (c p)), Finsupp.ext fun p => ?_⟩
    simp only [Finsupp.mapRange.linearMap_apply, map_sum, Finsupp.mapRange_single,
      Finsupp.finset_sum_apply, Finsupp.single_apply]
    by_cases hp : p ∈ c.support
    · rw [Finset.sum_eq_single p]
      · simp [hs]
      · intro q _ hq; exact if_neg hq
      · intro h; exact absurd hp h
    · rw [Finset.sum_eq_zero fun q hq => if_neg fun (h : q = p) => hp (h ▸ hq)]
      exact (Finsupp.notMem_support_iff.mp hp).symm
  · classical
    ext b
    refine ⟨?_, fun hb => ?_⟩
    · rintro ⟨a, rfl⟩
      rw [LinearMap.mem_ker]
      refine Finsupp.ext fun p => ?_
      change g (f (a p)) = 0
      exact LinearMap.mem_ker.mp (by rw [← hex]; exact ⟨a p, rfl⟩)
    · rw [LinearMap.mem_ker] at hb
      have hp : ∀ p, ∃ a, f a = b p := fun p => by
        change b p ∈ LinearMap.range f
        rw [hex, LinearMap.mem_ker]
        simpa using Finsupp.ext_iff.mp hb p
      choose a ha using hp
      refine ⟨b.support.sum fun p => Finsupp.single p (a p), Finsupp.ext fun p => ?_⟩
      simp only [Finsupp.mapRange.linearMap_apply, map_sum, Finsupp.mapRange_single,
        Finsupp.finset_sum_apply, Finsupp.single_apply]
      by_cases hpm : p ∈ b.support
      · rw [Finset.sum_eq_single p]
        · simp [ha]
        · intro q _ hq; exact if_neg hq
        · intro h; exact absurd hpm h
      · rw [Finset.sum_eq_zero fun q hq => if_neg fun (h : q = p) => hpm (h ▸ hq)]
        exact (Finsupp.notMem_support_iff.mp hpm).symm

lemma P0_shortExact {L M N : Rep K V} {f : Hom L M} {g : Hom M N} (h : ShortExact f g) :
    ShortExact (P0Map f) (P0Map g) := by
  refine ⟨fun x a b hab => funext fun w => ?_, fun x c => ?_, fun x => ?_⟩
  · have hw : (Finsupp.mapRange.linearMap (α := Quiver.Path w x) (f.app w)) (a w) =
        (Finsupp.mapRange.linearMap (α := Quiver.Path w x) (f.app w)) (b w) := by
      rw [← indMapLinear_eq_mapRange]; exact congrFun hab w
    exact (finsupp_shortExact (α := Quiver.Path w x) (h.1 w) (h.2.1 w) (h.2.2 w)).1 hw
  · choose b hb using fun w =>
      (finsupp_shortExact (α := Quiver.Path w x) (h.1 w) (h.2.1 w) (h.2.2 w)).2.1 (c w)
    refine ⟨b, funext fun w => ?_⟩
    change (indMapLinear w (g.app w)).app x (b w) = c w
    rw [indMapLinear_eq_mapRange]; exact hb w
  · ext b
    refine ⟨?_, fun hb => ?_⟩
    · rintro ⟨a, rfl⟩
      refine funext fun w => ?_
      change (indMapLinear w (g.app w)).app x ((indMapLinear w (f.app w)).app x (a w)) = 0
      rw [indMapLinear_eq_mapRange, indMapLinear_eq_mapRange]
      exact LinearMap.mem_ker.mp (by
        rw [← (finsupp_shortExact (α := Quiver.Path w x) (h.1 w) (h.2.1 w) (h.2.2 w)).2.2]
        exact ⟨a w, rfl⟩)
    · have hw : ∀ w, ∃ a, (indMapLinear w (f.app w)).app x a = b w := fun w => by
        rw [indMapLinear_eq_mapRange]
        change b w ∈ LinearMap.range (Finsupp.mapRange.linearMap (α := Quiver.Path w x) (f.app w))
        rw [(finsupp_shortExact (α := Quiver.Path w x) (h.1 w) (h.2.1 w) (h.2.2 w)).2.2,
          LinearMap.mem_ker, ← indMapLinear_eq_mapRange]
        exact congrFun hb w
      choose a ha using hw
      exact ⟨a, funext ha⟩

lemma Q1_shortExact {L M N : Rep K V} {f : Hom L M} {g : Hom M N} (h : ShortExact f g) :
    ShortExact (Q1Map f) (Q1Map g) := by
  refine ⟨fun x a b hab => funext fun e => ?_, fun x c => ?_, fun x => ?_⟩
  · have he : (Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x) (f.app e.2.1)) (a e) =
        (Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x) (f.app e.2.1)) (b e) := by
      rw [← indMapLinear_eq_mapRange]; exact congrFun hab e
    exact (finsupp_shortExact (α := Quiver.Path e.1 x) (h.1 e.2.1) (h.2.1 e.2.1) (h.2.2 e.2.1)).1 he
  · choose b hb using fun e =>
      (finsupp_shortExact (α := Quiver.Path e.1 x) (h.1 e.2.1) (h.2.1 e.2.1) (h.2.2 e.2.1)).2.1 (c e)
    refine ⟨b, funext fun e => ?_⟩
    change (indMapLinear e.1 (g.app e.2.1)).app x (b e) = c e
    rw [indMapLinear_eq_mapRange]; exact hb e
  · ext b
    refine ⟨?_, fun hb => ?_⟩
    · rintro ⟨a, rfl⟩
      refine funext fun e => ?_
      change (indMapLinear e.1 (g.app e.2.1)).app x ((indMapLinear e.1 (f.app e.2.1)).app x (a e)) = 0
      rw [indMapLinear_eq_mapRange, indMapLinear_eq_mapRange]
      exact LinearMap.mem_ker.mp (by
        rw [← (finsupp_shortExact (α := Quiver.Path e.1 x) (h.1 e.2.1) (h.2.1 e.2.1) (h.2.2 e.2.1)).2.2]
        exact ⟨a e, rfl⟩)
    · have he : ∀ e, ∃ a, (indMapLinear e.1 (f.app e.2.1)).app x a = b e := fun e => by
        rw [indMapLinear_eq_mapRange]
        change b e ∈ LinearMap.range (Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x) (f.app e.2.1))
        rw [(finsupp_shortExact (α := Quiver.Path e.1 x) (h.1 e.2.1) (h.2.1 e.2.1) (h.2.2 e.2.1)).2.2,
          LinearMap.mem_ker, ← indMapLinear_eq_mapRange]
        exact congrFun hb e
      choose a ha using he
      exact ⟨a, funext ha⟩

/-- Snake lemma for `phiMap`: `nuInv` is left-exact and `tauInv` preserves short exactness when
`nuInv N = 0`. -/
lemma nuInv_zero_of_ext {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    (h : ShortExact f g) (hL : (nuInv L).IsZero) (hN : (nuInv N).IsZero) :
    (nuInv M).IsZero := by
  have hP := P0_shortExact h
  refine nuInv_zero_of_phiMap_injective fun x => ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro b hb
  rw [LinearMap.mem_ker] at hb
  have hgb : (phiMap N).app x ((P0Map g).app x b) = 0 := by
    have := LinearMap.congr_fun (congrArg (fun k => k.app x) (phiMap_nat g)) b
    simp only [hom_comp_app, LinearMap.comp_apply] at this
    rw [← this, hb, map_zero]
  have hker : b ∈ LinearMap.ker ((P0Map g).app x) :=
    phiMap_injective_of_nuInv_zero hN x (hgb.trans (map_zero _).symm)
  rw [← hP.2.2 x] at hker
  obtain ⟨a, rfl⟩ := hker
  have hfa : (Q1Map f).app x ((phiMap L).app x a) = 0 := by
    have := LinearMap.congr_fun (congrArg (fun k => k.app x) (phiMap_nat f)) a
    exact (show (Q1Map f).app x ((phiMap L).app x a) = (phiMap M).app x ((P0Map f).app x a) from this).trans hb
  have ha0 : a = 0 := phiMap_injective_of_nuInv_zero hL x
    (((Q1_shortExact h).1 x (hfa.trans (map_zero _).symm)).trans (map_zero _).symm)
  rw [ha0, map_zero]

lemma tauInv_shortExact {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    (h : ShortExact f g) (hN : (nuInv N).IsZero) :
    ShortExact (tauInvMap f) (tauInvMap g) := by
  have hP := P0_shortExact h
  have hQ := Q1_shortExact h
  refine ⟨fun x q₁ q₂ hq => ?_, fun x q => ?_, fun x => ?_⟩
  · obtain ⟨y₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
    obtain ⟨y₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
    refine eq_of_sub_eq_zero ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
    have hfy : (Q1Map f).app x (y₁ - y₂) ∈ LinearMap.range ((phiMap M).app x) :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        rw [map_sub]; exact sub_eq_zero.mpr hq)
    obtain ⟨b, hb⟩ := hfy
    have hgb : (phiMap N).app x ((P0Map g).app x b) = 0 := by
      have t1 := LinearMap.congr_fun (congrArg (fun k => k.app x) (phiMap_nat g)) b
      simp only [hom_comp_app, LinearMap.comp_apply] at t1
      rw [← t1, hb]
      exact LinearMap.mem_ker.mp (by rw [← hQ.2.2 x]; exact ⟨y₁ - y₂, rfl⟩)
    have hbk : b ∈ LinearMap.ker ((P0Map g).app x) :=
      phiMap_injective_of_nuInv_zero hN x (hgb.trans (map_zero _).symm)
    rw [← hP.2.2 x] at hbk
    obtain ⟨a, rfl⟩ := hbk
    refine ⟨a, hQ.1 x ?_⟩
    have t2 : (Q1Map f).app x ((phiMap L).app x a) = (phiMap M).app x ((P0Map f).app x a) :=
      LinearMap.congr_fun (congrArg (fun k => k.app x) (phiMap_nat f)) a
    exact t2.trans hb
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨y, rfl⟩ := hQ.2.1 x z
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  · ext q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨?_, fun hq => ?_⟩
    · rintro ⟨q₀, hq₀⟩
      obtain ⟨y₀, rfl⟩ := Submodule.mkQ_surjective _ q₀
      change Submodule.Quotient.mk ((Q1Map g).app x y) = 0
      have : (Q1Map f).app x y₀ - y ∈ LinearMap.range ((phiMap M).app x) :=
        (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr hq₀)
      obtain ⟨b, hb⟩ := this
      have hgy : (Q1Map g).app x y = -(phiMap N).app x ((P0Map g).app x b) := by
        have hg0 : (Q1Map g).app x ((Q1Map f).app x y₀) = 0 :=
          LinearMap.mem_ker.mp (by rw [← hQ.2.2 x]; exact ⟨y₀, rfl⟩)
        have t1 := LinearMap.congr_fun (congrArg (fun k => k.app x) (phiMap_nat g)) b
        have t2 := congrArg ((Q1Map g).app x) hb
        simp only [map_sub, hg0, zero_sub] at t2
        exact neg_eq_iff_eq_neg.mp (t2.symm.trans t1)
      rw [hgy]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨-(P0Map g).app x b, map_neg _ _⟩
    · have : (Q1Map g).app x y ∈ LinearMap.range ((phiMap N).app x) :=
        (Submodule.Quotient.mk_eq_zero _).mp hq
      obtain ⟨c, hc⟩ := this
      obtain ⟨b, rfl⟩ := hP.2.1 x c
      have hyk : y - (phiMap M).app x b ∈ LinearMap.ker ((Q1Map g).app x) := by
        have t1 := LinearMap.congr_fun (congrArg (fun k => k.app x) (phiMap_nat g)) b
        simp only [hom_comp_app, LinearMap.comp_apply] at t1
        rw [LinearMap.mem_ker, map_sub, t1, hc, sub_self]
      rw [← hQ.2.2 x] at hyk
      obtain ⟨y₀, hy₀⟩ := hyk
      refine ⟨Submodule.Quotient.mk y₀, ?_⟩
      change Submodule.Quotient.mk ((Q1Map f).app x y₀) = Submodule.Quotient.mk y
      rw [hy₀]
      exact eq_of_sub_eq_zero ((Submodule.Quotient.mk_eq_zero _).mpr ⟨-b, by simp⟩)

/-! ### AR duality: `τ(τ⁻ M) ≅ M` when `ν⁻¹ M = 0`, `τ⁻` full & faithful, and `M ≅ P ⊕ τ⁻(τ M)` -/

lemma tau_tauInv_iso (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim)
    (hnu : (nuInv M).IsZero) : Nonempty (RepIso M (tau (tauInv M))) := by
  haveI := fun w => hM w
  have hse : ShortExact (phiMap M) (cokerProj (phiMap M)) :=
    ⟨phiMap_injective_of_nuInv_zero hnu, fun _ => Submodule.mkQ_surjective _, fun _ => (Submodule.ker_mkQ _).symm⟩
  have hker : RepIso M (nakayamaMap (phiMap M)).ker :=
    isoTrans (kerIsoOfShortExact (shortExact_injRes M))
      (kerIsoOfSquare (piNakayamaIso (K := K) hA (fun w => M.obj w) id)
        (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1))
        (nakayama_phiMap_comm hA M hM))
  have htr : IsARTranslate (tauInv M) M :=
    ⟨tauInv_isFiniteDim hA hM, hM, P0 M, Q1 M, phiMap M, cokerProj (phiMap M),
     P0_isProjective hA hM, Q1_isProjective hA hM, hse, ⟨hker⟩⟩
  exact isARTranslate_unique htr (isARTranslate_tau hA (tauInv_isFiniteDim hA hM))

/-- Explicit transport of a morphism between free projectives to coinduced injectives via `ν`. -/
noncomputable def nuTransport (hA : IsAcyclic V)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {W₁ : ι₁ → Type} [∀ i, AddCommGroup (W₁ i)] [∀ i, Module K (W₁ i)] [∀ i, Module.Finite K (W₁ i)]
    {W₂ : ι₂ → Type} [∀ j, AddCommGroup (W₂ j)] [∀ j, Module K (W₂ j)] [∀ j, Module.Finite K (W₂ j)]
    {w₁ : ι₁ → V} {w₂ : ι₂ → V}
    (h : Hom (piRep fun i => ind (K := K) (V := V) (W₁ i) (w₁ i))
             (piRep fun j => ind (K := K) (V := V) (W₂ j) (w₂ j))) :
    Hom (piRep fun i => coind (K := K) (V := V) (W₁ i) (w₁ i))
        (piRep fun j => coind (K := K) (V := V) (W₂ j) (w₂ j)) :=
  (piNakayamaIso (K := K) hA W₂ w₂).invHom.comp ((nakayamaMap h).comp (piNakayamaIso (K := K) hA W₁ w₁).toHom)

lemma tauInvMap_injective (hA : IsAcyclic V) {M N : Rep K V}
    (hM : M.IsFiniteDim) (hN : N.IsFiniteDim) (hnuN : (nuInv N).IsZero) :
    Function.Injective (tauInvMap : Hom M N → Hom (tauInv M) (tauInv N)) := by
  haveI := fun w => hM w
  haveI := fun w => hN w
  suffices ∀ f : Hom M N, tauInvMap f = 0 → f = 0 by
    intro f₁ f₂ h
    have hd : tauInvMap (f₁ - f₂) = 0 := by
      refine hom_ext fun x => LinearMap.ext fun q => ?_
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      have h12 := LinearMap.congr_fun (congrArg (fun k => k.app x) h) (Submodule.Quotient.mk y)
      change Submodule.Quotient.mk ((Q1Map (f₁ - f₂)).app x y) = 0
      have hsub : (Q1Map (f₁ - f₂)).app x y = (Q1Map f₁).app x y - (Q1Map f₂).app x y :=
        funext fun e => by
          change (indMapLinear e.1 ((f₁ - f₂).app e.2.1)).app x (y e) =
            (indMapLinear e.1 (f₁.app e.2.1)).app x (y e) - (indMapLinear e.1 (f₂.app e.2.1)).app x (y e)
          rw [hom_sub_app, indMapLinear_sub_apply]
      rw [hsub, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact h12
    exact sub_eq_zero.mp (this (f₁ - f₂) hd)
  intro f hf
  have hmem : ∀ x (y : (Q1 M).obj x), (Q1Map f).app x y ∈ LinearMap.range ((phiMap N).app x) :=
    fun x y => (Submodule.Quotient.mk_eq_zero _).mp
      (LinearMap.congr_fun (congrArg (fun k => k.app x) hf) (Submodule.Quotient.mk y))
  have hinjN := phiMap_injective_of_nuInv_zero hnuN
  let k : Hom (Q1 M) (P0 N) :=
    { app := fun x =>
        { toFun := fun y => (hmem x y).choose
          map_add' := fun y₁ y₂ => hinjN x <| by
            rw [(hmem x (y₁ + y₂)).choose_spec, map_add, map_add,
              (hmem x y₁).choose_spec, (hmem x y₂).choose_spec]
          map_smul' := fun c y => hinjN x <| by
            rw [RingHom.id_apply, (hmem x (c • y)).choose_spec, map_smul, map_smul,
              (hmem x y).choose_spec] }
      naturality := fun {u v} a => LinearMap.ext fun y => hinjN v <| by
        change (phiMap N).app v ((P0 N).map a (hmem u y).choose) =
          (phiMap N).app v (hmem v ((Q1 M).map a y)).choose
        rw [← hom_nat_apply (phiMap N) a, (hmem u y).choose_spec,
          (hmem v ((Q1 M).map a y)).choose_spec, hom_nat_apply (Q1Map f) a] }
  have hk : (phiMap N).comp k = Q1Map f :=
    hom_ext fun x => LinearMap.ext fun y => (hmem x y).choose_spec
  have hkphi : k.comp (phiMap M) = P0Map f := hom_ext fun x => LinearMap.ext fun ξ =>
    hinjN x <| by
      have t1 := LinearMap.congr_fun (congrArg (fun r => r.app x) hk) ((phiMap M).app x ξ)
      have t2 := LinearMap.congr_fun (congrArg (fun r => r.app x) (phiMap_nat f)) ξ
      exact t1.trans t2
  -- Apply nakayamaMap!
  let ePM := piNakayamaIso (K := K) hA (fun w : V => M.obj w) id
  let eQM := piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)
  let ePN := piNakayamaIso (K := K) hA (fun w : V => N.obj w) id
  have hI0f : ePN.toHom.comp (I0Map f) = (nakayamaMap (P0Map f)).comp ePM.toHom := by
    letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
    classical
    refine hom_ext fun v => LinearMap.ext fun α => LinearMap.ext fun h => ?_
    have hns : ∀ {A : Rep K V} (s : Finset V) (ψ : V → (nakayama A).obj v)
        (k : Hom A (projRep K V v)), (∑ a ∈ s, ψ a) k = ∑ a ∈ s, ψ a k := fun s ψ k => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    change (∑ w : V, (nakayamaMap (piIncl (fun t => ind (N.obj t) t) w)).app v
        ((coindToNakayamaInd hA (N.obj w) w).app v ((f.app w).comp (α w)))) h =
      ((nakayamaMap (P0Map f)).app v
        (∑ w : V, (nakayamaMap (piIncl (fun t => ind (M.obj t) t) w)).app v
          ((coindToNakayamaInd hA (M.obj w) w).app v (α w)))) h
    rw [map_sum]
    refine (hns Finset.univ _ h).trans ((Finset.sum_congr rfl fun w _ => ?_).trans
      (hns Finset.univ _ h).symm)
    refine Finset.sum_congr rfl fun p _ => congrArg (fun ξ : (projRep K V v).obj w => ξ p) <|
      congrArg (h.app w) (funext fun w' => ?_)
    by_cases hw' : w' = w
    · subst hw'
      have hs1 := piIncl_same (fun t => ind (K := K) (N.obj t) t) w' w'
        (Finsupp.single (.nil : Quiver.Path w' w') (f.app w' (α w' (Finsupp.single p 1))))
      have hs2 := piIncl_same (fun t => ind (K := K) (M.obj t) t) w' w'
        (Finsupp.single (.nil : Quiver.Path w' w') (α w' (Finsupp.single p 1)))
      exact hs1.trans ((indMapLinear_single w' (f.app w') .nil
        (α w' (Finsupp.single p 1))).symm.trans
        (congrArg ((indMapLinear w' (f.app w')).app w') hs2.symm))
    · have hs1 := piIncl_ne (fun t => ind (K := K) (N.obj t) t) hw' w
        (Finsupp.single (.nil : Quiver.Path w w) (f.app w (α w (Finsupp.single p 1))))
      have hs2 := piIncl_ne (fun t => ind (K := K) (M.obj t) t) hw' w
        (Finsupp.single (.nil : Quiver.Path w w) (α w (Finsupp.single p 1)))
      exact hs1.trans ((((indMapLinear w' (f.app w')).app w).map_zero).symm.trans
        (congrArg ((indMapLinear w' (f.app w')).app w) hs2.symm))
  let k' : Hom (I1 M) (I0 N) := ePN.invHom.comp ((nakayamaMap k).comp eQM.toHom)
  have hk'c : k'.comp (cMap M) = I0Map f := by
    calc k'.comp (cMap M)
        = ePN.invHom.comp ((nakayamaMap k).comp (eQM.toHom.comp (cMap M))) := by
          simp only [k', hom_comp_assoc]
      _ = ePN.invHom.comp ((nakayamaMap (k.comp (phiMap M))).comp ePM.toHom) := by
          rw [nakayama_phiMap_comm hA M hM, nakayamaMap_comp, hom_comp_assoc]
      _ = ePN.invHom.comp (ePN.toHom.comp (I0Map f)) := by rw [hkphi, hI0f]
      _ = I0Map f := by rw [← hom_comp_assoc, ePN.left_inv, hom_id_comp]
  have hce : (cMap M).comp (etaM M) = 0 := hom_ext fun x => LinearMap.ext fun m =>
    show (cMap M).app x ((etaM M).app x m) = 0 from
      LinearMap.mem_ker.mp (by rw [← (shortExact_injRes M).2.2 x]; exact ⟨m, rfl⟩)
  have hzero : (etaM N).comp f = 0 := by
    rw [← etaM_nat f, ← hk'c, hom_comp_assoc, hce, hom_comp_zero]
  exact hom_ext fun x => LinearMap.ext fun m => (shortExact_injRes N).1 x <|
    (LinearMap.congr_fun (congrArg (fun r => r.app x) hzero) m).trans (map_zero _).symm

lemma invNakayama_nakayama_recover [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {W₁ : ι₁ → Type} [∀ i, AddCommGroup (W₁ i)] [∀ i, Module K (W₁ i)] [∀ i, Module.Finite K (W₁ i)]
    {W₂ : ι₂ → Type} [∀ j, AddCommGroup (W₂ j)] [∀ j, Module K (W₂ j)] [∀ j, Module.Finite K (W₂ j)]
    {w₁ : ι₁ → V} {w₂ : ι₂ → V}
    (r : Hom (piRep fun i => ind (W₁ i) (w₁ i)) (piRep fun j => ind (W₂ j) (w₂ j))) :
    (piInvNakayamaIso (K := K) hA W₂ w₂).invHom.comp
      ((invNakayamaMap ((piNakayamaIso (K := K) hA W₂ w₂).invHom.comp
        ((nakayamaMap r).comp (piNakayamaIso (K := K) hA W₁ w₁).toHom))).comp
        (piInvNakayamaIso (K := K) hA W₁ w₁).toHom) = r := by
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  classical
  refine hom_ext fun v => LinearMap.ext fun ξ => funext fun j => ?_
  have hxi : ξ = ∑ i : ι₁, (piIncl (fun k => ind (W₁ k) (w₁ k)) i).app v (ξ i) := by
    ext i'; simp [piIncl, Finset.sum_apply, Pi.single_apply]
  rw [hxi, map_sum, map_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finsupp.induction_linear (ξ i)
    (by rw [map_zero, map_zero, map_zero])
    (fun a b ha hb => by simp only [map_add, Pi.add_apply, ha, hb]) fun p₀ m₀ => ?_
  refine Finsupp.ext fun q₀ => eval_injective_of_dual K fun lam => ?_
  set R := (piNakayamaIso (K := K) hA W₂ w₂).invHom.comp
    ((nakayamaMap r).comp (piNakayamaIso (K := K) hA W₁ w₁).toHom)
  have hR : ∀ (x : V) (F : (coind (W₁ i) (w₁ i)).obj x)
      (h : Hom (ind (W₂ j) (w₂ j)) (projRep K V x)),
      (coindToNakayamaInd hA (W₂ j) (w₂ j)).app x
        (R.app x ((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app x F) j) h =
      (coindToNakayamaInd hA (W₁ i) (w₁ i)).app x F
        (((h.comp (piProj (fun k => ind (W₂ k) (w₂ k)) j)).comp r).comp
          (piIncl (fun k => ind (W₁ k) (w₁ k)) i)) := by
    intro x F h
    have h1 : (R.app x ((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app x F)) j =
        (nakayamaIndIso hA (W₂ j) (w₂ j)).invHom.app x
          ((nakayamaMap (piProj (fun k => ind (W₂ k) (w₂ k)) j)).app x
            ((nakayamaMap r).app x
              ((piNakayamaIso (K := K) hA W₁ w₁).toHom.app x
                ((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app x F)))) := rfl
    -- Note: (piNakayamaIso W₂).invHom extracts component j via nakayamaMap (piIncl j), then nakayamaIndIso.invHom!
    have h2 := LinearMap.congr_fun
      (LinearMap.congr_fun (congrArg (fun t => t.app x)
        (nakayamaIndIso hA (W₂ j) (w₂ j)).right_inv)
        ((nakayamaMap (piProj (fun k => ind (W₂ k) (w₂ k)) j)).app x
          ((nakayamaMap r).app x
            ((piNakayamaIso (K := K) hA W₁ w₁).toHom.app x
              ((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app x F))))) h
    change _ = _ at h2
    rw [h1]
    refine h2.trans ?_
    have hns : ∀ (s : Finset ι₁)
        (ψ : ι₁ → (nakayama (piRep fun k => ind (W₁ k) (w₁ k))).obj x),
        (∑ i' ∈ s, ψ i') ((h.comp (piProj (fun k => ind (W₂ k) (w₂ k)) j)).comp r) =
          ∑ i' ∈ s, ψ i' ((h.comp (piProj (fun k => ind (W₂ k) (w₂ k)) j)).comp r) := fun s ψ => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    change (∑ i' : ι₁, (nakayamaMap (piIncl (fun k => ind (W₁ k) (w₁ k)) i')).app x
        ((coindToNakayamaInd hA (W₁ i') (w₁ i')).app x
          (((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app x F) i')))
        ((h.comp (piProj (fun k => ind (W₂ k) (w₂ k)) j)).comp r) = _
    refine (hns Finset.univ _).trans ?_
    rw [Finset.sum_eq_single i]
    · change ((coindToNakayamaInd hA (W₁ i) (w₁ i)).app x
        (((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app x F) i)) _ = _
      rw [piIncl_same]; rfl
    · intro i' _ hi'
      change ((coindToNakayamaInd hA (W₁ i') (w₁ i')).app x
        (((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app x F) i')) _ = 0
      rw [piIncl_ne _ hi', ((coindToNakayamaInd hA (W₁ i') (w₁ i')).app x).map_zero]; rfl
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Evaluate LHS at q₀ using invNakayamaCoindIso.invHom formula!
  set F₀ : (coind (W₁ i) (w₁ i)).obj (w₂ j) :=
    ((indToInvNakayamaCoind (W₁ i) (w₁ i)).app v (Finsupp.single p₀ m₀)).app (w₂ j)
      (Finsupp.lapply (R := K) q₀)
  have hLHS : (((piInvNakayamaIso (K := K) hA W₂ w₂).invHom.app v
      ((invNakayamaMap R).app v
        ((piInvNakayamaIso (K := K) hA W₁ w₁).toHom.app v
          ((piIncl (fun k => ind (W₁ k) (w₁ k)) i).app v (Finsupp.single p₀ m₀))))) j) q₀ =
      (R.app (w₂ j) ((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app (w₂ j) F₀) j)
        (Finsupp.single .nil 1) := by
    set ψ : Hom (injRep K V v) (coind (W₂ j) (w₂ j)) :=
      (piProj (fun k => coind (W₂ k) (w₂ k)) j).comp
        (R.comp ((piInvNakayamaIso (K := K) hA W₁ w₁).toHom.app v
          ((piIncl (fun k => ind (W₁ k) (w₁ k)) i).app v (Finsupp.single p₀ m₀))))
    set ξ₂ := (invNakayamaCoindIso hA (W₂ j) (w₂ j)).invHom.app v ψ
    have happ : (indToInvNakayamaCoind (W₂ j) (w₂ j)).app v ξ₂ = ψ :=
      LinearMap.congr_fun (congrArg (fun t => t.app v)
        (invNakayamaCoindIso hA (W₂ j) (w₂ j)).right_inv) ψ
    have hev : (((indToInvNakayamaCoind (W₂ j) (w₂ j)).app v ξ₂).app (w₂ j)
        (Finsupp.lapply (R := K) q₀)) (Finsupp.single .nil 1) = ξ₂ q₀ :=
      Finsupp.induction_linear ξ₂ (by rw [map_zero]; rfl)
        (fun a b ha hb => by rw [map_add, Finsupp.coe_add, Pi.add_apply, ← ha, ← hb]; rfl)
        fun q m => by
          refine (indToInvNakayamaCoind_single (K := K) (W := W₂ j) (w₂ j) q m
            (Finsupp.lapply (R := K) q₀ : (injRep K V v).obj (w₂ j)) .nil).trans ?_
          have : (.nil : Quiver.Path (w₂ j) (w₂ j)).comp q = q := by
            clear * -; induction q with | nil => rfl | cons q c ih => simp [Quiver.Path.comp_cons, ih]
          rw [this]; change (Finsupp.single q (1 : K) q₀) • m = _; simp [Finsupp.single_apply]
    change ξ₂ q₀ = _
    rw [← hev, happ]
    change (R.app (w₂ j) (fun i' => ((indToInvNakayamaCoind (W₁ i') (w₁ i')).app v
        (((piIncl (fun k => ind (W₁ k) (w₁ k)) i).app v (Finsupp.single p₀ m₀)) i')).app (w₂ j)
        (Finsupp.lapply (R := K) q₀)) j) (Finsupp.single .nil 1) = _
    refine congrArg (fun α : (piRep fun k => coind (W₂ k) (w₂ k)).obj (w₂ j) =>
      α j (Finsupp.single .nil 1)) (congrArg (R.app (w₂ j)) (funext fun i' => ?_))
    by_cases hi' : i' = i
    · subst hi'
      rw [piIncl_same, piIncl_same]
    · rw [piIncl_ne _ hi', piIncl_ne _ hi', map_zero]; rfl
  refine (congrArg lam hLHS).trans ?_
  let hlam : Hom (ind (W₂ j) (w₂ j)) (projRep K V (w₂ j)) :=
    indLift ((Finsupp.lsingle (.nil : Quiver.Path (w₂ j) (w₂ j))).comp lam)
  have hev2 : (coindToNakayamaInd hA (W₂ j) (w₂ j)).app (w₂ j)
      (R.app (w₂ j) ((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app (w₂ j) F₀) j) hlam =
      lam ((R.app (w₂ j) ((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app (w₂ j) F₀) j)
        (Finsupp.single .nil 1)) := by
    rw [coindToNakayamaInd_apply, Finset.sum_eq_single (.nil : Quiver.Path (w₂ j) (w₂ j))]
    · have hs := indLift_single (M := projRep K V (w₂ j))
        ((Finsupp.lsingle (.nil : Quiver.Path (w₂ j) (w₂ j)) :
          K →ₗ[K] (projRep K V (w₂ j)).obj (w₂ j)).comp lam) .nil
        ((R.app (w₂ j) ((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app (w₂ j) F₀) j)
          (Finsupp.single .nil 1))
      change (hlam.app (w₂ j) _) .nil = _
      rw [hs, pathMap_nil]; exact Finsupp.single_eq_same
    · intro p _ hp
      have hs := indLift_single (M := projRep K V (w₂ j))
        ((Finsupp.lsingle (.nil : Quiver.Path (w₂ j) (w₂ j)) :
          K →ₗ[K] (projRep K V (w₂ j)).obj (w₂ j)).comp lam) .nil
        ((R.app (w₂ j) ((piIncl (fun k => coind (W₁ k) (w₁ k)) i).app (w₂ j) F₀) j)
          (Finsupp.single p 1))
      change (hlam.app (w₂ j) _) p = 0
      rw [hs, pathMap_nil]; exact Finsupp.single_eq_of_ne hp
    · intro hp; exact absurd (Finset.mem_univ _) hp
  rw [← hev2, hR, coindToNakayamaInd_apply]
  have hF₀ : ∀ p : Quiver.Path (w₂ j) (w₁ i),
      F₀ (Finsupp.single p 1) = (if p.comp p₀ = q₀ then (1 : K) else 0) • m₀ := fun p => by
    refine (indToInvNakayamaCoind_single (K := K) (W := W₁ i) (w₁ i) p₀ m₀
      (Finsupp.lapply (R := K) q₀ : (injRep K V v).obj (w₂ j)) p).trans ?_
    change (Finsupp.single (p.comp p₀) (1 : K) q₀) • m₀ = _
    rw [Finsupp.single_apply]
  simp_rw [hF₀]
  set g := ((hlam.comp (piProj (fun k => ind (W₂ k) (w₂ k)) j)).comp r).comp
    (piIncl (fun k => ind (W₁ k) (w₁ k)) i)
  have hsum : (∑ p : Quiver.Path (w₂ j) (w₁ i),
      (g.app (w₁ i) (Finsupp.single .nil ((if p.comp p₀ = q₀ then (1 : K) else 0) • m₀))) p) =
      (g.app v (Finsupp.single p₀ m₀)) q₀ := by
    have hnat := hom_nat_path g p₀ (Finsupp.single .nil m₀)
    rw [ind_pathMap] at hnat
    have hnil : (.nil : Quiver.Path (w₁ i) (w₁ i)).comp p₀ = p₀ := by
      clear * -; induction p₀ with | nil => rfl | cons p c ih => simp [Quiver.Path.comp_cons, ih]
    rw [hnil] at hnat
    rw [← hnat]
    let pm := pathMap (projRep K V (w₂ j)) p₀
    have hpm : ∀ ξ : Quiver.Path (w₂ j) (w₁ i) →₀ K,
        (pm ξ) q₀ =
          ∑ p : Quiver.Path (w₂ j) (w₁ i), if p.comp p₀ = q₀ then ξ p else 0 := fun ξ =>
      Finsupp.induction_linear ξ
        ((congrArg (fun ζ : Quiver.Path (w₂ j) v →₀ K => ζ q₀) pm.map_zero).trans
          (Finset.sum_eq_zero fun _ _ => by split_ifs <;> rfl).symm)
        (fun a b ha hb =>
          (congrArg (fun ζ : Quiver.Path (w₂ j) v →₀ K => ζ q₀) (pm.map_add a b)).trans
            ((congrArg₂ (· + ·) ha hb).trans
              ((Finset.sum_add_distrib.symm).trans
                (Finset.sum_congr rfl fun p _ => by split_ifs <;> simp))))
        fun p c => by
          have hip : pm (Finsupp.single p c) = Finsupp.single (p.comp p₀) c :=
            ind_pathMap (K := K) (W := K) (w₂ j) p₀ p c
          refine (congrArg (fun ζ : Quiver.Path (w₂ j) v →₀ K => ζ q₀) hip).trans (symm ?_)
          rw [Finset.sum_eq_single p]
          · rw [Finsupp.single_eq_same, Finsupp.single_apply]
          · intro p' _ hp'; rw [Finsupp.single_eq_of_ne' hp'.symm, ite_self]
          · intro hp; exact absurd (Finset.mem_univ p) hp
    refine symm ((hpm (g.app (w₁ i) (Finsupp.single .nil m₀))).trans
      (Finset.sum_congr rfl fun p _ => ?_))
    by_cases hc : p.comp p₀ = q₀
    · rw [if_pos hc, if_pos hc, one_smul]; rfl
    · rw [if_neg hc, if_neg hc, zero_smul, Finsupp.single_zero, (g.app (w₁ i)).map_zero]; rfl
  rw [hsum]
  let η : Quiver.Path (w₂ j) v →₀ W₂ j :=
    (r.app v ((piIncl (fun k => ind (W₁ k) (w₁ k)) i).app v (Finsupp.single p₀ m₀))) j
  change (hlam.app v η) q₀ = lam (η q₀)
  refine Finsupp.induction_linear η
    ((congrArg (fun ζ : Quiver.Path (w₂ j) v →₀ K => ζ q₀) (hlam.app v).map_zero).trans
      lam.map_zero.symm)
    (fun a b ha hb =>
      (congrArg (fun ζ : Quiver.Path (w₂ j) v →₀ K => ζ q₀) ((hlam.app v).map_add a b)).trans
        ((congrArg₂ (· + ·) ha hb).trans (lam.map_add (a q₀) (b q₀)).symm))
    fun q m => by
      have hs := indLift_single (M := projRep K V (w₂ j))
        ((Finsupp.lsingle (.nil : Quiver.Path (w₂ j) (w₂ j)) :
          K →ₗ[K] (projRep K V (w₂ j)).obj (w₂ j)).comp lam) q m
      have hip : pathMap (projRep K V (w₂ j)) q
          (Finsupp.single (.nil : Quiver.Path (w₂ j) (w₂ j)) (lam m)) =
          Finsupp.single ((.nil : Quiver.Path (w₂ j) (w₂ j)).comp q) (lam m) :=
        ind_pathMap (K := K) (W := K) (w₂ j) q .nil (lam m)
      have hnil : (.nil : Quiver.Path (w₂ j) (w₂ j)).comp q = q := by
        clear * -; induction q with | nil => rfl | cons q c ih => simp [Quiver.Path.comp_cons, ih]
      have hhip : pathMap (projRep K V (w₂ j)) q
          (Finsupp.single (.nil : Quiver.Path (w₂ j) (w₂ j)) (lam m)) =
          Finsupp.single q (lam m) :=
        hip.trans (congrArg (fun p => Finsupp.single p (lam m)) hnil)
      refine (congrArg (fun ζ : Quiver.Path (w₂ j) v →₀ K => ζ q₀)
        (hs.trans hhip)).trans ?_
      change (Finsupp.single q (lam m)) q₀ = lam ((Finsupp.single q m) q₀)
      by_cases hq : q = q₀
      · subst hq; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' hq, Finsupp.single_eq_of_ne' hq, lam.map_zero]

lemma factorThroughMono {A B C : Rep K V} (i : Hom A B) (hi : i.Injective) (h : Hom C B)
    (hmem : ∀ x (c : C.obj x), h.app x c ∈ LinearMap.range (i.app x)) :
    ∃ k : Hom C A, i.comp k = h :=
  ⟨{ app := fun x =>
       { toFun := fun c => (hmem x c).choose
         map_add' := fun a b => hi x <| by
           rw [(hmem x (a + b)).choose_spec, map_add, map_add,
             (hmem x a).choose_spec, (hmem x b).choose_spec]
         map_smul' := fun r a => hi x <| by
           rw [RingHom.id_apply, (hmem x (r • a)).choose_spec, map_smul, map_smul,
             (hmem x a).choose_spec] }
     naturality := fun a => LinearMap.ext fun c => hi _ <| by
       change i.app _ (A.map a (hmem _ c).choose) = i.app _ (hmem _ (C.map a c)).choose
       rw [← hom_nat_apply i a, (hmem _ c).choose_spec, (hmem _ (C.map a c)).choose_spec]
       exact hom_nat_apply h a c },
   hom_ext fun x => LinearMap.ext fun c => (hmem x c).choose_spec⟩

lemma factorThroughShortExact {A B C D : Rep K V} {f : Hom A B} {g : Hom B C}
    (hse : ShortExact f g) (h : Hom B D) (hkill : h.comp f = 0) :
    ∃ s : Hom C D, s.comp g = h := by
  have heq : ∀ x (b₁ b₂ : B.obj x), g.app x b₁ = g.app x b₂ → h.app x b₁ = h.app x b₂ := by
    intro x b₁ b₂ hb
    have hk : b₁ - b₂ ∈ LinearMap.ker (g.app x) := by rw [LinearMap.mem_ker, map_sub, hb, sub_self]
    rw [← hse.2.2 x] at hk
    obtain ⟨a, ha⟩ := hk
    have h0 : h.app x (f.app x a) = 0 := congrArg (fun r => r.app x a) hkill
    rw [ha, map_sub] at h0
    exact sub_eq_zero.mp h0
  refine ⟨{ app := fun x =>
              { toFun := fun z => h.app x (Classical.choose (hse.2.1 x z))
                map_add' := fun z₁ z₂ => (heq x _ _ (by
                  rw [Classical.choose_spec (hse.2.1 x (z₁ + z₂)), map_add,
                    Classical.choose_spec (hse.2.1 x z₁),
                    Classical.choose_spec (hse.2.1 x z₂)])).trans (map_add (h.app x) _ _)
                map_smul' := fun r z => (heq x _ _ (by
                  rw [Classical.choose_spec (hse.2.1 x (r • z)), map_smul,
                    Classical.choose_spec (hse.2.1 x z)])).trans (map_smul (h.app x) r _) }
            naturality := fun a => LinearMap.ext fun z => by
              exact (hom_nat_apply h a (Classical.choose (hse.2.1 _ z))).trans
                (heq _ _ _ ((hom_nat_apply g a (Classical.choose (hse.2.1 _ z))).symm.trans
                  ((congrArg (C.map a) (Classical.choose_spec (hse.2.1 _ z))).trans
                    (Classical.choose_spec (hse.2.1 _ (C.map a z))).symm))) },
    hom_ext fun x => LinearMap.ext fun b =>
      heq x _ _ (Classical.choose_spec (hse.2.1 x (g.app x b)))⟩

lemma nakayama_Q1Map [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {M N : Rep K V} (hM : M.IsFiniteDim) (hN : N.IsFiniteDim) (f : Hom M N) :
    letI := fun w => hM w
    letI := fun w => hN w
    (piNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1)).invHom.comp
      ((nakayamaMap (Q1Map f)).comp
        (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)).toHom) =
      I1Map f := by
  haveI := fun w => hM w
  haveI := fun w => hN w
  letI : ∀ a b : V, Fintype (Quiver.Path a b) := pathFintype hA
  let eQM := piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)
  let eQN := piNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1)
  suffices h : (nakayamaMap (Q1Map f)).comp eQM.toHom = eQN.toHom.comp (I1Map f) by
    calc eQN.invHom.comp ((nakayamaMap (Q1Map f)).comp eQM.toHom)
        = eQN.invHom.comp (eQN.toHom.comp (I1Map f)) := congrArg (eQN.invHom.comp) h
      _ = (eQN.invHom.comp eQN.toHom).comp (I1Map f) := (hom_comp_assoc _ _ _).symm
      _ = I1Map f := by rw [eQN.left_inv, hom_id_comp]
  refine hom_ext fun v => LinearMap.ext fun γ => LinearMap.ext fun h => ?_
  classical
  have hns : ∀ {A : Rep K V} (s : Finset (Arrow V)) (ψ : Arrow V → (nakayama A).obj v)
      (k : Hom A (projRep K V v)), (∑ a ∈ s, ψ a) k = ∑ a ∈ s, ψ a k := fun s ψ k => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  change ((nakayamaMap (Q1Map f)).app v
      (∑ e : Arrow V, (nakayamaMap (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e)).app v
        ((coindToNakayamaInd hA (M.obj e.2.1) e.1).app v (γ e)))) h =
    (∑ e : Arrow V, (nakayamaMap (piIncl (fun a : Arrow V => ind (N.obj a.2.1) a.1) e)).app v
      ((coindToNakayamaInd hA (N.obj e.2.1) e.1).app v ((f.app e.2.1).comp (γ e)))) h
  rw [_root_.map_sum ((nakayamaMap (Q1Map f)).app v)]
  refine (hns Finset.univ _ h).trans ((Finset.sum_congr rfl fun e _ => ?_).trans
    (hns Finset.univ _ h).symm)
  change (∑ p : Quiver.Path v e.1,
      (((h.comp (Q1Map f)).comp (piIncl (fun a : Arrow V => ind (M.obj a.2.1) a.1) e)).app e.1
        (Finsupp.single .nil (γ e (Finsupp.single p 1)))) p) =
    ∑ p : Quiver.Path v e.1,
      ((h.comp (piIncl (fun a : Arrow V => ind (N.obj a.2.1) a.1) e)).app e.1
        (Finsupp.single .nil (f.app e.2.1 (γ e (Finsupp.single p 1))))) p
  refine Finset.sum_congr rfl fun p _ => congrArg (fun ξ : (projRep K V v).obj e.1 => ξ p) <|
    congrArg (h.app e.1) (funext fun e' => ?_)
  by_cases he' : e' = e
  · subst he'
    have hs1 := piIncl_same (fun a : Arrow V => ind (K := K) (M.obj a.2.1) a.1) e' e'.1
      (Finsupp.single (.nil : Quiver.Path e'.1 e'.1) (γ e' (Finsupp.single p 1)))
    have hs2 := piIncl_same (fun a : Arrow V => ind (K := K) (N.obj a.2.1) a.1) e' e'.1
      (Finsupp.single (.nil : Quiver.Path e'.1 e'.1) (f.app e'.2.1 (γ e' (Finsupp.single p 1))))
    exact (congrArg ((indMapLinear e'.1 (f.app e'.2.1)).app e'.1) hs1).trans
      ((indMapLinear_single e'.1 (f.app e'.2.1) .nil (γ e' (Finsupp.single p 1))).trans hs2.symm)
  · have hs1 := piIncl_ne (fun a : Arrow V => ind (K := K) (M.obj a.2.1) a.1) he' e.1
      (Finsupp.single (.nil : Quiver.Path e.1 e.1) (γ e (Finsupp.single p 1)))
    have hs2 := piIncl_ne (fun a : Arrow V => ind (K := K) (N.obj a.2.1) a.1) he' e.1
      (Finsupp.single (.nil : Quiver.Path e.1 e.1) (f.app e.2.1 (γ e (Finsupp.single p 1))))
    exact (congrArg ((indMapLinear e'.1 (f.app e'.2.1)).app e.1) hs1).trans
      ((((indMapLinear e'.1 (f.app e'.2.1)).app e.1).map_zero).trans hs2.symm)

lemma cMap_nakayama_comm_aux [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {M N : Rep K V} (hM : M.IsFiniteDim) (hN : N.IsFiniteDim)
    (α : Hom (Q1 M) (Q1 N)) (β : Hom (P0 M) (P0 N))
    (hβ : (phiMap N).comp β = α.comp (phiMap M)) :
    letI := fun w => hM w
    letI := fun w => hN w
    ∃ β' : Hom (I0 M) (I0 N), (cMap N).comp β' =
      ((piNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1)).invHom.comp
        ((nakayamaMap α).comp
          (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)).toHom)).comp
        (cMap M) := by
  haveI := fun w => hM w
  haveI := fun w => hN w
  let ePM := piNakayamaIso (K := K) hA (fun w : V => M.obj w) id
  let eQM := piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)
  let ePN := piNakayamaIso (K := K) hA (fun w : V => N.obj w) id
  let eQN := piNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1)
  let β' : Hom (I0 M) (I0 N) := ePN.invHom.comp ((nakayamaMap β).comp ePM.toHom)
  let α' : Hom (I1 M) (I1 N) := eQN.invHom.comp ((nakayamaMap α).comp eQM.toHom)
  refine ⟨β', ?_⟩
  have h1 : eQN.toHom.comp ((cMap N).comp β') = eQN.toHom.comp (α'.comp (cMap M)) := by
    calc eQN.toHom.comp ((cMap N).comp β')
        = (eQN.toHom.comp (cMap N)).comp β' := (hom_comp_assoc eQN.toHom (cMap N) β').symm
      _ = ((nakayamaMap (phiMap N)).comp ePN.toHom).comp β' := by
          rw [nakayama_phiMap_comm hA N hN]
      _ = (nakayamaMap ((phiMap N).comp β)).comp ePM.toHom := by
          simp only [β', nakayamaMap_comp, hom_comp_assoc]
          rw [← hom_comp_assoc ePN.toHom, ePN.right_inv, hom_id_comp]
      _ = (nakayamaMap (α.comp (phiMap M))).comp ePM.toHom := by rw [hβ]
      _ = (nakayamaMap α).comp (eQM.toHom.comp (cMap M)) := by
          rw [nakayamaMap_comp, hom_comp_assoc, nakayama_phiMap_comm hA M hM]
      _ = eQN.toHom.comp (α'.comp (cMap M)) := by
          simp only [α', ← hom_comp_assoc, eQN.right_inv, hom_id_comp]
  calc (cMap N).comp β'
      = (eQN.invHom.comp eQN.toHom).comp ((cMap N).comp β') := by rw [eQN.left_inv, hom_id_comp]
    _ = eQN.invHom.comp (eQN.toHom.comp ((cMap N).comp β')) := hom_comp_assoc _ _ _
    _ = eQN.invHom.comp (eQN.toHom.comp (α'.comp (cMap M))) := congrArg (eQN.invHom.comp) h1
    _ = (eQN.invHom.comp eQN.toHom).comp (α'.comp (cMap M)) := (hom_comp_assoc _ _ _).symm
    _ = α'.comp (cMap M) := by rw [eQN.left_inv, hom_id_comp]

lemma invNakayama_comp_split {A B C A' B' C' : Rep K V}
    (iA : RepIso A (invNakayama A')) (iB : RepIso B (invNakayama B'))
    (iC : RepIso C (invNakayama C'))
    (c : Hom B' C') (s : Hom A' B') (p : Hom B C)
    (hc : iC.toHom.comp p = (invNakayamaMap c).comp iB.toHom) :
    iC.invHom.comp ((invNakayamaMap (c.comp s)).comp iA.toHom) =
      p.comp (iB.invHom.comp ((invNakayamaMap s).comp iA.toHom)) := by
  have hp : iC.invHom.comp ((invNakayamaMap c).comp iB.toHom) = p := by
    rw [← hc, ← hom_comp_assoc, iC.left_inv, hom_id_comp]
  rw [invNakayamaMap_comp, ← hp]
  simp only [hom_comp_assoc]
  rw [← hom_comp_assoc iB.toHom, iB.right_inv, hom_id_comp]

lemma nakayama_sub_Q1Map_aux [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {M N : Rep K V} (hM : M.IsFiniteDim) (hN : N.IsFiniteDim)
    (α : Hom (Q1 M) (Q1 N)) (f : Hom M N) (t : Hom (I1 M) (I1 N))
    (hα' : letI := fun w => hM w; letI := fun w => hN w
      (piNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1)).invHom.comp
        ((nakayamaMap α).comp
          (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)).toHom) -
        I1Map f = t) :
    letI := fun w => hM w; letI := fun w => hN w
    (piNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1)).invHom.comp
      ((nakayamaMap (α - Q1Map f)).comp
        (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)).toHom) = t := by
  haveI := fun w => hM w
  haveI := fun w => hN w
  have hns : nakayamaMap (α - Q1Map f) = nakayamaMap α - nakayamaMap (Q1Map f) := by
    rw [sub_eq_add_neg, nakayamaMap_add, nakayamaMap_neg, ← sub_eq_add_neg]
  rw [hns, hom_sub_comp, hom_comp_sub, nakayama_Q1Map hA hM hN f]
  exact hα'

lemma sub_Q1Map_factors_aux [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {M N : Rep K V} (hM : M.IsFiniteDim) (hN : N.IsFiniteDim)
    (α : Hom (Q1 M) (Q1 N)) (f : Hom M N) (s : Hom (I1 M) (I0 N))
    (hα' : letI := fun w => hM w; letI := fun w => hN w
      (piNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1)).invHom.comp
        ((nakayamaMap α).comp
          (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)).toHom) -
        I1Map f = (cMap N).comp s) :
    ∃ σ : Hom (Q1 M) (P0 N), α - Q1Map f = (phiMap N).comp σ := by
  haveI := fun w => hM w
  haveI := fun w => hN w
  have h1 := nakayama_sub_Q1Map_aux hA hM hN α f ((cMap N).comp s) hα'
  have hrec := (invNakayama_nakayama_recover (K := K) (V := V) hA (α - Q1Map f)).symm
  have hsp := invNakayama_comp_split
    (piInvNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1))
    (piInvNakayamaIso (K := K) hA (fun w : V => N.obj w) id)
    (piInvNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1))
    (cMap N) s (phiMap N) (invNakayama_cMap_comm hA N)
  refine ⟨_, hrec.trans ((congrArg (fun u =>
    (piInvNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1)).invHom.comp
      ((invNakayamaMap u).comp
        (piInvNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)).toHom)) h1).trans
    hsp)⟩

lemma tauInvMap_finrank_eq [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hA : IsAcyclic V)
    {M N : Rep K V} (hM : M.IsFiniteDim) (hN : N.IsFiniteDim)
    (_hnuM : (nuInv M).IsZero) (hnuN : (nuInv N).IsZero) :
    Function.Surjective (tauInvMap : Hom M N → Hom (tauInv M) (tauInv N)) := by
  haveI := fun w => hM w
  haveI := fun w => hN w
  intro g
  obtain ⟨α, hα⟩ := (Q1_isProjective hA hM).2 (cokerProj (phiMap N))
    (g.comp (cokerProj (phiMap M))) (Q1_isProjective hA hN).1 (tauInv_isFiniteDim hA hN)
    (fun _ => Submodule.mkQ_surjective _)
  obtain ⟨β, hβ⟩ := factorThroughMono (phiMap N) (phiMap_injective_of_nuInv_zero hnuN)
    (α.comp (phiMap M)) fun x ξ => by
      rw [← Submodule.Quotient.mk_eq_zero]
      have t : (cokerProj (phiMap N)).app x (α.app x ((phiMap M).app x ξ)) =
          g.app x ((cokerProj (phiMap M)).app x ((phiMap M).app x ξ)) :=
        congrArg (fun r => r.app x ((phiMap M).app x ξ)) hα
      have hzeroM : (cokerProj (phiMap M)).app x ((phiMap M).app x ξ) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨ξ, rfl⟩
      exact t.trans (by rw [hzeroM]; exact map_zero (g.app x))
  obtain ⟨β', hcomm'⟩ := cMap_nakayama_comm_aux hA hM hN α β hβ
  set α' : Hom (I1 M) (I1 N) :=
    (piNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.2.1) (fun e => e.1)).invHom.comp
      ((nakayamaMap α).comp
        (piNakayamaIso (K := K) hA (fun e : Arrow V => M.obj e.2.1) (fun e => e.1)).toHom)
  have hseM := shortExact_injRes M
  have hseN := shortExact_injRes N
  obtain ⟨f, hf⟩ := factorThroughMono (etaM N) hseN.1 (β'.comp (etaM M)) fun x m => by
    rw [hseN.2.2 x, LinearMap.mem_ker]
    have t1 : (cMap N).app x (β'.app x ((etaM M).app x m)) =
        α'.app x ((cMap M).app x ((etaM M).app x m)) :=
      congrArg (fun r => r.app x ((etaM M).app x m)) hcomm'
    have h0 : (cMap M).app x ((etaM M).app x m) = 0 :=
      LinearMap.mem_ker.mp (by rw [← hseM.2.2 x]; exact ⟨m, rfl⟩)
    exact t1.trans (by rw [h0]; exact (α'.app x).map_zero)
  obtain ⟨s, hs⟩ := factorThroughShortExact hseM (β' - I0Map f)
    (by rw [hom_sub_comp, ← hf, etaM_nat, sub_self])
  have hα' : α' - I1Map f = (cMap N).comp s := by
    have hkill : (α' - I1Map f - (cMap N).comp s).comp (cMap M) = 0 := by
      have h1 : ((cMap N).comp s).comp (cMap M) = (cMap N).comp (β' - I0Map f) := by
        rw [hom_comp_assoc, hs]
      rw [hom_sub_comp, hom_sub_comp, h1, hom_comp_sub, ← hcomm', cMap_nat]
      exact sub_self _
    refine hom_ext fun x => LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := hseM.2.1 x z
    have hy0 : (α' - I1Map f - (cMap N).comp s).app x ((cMap M).app x y) = 0 :=
      congrArg (fun r => r.app x y) hkill
    rw [hom_sub_apply] at hy0
    exact sub_eq_zero.mp hy0
  obtain ⟨σ, hα_sub⟩ := sub_Q1Map_factors_aux hA hM hN α f s hα'
  refine ⟨f, hom_ext fun x => LinearMap.ext fun q => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  have hg1 : (cokerProj (phiMap N)).app x (α.app x y) = g.app x ((cokerProj (phiMap M)).app x y) :=
    LinearMap.congr_fun (congrArg (fun r => r.app x) hα) y
  change Submodule.Quotient.mk ((Q1Map f).app x y) = g.app x ((cokerProj (phiMap M)).app x y)
  rw [← hg1]
  change Submodule.Quotient.mk ((Q1Map f).app x y) = Submodule.Quotient.mk (α.app x y)
  symm
  refine eq_of_sub_eq_zero ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  have hs0 : (α - Q1Map f).app x y = (phiMap N).app x (σ.app x y) :=
    LinearMap.congr_fun (congrArg (fun r => r.app x) hα_sub) y
  rw [hom_sub_apply] at hs0
  exact ⟨σ.app x y, hs0.symm⟩

noncomputable def tauInvHomEquiv (hA : IsAcyclic V) {M N : Rep K V}
    (hM : M.IsFiniteDim) (hN : N.IsFiniteDim)
    (hnuM : (nuInv M).IsZero) (hnuN : (nuInv N).IsZero) :
    Hom M N ≃ₗ[K] Hom (tauInv M) (tauInv N) :=
  LinearEquiv.ofBijective
    { toFun := tauInvMap
      map_add' := fun f₁ f₂ => hom_ext fun x => LinearMap.ext fun q => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.Quotient.mk ((Q1Map (f₁ + f₂)).app x y) =
          Submodule.Quotient.mk ((Q1Map f₁).app x y + (Q1Map f₂).app x y)
        congr 1; funext e
        change (indMapLinear e.1 ((f₁ + f₂).app e.2.1)).app x (y e) =
          (indMapLinear e.1 (f₁.app e.2.1)).app x (y e) + (indMapLinear e.1 (f₂.app e.2.1)).app x (y e)
        rw [hom_add_app, indMapLinear_add_apply]
      map_smul' := fun c f => hom_ext fun x => LinearMap.ext fun q => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        rw [RingHom.id_apply]
        change Submodule.Quotient.mk ((Q1Map (c • f)).app x y) =
          Submodule.Quotient.mk (c • (Q1Map f).app x y)
        congr 1; funext e
        change (indMapLinear e.1 ((c • f).app e.2.1)).app x (y e) =
          c • (indMapLinear e.1 (f.app e.2.1)).app x (y e)
        rw [hom_smul_app, indMapLinear_smul_apply] }
    ⟨tauInvMap_injective hA hM hN hnuN, tauInvMap_finrank_eq hA hM hN hnuM hnuN⟩

/-! ### Splitting off projective and injective summands, `ν⁻¹(τ N) = 0`, and `N ≅ P ⊕ τ⁻(τ N)` -/

noncomputable def totalDim (M : Rep K V) : ℕ :=
  ∑ v : V, Module.finrank K (M.obj v)

lemma totalDim_directSum {A B : Rep K V} (hA : A.IsFiniteDim) (hB : B.IsFiniteDim) :
    totalDim (directSum A B) = totalDim A + totalDim B := by
  simp only [totalDim, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  haveI := hA v; haveI := hB v
  exact Module.finrank_prod

lemma totalDim_iso {A B : Rep K V} (e : RepIso A B) : totalDim A = totalDim B :=
  Finset.sum_congr rfl fun v _ => LinearEquiv.finrank_eq (isoLinearEquiv e v)

lemma totalDim_pos_of_not_isZero {M : Rep K V} (hM : M.IsFiniteDim) (h : ¬ M.IsZero) :
    0 < totalDim M := by
  simp only [Rep.IsZero, not_forall] at h
  obtain ⟨v, hv⟩ := h
  haveI := hM v
  haveI : Nontrivial (M.obj v) := not_subsingleton_iff_nontrivial.mp hv
  have hpos : 0 < Module.finrank K (M.obj v) := Module.finrank_pos
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun w => Module.finrank K (M.obj w)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))

lemma split_projective (hA : IsAcyclic V) :
    ∀ {M : Rep K V}, M.IsFiniteDim →
      ∃ (M₀ : Rep K V) (k : ℕ) (vs : Fin k → V),
        M₀.IsFiniteDim ∧ (∀ v : V, Subsingleton (Hom M₀ (projRep K V v))) ∧
        Nonempty (RepIso M (directSum M₀ (piRep fun i => projRep K V (vs i)))) := by
  suffices ∀ n : ℕ, ∀ {M : Rep K V}, M.IsFiniteDim → totalDim M ≤ n →
      ∃ (M₀ : Rep K V) (k : ℕ) (vs : Fin k → V),
        M₀.IsFiniteDim ∧ (∀ v : V, Subsingleton (Hom M₀ (projRep K V v))) ∧
        Nonempty (RepIso M (directSum M₀ (piRep fun i => projRep K V (vs i)))) from
    fun {M} hM => this (totalDim M) hM le_rfl
  intro n
  induction n with
  | zero =>
    intro M hM h0
    have hz : M.IsZero := by
      by_contra h
      have := totalDim_pos_of_not_isZero hM h; omega
    refine ⟨M, 0, Fin.elim0, hM, fun _ => hom_subsingleton_of_zero_left hz, ?_⟩
    exact ⟨isoOfEquiv
      (fun v =>
        { toFun := fun x => (x, fun i => Fin.elim0 i)
          invFun := Prod.fst
          map_add' := fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i)
          map_smul' := fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i)
          left_inv := fun _ => rfl
          right_inv := fun p => Prod.ext rfl (funext fun i => Fin.elim0 i) })
      (fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i))⟩
  | succ n ih =>
    intro M hM hle
    by_cases hall : ∀ v : V, Subsingleton (Hom M (projRep K V v))
    · refine ⟨M, 0, Fin.elim0, hM, hall, ⟨isoOfEquiv
        (fun v =>
          { toFun := fun x => (x, fun i => Fin.elim0 i), invFun := Prod.fst,
            map_add' := fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i),
            map_smul' := fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i),
            left_inv := fun _ => rfl,
            right_inv := fun _ => Prod.ext rfl (funext fun i => Fin.elim0 i) })
        (fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i))⟩⟩
    · simp only [not_forall] at hall
      obtain ⟨v, hv⟩ := hall
      haveI : Nontrivial (Hom M (projRep K V v)) := not_subsingleton_iff_nontrivial.mp hv
      obtain ⟨f, hf⟩ := exists_ne (0 : Hom M (projRep K V v))
      have him_fd := im_isFiniteDim f (projRep_isFiniteDim hA v)
      have him_nz : ¬ (imRep f).IsZero := fun hz => hf <| hom_ext fun w => LinearMap.ext fun x => by
        haveI : Subsingleton (LinearMap.range (f.app w)) := hz w
        exact congrArg Subtype.val (Subsingleton.elim (⟨f.app w x, x, rfl⟩ : LinearMap.range _) 0)
      have him_proj : IsProjective (imRep f) :=
        isProjective_of_mono hA him_fd (projRep_isProjective hA v) (imIncl f)
          (fun _ => Subtype.val_injective)
      obtain ⟨k₁, vs₁, ⟨e₁⟩⟩ := decomp_proj_of_mono hA him_fd (projRep_isProjective hA v)
        (imIncl f) (fun _ => Subtype.val_injective)
      obtain ⟨_, s, _, hgs, _, _⟩ := exists_split_data_of_proj (shortExact_ker_im f) hM him_proj
      let esp := isoSymm (splitOfSection (shortExact_ker_im f) s hgs)
      have hker_fd := ker_isFiniteDim f hM
      have hdim : totalDim f.ker ≤ n := by
        have h1 := totalDim_iso esp
        rw [totalDim_directSum hker_fd him_fd] at h1
        have h2 := totalDim_pos_of_not_isZero him_fd him_nz
        omega
      obtain ⟨M₀, k₂, vs₂, hM₀, hsub, ⟨e₂⟩⟩ := ih hker_fd hdim
      let eqv : Fin (k₂ + k₁) ≃ Fin k₂ ⊕ Fin k₁ := finSumFinEquiv.symm
      let Fsum : Fin k₂ ⊕ Fin k₁ → Rep K V := fun s => projRep K V (Sum.elim vs₂ vs₁ s)
      let esum : RepIso (directSum (piRep fun i => projRep K V (vs₂ i))
          (piRep fun j => projRep K V (vs₁ j)))
          (piRep fun l : Fin (k₂ + k₁) => projRep K V (Sum.elim vs₂ vs₁ (eqv l))) :=
        isoTrans (piSumIso _ _) <|
          isoTrans (piIso (G := Fsum) fun s => by cases s <;> exact isoRefl _)
            (piReindexIso eqv Fsum)
      let eassoc : ∀ A B C : Rep K V, RepIso (directSum (directSum A B) C)
          (directSum A (directSum B C)) := fun A B C =>
        isoOfEquiv (fun x => LinearEquiv.prodAssoc K (A.obj x) (B.obj x) (C.obj x))
          (fun _ _ => rfl)
      exact ⟨M₀, k₂ + k₁, fun l => Sum.elim vs₂ vs₁ (eqv l), hM₀, hsub,
        ⟨isoTrans esp (isoTrans (directSumIso e₂ e₁)
          (isoTrans (eassoc _ _ _) (directSumIso (isoRefl M₀) esum)))⟩⟩

lemma split_injective (hA : IsAcyclic V) :
    ∀ {M : Rep K V}, M.IsFiniteDim →
      ∃ (M₀ J : Rep K V), M₀.IsFiniteDim ∧ (nuInv M₀).IsZero ∧ IsInjective J ∧
        Nonempty (RepIso M (directSum M₀ J)) := by
  suffices ∀ n : ℕ, ∀ {M : Rep K V}, M.IsFiniteDim → totalDim M ≤ n →
      ∃ (M₀ J : Rep K V), M₀.IsFiniteDim ∧ (nuInv M₀).IsZero ∧ IsInjective J ∧
        Nonempty (RepIso M (directSum M₀ J)) from
    fun {M} hM => this (totalDim M) hM le_rfl
  intro n
  induction n with
  | zero =>
    intro M hM h0
    have hz : M.IsZero := by
      by_contra h; have := totalDim_pos_of_not_isZero hM h; omega
    refine ⟨M, zeroRep K V, hM,
      (nuInv_isZero_iff hA M).2 fun _ => hom_subsingleton_of_zero_right hz,
      isInjective_of_isZero zeroRep_isZero,
      ⟨isoOfEquiv (fun v =>
        { toFun := fun x => (x, PUnit.unit), invFun := Prod.fst,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
          left_inv := fun _ => rfl, right_inv := fun ⟨_, ⟨⟩⟩ => rfl }) (fun _ _ => rfl)⟩⟩
  | succ n ih =>
    intro M hM hle
    by_cases hnu : (nuInv M).IsZero
    · exact ⟨M, zeroRep K V, hM, hnu, isInjective_of_isZero zeroRep_isZero,
        ⟨isoOfEquiv (fun v =>
          { toFun := fun x => (x, PUnit.unit), invFun := Prod.fst,
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
            left_inv := fun _ => rfl, right_inv := fun ⟨_, ⟨⟩⟩ => rfl }) (fun _ _ => rfl)⟩⟩
    · rw [nuInv_isZero_iff hA M, not_forall] at hnu
      obtain ⟨v, hv⟩ := hnu
      haveI : Nontrivial (Hom (injRep K V v) M) := not_subsingleton_iff_nontrivial.mp hv
      obtain ⟨f, hf⟩ := exists_ne (0 : Hom (injRep K V v) M)
      have him_fd := im_isFiniteDim f hM
      have him_nz : ¬ (imRep f).IsZero := fun hz => hf <| hom_ext fun w => LinearMap.ext fun x => by
        haveI : Subsingleton (LinearMap.range (f.app w)) := hz w
        exact congrArg Subtype.val (Subsingleton.elim (⟨f.app w x, x, rfl⟩ : LinearMap.range _) 0)
      have him_inj : IsInjective (imRep f) :=
        isInjective_of_epi hA (injRep_isInjective hA v) him_fd (imProj f)
          (fun w => LinearMap.surjective_rangeRestrict _)
      obtain ⟨r, _, hrf, _, _, _⟩ := exists_split_data_of_inj (shortExact_im_coker f) hM him_inj
      let esp := splitOfRetraction (shortExact_im_coker f) r hrf
      have hcok_fd := coker_isFiniteDim f hM
      have hdim : totalDim f.coker ≤ n := by
        have h1 := totalDim_iso esp
        rw [totalDim_directSum him_fd hcok_fd] at h1
        have h2 := totalDim_pos_of_not_isZero him_fd him_nz
        omega
      obtain ⟨M₀, J₂, hM₀, hnu₀, hJ₂, ⟨e₂⟩⟩ := ih hcok_fd hdim
      let eswap : RepIso (directSum (imRep f) (directSum M₀ J₂))
          (directSum M₀ (directSum (imRep f) J₂)) :=
        isoOfEquiv
          (fun x =>
            { toFun := fun ⟨a, b, c⟩ => (b, a, c), invFun := fun ⟨b, a, c⟩ => (a, b, c),
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
          (fun _ _ => rfl)
      exact ⟨M₀, directSum (imRep f) J₂, hM₀, hnu₀, directSum_isInjective him_inj hJ₂,
        ⟨isoTrans esp (isoTrans (directSumIso (isoRefl _) e₂) eswap)⟩⟩

lemma isInjective_of_tauInv_zero (hA : IsAcyclic V) {M : Rep K V} (hM : M.IsFiniteDim)
    (hz : (tauInv M).IsZero) : IsInjective M := by
  obtain ⟨M₀, J, hM₀, hnu₀, hJ, ⟨e⟩⟩ := split_injective hA hM
  have hz' : (directSum (tauInv M₀) (tauInv J)).IsZero :=
    (iso_isZero_iff (isoTrans (tauInvIso e) (tauInvDirectSumIso M₀ J))).1 hz
  have hz₀ : (tauInv M₀).IsZero := (directSum_isZero_iff.1 hz').1
  obtain ⟨e₀⟩ := tau_tauInv_iso hA hM₀ hnu₀
  have hM₀z : M₀.IsZero := (iso_isZero_iff e₀).2 (tau_zero_of_isZero hA hz₀)
  exact (iso_isInjective_iff e).2 (directSum_isInjective (isInjective_of_isZero hM₀z) hJ)

lemma psiMap_surjective_of_no_proj (hA : IsAcyclic V) {N : Rep K V} (hN : N.IsFiniteDim)
    (hno : ∀ v : V, Subsingleton (Hom N (projRep K V v))) :
    (psiMap N).Surjective := by
  haveI := fun w => hN w
  have hse := shortExact_projRes hA N
  have hnak_surj : (nakayamaMap (dMap N)).Surjective := fun v Λ => by
    haveI := hno v
    haveI := hom_finite (P0_isProjective hA hN).1 (projRep_isFiniteDim hA v)
    haveI := hom_finite (P1_isProjective hA hN).1 (projRep_isFiniteDim hA v)
    have hinj : Function.Injective (precompLinear (dMap N) (projRep K V v)) := by
      intro g₁ g₂ hg
      suffices g₁ - g₂ = 0 from sub_eq_zero.mp this
      have hkill : (g₁ - g₂).comp (dMap N) = 0 := by
        rw [hom_sub_comp, sub_eq_zero]; exact hg
      have hker : ∀ x, LinearMap.ker ((epsM N).app x) ≤ LinearMap.ker ((g₁ - g₂).app x) := by
        intro x _ hx
        rw [← hse.2.2 x] at hx
        obtain ⟨y, rfl⟩ := hx
        exact LinearMap.congr_fun (congrArg (fun r => r.app x) hkill) y
      let q : Hom N (projRep K V v) :=
        { app := fun x =>
            { toFun := fun m => (g₁ - g₂).app x (Classical.choose (hse.2.1 x m))
              map_add' := fun a b => by
                have h1 := Classical.choose_spec (hse.2.1 x (a + b))
                have h2 := Classical.choose_spec (hse.2.1 x a)
                have h3 := Classical.choose_spec (hse.2.1 x b)
                have : Classical.choose (hse.2.1 x (a + b)) -
                    (Classical.choose (hse.2.1 x a) + Classical.choose (hse.2.1 x b)) ∈
                    LinearMap.ker ((epsM N).app x) := by
                  rw [LinearMap.mem_ker, map_sub, map_add, h1, h2, h3, sub_self]
                have h0 : (g₁ - g₂).app x _ = 0 := hker x this; rwa [map_sub, map_add, sub_eq_zero] at h0
              map_smul' := fun c a => by
                have h1 := Classical.choose_spec (hse.2.1 x (c • a))
                have h2 := Classical.choose_spec (hse.2.1 x a)
                have : Classical.choose (hse.2.1 x (c • a)) -
                    c • Classical.choose (hse.2.1 x a) ∈ LinearMap.ker ((epsM N).app x) := by
                  rw [LinearMap.mem_ker, map_sub, map_smul, h1, h2, sub_self]
                have h0 : (g₁ - g₂).app x _ = 0 := hker x this; rwa [map_sub, map_smul, sub_eq_zero] at h0 }
          naturality := fun a => LinearMap.ext fun m => by
            have h1 := Classical.choose_spec (hse.2.1 _ m)
            have h2 := Classical.choose_spec (hse.2.1 _ (N.map a m))
            have : (P0 N).map a (Classical.choose (hse.2.1 _ m)) -
                Classical.choose (hse.2.1 _ (N.map a m)) ∈ LinearMap.ker ((epsM N).app _) := by
              rw [LinearMap.mem_ker, map_sub, ← hom_nat_apply (epsM N) a, h1, h2, sub_self]
            have := LinearMap.mem_ker.mp (hker _ this)
            rw [map_sub, ← hom_nat_apply (g₁ - g₂) a, sub_eq_zero] at this
            exact this }
      have hq0 : q = 0 := Subsingleton.elim q 0
      refine hom_ext fun x => LinearMap.ext fun z => ?_
      have hz : z - Classical.choose (hse.2.1 x ((epsM N).app x z)) ∈
          LinearMap.ker ((epsM N).app x) := by
        rw [LinearMap.mem_ker, map_sub, Classical.choose_spec (hse.2.1 x _), sub_self]
      have hk0 : (g₁ - g₂).app x (z - Classical.choose (hse.2.1 x ((epsM N).app x z))) = 0 :=
        LinearMap.mem_ker.mp (hker x hz)
      rw [map_sub, sub_eq_zero] at hk0
      have h2 : (g₁ - g₂).app x (Classical.choose (hse.2.1 x ((epsM N).app x z))) = 0 :=
        LinearMap.congr_fun (congrArg (fun r => r.app x) hq0) ((epsM N).app x z)
      exact hk0.trans h2
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _
      (LinearMap.ker_eq_bot.mpr hinj)
    exact ⟨Λ.comp r, LinearMap.ext fun g => congrArg Λ (LinearMap.congr_fun hr g)⟩
  let e1 := piNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.1) (fun e => e.2.1)
  let e0 := piNakayamaIso (K := K) hA (fun w : V => N.obj w) id
  have hcomm := nakayama_dMap_comm hA N hN
  intro v y
  obtain ⟨z, hz⟩ := hnak_surj v (e0.toHom.app v y)
  refine ⟨e1.invHom.app v z, (isoLinearEquiv e0 v).injective ?_⟩
  have t1 : e0.toHom.app v ((psiMap N).app v (e1.invHom.app v z)) =
      (nakayamaMap (dMap N)).app v (e1.toHom.app v (e1.invHom.app v z)) :=
    congrArg (fun r => r.app v (e1.invHom.app v z)) hcomm
  have t2 : e1.toHom.app v (e1.invHom.app v z) = z :=
    congrArg (fun r => r.app v z) e1.right_inv
  exact t1.trans ((congrArg ((nakayamaMap (dMap N)).app v) t2).trans hz)

lemma nuInv_tau_and_tauInv_tau_of_no_proj (hA : IsAcyclic V) {N : Rep K V} (hN : N.IsFiniteDim)
    (hno : ∀ v : V, Subsingleton (Hom N (projRep K V v))) :
    (nuInv (tau N)).IsZero ∧ Nonempty (RepIso N (tauInv (tau N))) := by
  have hse : ShortExact (kerIncl (psiMap N)) (psiMap N) :=
    ⟨fun _ => Subtype.val_injective, psiMap_surjective_of_no_proj hA hN hno,
     fun _ => Submodule.range_subtype _⟩
  have hcomm := invNakayama_psiMap_comm hA N
  let i1 := piInvNakayamaIso (K := K) hA (fun e : Arrow V => N.obj e.1) (fun e => e.2.1)
  let i0 := piInvNakayamaIso (K := K) hA (fun w : V => N.obj w) id
  have hd_inj := (shortExact_projRes hA N).1
  have hinv_inj : (invNakayamaMap (psiMap N)).Injective := fun v a b hab => by
    apply (isoLinearEquiv i1 v).symm.injective
    apply hd_inj v
    apply (isoLinearEquiv i0 v).injective
    have t1 : i0.toHom.app v ((dMap N).app v (i1.invHom.app v a)) =
        (invNakayamaMap (psiMap N)).app v (i1.toHom.app v (i1.invHom.app v a)) :=
      congrArg (fun r => r.app v (i1.invHom.app v a)) hcomm
    have t2 : i0.toHom.app v ((dMap N).app v (i1.invHom.app v b)) =
        (invNakayamaMap (psiMap N)).app v (i1.toHom.app v (i1.invHom.app v b)) :=
      congrArg (fun r => r.app v (i1.invHom.app v b)) hcomm
    have ra : i1.toHom.app v (i1.invHom.app v a) = a :=
      congrArg (fun r => r.app v a) i1.right_inv
    have rb : i1.toHom.app v (i1.invHom.app v b) = b :=
      congrArg (fun r => r.app v b) i1.right_inv
    change i0.toHom.app v ((dMap N).app v (i1.invHom.app v a)) =
      i0.toHom.app v ((dMap N).app v (i1.invHom.app v b))
    rw [t1, t2, ra, rb, hab]
  refine ⟨?_, ?_⟩
  · rw [nuInv_isZero_iff hA (tau N)]
    intro v
    refine ⟨fun g₁ g₂ => hom_ext fun x => LinearMap.ext fun φ => Subtype.ext ?_⟩
    have : (invNakayamaMap (psiMap N)).app v ((kerIncl (psiMap N)).comp (g₁ - g₂)) = 0 :=
      hom_ext fun y => LinearMap.ext fun ψ => by
        simp only [invNakayamaMap, postcompLinear, LinearMap.coe_mk, AddHom.coe_mk,
          hom_comp_app, LinearMap.comp_apply, kerIncl, Submodule.coe_subtype, hom_zero_app,
          LinearMap.zero_apply]
        exact ((g₁ - g₂).app y ψ).2
    have h0 := hinv_inj v (this.trans (map_zero _).symm)
    have h1 : (kerIncl (psiMap N)).app x ((g₁ - g₂).app x φ) = 0 :=
      LinearMap.congr_fun (congrArg (fun r => r.app x) h0) φ
    have hsub_x : (g₁.app x φ).1 - (g₂.app x φ).1 = 0 :=
      (congrArg Subtype.val (hom_sub_apply g₁ g₂ x φ)).symm.trans h1
    exact sub_eq_zero.mp hsub_x
  · have hcok : RepIso N (invNakayamaMap (psiMap N)).coker :=
      isoTrans (isoSymm (cokerIsoOfShortExact (shortExact_projRes hA N)))
        (cokerIsoOfSquare i1 i0 hcomm)
    have htr : IsInvARTranslate (tau N) N :=
      ⟨tau_isFiniteDim hA hN, hN, J0 N, I0 N, kerIncl (psiMap N), psiMap N,
       J0_isInjective hA hN, I0_isInjective hA hN, hse, ⟨hcok⟩⟩
    exact isInvARTranslate_unique htr (isInvARTranslate_tauInv hA (tau_isFiniteDim hA hN))

lemma nuInv_tau_zero (hA : IsAcyclic V) {N : Rep K V} (hN : N.IsFiniteDim) :
    (nuInv (tau N)).IsZero := by
  obtain ⟨N₀, k, vs, hN₀, hno, ⟨e⟩⟩ := split_projective hA hN
  let P := piRep fun i : Fin k => projRep K V (vs i)
  have hP : IsProjective P := piRep_isProjective fun i => projRep_isProjective hA (vs i)
  have hτP : (tau P).IsZero := tau_zero_of_isProjective hA hP
  let eτ : RepIso (tau N) (tau N₀) :=
    isoTrans (tauIso hA hN e) <|
      isoTrans (tauDirectSumIso hA hN₀ hP.1) <|
        isoOfBijective (directSumFst (tau N₀) (tau P))
          (fun v p₁ p₂ hp => Prod.ext hp (by haveI := hτP v; exact Subsingleton.elim _ _))
          (fun _ x => ⟨(x, 0), rfl⟩)
  exact (iso_isZero_iff (nuInvIso eτ)).2 (nuInv_tau_and_tauInv_tau_of_no_proj hA hN₀ hno).1

lemma decomp_proj_and_tauInv_tau (hA : IsAcyclic V) {N : Rep K V} (hN : N.IsFiniteDim) :
    ∃ (k : ℕ) (vs : Fin k → V),
      Nonempty (RepIso N (directSum (tauInv (tau N))
        (piRep fun i : Fin k => projRep K V (vs i)))) := by
  obtain ⟨N₀, k, vs, hN₀, hno, ⟨e⟩⟩ := split_projective hA hN
  let P := piRep fun i : Fin k => projRep K V (vs i)
  have hP : IsProjective P := piRep_isProjective fun i => projRep_isProjective hA (vs i)
  have hτP : (tau P).IsZero := tau_zero_of_isProjective hA hP
  let eτ : RepIso (tau N) (tau N₀) :=
    isoTrans (tauIso hA hN e) <|
      isoTrans (tauDirectSumIso hA hN₀ hP.1) <|
        isoOfBijective (directSumFst (tau N₀) (tau P))
          (fun v p₁ p₂ hp => Prod.ext hp (by haveI := hτP v; exact Subsingleton.elim _ _))
          (fun _ x => ⟨(x, 0), rfl⟩)
  obtain ⟨e₀⟩ := (nuInv_tau_and_tauInv_tau_of_no_proj hA hN₀ hno).2
  exact ⟨k, vs, ⟨isoTrans e (directSumIso (isoTrans e₀ (tauInvIso (isoSymm eτ))) (isoRefl P))⟩⟩

lemma decomp_of_iter_tau_zero (hA : IsAcyclic V) :
    ∀ (m : ℕ) {M : Rep K V}, M.IsFiniteDim → ((tau^[m]) M).IsZero →
      ∃ (k : ℕ) (ns : Fin k → ℕ) (vs : Fin k → V),
        (∀ i, ns i < m) ∧
        Nonempty (RepIso M (piRep fun i : Fin k => (tauInv^[ns i]) (projRep K V (vs i))))
  | 0, M, _, hz =>
    ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
      isZero_iso hz (piRep_isZero_iff.2 fun i => Fin.elim0 i)⟩
  | m + 1, M, hM, hz => by
    rw [Function.iterate_succ_apply] at hz
    obtain ⟨k₀, vs₀, ⟨e₀⟩⟩ := decomp_proj_and_tauInv_tau hA hM
    obtain ⟨k₁, ns₁, vs₁, hlt₁, ⟨e₁⟩⟩ :=
      decomp_of_iter_tau_zero hA m (tau_isFiniteDim hA hM) hz
    let eτ₁ : RepIso (tauInv (tau M))
        (piRep fun i : Fin k₁ => (tauInv^[ns₁ i + 1]) (projRep K V (vs₁ i))) :=
      isoTrans (tauInvIso e₁) <|
        isoTrans (tauInvPiIso _) <|
          piIso fun i => by rw [Function.iterate_succ_apply']; exact isoRefl _
    let eqv : Fin (k₁ + k₀) ≃ Fin k₁ ⊕ Fin k₀ := finSumFinEquiv.symm
    let ns : Fin (k₁ + k₀) → ℕ := fun l => Sum.elim (fun i => ns₁ i + 1) (fun _ => 0) (eqv l)
    let vs : Fin (k₁ + k₀) → V := fun l => Sum.elim vs₁ vs₀ (eqv l)
    have hlt : ∀ l, ns l < m + 1 := fun l => by
      dsimp [ns]; cases eqv l with
      | inl i => exact Nat.succ_lt_succ (hlt₁ i)
      | inr _ => exact Nat.succ_pos m
    let Fsum : Fin k₁ ⊕ Fin k₀ → Rep K V :=
      fun s => (tauInv^[Sum.elim (fun i => ns₁ i + 1) (fun _ => 0) s]) (projRep K V (Sum.elim vs₁ vs₀ s))
    let esum : RepIso
        (directSum (piRep fun i : Fin k₁ => (tauInv^[ns₁ i + 1]) (projRep K V (vs₁ i)))
          (piRep fun j : Fin k₀ => projRep K V (vs₀ j)))
        (piRep fun l : Fin (k₁ + k₀) => (tauInv^[ns l]) (projRep K V (vs l))) :=
      isoTrans (piSumIso _ _) <|
        isoTrans (piIso (G := Fsum) fun s => by cases s <;> exact isoRefl _)
          (piReindexIso eqv Fsum)
    exact ⟨k₁ + k₀, ns, vs, hlt,
      ⟨isoTrans e₀ (isoTrans (directSumIso eτ₁ (isoRefl _)) esum)⟩⟩

/-! ## Section 5: Infinite representation type implies `ν⁻¹(τ⁻ⁿ P(v)) = 0` for all `n, v` -/

lemma projRep_not_isZero (v : V) : ¬ (projRep K V v).IsZero := fun h => by
  haveI : Subsingleton (Quiver.Path v v →₀ K) := h v
  have : (Finsupp.single (.nil : Quiver.Path v v) (1 : K)) = 0 := Subsingleton.elim _ _
  exact (one_ne_zero (α := K)) (by simpa using Finsupp.ext_iff.mp this .nil)

lemma end_projRep_finrank_one (hA : IsAcyclic V) (v : V) :
    Module.finrank K (Hom (projRep K V v) (projRep K V v)) = 1 := by
  let e : Hom (ind (K := K) (V := V) K v) (ind (K := K) (V := V) K v) ≃ₗ[K] K :=
    { toFun := fun f => (f.app v (Finsupp.single .nil 1)) .nil
      invFun := fun c => c • Hom.id (ind (K := K) (V := V) K v)
      map_add' := fun _ _ => rfl
      map_smul' := fun c f => by
        rw [hom_smul_app, LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul]
      left_inv := fun f => by
        dsimp only
        refine hom_from_ind_ext fun c => ?_
        have hc : (Finsupp.single (.nil : Quiver.Path v v) c) =
            c • Finsupp.single (.nil : Quiver.Path v v) (1 : K) := by simp
        rw [hc, map_smul, map_smul, hom_smul_app, LinearMap.smul_apply, hom_id_app, LinearMap.id_apply]
        refine Finsupp.ext fun p => ?_
        rw [path_nil_unique hA v p]
        simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
          one_mul, mul_comm]
      right_inv := fun c => by
        dsimp only
        rw [hom_smul_app, LinearMap.smul_apply, hom_id_app, LinearMap.id_apply,
          Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] }
  rw [projRep_eq_ind, LinearEquiv.finrank_eq e, Module.finrank_self]

lemma isIndecomposable_of_end_finrank_one {X : Rep K V}
    (h : Module.finrank K (Hom X X) = 1) : X.IsIndecomposable := by
  refine ⟨fun hz => ?_, fun A B ⟨e⟩ => ?_⟩
  · haveI := hom_subsingleton_of_zero_left (N := X) hz
    have := Module.finrank_zero_of_subsingleton (R := K) (M := Hom X X)
    omega
  · by_contra hab
    rw [not_or] at hab
    obtain ⟨hA, hB⟩ := hab
    let p₁ : Hom X X := e.invHom.comp ((directSumInl A B).comp ((directSumFst A B).comp e.toHom))
    let p₂ : Hom X X := e.invHom.comp ((directSumInr A B).comp ((directSumSnd A B).comp e.toHom))
    have hp₁ : p₁ ≠ 0 := fun h0 => hA fun v => ⟨fun a₁ a₂ => by
      have : ∀ a : A.obj v, a = 0 := fun a => by
        have t := LinearMap.congr_fun (congrArg (fun r => r.app v)
          (show (directSumFst A B).comp (e.toHom.comp (p₁.comp (e.invHom.comp (directSumInl A B)))) = 0 by
            rw [h0, hom_zero_comp, hom_comp_zero, hom_comp_zero])) a
        have he : ∀ z, e.toHom.app v (e.invHom.app v z) = z := fun z =>
          LinearMap.congr_fun (congrArg (fun r => r.app v) e.right_inv) z
        simp only [p₁, hom_comp_app, LinearMap.comp_apply, he] at t
        exact t
      rw [this a₁, this a₂]⟩
    have hp₂ : p₂ ≠ 0 := fun h0 => hB fun v => ⟨fun b₁ b₂ => by
      have : ∀ b : B.obj v, b = 0 := fun b => by
        have t := LinearMap.congr_fun (congrArg (fun r => r.app v)
          (show (directSumSnd A B).comp (e.toHom.comp (p₂.comp (e.invHom.comp (directSumInr A B)))) = 0 by
            rw [h0, hom_zero_comp, hom_comp_zero, hom_comp_zero])) b
        have he : ∀ z, e.toHom.app v (e.invHom.app v z) = z := fun z =>
          LinearMap.congr_fun (congrArg (fun r => r.app v) e.right_inv) z
        simp only [p₂, hom_comp_app, LinearMap.comp_apply, he] at t
        exact t
      rw [this b₁, this b₂]⟩
    have hli : LinearIndependent K ![p₁, p₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • p₁ + c 1 • p₂ = 0 := by simpa [Fin.sum_univ_two] using hc
      have h0 : c 0 = 0 := by
        by_contra hc0
        apply hp₁
        have hcomp : p₁.comp (c 0 • p₁ + c 1 • p₂) = 0 := by rw [hsum, hom_comp_zero]
        have hp11 : p₁.comp p₁ = p₁ := hom_ext fun v => LinearMap.ext fun x => by
          have he : ∀ z, e.toHom.app v (e.invHom.app v z) = z := fun z =>
            LinearMap.congr_fun (congrArg (fun r => r.app v) e.right_inv) z
          simp only [p₁, hom_comp_app, LinearMap.comp_apply, he]; rfl
        have hp12 : p₁.comp p₂ = 0 := hom_ext fun v => LinearMap.ext fun x => by
          have he : ∀ z, e.toHom.app v (e.invHom.app v z) = z := fun z =>
            LinearMap.congr_fun (congrArg (fun r => r.app v) e.right_inv) z
          simp only [p₁, p₂, hom_comp_app, LinearMap.comp_apply, he]
          change e.invHom.app v (0, 0) = 0; exact map_zero (e.invHom.app v)
        have hcs : ∀ (s : K) (q : Hom X X), p₁.comp (s • q) = s • (p₁.comp q) := fun s q =>
          hom_ext fun v => LinearMap.ext fun x => map_smul (p₁.app v) s (q.app v x)
        have : c 0 • p₁ = 0 := by
          rw [hom_comp_add, hcs, hcs, hp11, hp12, smul_zero, add_zero] at hcomp; exact hcomp
        exact (smul_eq_zero.mp this).resolve_left hc0
      rw [h0, zero_smul, zero_add] at hsum
      have h1 : c 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hp₂
      intro i; fin_cases i <;> assumption
    have hfd : Module.Finite K (Hom X X) :=
      Module.finite_of_finrank_eq_succ h
    have hle := hli.fintype_card_le_finrank
    simp [h] at hle

lemma end_iter_proj_finrank_one (hA : IsAcyclic V) (v : V) :
    ∀ n : ℕ, (∀ k < n, (nuInv ((tauInv^[k]) (projRep K V v))).IsZero) →
      Module.finrank K (Hom ((tauInv^[n]) (projRep K V v)) ((tauInv^[n]) (projRep K V v))) = 1
  | 0, _ => end_projRep_finrank_one (K := K) hA v
  | n + 1, h => by
    rw [Function.iterate_succ_apply']
    have hfd := iter_tauInv_isFiniteDim (K := K) hA n (projRep_isFiniteDim (K := K) hA v)
    have hnu := h n (Nat.lt_succ_self n)
    rw [← LinearEquiv.finrank_eq (tauInvHomEquiv hA hfd hfd hnu hnu)]
    exact end_iter_proj_finrank_one hA v n fun k hk => h k (Nat.lt_succ_of_lt hk)

lemma nuInv_zero_of_iter_nonzero (hA : IsAcyclic V) {v : V} {m : ℕ}
    (hnz : ¬ ((tauInv^[m]) (projRep K V v)).IsZero) :
    ∀ k < m, (nuInv ((tauInv^[k]) (projRep K V v))).IsZero := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_contra hnu
    have hind : ((tauInv^[k]) (projRep K V v)).IsIndecomposable :=
      isIndecomposable_of_end_finrank_one
        (end_iter_proj_finrank_one (K := K) hA v k fun j hj => ih j hj (lt_trans hj hk))
    obtain ⟨M₀, J, _, hnu₀, hJ, ⟨e⟩⟩ :=
      split_injective (K := K) hA (iter_tauInv_isFiniteDim (K := K) hA k (projRep_isFiniteDim (K := K) hA v))
    have hJnz : ¬ J.IsZero := fun hJz => hnu <|
      (iso_isZero_iff (nuInvIso e)).2 <|
        (iso_isZero_iff (isoOfBijective (directSumFst M₀ J)
          (fun w p₁ p₂ hp => Prod.ext hp (by haveI := hJz w; exact Subsingleton.elim _ _))
          (fun _ x => ⟨(x, 0), rfl⟩) |> nuInvIso)).2 hnu₀
    have hM₀z : M₀.IsZero := (hind.2 M₀ J ⟨e⟩).resolve_right hJnz
    have hinj : IsInjective ((tauInv^[k]) (projRep K V v)) :=
      (iso_isInjective_iff e).2 (directSum_isInjective (isInjective_of_isZero hM₀z) hJ)
    have hz1 : ((tauInv^[k + 1]) (projRep K V v)).IsZero := by
      rw [Function.iterate_succ_apply']; exact tauInv_zero_of_isInjective hA hinj
    have hzm : ∀ d : ℕ, ((tauInv^[k + 1 + d]) (projRep K V v)).IsZero := fun d => by
      induction d with
      | zero => exact hz1
      | succ d ihd =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact tauInv_zero_of_isZero hA ihd
    have := hzm (m - (k + 1))
    rw [show k + 1 + (m - (k + 1)) = m by omega] at this
    exact hnz this

lemma iter_tauInvMap_ne_zero (hA : IsAcyclic V) :
    ∀ (r : ℕ) {M N : Rep K V}, M.IsFiniteDim → N.IsFiniteDim →
      (∀ k < r, (nuInv ((tauInv^[k]) N)).IsZero) →
      ∀ {f : Hom M N}, f ≠ 0 →
        ∃ g : Hom ((tauInv^[r]) M) ((tauInv^[r]) N), g ≠ 0
  | 0, _, _, _, _, _, f, hf => ⟨f, hf⟩
  | r + 1, M, N, hM, hN, hnu, f, hf => by
    obtain ⟨g, hg⟩ := iter_tauInvMap_ne_zero hA r hM hN
      (fun k hk => hnu k (Nat.lt_succ_of_lt hk)) hf
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨tauInvMap g, fun h0 => hg ?_⟩
    exact tauInvMap_injective hA (iter_tauInv_isFiniteDim hA r hM)
      (iter_tauInv_isFiniteDim hA r hN) (hnu r (Nat.lt_succ_self r))
      (h0.trans (tauInvMap_zero _ _).symm)

lemma no_nonzero_from_inj (hA : IsAcyclic V) {I X : Rep K V}
    (hI : IsInjective I) (hX : X.IsFiniteDim) (hnuX : (nuInv X).IsZero)
    (f : Hom I X) : f = 0 := by
  by_contra hf
  have him_fd := im_isFiniteDim f hX
  have him_nz : ¬ (imRep f).IsZero := fun hz => hf <| hom_ext fun w => LinearMap.ext fun x => by
    haveI : Subsingleton (LinearMap.range (f.app w)) := hz w
    exact congrArg Subtype.val (Subsingleton.elim (⟨f.app w x, x, rfl⟩ : LinearMap.range _) 0)
  have him_inj : IsInjective (imRep f) :=
    isInjective_of_epi hA hI him_fd (imProj f) (fun _ => LinearMap.surjective_rangeRestrict _)
  -- Pick v with (imRep f).obj v nontrivial, get nonzero map injRep v → imRep f → X!
  have him_nu : ¬ (nuInv (imRep f)).IsZero := fun h0 => by
    obtain ⟨e⟩ := tau_tauInv_iso hA him_fd h0
    exact him_nz ((iso_isZero_iff e).2 (tau_zero_of_isZero hA (tauInv_zero_of_isInjective hA him_inj)))
  rw [nuInv_isZero_iff hA] at him_nu hnuX
  simp only [not_forall] at him_nu
  obtain ⟨v, hv⟩ := him_nu
  haveI : Nontrivial (Hom (injRep K V v) (imRep f)) := not_subsingleton_iff_nontrivial.mp hv
  obtain ⟨g, hg⟩ := exists_ne (0 : Hom (injRep K V v) (imRep f))
  have hcomp : (imIncl f).comp g = 0 := @Subsingleton.elim _ (hnuX v) _ _
  exact hg <| hom_ext fun w => LinearMap.ext fun y => Subtype.ext <|
    LinearMap.congr_fun (congrArg (fun r => r.app w) hcomp) y

lemma propagate_back (hA : IsAcyclic V) {v w : V} (b : v ⟶ w)
    (hw : ∃ m : ℕ, ((tauInv^[m]) (projRep K V w)).IsZero) :
    ∃ m : ℕ, ((tauInv^[m]) (projRep K V v)).IsZero := by
  classical
  let m := Nat.find hw
  have hm : ((tauInv^[m]) (projRep K V w)).IsZero := Nat.find_spec hw
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => projRep_not_isZero w (h0 ▸ hm)
  refine ⟨m, ?_⟩
  by_contra hnv
  have hnu_v := nuInv_zero_of_iter_nonzero hA hnv
  have hinj_w : IsInjective ((tauInv^[m - 1]) (projRep K V w)) :=
    isInjective_of_tauInv_zero hA (iter_tauInv_isFiniteDim hA (m - 1) (projRep_isFiniteDim hA w))
      (by have hm1 : (m - 1).succ = m := by omega
          rwa [← Function.iterate_succ_apply' tauInv, hm1])
  have hf0 : (projPrecomp (K := K) b) ≠ 0 := fun h0 => by
    have h1 : (projPrecomp (K := K) b).app w (Finsupp.single .nil 1) = 0 :=
      congrArg (fun r => r.app w (Finsupp.single .nil 1)) h0
    have h2 : (Finsupp.mapDomain (fun q => b.toPath.comp q)
        (Finsupp.single (.nil : Quiver.Path w w) (1 : K))) (Quiver.Hom.toPath b) = 0 :=
      congrArg (fun ξ : (projRep K V v).obj w => ξ (Quiver.Hom.toPath b)) h1
    rw [Finsupp.mapDomain_single] at h2
    exact (one_ne_zero (α := K)) (by simpa using h2)
  obtain ⟨g, hg⟩ := iter_tauInvMap_ne_zero hA (m - 1)
    (projRep_isFiniteDim hA w) (projRep_isFiniteDim hA v)
    (fun k hk => hnu_v k (by omega)) hf0
  exact hg (no_nonzero_from_inj hA hinj_w
    (iter_tauInv_isFiniteDim hA (m - 1) (projRep_isFiniteDim hA v))
    (hnu_v (m - 1) (by omega)) g)

lemma propagate_fwd (hA : IsAcyclic V) {u v : V} (a : u ⟶ v)
    (hu : ∃ m : ℕ, ((tauInv^[m]) (projRep K V u)).IsZero) :
    ∃ m : ℕ, ((tauInv^[m]) (projRep K V v)).IsZero := by
  classical
  let m := Nat.find hu
  have hm : ((tauInv^[m]) (projRep K V u)).IsZero := Nat.find_spec hu
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => projRep_not_isZero u (h0 ▸ hm)
  refine ⟨m + 1, ?_⟩
  by_contra hnv
  have hnu_v := nuInv_zero_of_iter_nonzero hA hnv
  have hinj_u : IsInjective ((tauInv^[m - 1]) (projRep K V u)) :=
    isInjective_of_tauInv_zero hA (iter_tauInv_isFiniteDim hA (m - 1) (projRep_isFiniteDim hA u))
      (by have hm1 : (m - 1).succ = m := by omega
          rwa [← Function.iterate_succ_apply' tauInv, hm1])
  -- Construct nonzero morphism P(u) → τ⁻ P(v) because (P0 (P(v))).obj u = 0 and (Q1 (P(v))).obj u ≠ 0!
  have hP0_zero : ∀ ξ : (P0 (projRep K V v)).obj u, ξ = 0 := fun ξ =>
    funext fun w => Finsupp.ext fun r => Finsupp.ext fun p => by
      have hcyc := hA u ((Quiver.Hom.toPath a).comp (p.comp r))
      have : ((Quiver.Hom.toPath a).comp (p.comp r)).length = 1 + (p.comp r).length := by
        clear * -; generalize p.comp r = s
        induction s with | nil => rfl | cons s c ih => simp [Quiver.Path.comp_cons, ih]; omega
      omega
  classical
  let y₀ : (Q1 (projRep K V v)).obj u :=
    (piIncl (fun e : Arrow V => ind ((projRep K V v).obj e.2.1) e.1) ⟨u, v, a⟩).app u
      (Finsupp.single .nil (Finsupp.single .nil (1 : K)))
  have hy₀ : (Submodule.Quotient.mk y₀ : (tauInv (projRep K V v)).obj u) ≠ 0 := fun h0 => by
    obtain ⟨ξ, hξ⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    rw [hP0_zero ξ, map_zero] at hξ
    have h1 : (y₀ ⟨u, v, a⟩ .nil : (projRep K V v).obj v) .nil = 0 :=
      congrArg (fun η : (Q1 (projRep K V v)).obj u => (η ⟨u, v, a⟩ .nil) .nil) hξ.symm
    have h2 : y₀ ⟨u, v, a⟩ = Finsupp.single (.nil : Quiver.Path u u)
        (Finsupp.single (.nil : Quiver.Path v v) (1 : K)) :=
      piIncl_same (fun e : Arrow V => ind (K := K) ((projRep K V v).obj e.2.1) e.1) ⟨u, v, a⟩ u _
    have h3 : (y₀ ⟨u, v, a⟩ .nil : (projRep K V v).obj v) .nil = 1 := by
      have h3a : (y₀ ⟨u, v, a⟩ .nil : (projRep K V v).obj v) =
          Finsupp.single (.nil : Quiver.Path v v) (1 : K) := by
        rw [h2]; exact Finsupp.single_eq_same
      rw [h3a]; exact Finsupp.single_eq_same
    exact one_ne_zero (h3.symm.trans h1)
  let f₀ : Hom (projRep K V u) (tauInv (projRep K V v)) :=
    indLift (LinearMap.toSpanSingleton K ((tauInv (projRep K V v)).obj u) (Submodule.Quotient.mk y₀))
  have hf₀ : f₀ ≠ 0 := fun h0 => hy₀ <| by
    have h1 : f₀.app u (Finsupp.single .nil (1 : K)) = 0 :=
      congrArg (fun r => r.app u (Finsupp.single .nil (1 : K))) h0
    change (indLift (LinearMap.toSpanSingleton K ((tauInv (projRep K V v)).obj u)
      (Submodule.Quotient.mk y₀))).app u (Finsupp.single .nil (1 : K)) = 0 at h1
    rw [indLift_single, pathMap_nil, LinearMap.id_apply] at h1
    change (1 : K) • (Submodule.Quotient.mk y₀ : (tauInv (projRep K V v)).obj u) = 0 at h1
    rwa [one_smul] at h1
  obtain ⟨g, hg⟩ := iter_tauInvMap_ne_zero hA (m - 1)
    (projRep_isFiniteDim hA u) (tauInv_isFiniteDim hA (projRep_isFiniteDim hA v))
    (fun k hk => by
      rw [← Function.iterate_succ_apply tauInv]
      exact hnu_v (k + 1) (by omega)) hf₀
  have hgv : ((tauInv^[m - 1]) (tauInv (projRep K V v))) = ((tauInv^[m]) (projRep K V v)) := by
    have hm1 : (m - 1).succ = m := by omega
    rw [← Function.iterate_succ_apply tauInv, hm1]
  have hcast : ∀ {X A B : Rep K V} (he : A = B) (k : Hom X A), k ≠ 0 → (he ▸ k : Hom X B) ≠ 0 := by
    rintro X A _ rfl k hk; exact hk
  exact (hcast hgv g hg) (no_nonzero_from_inj hA hinj_u
    (iter_tauInv_isFiniteDim hA m (projRep_isFiniteDim hA v))
    (hnu_v m (Nat.lt_succ_self m)) (hgv ▸ g))

lemma all_nuInv_iter_proj_zero (hA : IsAcyclic V) (hC : IsConnectedQuiver V)
    (hInf : ¬ IsRepresentationFinite K V) :
    ∀ (n : ℕ) (v : V), (nuInv ((tauInv^[n]) (projRep K V v))).IsZero := by
  suffices hall : ∀ (m : ℕ) (v : V), ¬ ((tauInv^[m]) (projRep K V v)).IsZero from
    fun n v => nuInv_zero_of_iter_nonzero hA (hall (n + 1) v) n (Nat.lt_succ_self n)
  by_contra hnot
  simp only [not_forall, Classical.not_not] at hnot
  obtain ⟨m₀, v₀, hv₀⟩ := hnot
  have hev : ∀ u : V, ∃ m : ℕ, ((tauInv^[m]) (projRep K V u)).IsZero := fun u => by
    induction hC v₀ u with
    | refl => exact ⟨m₀, hv₀⟩
    | tail _ hstep ih =>
      rcases hstep with ⟨⟨a⟩⟩ | ⟨⟨b⟩⟩
      · exact propagate_fwd hA a ih
      · exact propagate_back hA b ih
  classical
  let mu : V → ℕ := fun u => Nat.find (hev u)
  let M : ℕ := (Finset.univ.sup mu) + 1
  have hmu_le : ∀ u : V, mu u < M := fun u =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))
  -- Every f.d. representation X satisfies (tau^[M] X).IsZero!
  have htauM : ∀ (X : Rep K V), X.IsFiniteDim → ((tau^[M]) X).IsZero := by
    intro X hX
    by_contra hnz
    simp only [Rep.IsZero, not_forall] at hnz
    obtain ⟨u, hu⟩ := hnz
    haveI : Nontrivial (((tau^[M]) X).obj u) := not_subsingleton_iff_nontrivial.mp hu
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : ((tau^[M]) X).obj u)
    let f₀ : Hom (projRep K V u) ((tau^[M]) X) :=
      indLift (LinearMap.toSpanSingleton K (((tau^[M]) X).obj u) x₀)
    have hf₀ : f₀ ≠ 0 := fun h0 => hx₀ <| by
      have h1 : f₀.app u (Finsupp.single .nil (1 : K)) = 0 :=
        congrArg (fun r => r.app u (Finsupp.single .nil (1 : K))) h0
      change (indLift (LinearMap.toSpanSingleton K (((tau^[M]) X).obj u) x₀)).app u
        (Finsupp.single .nil (1 : K)) = 0 at h1
      rwa [indLift_single, pathMap_nil, LinearMap.id_apply, LinearMap.toSpanSingleton_apply, one_smul] at h1
    have hmu_pos : 0 < mu u := Nat.pos_of_ne_zero fun h0 => by
      have hspec : ((tauInv^[mu u]) (projRep K V u)).IsZero := Nat.find_spec (hev u)
      rw [h0] at hspec
      exact projRep_not_isZero u hspec
    have hmu_lt := hmu_le u
    -- Propagate nonzero morphism r steps: Hom (tauInv^[r] P(u)) (tau^[M - r] X)
    have hstep : ∀ r : ℕ, r ≤ mu u - 1 →
        ∃ g : Hom ((tauInv^[r]) (projRep K V u)) ((tau^[M - r]) X), g ≠ 0 := by
      intro r hr
      induction r with
      | zero => exact ⟨f₀, hf₀⟩
      | succ r ih =>
        obtain ⟨g, hg⟩ := ih (by omega)
        have hMr : M - r = (M - (r + 1)) + 1 := by omega
        set Y := (tau^[M - (r + 1)]) X
        have hY : Y.IsFiniteDim := iter_tau_isFiniteDim hA (M - (r + 1)) hX
        have hτY : (tau^[M - r]) X = tau Y := by rw [hMr, Function.iterate_succ_apply']
        let g₁ : Hom ((tauInv^[r]) (projRep K V u)) (tau Y) := hτY ▸ g
        have hg₁ : g₁ ≠ 0 := by
          have hc : ∀ {A B C : Rep K V} (he : B = C) (k : Hom A B), k ≠ 0 → (he ▸ k : Hom A C) ≠ 0 :=
            by rintro A B _ rfl k hk; exact hk
          exact hc hτY g hg
        have hnuτY : (nuInv (tau Y)).IsZero := nuInv_tau_zero hA hY
        have hg' : tauInvMap g₁ ≠ 0 := fun h0 => hg₁ <|
          tauInvMap_injective hA (iter_tauInv_isFiniteDim hA r (projRep_isFiniteDim hA u))
            (tau_isFiniteDim hA hY) hnuτY (h0.trans (tauInvMap_zero _ _).symm)
        obtain ⟨k, vs, ⟨ed⟩⟩ := decomp_proj_and_tauInv_tau hA hY
        let emb : Hom (tauInv (tau Y)) Y := ed.invHom.comp (directSumInl _ _)
        have hemb : emb.Injective := fun w a b hab =>
          (Prod.mk.inj ((isoLinearEquiv (isoSymm ed) w).injective hab)).1
        rw [Function.iterate_succ_apply']
        refine ⟨emb.comp (tauInvMap g₁), fun h0 => hg' <| hom_ext fun w => LinearMap.ext fun z => ?_⟩
        exact hemb w ((LinearMap.congr_fun (congrArg (fun t => t.app w) h0) z).trans (map_zero _).symm)
    obtain ⟨g, hg⟩ := hstep (mu u - 1) le_rfl
    have hinj : IsInjective ((tauInv^[mu u - 1]) (projRep K V u)) :=
      isInjective_of_tauInv_zero hA
        (iter_tauInv_isFiniteDim hA (mu u - 1) (projRep_isFiniteDim hA u))
        (by have hm1 : (mu u - 1).succ = mu u := by omega
            rw [← Function.iterate_succ_apply' tauInv, hm1]; exact Nat.find_spec (hev u))
    have hpos_rem : M - (mu u - 1) = (M - mu u) + 1 := by omega
    have hnu_tgt : (nuInv ((tau^[M - (mu u - 1)]) X)).IsZero := by
      rw [hpos_rem, Function.iterate_succ_apply']
      exact nuInv_tau_zero hA (iter_tau_isFiniteDim hA (M - mu u) hX)
    exact hg (no_nonzero_from_inj hA hinj
      (iter_tau_isFiniteDim hA (M - (mu u - 1)) hX) hnu_tgt g)
  -- Deduce IsRepresentationFinite K V, contradicting hInf!
  apply hInf
  let idx := Fin M × V
  let eqv : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
  refine ⟨Fintype.card idx, fun i => (tauInv^[(eqv i).1.1]) (projRep K V (eqv i).2),
    fun X hX hXind => ?_⟩
  obtain ⟨k, ns, vs, hlt, ⟨e⟩⟩ := decomp_of_iter_tau_zero hA M hX (htauM X hX)
  -- An indecomposable finite direct sum must be isomorphic to one of its summands!
  have hpick : ∀ (k : ℕ) (F : Fin k → Rep K V) {Y : Rep K V},
      Y.IsIndecomposable → Nonempty (RepIso Y (piRep F)) →
      ∃ j : Fin k, Nonempty (RepIso Y (F j)) := by
    intro k
    induction k with
    | zero =>
      intro F Y hY ⟨eY⟩
      exact absurd ((iso_isZero_iff eY).2 (piRep_isZero_iff.2 fun i => Fin.elim0 i)) hY.1
    | succ k ih =>
      intro F Y hY ⟨eY⟩
      let esplit : RepIso (piRep F) (directSum (F 0) (piRep fun j : Fin k => F j.succ)) :=
        isoOfEquiv
          (fun w =>
            { toFun := fun g => (g 0, fun j => g j.succ)
              invFun := fun p i => Fin.cases p.1 p.2 i
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun g => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i
              right_inv := fun _ => rfl })
          (fun _ _ => rfl)
      rcases hY.2 _ _ ⟨isoTrans eY esplit⟩ with h0 | hrest
      · have hproj : RepIso (directSum (F 0) (piRep fun j : Fin k => F j.succ))
            (piRep fun j : Fin k => F j.succ) :=
          isoOfBijective (directSumSnd _ _)
            (fun w p₁ p₂ hp => Prod.ext (by haveI := h0 w; exact Subsingleton.elim _ _) hp)
            (fun _ y => ⟨(0, y), rfl⟩)
        obtain ⟨j, ⟨ej⟩⟩ := ih (fun j => F j.succ) hY ⟨isoTrans eY (isoTrans esplit hproj)⟩
        exact ⟨j.succ, ⟨ej⟩⟩
      · have hproj : RepIso (directSum (F 0) (piRep fun j : Fin k => F j.succ)) (F 0) :=
          isoOfBijective (directSumFst _ _)
            (fun w p₁ p₂ hp => Prod.ext hp (by haveI := hrest w; exact Subsingleton.elim _ _))
            (fun _ x => ⟨(x, 0), rfl⟩)
        exact ⟨0, ⟨isoTrans eY (isoTrans esplit hproj)⟩⟩
  obtain ⟨j, ⟨ej⟩⟩ := hpick k (fun i => (tauInv^[ns i]) (projRep K V (vs i))) hXind ⟨e⟩
  let s : idx := (⟨ns j, hlt j⟩, vs j)
  refine ⟨eqv.symm s, ?_⟩
  simpa [s] using (⟨ej⟩ : Nonempty (RepIso X ((tauInv^[ns j]) (projRep K V (vs j)))))

/-! ## Section 6: Fundamental exact sequence for `P(v)` and proof of `main` -/

abbrev InArrow (V : Type) [Quiver.{0} V] (v : V) := Σ y : V, y ⟶ v
abbrev OutArrow (V : Type) [Quiver.{0} V] (v : V) := Σ w : V, v ⟶ w

noncomputable instance inArrowFintype (v : V) : Fintype (InArrow V v) := Sigma.instFintype
noncomputable instance outArrowFintype (v : V) : Fintype (OutArrow V v) := Sigma.instFintype

noncomputable def singleNilLM (v : V) : K →ₗ[K] (Quiver.Path v v →₀ K) :=
  Finsupp.lsingle (.nil : Quiver.Path v v)

noncomputable def evalNilLM (v : V) : (Quiver.Path v v →₀ K) →ₗ[K] K :=
  Finsupp.lapply (R := K) (.nil : Quiver.Path v v)

noncomputable def precompArrowLM {v w : V} (b : v ⟶ w) (z : V) :
    (Quiver.Path w z →₀ K) →ₗ[K] (Quiver.Path v z →₀ K) :=
  Finsupp.lmapDomain K K fun q : Quiver.Path w z => (Quiver.Hom.toPath b).comp q

noncomputable def comapArrowLM {v w : V} (b : v ⟶ w) (z : V) :
    (Quiver.Path v z →₀ K) →ₗ[K] (Quiver.Path w z →₀ K) where
  toFun ζ := ζ.comapDomain (fun q => (Quiver.Hom.toPath b).comp q) (toPath_comp_injective b).injOn
  map_add' _ _ := Finsupp.ext fun _ => rfl
  map_smul' _ _ := Finsupp.ext fun _ => rfl

noncomputable def p0ProjTo [DecidableEq V] (v x : V)
    (p : (projRep K V v).obj x ×
      (piRep fun b : OutArrow V v => P0 (projRep K V b.1)).obj x) :
    (P0 (projRep K V v)).obj x :=
  fun z =>
    (if h : v = z then
      Eq.rec (motive := fun t _ => Quiver.Path t x →₀ (Quiver.Path v t →₀ K))
        (Finsupp.mapRange.linearMap (α := Quiver.Path v x) (singleNilLM (K := K) v) p.1) h
     else 0) +
    ∑ b : OutArrow V v,
      Finsupp.mapRange.linearMap (α := Quiver.Path z x) (precompArrowLM (K := K) b.2 z) (p.2 b z)

noncomputable def p0ProjDecompIso [DecidableEq V] (v : V) :
    RepIso (directSum (projRep K V v) (piRep fun b : OutArrow V v => P0 (projRep K V b.1)))
      (P0 (projRep K V v)) :=
  isoOfEquiv
    (fun x =>
      { toFun := p0ProjTo (K := K) v x
        invFun := fun η =>
          (Finsupp.mapRange.linearMap (α := Quiver.Path v x) (evalNilLM (K := K) v) (η v),
           fun b z => Finsupp.mapRange.linearMap (α := Quiver.Path z x)
             (comapArrowLM (K := K) b.2 z) (η z))
        map_add' := fun ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ => funext fun z => by
          show p0ProjTo v x (a₁ + a₂, r₁ + r₂) z =
            p0ProjTo v x (a₁, r₁) z + p0ProjTo v x (a₂, r₂) z
          unfold p0ProjTo
          have hsum : ∑ b : OutArrow V v,
              Finsupp.mapRange.linearMap (α := Quiver.Path z x)
                (precompArrowLM (K := K) b.2 z) (r₁ b z + r₂ b z) =
              (∑ b : OutArrow V v, Finsupp.mapRange.linearMap (α := Quiver.Path z x)
                (precompArrowLM (K := K) b.2 z) (r₁ b z)) +
              (∑ b : OutArrow V v, Finsupp.mapRange.linearMap (α := Quiver.Path z x)
                (precompArrowLM (K := K) b.2 z) (r₂ b z)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ => _root_.map_add _ _ _
          by_cases h : v = z
          · subst h; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
            have hm := (Finsupp.mapRange.linearMap (α := Quiver.Path v x)
              (singleNilLM (K := K) v)).map_add a₁ a₂
            exact (congrArg₂ (· + ·) hm hsum).trans (add_add_add_comm _ _ _ _)
          · rw [dif_neg h, dif_neg h, dif_neg h, zero_add, zero_add, zero_add]
            exact hsum
        map_smul' := fun c ⟨a, r⟩ => funext fun z => by
          show p0ProjTo v x (c • a, c • r) z = c • p0ProjTo v x (a, r) z
          unfold p0ProjTo
          have hsum : ∑ b : OutArrow V v,
              Finsupp.mapRange.linearMap (α := Quiver.Path z x)
                (precompArrowLM (K := K) b.2 z) (c • r b z) =
              c • ∑ b : OutArrow V v, Finsupp.mapRange.linearMap (α := Quiver.Path z x)
                (precompArrowLM (K := K) b.2 z) (r b z) := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun b _ => _root_.map_smul _ c (r b z)
          by_cases h : v = z
          · subst h; rw [dif_pos rfl, dif_pos rfl]
            have hm := (Finsupp.mapRange.linearMap (α := Quiver.Path v x)
              (singleNilLM (K := K) v)).map_smul c a
            exact (congrArg₂ (· + ·) hm hsum).trans (smul_add c _ _).symm
          · rw [dif_neg h, dif_neg h, zero_add, zero_add]
            exact hsum
        left_inv := fun ⟨ξ₀, ξr⟩ => Prod.ext
          (Finsupp.ext fun r => by
            have hadd : ∀ (A B : Quiver.Path v x →₀ (Quiver.Path v v →₀ K)),
                (A + B) r .nil = A r .nil + B r .nil := fun _ _ => rfl
            have hsum : ∀ (s : Finset (OutArrow V v))
                (φ : OutArrow V v → (Quiver.Path v x →₀ (Quiver.Path v v →₀ K))),
                (∑ b ∈ s, φ b) r .nil = ∑ b ∈ s, φ b r .nil := fun s φ => by
              classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]; rfl
            show (p0ProjTo v x (ξ₀, ξr) v r) .nil = ξ₀ r
            unfold p0ProjTo
            rw [dif_pos rfl]; refine ((hadd _ _).trans (congrArg₂ (· + ·) rfl (hsum Finset.univ _))).trans ?_
            have h1 : (Finsupp.mapRange.linearMap (α := Quiver.Path v x)
                (singleNilLM (K := K) v) ξ₀ r) .nil = ξ₀ r := Finsupp.single_eq_same
            rw [h1]
            refine add_eq_left.mpr (Finset.sum_eq_zero fun b _ => ?_)
            change (Finsupp.mapDomain (fun q => (Quiver.Hom.toPath b.2).comp q) (ξr b v r)) .nil = 0
            exact Finsupp.mapDomain_notin_range _ _ fun ⟨q, hq⟩ => toPath_comp_ne_nil b.2 q hq)
          (funext fun ⟨w₀, b₀⟩ => funext fun z => Finsupp.ext fun r => Finsupp.ext fun q => by
            have hadd : ∀ (A B : Quiver.Path z x →₀ (Quiver.Path v z →₀ K)),
                (A + B) r ((Quiver.Hom.toPath b₀).comp q) =
                  A r ((Quiver.Hom.toPath b₀).comp q) + B r ((Quiver.Hom.toPath b₀).comp q) :=
              fun _ _ => rfl
            have hsum : ∀ (s : Finset (OutArrow V v))
                (φ : OutArrow V v → (Quiver.Path z x →₀ (Quiver.Path v z →₀ K))),
                (∑ b ∈ s, φ b) r ((Quiver.Hom.toPath b₀).comp q) =
                  ∑ b ∈ s, φ b r ((Quiver.Hom.toPath b₀).comp q) := fun s φ => by
              classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]; rfl
            show (p0ProjTo v x (ξ₀, ξr) z r) ((Quiver.Hom.toPath b₀).comp q) = ξr ⟨w₀, b₀⟩ z r q
            unfold p0ProjTo
            refine ((hadd _ _).trans (congrArg₂ (· + ·) rfl (hsum Finset.univ _))).trans ?_
            have h0 : ((if h : v = z then
                Eq.rec (motive := fun t _ => Quiver.Path t x →₀ (Quiver.Path v t →₀ K))
                  (Finsupp.mapRange.linearMap (α := Quiver.Path v x) (singleNilLM (K := K) v) ξ₀) h
                else 0) r) ((Quiver.Hom.toPath b₀).comp q) = 0 := by
              by_cases h : v = z
              · subst h; rw [dif_pos rfl]
                exact Finsupp.single_eq_of_ne (toPath_comp_ne_nil b₀ q)
              · rw [dif_neg h]; rfl
            rw [h0, zero_add, Finset.sum_eq_single (⟨w₀, b₀⟩ : OutArrow V v)]
            · exact Finsupp.mapDomain_apply (toPath_comp_injective b₀) (ξr ⟨w₀, b₀⟩ z r) q
            · rintro ⟨w, b⟩ _ hne
              change (Finsupp.mapDomain (fun q' => (Quiver.Hom.toPath b).comp q')
                (ξr ⟨w, b⟩ z r)) ((Quiver.Hom.toPath b₀).comp q) = 0
              refine Finsupp.mapDomain_notin_range _ _ fun ⟨q', hq'⟩ => ?_
              obtain ⟨rfl, h2⟩ := Sigma.mk.inj (toPath_comp_sigma_eq hq'.symm)
              obtain ⟨rfl, _⟩ := Prod.mk.inj (eq_of_heq h2); exact hne rfl
            · intro h; exact absurd (Finset.mem_univ _) h)
        right_inv := fun η => funext fun z => Finsupp.ext fun r => Finsupp.ext fun p => by
          have hadd : ∀ (A B : Quiver.Path z x →₀ (Quiver.Path v z →₀ K)),
              (A + B) r p = A r p + B r p := fun _ _ => rfl
          have hsum : ∀ (s : Finset (OutArrow V v))
              (φ : OutArrow V v → (Quiver.Path z x →₀ (Quiver.Path v z →₀ K))),
              (∑ b ∈ s, φ b) r p = ∑ b ∈ s, φ b r p := fun s φ => by
            classical
            induction s using Finset.induction_on with
            | empty => rfl
            | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]; rfl
          unfold p0ProjTo
          dsimp only
          refine ((hadd _ _).trans (congrArg₂ (· + ·) rfl (hsum Finset.univ _))).trans ?_
          cases hp : pathHead p with
          | inl h =>
            have hz : v = z := h.down
            subst hz
            have hp0 : p = .nil := by
              have t := pathOfHead_pathHead p; rw [hp] at t; exact t.symm
            subst hp0
            rw [dif_pos rfl]
            have h1 : (Finsupp.single (.nil : Quiver.Path v v) (η v r .nil)) .nil = η v r .nil :=
              Finsupp.single_eq_same
            refine (congrArg₂ (· + ·) h1 (Finset.sum_eq_zero fun b _ => ?_)).trans (add_zero _)
            change (Finsupp.mapDomain (fun q => (Quiver.Hom.toPath b.2).comp q) _) .nil = 0
            exact Finsupp.mapDomain_notin_range _ _ fun ⟨q, hq⟩ => toPath_comp_ne_nil b.2 q hq
          | inr s =>
            rcases s with ⟨w₀, b₀, q₀⟩
            have hpe : p = (Quiver.Hom.toPath b₀).comp q₀ := by
              have t := pathOfHead_pathHead p; rw [hp] at t; exact t.symm
            subst hpe
            have h0 : ((if h : v = z then
                Eq.rec (motive := fun t _ => Quiver.Path t x →₀ (Quiver.Path v t →₀ K))
                  (Finsupp.mapRange.linearMap (α := Quiver.Path v x) (singleNilLM (K := K) v)
                    (Finsupp.mapRange.linearMap (α := Quiver.Path v x) (evalNilLM (K := K) v) (η v))) h
                else 0) r) ((Quiver.Hom.toPath b₀).comp q₀) = 0 := by
              by_cases h : v = z
              · subst h; rw [dif_pos rfl]
                exact Finsupp.single_eq_of_ne (toPath_comp_ne_nil b₀ q₀)
              · rw [dif_neg h]; rfl
            rw [h0, zero_add, Finset.sum_eq_single (⟨w₀, b₀⟩ : OutArrow V v)]
            · exact Finsupp.mapDomain_apply (toPath_comp_injective b₀) _ q₀
            · rintro ⟨w, b⟩ _ hne
              change (Finsupp.mapDomain (fun q => (Quiver.Hom.toPath b).comp q) _)
                ((Quiver.Hom.toPath b₀).comp q₀) = 0
              refine Finsupp.mapDomain_notin_range _ _ fun ⟨q, hq⟩ => ?_
              obtain ⟨rfl, h2⟩ := Sigma.mk.inj (toPath_comp_sigma_eq hq.symm)
              obtain ⟨rfl, _⟩ := Prod.mk.inj (eq_of_heq h2); exact hne rfl
            · intro h; exact absurd (Finset.mem_univ _) h })
    (fun c ⟨ξ₀, ξr⟩ => funext fun z => by
      let mc := (ind (K := K) ((projRep K V v).obj z) z).map c
      refine (mc.map_add _ _).trans (congrArg₂ (· + ·) ?_ ((_root_.map_sum mc _ Finset.univ).trans ?_))
      · by_cases h : v = z
        · subst h; rw [dif_pos rfl, dif_pos rfl]
          exact (mapRange_lmapDomain_comm (singleNilLM (K := K) v) _ ξ₀).symm
        · rw [dif_neg h, dif_neg h]; exact mc.map_zero
      · exact Finset.sum_congr rfl fun b _ =>
          (mapRange_lmapDomain_comm (precompArrowLM (K := K) b.2 z) _ (ξr b z)).symm)

noncomputable def q1ProjTo [DecidableEq V] (v x : V)
    (p : (piRep fun a : InArrow V v => projRep K V a.1).obj x ×
      (piRep fun b : OutArrow V v => Q1 (projRep K V b.1)).obj x) :
    (Q1 (projRep K V v)).obj x :=
  fun e =>
    (if h : v = e.2.1 then
      Eq.rec (motive := fun t _ => Quiver.Path e.1 x →₀ (Quiver.Path v t →₀ K))
        (Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x) (singleNilLM (K := K) v)
          (p.1 ⟨e.1, h ▸ e.2.2⟩)) h
     else 0) +
    ∑ b : OutArrow V v,
      Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x)
        (precompArrowLM (K := K) b.2 e.2.1) (p.2 b e)

noncomputable def q1ProjDecompIso [DecidableEq V] (v : V) :
    RepIso (directSum (piRep fun a : InArrow V v => projRep K V a.1)
                      (piRep fun b : OutArrow V v => Q1 (projRep K V b.1)))
      (Q1 (projRep K V v)) :=
  isoOfEquiv
    (fun x =>
      { toFun := q1ProjTo (K := K) v x
        invFun := fun η =>
          (fun a => Finsupp.mapRange.linearMap (α := Quiver.Path a.1 x)
             (evalNilLM (K := K) v) (η ⟨a.1, v, a.2⟩),
           fun b e => Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x)
             (comapArrowLM (K := K) b.2 e.2.1) (η e))
        map_add' := fun ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ => funext fun ⟨y, z, a⟩ => by
          show q1ProjTo v x (a₁ + a₂, r₁ + r₂) ⟨y, z, a⟩ =
            q1ProjTo v x (a₁, r₁) ⟨y, z, a⟩ + q1ProjTo v x (a₂, r₂) ⟨y, z, a⟩
          unfold q1ProjTo
          have hsum : ∑ b : OutArrow V v,
              Finsupp.mapRange.linearMap (α := Quiver.Path y x)
                (precompArrowLM (K := K) b.2 z) (r₁ b ⟨y, z, a⟩ + r₂ b ⟨y, z, a⟩) =
              (∑ b : OutArrow V v, Finsupp.mapRange.linearMap (α := Quiver.Path y x)
                (precompArrowLM (K := K) b.2 z) (r₁ b ⟨y, z, a⟩)) +
              (∑ b : OutArrow V v, Finsupp.mapRange.linearMap (α := Quiver.Path y x)
                (precompArrowLM (K := K) b.2 z) (r₂ b ⟨y, z, a⟩)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ => _root_.map_add _ _ _
          by_cases h : v = z
          · subst h; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
            have hm := (Finsupp.mapRange.linearMap (α := Quiver.Path y x)
              (singleNilLM (K := K) v)).map_add (a₁ ⟨y, a⟩) (a₂ ⟨y, a⟩)
            exact (congrArg₂ (· + ·) hm hsum).trans (add_add_add_comm _ _ _ _)
          · rw [dif_neg h, dif_neg h, dif_neg h, zero_add, zero_add, zero_add]; exact hsum
        map_smul' := fun c ⟨a₀, r⟩ => funext fun ⟨y, z, a⟩ => by
          show q1ProjTo v x (c • a₀, c • r) ⟨y, z, a⟩ =
            c • q1ProjTo v x (a₀, r) ⟨y, z, a⟩
          unfold q1ProjTo
          have hsum : ∑ b : OutArrow V v,
              Finsupp.mapRange.linearMap (α := Quiver.Path y x)
                (precompArrowLM (K := K) b.2 z) (c • r b ⟨y, z, a⟩) =
              c • ∑ b : OutArrow V v, Finsupp.mapRange.linearMap (α := Quiver.Path y x)
                (precompArrowLM (K := K) b.2 z) (r b ⟨y, z, a⟩) := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun b _ => _root_.map_smul _ c (r b ⟨y, z, a⟩)
          by_cases h : v = z
          · subst h; rw [dif_pos rfl, dif_pos rfl]
            have hm := (Finsupp.mapRange.linearMap (α := Quiver.Path y x)
              (singleNilLM (K := K) v)).map_smul c (a₀ ⟨y, a⟩)
            exact (congrArg₂ (· + ·) hm hsum).trans (smul_add c _ _).symm
          · rw [dif_neg h, dif_neg h, zero_add, zero_add]; exact hsum
        left_inv := fun ⟨α₀, αr⟩ => Prod.ext
          (funext fun ⟨y, a⟩ => Finsupp.ext fun r => by
            have hadd : ∀ (A B : Quiver.Path y x →₀ (Quiver.Path v v →₀ K)),
                (A + B) r .nil = A r .nil + B r .nil := fun _ _ => rfl
            have hsum : ∀ (s : Finset (OutArrow V v))
                (φ : OutArrow V v → (Quiver.Path y x →₀ (Quiver.Path v v →₀ K))),
                (∑ b ∈ s, φ b) r .nil = ∑ b ∈ s, φ b r .nil := fun s φ => by
              classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]; rfl
            show (q1ProjTo v x (α₀, αr) ⟨y, v, a⟩ r) .nil = α₀ ⟨y, a⟩ r
            unfold q1ProjTo
            rw [dif_pos rfl]; refine ((hadd _ _).trans (congrArg₂ (· + ·) rfl (hsum Finset.univ _))).trans ?_
            have h1 : (Finsupp.mapRange.linearMap (α := Quiver.Path y x)
                (singleNilLM (K := K) v) (α₀ ⟨y, a⟩) r) .nil = α₀ ⟨y, a⟩ r :=
              Finsupp.single_eq_same
            rw [h1]
            refine add_eq_left.mpr (Finset.sum_eq_zero fun b _ => ?_)
            change (Finsupp.mapDomain (fun q => (Quiver.Hom.toPath b.2).comp q)
              (αr b ⟨y, v, a⟩ r)) .nil = 0
            exact Finsupp.mapDomain_notin_range _ _ fun ⟨q, hq⟩ => toPath_comp_ne_nil b.2 q hq)
          (funext fun ⟨w₀, b₀⟩ => funext fun ⟨y, z, a⟩ => Finsupp.ext fun r => Finsupp.ext fun q => by
            have hadd : ∀ (A B : Quiver.Path y x →₀ (Quiver.Path v z →₀ K)),
                (A + B) r ((Quiver.Hom.toPath b₀).comp q) =
                  A r ((Quiver.Hom.toPath b₀).comp q) + B r ((Quiver.Hom.toPath b₀).comp q) :=
              fun _ _ => rfl
            have hsum : ∀ (s : Finset (OutArrow V v))
                (φ : OutArrow V v → (Quiver.Path y x →₀ (Quiver.Path v z →₀ K))),
                (∑ b ∈ s, φ b) r ((Quiver.Hom.toPath b₀).comp q) =
                  ∑ b ∈ s, φ b r ((Quiver.Hom.toPath b₀).comp q) := fun s φ => by
              classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]; rfl
            show (q1ProjTo v x (α₀, αr) ⟨y, z, a⟩ r) ((Quiver.Hom.toPath b₀).comp q) =
              αr ⟨w₀, b₀⟩ ⟨y, z, a⟩ r q
            unfold q1ProjTo
            refine ((hadd _ _).trans (congrArg₂ (· + ·) rfl (hsum Finset.univ _))).trans ?_
            have h0 : ((if h : v = z then
                Eq.rec (motive := fun t _ => Quiver.Path y x →₀ (Quiver.Path v t →₀ K))
                  (Finsupp.mapRange.linearMap (α := Quiver.Path y x)
                    (singleNilLM (K := K) v) (α₀ ⟨y, h ▸ a⟩)) h
                else 0) r) ((Quiver.Hom.toPath b₀).comp q) = 0 := by
              by_cases h : v = z
              · subst h; rw [dif_pos rfl]
                exact Finsupp.single_eq_of_ne (toPath_comp_ne_nil b₀ q)
              · rw [dif_neg h]; rfl
            rw [h0, zero_add, Finset.sum_eq_single (⟨w₀, b₀⟩ : OutArrow V v)]
            · exact Finsupp.mapDomain_apply (toPath_comp_injective b₀) (αr ⟨w₀, b₀⟩ ⟨y, z, a⟩ r) q
            · rintro ⟨w, b⟩ _ hne
              change (Finsupp.mapDomain (fun q' => (Quiver.Hom.toPath b).comp q')
                (αr ⟨w, b⟩ ⟨y, z, a⟩ r)) ((Quiver.Hom.toPath b₀).comp q) = 0
              refine Finsupp.mapDomain_notin_range _ _ fun ⟨q', hq'⟩ => ?_
              obtain ⟨rfl, h2⟩ := Sigma.mk.inj (toPath_comp_sigma_eq hq'.symm)
              obtain ⟨rfl, _⟩ := Prod.mk.inj (eq_of_heq h2); exact hne rfl
            · intro h; exact absurd (Finset.mem_univ _) h)
        right_inv := fun η => funext fun ⟨y, z, a⟩ => Finsupp.ext fun r => Finsupp.ext fun p => by
          have hadd : ∀ (A B : Quiver.Path y x →₀ (Quiver.Path v z →₀ K)),
              (A + B) r p = A r p + B r p := fun _ _ => rfl
          have hsum : ∀ (s : Finset (OutArrow V v))
              (φ : OutArrow V v → (Quiver.Path y x →₀ (Quiver.Path v z →₀ K))),
              (∑ b ∈ s, φ b) r p = ∑ b ∈ s, φ b r p := fun s φ => by
            classical
            induction s using Finset.induction_on with
            | empty => rfl
            | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]; rfl
          unfold q1ProjTo
          dsimp only
          refine ((hadd _ _).trans (congrArg₂ (· + ·) rfl (hsum Finset.univ _))).trans ?_
          cases hp : pathHead p with
          | inl h =>
            have hz : v = z := h.down
            subst hz
            have hp0 : p = .nil := by
              have t := pathOfHead_pathHead p; rw [hp] at t; exact t.symm
            subst hp0
            rw [dif_pos rfl]
            have h1 : (Finsupp.single (.nil : Quiver.Path v v) (η ⟨y, v, a⟩ r .nil)) .nil =
                η ⟨y, v, a⟩ r .nil := Finsupp.single_eq_same
            refine (congrArg₂ (· + ·) h1 (Finset.sum_eq_zero fun b _ => ?_)).trans (add_zero _)
            change (Finsupp.mapDomain (fun q => (Quiver.Hom.toPath b.2).comp q) _) .nil = 0
            exact Finsupp.mapDomain_notin_range _ _ fun ⟨q, hq⟩ => toPath_comp_ne_nil b.2 q hq
          | inr s =>
            rcases s with ⟨w₀, b₀, q₀⟩
            have hpe : p = (Quiver.Hom.toPath b₀).comp q₀ := by
              have t := pathOfHead_pathHead p; rw [hp] at t; exact t.symm
            subst hpe
            have h0 : ((if h : v = z then
                Eq.rec (motive := fun t _ => Quiver.Path y x →₀ (Quiver.Path v t →₀ K))
                  (Finsupp.mapRange.linearMap (α := Quiver.Path y x) (singleNilLM (K := K) v)
                    (Finsupp.mapRange.linearMap (α := Quiver.Path y x)
                      (evalNilLM (K := K) v) (η ⟨y, v, h ▸ a⟩))) h
                else 0) r) ((Quiver.Hom.toPath b₀).comp q₀) = 0 := by
              by_cases h : v = z
              · subst h; rw [dif_pos rfl]
                exact Finsupp.single_eq_of_ne (toPath_comp_ne_nil b₀ q₀)
              · rw [dif_neg h]; rfl
            rw [h0, zero_add, Finset.sum_eq_single (⟨w₀, b₀⟩ : OutArrow V v)]
            · exact Finsupp.mapDomain_apply (toPath_comp_injective b₀) _ q₀
            · rintro ⟨w, b⟩ _ hne
              change (Finsupp.mapDomain (fun q => (Quiver.Hom.toPath b).comp q) _)
                ((Quiver.Hom.toPath b₀).comp q₀) = 0
              refine Finsupp.mapDomain_notin_range _ _ fun ⟨q, hq⟩ => ?_
              obtain ⟨rfl, h2⟩ := Sigma.mk.inj (toPath_comp_sigma_eq hq.symm)
              obtain ⟨rfl, _⟩ := Prod.mk.inj (eq_of_heq h2); exact hne rfl
            · intro h; exact absurd (Finset.mem_univ _) h })
    (fun c ⟨α₀, αr⟩ => funext fun ⟨y, z, a⟩ => by
      let mc := (ind (K := K) ((projRep K V v).obj z) y).map c
      refine (mc.map_add _ _).trans (congrArg₂ (· + ·) ?_ ((_root_.map_sum mc _ Finset.univ).trans ?_))
      · by_cases h : v = z
        · subst h; rw [dif_pos rfl, dif_pos rfl]
          exact (mapRange_lmapDomain_comm (singleNilLM (K := K) v) _ (α₀ ⟨y, a⟩)).symm
        · rw [dif_neg h, dif_neg h]; exact mc.map_zero
      · exact Finset.sum_congr rfl fun b _ =>
          (mapRange_lmapDomain_comm (precompArrowLM (K := K) b.2 z) _ (αr b ⟨y, z, a⟩)).symm)

/-- For every vertex `v`, when all `P(u)` satisfy `ν⁻¹ P(u) = 0`, we have a short exact sequence
`0 → P(v) → (⨁_{a : y → v} P(y)) ⊕ (⨁_{b : v → w} τ⁻ P(w)) → τ⁻ P(v) → 0`. -/
lemma proj_fundamental_exact (hA : IsAcyclic V)
    (hnu : ∀ u : V, (nuInv (projRep K V u)).IsZero) (v : V) :
    ∃ (f : Hom (projRep K V v)
        (directSum (piRep fun a : InArrow V v => projRep K V a.1)
                   (piRep fun b : OutArrow V v => tauInv (projRep K V b.1))))
      (g : Hom (directSum (piRep fun a : InArrow V v => projRep K V a.1)
                          (piRep fun b : OutArrow V v => tauInv (projRep K V b.1)))
               (tauInv (projRep K V v))),
      ShortExact f g := by
  classical
  let Drest := piRep fun b : OutArrow V v => P0 (projRep K V b.1)
  let Crest := piRep fun b : OutArrow V v => Q1 (projRep K V b.1)
  let Cin := piRep fun a : InArrow V v => projRep K V a.1
  let Cout := piRep fun b : OutArrow V v => tauInv (projRep K V b.1)
  let eD : RepIso (directSum (projRep K V v) Drest) (P0 (projRep K V v)) :=
    p0ProjDecompIso (K := K) v
  let eC : RepIso (directSum Cin Crest) (Q1 (projRep K V v)) :=
    q1ProjDecompIso (K := K) v
  let Φ : Hom (directSum (projRep K V v) Drest) (directSum Cin Crest) :=
    eC.invHom.comp ((phiMap (projRep K V v)).comp eD.toHom)
  have hΦ_inj : Φ.Injective := fun x p₁ p₂ hp =>
    (isoLinearEquiv eD x).injective <| phiMap_injective_of_nuInv_zero (hnu v) x <|
      (isoLinearEquiv eC x).symm.injective hp
  let Φr : Hom Drest Crest := piMap fun b => phiMap (projRep K V b.1)
  have hΦ_rest : ∀ (x : V) (ξr : Drest.obj x), Φ.app x (0, ξr) = (0, Φr.app x ξr) := by
    intro x ξr
    have hcomp : ∀ (b : OutArrow V v) (e : Arrow V),
        Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x) (precompArrowLM (K := K) b.2 e.2.1)
          ((phiMap (projRep K V b.1)).app x (ξr b) e) =
        ((indPrecomp (K := K) (W := (projRep K V v).obj e.2.1) e.2.2).app x
          (Finsupp.mapRange.linearMap (α := Quiver.Path e.2.1 x) (precompArrowLM (K := K) b.2 e.2.1) (ξr b e.2.1)) :
          (ind (K := K) ((projRep K V v).obj e.2.1) e.1).obj x) -
        (indMapLinear e.1 ((projRep K V v).map e.2.2)).app x
          (Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x) (precompArrowLM (K := K) b.2 e.1) (ξr b e.1)) := by
      intro ⟨w, b⟩ ⟨y, z, c⟩
      change (Finsupp.mapRange.linearMap (α := Quiver.Path y x) (precompArrowLM (K := K) b z))
          (((phiMap (projRep K V w)).app x (ξr ⟨w, b⟩)) ⟨y, z, c⟩) = _
      rw [phiMap_app]
      have hms := _root_.map_sub (Finsupp.mapRange.linearMap (α := Quiver.Path y x)
        (precompArrowLM (K := K) b z))
        (((indPrecomp (K := K) (W := (projRep K V w).obj z) c).app x (ξr ⟨w, b⟩ z)) :
          Quiver.Path y x →₀ (Quiver.Path w z →₀ K))
        (((indMapLinear y ((projRep K V w).map c)).app x (ξr ⟨w, b⟩ y)) :
          Quiver.Path y x →₀ (Quiver.Path w z →₀ K))
      refine hms.trans ?_
      congr 1
      · let L1 := Finsupp.mapRange.linearMap (α := Quiver.Path y x) (precompArrowLM (K := K) b z)
        let L2 := Finsupp.mapRange.linearMap (α := Quiver.Path z x) (precompArrowLM (K := K) b z)
        exact Finsupp.induction_linear (ξr ⟨w, b⟩ z : Quiver.Path z x →₀ (Quiver.Path w z →₀ K))
          ((congrArg L1 (((indPrecomp (K := K) c).app x).map_zero)).trans
            (L1.map_zero.trans (((indPrecomp (K := K) c).app x).map_zero.symm.trans
              (congrArg ((indPrecomp (K := K) c).app x) L2.map_zero.symm))))
          (fun u t hu ht =>
            (congrArg L1 (((indPrecomp (K := K) c).app x).map_add u t)).trans
              ((L1.map_add _ _).trans ((congrArg₂ (· + ·) hu ht).trans
                ((((indPrecomp (K := K) c).app x).map_add (L2 u) (L2 t)).symm.trans
                  (congrArg ((indPrecomp (K := K) c).app x) (L2.map_add u t).symm)))))
          fun r ζ => by
            have h1 : L1 (((indPrecomp (K := K) c).app x) (Finsupp.single r ζ)) =
                Finsupp.single ((Quiver.Hom.toPath c).comp r) (precompArrowLM (K := K) b z ζ) :=
              (congrArg L1 (indPrecomp_single c r ζ)).trans (Finsupp.mapRange_single (hf := (precompArrowLM (K := K) b z).map_zero))
            have h2 : ((indPrecomp (K := K) c).app x) (L2 (Finsupp.single r ζ)) =
                Finsupp.single ((Quiver.Hom.toPath c).comp r) (precompArrowLM (K := K) b z ζ) :=
              (congrArg ((indPrecomp (K := K) c).app x) (Finsupp.mapRange_single (hf := (precompArrowLM (K := K) b z).map_zero))).trans
                (indPrecomp_single c r _)
            exact h1.trans h2.symm
      · let L := Finsupp.mapRange.linearMap (α := Quiver.Path y x) (precompArrowLM (K := K) b z)
        let Ly := Finsupp.mapRange.linearMap (α := Quiver.Path y x) (precompArrowLM (K := K) b y)
        refine Finsupp.induction_linear (ξr ⟨w, b⟩ y : Quiver.Path y x →₀ (Quiver.Path w y →₀ K))
          ((congrArg L (((indMapLinear y ((projRep K V w).map c)).app x).map_zero)).trans
            (L.map_zero.trans (((indMapLinear y ((projRep K V v).map c)).app x).map_zero.symm.trans
              (congrArg ((indMapLinear y ((projRep K V v).map c)).app x) Ly.map_zero.symm))))
          (fun u t hu ht =>
            (congrArg L (((indMapLinear y ((projRep K V w).map c)).app x).map_add u t)).trans
              ((L.map_add _ _).trans ((congrArg₂ (· + ·) hu ht).trans
                ((((indMapLinear y ((projRep K V v).map c)).app x).map_add (Ly u) (Ly t)).symm.trans
                  (congrArg ((indMapLinear y ((projRep K V v).map c)).app x) (Ly.map_add u t).symm)))))
          fun r ζ => ?_
        have h1 : L (((indMapLinear y ((projRep K V w).map c)).app x) (Finsupp.single r ζ)) =
            Finsupp.single r (precompArrowLM (K := K) b z (((projRep K V w).map c) ζ)) :=
          (congrArg L (indMapLinear_single y ((projRep K V w).map c) r ζ)).trans
            (Finsupp.mapRange_single (hf := (precompArrowLM (K := K) b z).map_zero))
        have h2 : ((indMapLinear y ((projRep K V v).map c)).app x) (Ly (Finsupp.single r ζ)) =
            Finsupp.single r (((projRep K V v).map c) (precompArrowLM (K := K) b y ζ)) :=
          (congrArg ((indMapLinear y ((projRep K V v).map c)).app x) (Finsupp.mapRange_single (hf := (precompArrowLM (K := K) b y).map_zero))).trans
            (indMapLinear_single y ((projRep K V v).map c) r _)
        refine h1.trans ((congrArg (Finsupp.single r) ?_).trans h2.symm)
        exact Finsupp.induction_linear (ζ : Quiver.Path w y →₀ K)
          ((congrArg (precompArrowLM (K := K) b z) ((projRep K V w).map c).map_zero).trans
            ((precompArrowLM (K := K) b z).map_zero.trans
              (((projRep K V v).map c).map_zero.symm.trans
                (congrArg ((projRep K V v).map c) (precompArrowLM (K := K) b y).map_zero.symm))))
          (fun u t hu ht =>
            (congrArg (precompArrowLM (K := K) b z) (((projRep K V w).map c).map_add u t)).trans
              (((precompArrowLM (K := K) b z).map_add _ _).trans
                ((congrArg₂ (· + ·) hu ht).trans
                  ((((projRep K V v).map c).map_add _ _).symm.trans
                    (congrArg ((projRep K V v).map c)
                      (((precompArrowLM (K := K) b y).map_add u t).symm))))))
          fun q m => by
            change Finsupp.mapDomain (fun s => (Quiver.Hom.toPath b).comp s)
                (Finsupp.mapDomain (fun s => s.cons c) (Finsupp.single q m)) =
              Finsupp.mapDomain (fun s => s.cons c)
                (Finsupp.mapDomain (fun s => (Quiver.Hom.toPath b).comp s) (Finsupp.single q m))
            rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
              Finsupp.mapDomain_single, Quiver.Path.comp_cons]
    have hphiD : (phiMap (projRep K V v)).app x (eD.toHom.app x (0, ξr)) =
        eC.toHom.app x (0, Φr.app x ξr) := funext fun e => by
      have hD0 : ∀ z, eD.toHom.app x (0, ξr) z = ∑ b : OutArrow V v,
          (Finsupp.mapRange.linearMap (α := Quiver.Path z x) (precompArrowLM (K := K) b.2 z) (ξr b z) :
            (ind (K := K) ((projRep K V v).obj z) z).obj x) :=
        fun z => by
          show p0ProjTo v x (0, ξr) z = _; unfold p0ProjTo
          by_cases h : v = z
          · subst h; rw [dif_pos rfl]
            change Finsupp.mapRange.linearMap _ (0 : Quiver.Path v x →₀ K) + _ = _
            rw [map_zero, zero_add]
          · rw [dif_neg h, zero_add]
      have hC0 : eC.toHom.app x (0, Φr.app x ξr) e = ∑ b : OutArrow V v,
          (Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x) (precompArrowLM (K := K) b.2 e.2.1)
            ((phiMap (projRep K V b.1)).app x (ξr b) e) :
            (ind (K := K) ((projRep K V v).obj e.2.1) e.1).obj x) := by
        rcases e with ⟨ey, ez, ec⟩
        show q1ProjTo v x (0, Φr.app x ξr) ⟨ey, ez, ec⟩ = _; unfold q1ProjTo
        by_cases h : v = ez
        · subst h; rw [dif_pos rfl]
          have hz0 : Finsupp.mapRange.linearMap (α := Quiver.Path ey x)
              (singleNilLM (K := K) v) (0 : Quiver.Path ey x →₀ K) = 0 :=
            (Finsupp.mapRange.linearMap (α := Quiver.Path ey x) (singleNilLM (K := K) v)).map_zero
          exact (congrArg₂ (· + ·) hz0 rfl).trans (zero_add _)
        · rw [dif_neg h]; exact zero_add _
      rw [phiMap_app, hD0 e.2.1, hD0 e.1, hC0]
      have hs1 := _root_.map_sum ((indPrecomp (K := K) (W := (projRep K V v).obj e.2.1) e.2.2).app x)
        (fun b : OutArrow V v => (Finsupp.mapRange.linearMap (α := Quiver.Path e.2.1 x)
          (precompArrowLM (K := K) b.2 e.2.1) (ξr b e.2.1) :
          (ind (K := K) ((projRep K V v).obj e.2.1) e.2.1).obj x)) Finset.univ
      have hs2 := _root_.map_sum ((indMapLinear e.1 ((projRep K V v).map e.2.2)).app x)
        (fun b : OutArrow V v => (Finsupp.mapRange.linearMap (α := Quiver.Path e.1 x)
          (precompArrowLM (K := K) b.2 e.1) (ξr b e.1) :
          (ind (K := K) ((projRep K V v).obj e.1) e.1).obj x)) Finset.univ
      refine (congrArg₂ (· - ·) hs1 hs2).trans ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => (hcomp b e).symm
    change eC.invHom.app x ((phiMap (projRep K V v)).app x (eD.toHom.app x (0, ξr))) = _
    rw [hphiD]
    exact congrArg (fun r => r.app x ((0, Φr.app x ξr) : (directSum Cin Crest).obj x)) eC.left_inv
  let qRest : Hom Crest Cout := piMap fun b => cokerProj (phiMap (projRep K V b.1))
  let qCC : Hom (directSum Cin Crest) (directSum Cin Cout) :=
    (directSumInl Cin Cout).comp (directSumFst Cin Crest) +
      (directSumInr Cin Cout).comp (qRest.comp (directSumSnd Cin Crest))
  let f : Hom (projRep K V v) (directSum Cin Cout) :=
    qCC.comp (Φ.comp (directSumInl (projRep K V v) Drest))
  let gIn : Hom Cin (tauInv (projRep K V v)) :=
    (cokerProj (phiMap (projRep K V v))).comp (eC.toHom.comp (directSumInl Cin Crest))
  have hker_g : ∀ (b : OutArrow V v) (x : V),
      LinearMap.range ((phiMap (projRep K V b.1)).app x) ≤
      LinearMap.ker (((cokerProj (phiMap (projRep K V v))).comp
        (eC.toHom.comp ((directSumInr Cin Crest).comp (piIncl _ b)))).app x) := by
    rintro b x _ ⟨ζ, rfl⟩
    change (cokerProj (phiMap (projRep K V v))).app x
      (eC.toHom.app x (0, (piIncl _ b).app x ((phiMap (projRep K V b.1)).app x ζ))) = 0
    have h1 : (piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x
        ((phiMap (projRep K V b.1)).app x ζ) =
        Φr.app x ((piIncl (fun b : OutArrow V v => P0 (projRep K V b.1)) b).app x ζ) :=
      funext fun b' => by
        change (piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x _ b' =
          (phiMap (projRep K V b'.1)).app x
            ((piIncl (fun b : OutArrow V v => P0 (projRep K V b.1)) b).app x ζ b')
        by_cases hb : b' = b
        · subst hb; rw [piIncl_same, piIncl_same]
        · rw [piIncl_ne _ hb, piIncl_ne _ hb, map_zero]
    rw [h1]
    have h2 : (0, Φr.app x ((piIncl (fun b : OutArrow V v => P0 (projRep K V b.1)) b).app x ζ)) =
        Φ.app x (0, (piIncl (fun b : OutArrow V v => P0 (projRep K V b.1)) b).app x ζ) :=
      (hΦ_rest x _).symm
    rw [h2]
    let y := (phiMap (projRep K V v)).app x
      (eD.toHom.app x (0, (piIncl (fun b : OutArrow V v => P0 (projRep K V b.1)) b).app x ζ))
    have t : eC.toHom.app x (eC.invHom.app x y) = y :=
      LinearMap.congr_fun (congrArg (fun r => r.app x) eC.right_inv) y
    exact (congrArg ((cokerProj (phiMap (projRep K V v))).app x) t).trans
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩)
  let gOut : Hom Cout (tauInv (projRep K V v)) :=
    piDesc fun b =>
      { app := fun x => Submodule.liftQ _ _ (hker_g b x)
        naturality := fun a => LinearMap.ext fun q => by
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
          exact hom_nat_apply ((cokerProj (phiMap (projRep K V v))).comp
            (eC.toHom.comp ((directSumInr Cin Crest).comp (piIncl _ b)))) a y }
  let g : Hom (directSum Cin Cout) (tauInv (projRep K V v)) :=
    gIn.comp (directSumFst Cin Cout) + gOut.comp (directSumSnd Cin Cout)
  have hgq : g.comp qCC = (cokerProj (phiMap (projRep K V v))).comp eC.toHom := by
    refine hom_ext fun x => LinearMap.ext fun ⟨α₀, αr⟩ => ?_
    have hqCC_app : ∀ (x : V) (p : Cin.obj x × Crest.obj x),
        qCC.app x p = (p.1, fun b => Submodule.Quotient.mk (p.2 b)) := fun x ⟨u, w⟩ =>
      Prod.ext (add_zero u) (zero_add _)
    have hαr : αr = ∑ b : OutArrow V v,
        (piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x (αr b) :=
      funext fun b' => by
        have hpa : (∑ b : OutArrow V v,
            (piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x (αr b)) b' =
            ∑ b : OutArrow V v,
              (piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x (αr b) b' :=
          Finset.sum_apply b' _ _
        rw [hpa, Finset.sum_eq_single b']
        · exact (piIncl_same (fun b : OutArrow V v => Q1 (projRep K V b.1)) b' x (αr b')).symm
        · intro b _ hb; exact piIncl_ne (fun b : OutArrow V v => Q1 (projRep K V b.1)) hb.symm x (αr b)
        · intro h; exact absurd (Finset.mem_univ _) h
    have hpair : ((α₀, αr) : (directSum Cin Crest).obj x) =
        (directSumInl Cin Crest).app x α₀ +
        ∑ b : OutArrow V v, (directSumInr Cin Crest).app x
          ((piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x (αr b)) :=
      Prod.ext
        (by
          have hfst : ∀ (s : Finset (OutArrow V v)) (φ : OutArrow V v → (directSum Cin Crest).obj x),
              (∑ b ∈ s, φ b).1 = ∑ b ∈ s, (φ b).1 := fun s φ => by
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
          show α₀ = α₀ + (∑ b : OutArrow V v, (directSumInr Cin Crest).app x
            ((piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x (αr b))).1
          rw [hfst]
          have hz0 : (∑ b : OutArrow V v, ((directSumInr Cin Crest).app x
              ((piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x (αr b))).1) = 0 :=
            Finset.sum_eq_zero fun _ _ => rfl
          rw [hz0, add_zero])
        (by
          have hsnd : ∀ (s : Finset (OutArrow V v)) (φ : OutArrow V v → (directSum Cin Crest).obj x),
              (∑ b ∈ s, φ b).2 = ∑ b ∈ s, (φ b).2 := fun s φ => by
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
          show αr = 0 + (∑ b : OutArrow V v, (directSumInr Cin Crest).app x
            ((piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x (αr b))).2
          rw [zero_add, hsnd]; exact hαr)
    change g.app x (qCC.app x (α₀, αr)) = (cokerProj (phiMap (projRep K V v))).app x (eC.toHom.app x (α₀, αr))
    rw [hqCC_app]
    let qv : Cout.obj x := fun b => Submodule.Quotient.mk (αr b)
    change gIn.app x α₀ + gOut.app x qv = _
    have hgOut : gOut.app x qv = ∑ b : OutArrow V v,
        (cokerProj (phiMap (projRep K V v))).app x (eC.toHom.app x
          ((directSumInr Cin Crest).app x
            ((piIncl (fun b : OutArrow V v => Q1 (projRep K V b.1)) b).app x (αr b)))) := by
      dsimp only [gOut, piDesc]
      rw [sum_hom_app, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hgOut]
    conv_rhs => rw [hpair, map_add, map_add, map_sum, map_sum]
    rfl
  have hqCC_app : ∀ (x : V) (p : Cin.obj x × Crest.obj x),
      qCC.app x p = (p.1, fun b => Submodule.Quotient.mk (p.2 b)) := fun x ⟨u, w⟩ =>
    Prod.ext (add_zero u) (zero_add _)
  have hqCC_surj : qCC.Surjective := fun x ⟨α₀, q⟩ => by
    choose αr hαr using fun b => Submodule.mkQ_surjective _ (q b)
    exact ⟨(α₀, αr), (hqCC_app x (α₀, αr)).trans (Prod.ext rfl (funext hαr))⟩
  have hqCC_ker : ∀ (x : V) (p : Cin.obj x × Crest.obj x),
      qCC.app x p = 0 ↔ ∃ ξr : Drest.obj x, p = (0, Φr.app x ξr) := by
    intro x ⟨α₀, αr⟩
    rw [hqCC_app]
    change (α₀, fun b => Submodule.Quotient.mk (αr b)) = (0, 0) ↔ _
    rw [Prod.mk.injEq]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨ξr, h⟩ => ?_⟩
    · subst h1
      choose ξr hξr using fun b => (Submodule.Quotient.mk_eq_zero _).mp (congrFun h2 b)
      exact ⟨ξr, Prod.ext rfl (funext hξr).symm⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, funext fun b => (Submodule.Quotient.mk_eq_zero _).mpr ⟨ξr b, rfl⟩⟩
  refine ⟨f, g, fun x ξ₁ ξ₂ hξ => ?_, fun x t => ?_, fun x => ?_⟩
  · have hq0 : qCC.app x (Φ.app x (ξ₁ - ξ₂, 0)) = 0 := by
      have hf1 : f.app x (ξ₁ - ξ₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hξ
      exact hf1
    obtain ⟨ξr, hξr⟩ := (hqCC_ker x _).1 hq0
    have hfe : Φ.app x (ξ₁ - ξ₂, 0) = Φ.app x (0, ξr) := hξr.trans (hΦ_rest x ξr).symm
    exact sub_eq_zero.mp (Prod.mk.inj (hΦ_inj x hfe)).1
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ t
    refine ⟨qCC.app x (eC.invHom.app x y), ?_⟩
    have t1 : g.app x (qCC.app x (eC.invHom.app x y)) =
        (cokerProj (phiMap (projRep K V v))).app x (eC.toHom.app x (eC.invHom.app x y)) :=
      congrArg (fun r => r.app x (eC.invHom.app x y)) hgq
    have t2 : eC.toHom.app x (eC.invHom.app x y) = y :=
      congrArg (fun r => r.app x y) eC.right_inv
    rw [t1, t2]; rfl
  · ext z
    obtain ⟨p, rfl⟩ := hqCC_surj x z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨ξ₀, hξ₀⟩
      rw [LinearMap.mem_ker, ← hξ₀]
      have t1 : g.app x (qCC.app x (Φ.app x (ξ₀, 0))) =
          (cokerProj (phiMap (projRep K V v))).app x (eC.toHom.app x (Φ.app x (ξ₀, 0))) :=
        congrArg (fun r => r.app x (Φ.app x (ξ₀, 0))) hgq
      change g.app x (qCC.app x (Φ.app x (ξ₀, 0))) = 0
      rw [t1]
      have t2 : eC.toHom.app x (eC.invHom.app x
            ((phiMap (projRep K V v)).app x (eD.toHom.app x (ξ₀, 0)))) =
          (phiMap (projRep K V v)).app x (eD.toHom.app x (ξ₀, 0)) :=
        congrArg (fun r => r.app x ((phiMap (projRep K V v)).app x (eD.toHom.app x (ξ₀, 0))))
          eC.right_inv
      change (cokerProj (phiMap (projRep K V v))).app x
        (eC.toHom.app x (eC.invHom.app x
          ((phiMap (projRep K V v)).app x (eD.toHom.app x (ξ₀, 0))))) = 0
      rw [t2]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
    · have t1 : g.app x (qCC.app x p) =
          (cokerProj (phiMap (projRep K V v))).app x (eC.toHom.app x p) :=
        congrArg (fun r => r.app x p) hgq
      have hk : (cokerProj (phiMap (projRep K V v))).app x (eC.toHom.app x p) = 0 :=
        t1.symm.trans (LinearMap.mem_ker.mp hz)
      obtain ⟨η, hη⟩ := (Submodule.Quotient.mk_eq_zero _).mp hk
      let d : (directSum (projRep K V v) Drest).obj x := eD.invHom.app x η
      have hΦd : Φ.app x d = p := by
        have hd : eD.toHom.app x (eD.invHom.app x η) = η :=
          congrArg (fun r => r.app x η) eD.right_inv
        change eC.invHom.app x ((phiMap (projRep K V v)).app x (eD.toHom.app x (eD.invHom.app x η))) = p
        rw [hd, hη]
        exact congrArg (fun r => r.app x p) eC.left_inv
      refine ⟨d.1, ?_⟩
      have hsplit : d =
          ((d.1, 0) : (directSum (projRep K V v) Drest).obj x) +
          ((0, d.2) : (directSum (projRep K V v) Drest).obj x) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      have h1 : Φ.app x d = Φ.app x (d.1, 0) + Φ.app x (0, d.2) :=
        (congrArg (Φ.app x) hsplit).trans ((Φ.app x).map_add (d.1, 0) (0, d.2))
      have h2 : qCC.app x p = qCC.app x (Φ.app x (d.1, 0)) + qCC.app x (Φ.app x (0, d.2)) :=
        (congrArg (qCC.app x) (hΦd.symm.trans h1)).trans ((qCC.app x).map_add _ _)
      have h3 : qCC.app x (Φ.app x (0, d.2)) = 0 := by
        rw [hΦ_rest]; exact (hqCC_ker x _).2 ⟨d.2, rfl⟩
      change qCC.app x (Φ.app x (d.1, 0)) = qCC.app x p
      rw [h2, h3, add_zero]

/-! ### Closure classes `IsGood` and `AllNuZero`, well-founded induction, and `main` -/

def IsGood (M : Rep K V) : Prop :=
  ∃ (k : ℕ) (ns : Fin k → ℕ) (vs : Fin k → V),
    Nonempty (RepIso M (piRep fun i : Fin k => (tauInv^[ns i]) (projRep K V (vs i))))

def AllNuZero (X : Rep K V) : Prop :=
  ∀ j : ℕ, (nuInv ((tauInv^[j]) X)).IsZero

lemma isGood_isFiniteDim (hA : IsAcyclic V) {M : Rep K V} (h : IsGood M) : M.IsFiniteDim := by
  obtain ⟨k, ns, vs, ⟨e⟩⟩ := h
  exact (iso_isFiniteDim_iff e).2
    (piRep_isFiniteDim fun i => iter_tauInv_isFiniteDim hA (ns i) (projRep_isFiniteDim hA (vs i)))

lemma isGood_iso {M N : Rep K V} (e : RepIso M N) (h : IsGood N) : IsGood M := by
  obtain ⟨k, ns, vs, ⟨eN⟩⟩ := h
  exact ⟨k, ns, vs, ⟨isoTrans e eN⟩⟩

lemma isGood_iter_proj (n : ℕ) (v : V) : IsGood ((tauInv^[n]) (projRep K V v)) :=
  ⟨1, fun _ => n, fun _ => v,
    ⟨isoOfEquiv
      (fun x =>
        { toFun := fun m _ => m, invFun := fun g => g 0,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
          left_inv := fun _ => rfl,
          right_inv := fun g => funext fun i => by rw [Subsingleton.elim i 0] })
      (fun _ _ => rfl)⟩⟩

lemma isGood_tauInv {M : Rep K V} (h : IsGood M) : IsGood (tauInv M) := by
  obtain ⟨k, ns, vs, ⟨e⟩⟩ := h
  refine ⟨k, fun i => ns i + 1, vs, ⟨isoTrans (tauInvIso e) (isoTrans (tauInvPiIso _) ?_)⟩⟩
  exact piIso fun i => by rw [Function.iterate_succ_apply']; exact isoRefl _

lemma isGood_iter_tauInv : ∀ (r : ℕ) {M : Rep K V}, IsGood M → IsGood ((tauInv^[r]) M)
  | 0, _, h => h
  | r + 1, _, h => by rw [Function.iterate_succ_apply']; exact isGood_tauInv (isGood_iter_tauInv r h)

lemma isGood_pi {ι : Type} [Fintype ι] {F : ι → Rep K V} (hF : ∀ i, IsGood (F i)) :
    IsGood (piRep F) := by
  choose k ns vs he using hF
  let S := Σ i : ι, Fin (k i)
  let eqv : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun l => ns (eqv l).1 (eqv l).2, fun l => vs (eqv l).1 (eqv l).2, ?_⟩
  let e₁ : RepIso (piRep F)
      (piRep fun i => piRep fun j : Fin (k i) => (tauInv^[ns i j]) (projRep K V (vs i j))) :=
    piIso fun i => (he i).some
  let e₂ := isoSymm (piSigmaIso fun (i : ι) (j : Fin (k i)) =>
    (tauInv^[ns i j]) (projRep K V (vs i j)))
  let e₃ := piReindexIso eqv (fun s : S => (tauInv^[ns s.1 s.2]) (projRep K V (vs s.1 s.2)))
  exact ⟨isoTrans e₁ (isoTrans e₂ e₃)⟩

lemma isGood_directSum {A B : Rep K V} (hA : IsGood A) (hB : IsGood B) :
    IsGood (directSum A B) :=
  isGood_iso (directSumBoolIso A B) (isGood_pi fun b => by cases b <;> assumption)

lemma isGood_isPreprojective (hA : IsAcyclic V)
    (hall : ∀ (n : ℕ) (v : V), (nuInv ((tauInv^[n]) (projRep K V v))).IsZero)
    {M : Rep K V} (hM : IsGood M) : IsPreprojective M := by
  have iter_iso : ∀ (m : ℕ) {A B : Rep K V}, A.IsFiniteDim → RepIso A B →
      Nonempty (RepIso ((tau^[m]) A) ((tau^[m]) B)) := by
    intro m; induction m with
    | zero => intro _ _ _ e; exact ⟨e⟩
    | succ m ih =>
      intro A B hfd e
      simp only [Function.iterate_succ_apply']
      exact ⟨tauIso hA (iter_tau_isFiniteDim hA m hfd) (ih hfd e).some⟩
  have hunit : ∀ (n : ℕ) (v : V), ((tau^[n + 1]) ((tauInv^[n]) (projRep K V v))).IsZero := by
    intro n v
    induction n with
    | zero => exact tau_zero_of_isProjective hA (projRep_isProjective hA v)
    | succ n ih =>
      rw [Function.iterate_succ_apply' tauInv, Function.iterate_succ_apply tau]
      obtain ⟨e⟩ := tau_tauInv_iso hA
        (iter_tauInv_isFiniteDim hA n (projRep_isFiniteDim hA v)) (hall n v)
      exact (iso_isZero_iff (iter_iso (n + 1)
        (iter_tauInv_isFiniteDim hA n (projRep_isFiniteDim hA v)) e).some).1 ih
  have hmono : ∀ (n d : ℕ) (v : V),
      ((tau^[n + 1 + d]) ((tauInv^[n]) (projRep K V v))).IsZero := by
    intro n d v; induction d with
    | zero => exact hunit n v
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply' tau]
      exact tau_zero_of_isZero hA ih
  obtain ⟨k, ns, vs, ⟨e⟩⟩ := hM
  let N := (Finset.univ.sup ns) + 1
  have iter_pi : ∀ (m : ℕ) {ι : Type} [Fintype ι] (F : ι → Rep K V),
      (∀ i, (F i).IsFiniteDim) →
      Nonempty (RepIso ((tau^[m]) (piRep F)) (piRep fun i => (tau^[m]) (F i))) := by
    intro m; induction m with
    | zero => intro _ _ F _; exact ⟨isoRefl (piRep F)⟩
    | succ m ih =>
      intro _ _ F hF
      simp only [Function.iterate_succ_apply']
      exact ⟨isoTrans (tauIso hA (iter_tau_isFiniteDim hA m (piRep_isFiniteDim hF))
        (ih F hF).some) (tauPiIso hA _ fun i => iter_tau_isFiniteDim hA m (hF i))⟩
  have hFfd : ∀ i : Fin k, ((tauInv^[ns i]) (projRep K V (vs i))).IsFiniteDim :=
    fun i => iter_tauInv_isFiniteDim hA (ns i) (projRep_isFiniteDim hA (vs i))
  have hMfd : M.IsFiniteDim := (iso_isFiniteDim_iff e).2 (piRep_isFiniteDim hFfd)
  have hz : ((tau^[N]) M).IsZero :=
    (iso_isZero_iff (isoTrans (iter_iso N hMfd e).some (iter_pi N _ hFfd).some)).2 <|
      piRep_isZero_iff.2 fun i => by
        have hle : ns i ≤ Finset.univ.sup ns := Finset.le_sup (Finset.mem_univ i)
        have hN : N = ns i + 1 + (Finset.univ.sup ns - ns i) := by omega
        rw [hN]; exact hmono (ns i) _ (vs i)
  exact ⟨hMfd, N, (tau^[N]) M, (isIterARTranslate_iff hA hMfd N _).2 ⟨isoRefl _⟩, hz⟩

lemma allNuZero_iso {X Y : Rep K V} (e : RepIso X Y) (hY : AllNuZero Y) : AllNuZero X :=
  fun j => (iso_isZero_iff (nuInvIso (iterTauInvIso j e))).2 (hY j)

lemma allNuZero_tauInv {X : Rep K V} (hX : AllNuZero X) : AllNuZero (tauInv X) :=
  fun j => by rw [← Function.iterate_succ_apply tauInv]; exact hX (j + 1)

lemma allNuZero_iter_tauInv : ∀ (r : ℕ) {X : Rep K V}, AllNuZero X → AllNuZero ((tauInv^[r]) X)
  | 0, _, h => h
  | r + 1, _, h => by rw [Function.iterate_succ_apply']; exact allNuZero_tauInv (allNuZero_iter_tauInv r h)

lemma allNuZero_pi (hA : IsAcyclic V) {ι : Type} [Fintype ι] {F : ι → Rep K V}
    (hF : ∀ i, AllNuZero (F i)) : AllNuZero (piRep F) := fun j => by
  refine (iso_isZero_iff (nuInvIso (iterTauInvPiIso j F))).2 ?_
  rw [nuInv_isZero_iff hA]
  intro v
  refine ⟨fun g₁ g₂ => hom_ext fun x => LinearMap.ext fun φ => funext fun i => ?_⟩
  have hi := ((nuInv_isZero_iff hA _).1 (hF i j)) v
  have : (piProj _ i).comp g₁ = (piProj _ i).comp g₂ := @Subsingleton.elim _ hi _ _
  exact LinearMap.congr_fun (congrArg (fun r => r.app x) this) φ

lemma allNuZero_iter_proj
    (hall : ∀ (n : ℕ) (v : V), (nuInv ((tauInv^[n]) (projRep K V v))).IsZero)
    (n : ℕ) (v : V) : AllNuZero ((tauInv^[n]) (projRep K V v)) := fun j => by
  rw [← Function.iterate_add_apply]; exact hall (j + n) v

lemma allNuZero_ext {L M N : Rep K V} {f : Hom L M} {g : Hom M N}
    (h : ShortExact f g) (hL : AllNuZero L) (hN : AllNuZero N) : AllNuZero M := by
  have hpair : ∀ j : ℕ,
      (nuInv ((tauInv^[j]) M)).IsZero ∧
        ∃ (fj : Hom ((tauInv^[j]) L) ((tauInv^[j]) M))
          (gj : Hom ((tauInv^[j]) M) ((tauInv^[j]) N)), ShortExact fj gj := by
    intro j
    induction j with
    | zero => exact ⟨nuInv_zero_of_ext h (hL 0) (hN 0), f, g, h⟩
    | succ j ih =>
      obtain ⟨_, fj, gj, hsej⟩ := ih
      have hse' : ShortExact (tauInvMap fj) (tauInvMap gj) := tauInv_shortExact hsej (hN j)
      have hnu' : (nuInv (tauInv ((tauInv^[j]) M))).IsZero := by
        have hL' : (nuInv (tauInv ((tauInv^[j]) L))).IsZero := by
          rw [← Function.iterate_succ_apply' tauInv]; exact hL (j + 1)
        have hN' : (nuInv (tauInv ((tauInv^[j]) N))).IsZero := by
          rw [← Function.iterate_succ_apply' tauInv]; exact hN (j + 1)
        exact nuInv_zero_of_ext hse' hL' hN'
      rw [Function.iterate_succ_apply' tauInv j L,
          Function.iterate_succ_apply' tauInv j M,
          Function.iterate_succ_apply' tauInv j N]
      exact ⟨hnu', tauInvMap fj, tauInvMap gj, hse'⟩
  exact fun j => (hpair j).1

lemma shortExact_comp_mono {A B C K₁ K₂ : Rep K V}
    {f₁ : Hom A B} {g₁ : Hom B K₁} {f₂ : Hom B C} {g₂ : Hom C K₂}
    (h₁ : ShortExact f₁ g₁) (h₂ : ShortExact f₂ g₂)
    (hK₁ : AllNuZero K₁) (hK₂ : AllNuZero K₂) :
    ShortExact (f₂.comp f₁) (cokerProj (f₂.comp f₁)) ∧ AllNuZero (f₂.comp f₁).coker := by
  have hinj : (f₂.comp f₁).Injective := fun x => (h₂.1 x).comp (h₁.1 x)
  refine ⟨⟨hinj, fun _ => Submodule.mkQ_surjective _, fun _ => (Submodule.ker_mkQ _).symm⟩, ?_⟩
  -- Short exact sequence 0 → K₁ → coker(f₂ ∘ f₁) → K₂ → 0!
  have hker₁ : ∀ x, LinearMap.range (f₁.app x) ≤
      LinearMap.ker (((cokerProj (f₂.comp f₁)).comp f₂).app x) := by
    rintro x _ ⟨a, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
  let u₀ : Hom f₁.coker (f₂.comp f₁).coker :=
    { app := fun x => Submodule.liftQ _ _ (hker₁ x)
      naturality := fun a => LinearMap.ext fun q => by
        obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
        exact hom_nat_apply ((cokerProj (f₂.comp f₁)).comp f₂) a b }
  let ec₁ := cokerIsoOfShortExact h₁
  let u : Hom K₁ (f₂.comp f₁).coker := u₀.comp ec₁.invHom
  have hker₂ : ∀ x, LinearMap.range ((f₂.comp f₁).app x) ≤ LinearMap.ker (g₂.app x) := by
    rintro x _ ⟨a, rfl⟩
    exact LinearMap.mem_ker.mp (by rw [← h₂.2.2 x]; exact ⟨f₁.app x a, rfl⟩)
  let w : Hom (f₂.comp f₁).coker K₂ :=
    { app := fun x => Submodule.liftQ _ _ (hker₂ x)
      naturality := fun a => LinearMap.ext fun q => by
        obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q
        exact hom_nat_apply g₂ a c }
  have hec₁ : ∀ x (b : B.obj x), ec₁.invHom.app x (g₁.app x b) = Submodule.Quotient.mk b :=
    fun x b => (isoLinearEquiv ec₁ x).injective
      (LinearMap.congr_fun (congrArg (fun r => r.app x) ec₁.right_inv) (g₁.app x b))
  have hu_apply : ∀ x (b : B.obj x),
      u.app x (g₁.app x b) = Submodule.Quotient.mk (f₂.app x b) := fun x b => by
    change u₀.app x (ec₁.invHom.app x (g₁.app x b)) = _
    rw [hec₁]; rfl
  have hse : ShortExact u w := by
    refine ⟨fun x k₁ k₂ hk => ?_, fun x k₂ => ?_, fun x => ?_⟩
    · obtain ⟨b₁, rfl⟩ := h₁.2.1 x k₁
      obtain ⟨b₂, rfl⟩ := h₁.2.1 x k₂
      have : f₂.app x (b₁ - b₂) ∈ LinearMap.range ((f₂.comp f₁).app x) := by
        refine (Submodule.Quotient.mk_eq_zero _).mp ?_
        have h0 : u.app x (g₁.app x b₁) - u.app x (g₁.app x b₂) = 0 := sub_eq_zero.mpr hk
        rw [hu_apply, hu_apply] at h0
        change (Submodule.Quotient.mk (f₂.app x b₁ - f₂.app x b₂) :
          C.obj x ⧸ LinearMap.range ((f₂.comp f₁).app x)) = 0 at h0
        rwa [← map_sub] at h0
      obtain ⟨a, ha⟩ := this
      have hb : b₁ - b₂ = f₁.app x a := h₂.1 x ha.symm
      have hg0 : g₁.app x (f₁.app x a) = 0 :=
        LinearMap.mem_ker.mp (by rw [← h₁.2.2 x]; exact ⟨a, rfl⟩)
      exact eq_of_sub_eq_zero (by rw [← map_sub, hb, hg0])
    · obtain ⟨c, rfl⟩ := h₂.2.1 x k₂
      exact ⟨Submodule.Quotient.mk c, rfl⟩
    · ext q
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q
      refine ⟨?_, fun hq => ?_⟩
      · rintro ⟨k₁, hk₁⟩
        change w.app x ((Submodule.mkQ (LinearMap.range ((f₂.comp f₁).app x))) c) = 0
        rw [← hk₁]
        obtain ⟨b, rfl⟩ := h₁.2.1 x k₁
        rw [hu_apply]
        change g₂.app x (f₂.app x b) = 0
        exact LinearMap.mem_ker.mp (by rw [← h₂.2.2 x]; exact ⟨b, rfl⟩)
      · have hc : c ∈ LinearMap.ker (g₂.app x) := hq
        rw [← h₂.2.2 x] at hc
        obtain ⟨b, rfl⟩ := hc
        exact ⟨g₁.app x b, hu_apply x b⟩
  exact allNuZero_ext hse hK₁ hK₂

lemma shortExact_pi {ι : Type} {A B C : ι → Rep K V}
    {f : ∀ i, Hom (A i) (B i)} {g : ∀ i, Hom (B i) (C i)}
    (h : ∀ i, ShortExact (f i) (g i)) :
    ShortExact (piMap f) (piMap g) :=
  ⟨fun x a₁ a₂ ha => funext fun i => (h i).1 x (congrFun ha i),
   fun x c => by
     choose b hb using fun i => (h i).2.1 x (c i)
     exact ⟨b, funext hb⟩,
   fun x => by
     ext b
     refine ⟨by rintro ⟨a, rfl⟩; exact funext fun i =>
                 LinearMap.mem_ker.mp (by rw [← (h i).2.2 x]; exact ⟨a i, rfl⟩),
             fun hb => by
               have hi : ∀ i, ∃ a, (f i).app x a = b i := fun i => by
                 change b i ∈ LinearMap.range ((f i).app x)
                 rw [(h i).2.2 x]; exact congrFun hb i
               choose a ha using hi
               exact ⟨a, funext ha⟩⟩⟩

lemma shortExact_directSum {A₁ B₁ C₁ A₂ B₂ C₂ : Rep K V}
    {f₁ : Hom A₁ B₁} {g₁ : Hom B₁ C₁} {f₂ : Hom A₂ B₂} {g₂ : Hom B₂ C₂}
    (h₁ : ShortExact f₁ g₁) (h₂ : ShortExact f₂ g₂) :
    ShortExact
      ((directSumInl B₁ B₂).comp (f₁.comp (directSumFst A₁ A₂)) +
        (directSumInr B₁ B₂).comp (f₂.comp (directSumSnd A₁ A₂)))
      ((directSumInl C₁ C₂).comp (g₁.comp (directSumFst B₁ B₂)) +
        (directSumInr C₁ C₂).comp (g₂.comp (directSumSnd B₁ B₂))) :=
  ⟨fun x p₁ p₂ hp => by
      have h1 : f₁.app x p₁.1 + 0 = f₁.app x p₂.1 + 0 := (Prod.mk.inj hp).1
      have h2 : 0 + f₂.app x p₁.2 = 0 + f₂.app x p₂.2 := (Prod.mk.inj hp).2
      rw [add_zero, add_zero] at h1; rw [zero_add, zero_add] at h2
      exact Prod.ext (h₁.1 x h1) (h₂.1 x h2),
   fun x ⟨c₁, c₂⟩ => by
     obtain ⟨b₁, rfl⟩ := h₁.2.1 x c₁
     obtain ⟨b₂, rfl⟩ := h₂.2.1 x c₂
     exact ⟨(b₁, b₂), Prod.ext (add_zero _) (zero_add _)⟩,
   fun x => by
     ext ⟨b₁, b₂⟩
     refine ⟨by rintro ⟨⟨a₁, a₂⟩, hp⟩
                have heq : (f₁.app x a₁, f₂.app x a₂) = (b₁, b₂) :=
                  Prod.ext ((add_zero _).symm.trans (Prod.mk.inj hp).1)
                    ((zero_add _).symm.trans (Prod.mk.inj hp).2)
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                have hg1 : g₁.app x (f₁.app x a₁) = 0 :=
                  LinearMap.mem_ker.mp (by rw [← h₁.2.2 x]; exact ⟨a₁, rfl⟩)
                have hg2 : g₂.app x (f₂.app x a₂) = 0 :=
                  LinearMap.mem_ker.mp (by rw [← h₂.2.2 x]; exact ⟨a₂, rfl⟩)
                exact Prod.ext ((add_zero _).trans hg1) ((zero_add _).trans hg2),
              fun hb => by
                have h1 : g₁.app x b₁ + 0 = 0 := (Prod.mk.inj hb).1
                have h2 : 0 + g₂.app x b₂ = 0 := (Prod.mk.inj hb).2
                rw [add_zero] at h1; rw [zero_add] at h2
                have hb1 : b₁ ∈ LinearMap.ker (g₁.app x) := h1
                have hb2 : b₂ ∈ LinearMap.ker (g₂.app x) := h2
                rw [← h₁.2.2 x] at hb1; rw [← h₂.2.2 x] at hb2
                obtain ⟨a₁, rfl⟩ := hb1; obtain ⟨a₂, rfl⟩ := hb2
                exact ⟨(a₁, a₂), Prod.ext (add_zero _) (zero_add _)⟩⟩⟩

lemma shortExact_iso_mid {A B B' C : Rep K V} {f : Hom A B} {g : Hom B C}
    (h : ShortExact f g) (e : RepIso B B') :
    ShortExact (e.toHom.comp f) (g.comp e.invHom) :=
  ⟨fun x a₁ a₂ ha => h.1 x ((isoLinearEquiv e x).injective ha),
   fun x c => by
     obtain ⟨b, rfl⟩ := h.2.1 x c
     exact ⟨e.toHom.app x b, congrArg (g.app x)
       (LinearMap.congr_fun (congrArg (fun r => r.app x) e.left_inv) b)⟩,
   fun x => by
     ext b'
     refine ⟨?_, fun hb' => ?_⟩
     · rintro ⟨a, rfl⟩
       have hli : e.invHom.app x (e.toHom.app x (f.app x a)) = f.app x a :=
         LinearMap.congr_fun (congrArg (fun r => r.app x) e.left_inv) (f.app x a)
       change g.app x (e.invHom.app x (e.toHom.app x (f.app x a))) = 0
       rw [hli]
       exact LinearMap.mem_ker.mp (by rw [← h.2.2 x]; exact ⟨a, rfl⟩)
     · have hk : e.invHom.app x b' ∈ LinearMap.ker (g.app x) := hb'
       rw [← h.2.2 x] at hk
       obtain ⟨a, ha⟩ := hk
       exact ⟨a, by
         change e.toHom.app x (f.app x a) = b'
         rw [ha]
         exact LinearMap.congr_fun (congrArg (fun r => r.app x) e.right_inv) b'⟩⟩

lemma shortExact_iso_left {A' A B C : Rep K V} {f : Hom A B} {g : Hom B C}
    (h : ShortExact f g) (e : RepIso A' A) :
    ShortExact (f.comp e.toHom) g :=
  ⟨fun x a₁ a₂ ha => (isoLinearEquiv e x).injective (h.1 x ha), h.2.1,
   fun x => by
     rw [← h.2.2 x]
     ext b
     exact ⟨by rintro ⟨a', rfl⟩; exact ⟨e.toHom.app x a', rfl⟩,
            by rintro ⟨a, rfl⟩; exact ⟨e.invHom.app x a, congrArg (f.app x)
                 (LinearMap.congr_fun (congrArg (fun r => r.app x) e.right_inv) a)⟩⟩⟩

lemma iter_tauInv_shortExact :
    ∀ (n : ℕ) {A B C : Rep K V} {f : Hom A B} {g : Hom B C},
      ShortExact f g → AllNuZero C →
      ∃ (fn : Hom ((tauInv^[n]) A) ((tauInv^[n]) B))
        (gn : Hom ((tauInv^[n]) B) ((tauInv^[n]) C)), ShortExact fn gn
  | 0, _, _, _, f, g, h, _ => ⟨f, g, h⟩
  | n + 1, A, B, C, f, g, h, hC => by
    obtain ⟨fn, gn, hn⟩ := iter_tauInv_shortExact n h hC
    rw [Function.iterate_succ_apply' tauInv n A,
        Function.iterate_succ_apply' tauInv n B,
        Function.iterate_succ_apply' tauInv n C]
    exact ⟨tauInvMap fn, tauInvMap gn, tauInv_shortExact hn (hC n)⟩

/-- One-step embedding for projectives `P(v) ↪ τ⁻(G_v)` with `G_v` good and cokernel in `AllNuZero`. -/
lemma proj_embed_one (hA : IsAcyclic V)
    (hall : ∀ (n : ℕ) (v : V), (nuInv ((tauInv^[n]) (projRep K V v))).IsZero) (v : V) :
    ∃ (G C : Rep K V) (f : Hom (projRep K V v) (tauInv G)) (g : Hom (tauInv G) C),
      IsGood G ∧ AllNuZero C ∧ ShortExact f g := by
  refine @WellFounded.induction V _ (inArrow_wf hA)
    (fun v => ∃ (G C : Rep K V) (f : Hom (projRep K V v) (tauInv G)) (g : Hom (tauInv G) C),
      IsGood G ∧ AllNuZero C ∧ ShortExact f g) v fun v ih => ?_
  obtain ⟨f₁, g₁, hse₁⟩ := proj_fundamental_exact hA (hall 0) v
  choose Ga Ca fa ga hGa hCa hsea using fun a : InArrow V v => ih a.1 ⟨a.2⟩
  let Gin : Rep K V := piRep Ga
  let Gout : Rep K V := piRep fun b : OutArrow V v => projRep K V b.1
  let G : Rep K V := directSum Gin Gout
  have hG : IsGood G := isGood_directSum (isGood_pi hGa)
    (isGood_pi fun b => isGood_iter_proj 0 b.1)
  have hse_in : ShortExact (piMap fa) (piMap ga) := shortExact_pi hsea
  let Cout := piRep fun b : OutArrow V v => tauInv (projRep K V b.1)
  have hse_id : ShortExact (Hom.id Cout) (0 : Hom Cout (zeroRep K V)) :=
    ⟨fun _ => Function.injective_id,
     fun x y => ⟨0, by dsimp [zeroRep] at y; exact Subsingleton.elim _ _⟩,
     fun _ => by ext; simp⟩
  have hse_sum := shortExact_directSum hse_in hse_id
  have hCsum : AllNuZero (directSum (piRep Ca) (zeroRep K V)) :=
    allNuZero_iso (directSumBoolIso _ _) <| allNuZero_pi hA fun b => by
      cases b
      · exact fun j => (nuInv_isZero_iff hA _).2 fun u =>
          hom_subsingleton_of_zero_right <| by
            clear * - hA
            induction j with
            | zero => exact zeroRep_isZero
            | succ j ih => rw [Function.iterate_succ_apply']; exact tauInv_zero_of_isZero hA ih
      · exact allNuZero_pi hA hCa
  let eMid : RepIso (directSum (piRep fun a => tauInv (Ga a)) Cout) (tauInv G) :=
    isoSymm (isoTrans (tauInvDirectSumIso Gin Gout)
      (directSumIso (tauInvPiIso Ga) (tauInvPiIso _)))
  have hse₂ := shortExact_iso_mid hse_sum eMid
  have hK₁ : AllNuZero (tauInv (projRep K V v)) := allNuZero_iter_proj hall 1 v
  obtain ⟨hcomp, hCcomp⟩ := shortExact_comp_mono hse₁ hse₂ hK₁ hCsum
  exact ⟨G, _, _, _, hG, hCcomp, hcomp⟩

/-- One-step embedding for every `IsGood P`: `P ↪ τ⁻(P₁)` with `P₁` good and cokernel in `AllNuZero`. -/
lemma good_embed_one (hA : IsAcyclic V)
    (hall : ∀ (n : ℕ) (v : V), (nuInv ((tauInv^[n]) (projRep K V v))).IsZero)
    {P : Rep K V} (hP : IsGood P) :
    ∃ (P₁ C : Rep K V) (f : Hom P (tauInv P₁)) (g : Hom (tauInv P₁) C),
      IsGood P₁ ∧ AllNuZero C ∧ ShortExact f g := by
  obtain ⟨k, ns, vs, ⟨eP⟩⟩ := hP
  have hsingle : ∀ i : Fin k,
      ∃ (Gi Ci : Rep K V) (fi : Hom ((tauInv^[ns i]) (projRep K V (vs i))) (tauInv Gi))
        (gi : Hom (tauInv Gi) Ci),
        IsGood Gi ∧ AllNuZero Ci ∧ ShortExact fi gi := fun i => by
    obtain ⟨G₀, C₀, f₀, g₀, hG₀, hC₀, hse₀⟩ := proj_embed_one hA hall (vs i)
    obtain ⟨fn, gn, hsen⟩ := iter_tauInv_shortExact (ns i) hse₀ hC₀
    have hcomm : (tauInv^[ns i]) (tauInv G₀) = tauInv ((tauInv^[ns i]) G₀) := by
      rw [← Function.iterate_succ_apply tauInv, Function.iterate_succ_apply']
    let eEq : RepIso ((tauInv^[ns i]) (tauInv G₀)) (tauInv ((tauInv^[ns i]) G₀)) :=
      hcomm ▸ isoRefl _
    have hsen' := shortExact_iso_mid hsen eEq
    exact ⟨(tauInv^[ns i]) G₀, (tauInv^[ns i]) C₀, _, _,
      isGood_iter_tauInv (ns i) hG₀, allNuZero_iter_tauInv (ns i) hC₀, hsen'⟩
  choose Gi Ci fi gi hGi hCi hsei using hsingle
  have hpi := shortExact_pi hsei
  have hpi' := shortExact_iso_mid (shortExact_iso_left hpi eP) (isoSymm (tauInvPiIso Gi))
  exact ⟨piRep Gi, piRep Ci, _, _, isGood_pi hGi, allNuZero_pi hA hCi, hpi'⟩

/-- Iterated `r`-step embedding: every `IsGood P` embeds into `τ⁻ʳ(P')` with `P'` good and cokernel
in `AllNuZero`. -/
lemma good_embed_iter (hA : IsAcyclic V)
    (hall : ∀ (n : ℕ) (v : V), (nuInv ((tauInv^[n]) (projRep K V v))).IsZero) :
    ∀ (r : ℕ) {P : Rep K V}, IsGood P →
      ∃ (P' C : Rep K V) (f : Hom P ((tauInv^[r]) P')) (g : Hom ((tauInv^[r]) P') C),
        IsGood P' ∧ AllNuZero C ∧ ShortExact f g
  | 0, P, hP =>
    ⟨P, zeroRep K V, Hom.id P, 0, hP,
     fun j => (nuInv_isZero_iff hA _).2 fun _ => hom_subsingleton_of_zero_right <| by
       induction j with
       | zero => exact zeroRep_isZero
       | succ j ih => rw [Function.iterate_succ_apply']; exact tauInv_zero_of_isZero hA ih,
     ⟨fun _ => Function.injective_id,
      fun _ y => ⟨0, by dsimp [zeroRep] at y; exact Subsingleton.elim _ _⟩,
      fun x => by ext a; exact ⟨fun _ => rfl, fun _ => ⟨a, rfl⟩⟩⟩⟩
  | r + 1, P, hP => by
    obtain ⟨P₁, C₁, f₁, g₁, hP₁, hC₁, hse₁⟩ := good_embed_one hA hall hP
    obtain ⟨P', C₂, f₂, g₂, hP', hC₂, hse₂⟩ := good_embed_iter hA hall r hP₁
    have hse₂' := tauInv_shortExact hse₂ (hC₂ 0)
    have hEq : tauInv ((tauInv^[r]) P') = (tauInv^[r + 1]) P' :=
      (Function.iterate_succ_apply' tauInv r P').symm
    let eEq : RepIso (tauInv ((tauInv^[r]) P')) ((tauInv^[r + 1]) P') := hEq ▸ isoRefl _
    have hse₂'' := shortExact_iso_mid hse₂' eEq
    obtain ⟨hcomp, hCcomp⟩ := shortExact_comp_mono hse₁ hse₂'' hC₁ (allNuZero_tauInv hC₂)
    exact ⟨P', _, _, _, hP', hCcomp, hcomp⟩

end WithFintype

end ARTranslate

end OMA.P_mo_346266

open OMA.S_mo_346266 OMA.P_mo_346266 in
theorem OMA.solution : type_of% @OMA.S_mo_346266.main := by
  intro K _ V _ _ _ _ hA hC hInf P hP r
  have hall := all_nuInv_iter_proj_zero (K := K) hA hC hInf
  obtain ⟨hPfd, m, Z, hiter, hZ⟩ := hP
  obtain ⟨eZ⟩ := (isIterARTranslate_iff hA hPfd m Z).1 hiter
  have hτm : ((tau^[m]) P).IsZero := (iso_isZero_iff eZ).1 hZ
  obtain ⟨k, ns, vs, _, ⟨eP⟩⟩ := decomp_of_iter_tau_zero hA m hPfd hτm
  have hPgood : IsGood P := ⟨k, ns, vs, ⟨eP⟩⟩
  obtain ⟨P', _, f, _, hP'good, _, hse⟩ := good_embed_iter hA hall r hPgood
  have hP'prep : IsPreprojective P' := isGood_isPreprojective hA hall hP'good
  exact ⟨r, P', (tauInv^[r]) P', f, le_rfl, hP'prep,
    isIterInvARTranslate_tauInv hA hP'prep.1 r, hse.1⟩
