import OMAStatements.S_mo_298826
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Disproof of MO 298826

We refute the existence of a countable ordinal `α_T` guaranteeing an `ω₁`-like elementary
equivalent model `B ≡ A_{α_T}*` for every countable first-order theory `T` and every proper
elementary chain `{A_i}_{i < α_T}` of countable models of `T`.

Counterexample theory: let `L_E` have a single binary relation symbol `E`, and let
`T_E = Th(ℕ × ℕ, E)` where `E (n, m₁) (k, m₂) ↔ n = k` (an equivalence relation with infinitely
many infinite equivalence classes). For every nonzero countable ordinal `α` we construct a
strictly proper, continuous elementary chain of countable models of `T_E` of length `α`:
- If `α = 1` or `α = Order.succ (Order.succ β)`, then `A_α*` has a `≤`-maximum element
  (`∃ a, ∀ x, x ≤ a`), which is incompatible with any `ω₁`-like structure `B`.
- If `α = o` or `α = Order.succ o` for a countable limit ordinal `o`, then `cf(o) = ω`, so
  choosing a cofinal sequence `seq : ℕ → o` we place each equivalence class `n ≥ 1` entirely below
  `seq n` while keeping infinitely many representatives of every class in `A_0`. Then `A_α*`
  satisfies both `σ₁ : ∀ x, ∃ w, ∀ y, E x y → y ≤ w` and `σ₂ : ∃ a, ∀ z, ∃ x, x ≤ a ∧ E x z`.
  Any `B ≡ A_α*` with countable `≤`-initial segments would then be a countable union of countable
  sets, contradicting `|B| = ℵ₁`.
-/

namespace MO298826Disproof

open FirstOrder
open scoped FirstOrder Cardinal
open OMA.S_mo_298826

/-- Single binary relation symbol `E`. -/
private inductive EqRel : ℕ → Type
  | eq : EqRel 2

/-- Relational language with a single binary relation symbol `E`. -/
private abbrev L_E : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, EqRel⟩

private lemma L_E_symbols_inj :
    Function.Injective
      (Sum.elim (fun x : Σ n, L_E.Functions n => Empty.elim x.2)
        (fun _ : Σ n, L_E.Relations n => ())) := by
  rintro (⟨_, f⟩ | ⟨n, r⟩) (⟨_, f'⟩ | ⟨m, r'⟩) _
  · exact Empty.elim f
  · exact Empty.elim f
  · exact Empty.elim f'
  · cases r
    cases r'
    rfl

private instance instCountableLE : Countable L_E.Symbols :=
  L_E_symbols_inj.countable

/-- Base countable model `M0 = ℕ × ℕ` with equivalence classes indexed by the first coordinate. -/
private abbrev M0 : Type 0 := ℕ × ℕ

/-- An `L_E`-structure on `U` interpreting `E x y` as `cls x = cls y`. -/
private abbrev clsStruct {U : Type 0} (cls : U → ℕ) : L_E.Structure U :=
  { funMap := fun f _ => Empty.elim f
    RelMap := fun {n} r x =>
      match n, r with
      | 2, .eq => cls (x 0) = cls (x 1) }

private abbrev instM0 : L_E.Structure M0 :=
  clsStruct Prod.fst

/-- Complete theory of `(ℕ × ℕ, E)`. -/
private def T_E : L_E.Theory :=
  @FirstOrder.Language.completeTheory L_E M0 instM0

private lemma clsAut_map_rel {ι : Type 0} {cls : (ℕ × ℕ) ⊕ ι → ℕ}
    (e : ((ℕ × ℕ) ⊕ ι) ≃ ((ℕ × ℕ) ⊕ ι)) (he : ∀ u, cls (e u) = cls u)
    {n : ℕ} (r : L_E.Relations n) (x : Fin n → (ℕ × ℕ) ⊕ ι) :
    @FirstOrder.Language.Structure.RelMap L_E _ (clsStruct cls) n r (e ∘ x) ↔
      @FirstOrder.Language.Structure.RelMap L_E _ (clsStruct cls) n r x := by
  cases r
  change cls (e (x 0)) = cls (e (x 1)) ↔ cls (x 0) = cls (x 1)
  rw [he, he]

/-- Any `cls`-preserving bijection of `(ℕ × ℕ) ⊕ ι` is an `L_E`-automorphism. -/
private def clsAut {ι : Type 0} {cls : (ℕ × ℕ) ⊕ ι → ℕ}
    (e : ((ℕ × ℕ) ⊕ ι) ≃ ((ℕ × ℕ) ⊕ ι)) (he : ∀ u, cls (e u) = cls u) :
    @FirstOrder.Language.Equiv L_E ((ℕ × ℕ) ⊕ ι) ((ℕ × ℕ) ⊕ ι)
      (clsStruct cls) (clsStruct cls) :=
  @FirstOrder.Language.Equiv.mk L_E ((ℕ × ℕ) ⊕ ι) ((ℕ × ℕ) ⊕ ι)
    (clsStruct cls) (clsStruct cls) e (fun f _ => Empty.elim f)
    (fun r x => clsAut_map_rel e he r x)

/-- Every subset of `(ℕ × ℕ) ⊕ ι` is an `L_E`-substructure since `L_E` has no functions. -/
private def mkSub {ι : Type 0} (cls : (ℕ × ℕ) ⊕ ι → ℕ)
    (S : Set ((ℕ × ℕ) ⊕ ι)) :
    @FirstOrder.Language.Substructure L_E ((ℕ × ℕ) ⊕ ι) (clsStruct cls) :=
  @FirstOrder.Language.Substructure.mk L_E ((ℕ × ℕ) ⊕ ι) (clsStruct cls)
    S (fun f _ _ => Empty.elim f)

private lemma mem_mkSub {ι : Type 0} (cls : (ℕ × ℕ) ⊕ ι → ℕ)
    (S : Set ((ℕ × ℕ) ⊕ ι)) (u : (ℕ × ℕ) ⊕ ι) :
    u ∈ mkSub cls S ↔ u ∈ S :=
  Iff.rfl

/-- Helper extracting the second coordinate of `Sum.inl p`, or `0` on `Sum.inr`. -/
private def sndOrZero {ι : Type 0} : (ℕ × ℕ) ⊕ ι → ℕ
  | Sum.inl p => p.2
  | Sum.inr _ => 0

/-- Strict upper bound on `sndOrZero (f i)` for `i : Fin n`. -/
private def strictBound {ι : Type 0} : (n : ℕ) → (Fin n → (ℕ × ℕ) ⊕ ι) → ℕ
  | 0, _ => 1
  | n + 1, f => max (sndOrZero (f 0) + 1) (strictBound n (fun i => f i.succ))

private lemma lt_strictBound {ι : Type 0} :
    ∀ (n : ℕ) (f : Fin n → (ℕ × ℕ) ⊕ ι) (i : Fin n), sndOrZero (f i) < strictBound n f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · intro j
      exact lt_of_lt_of_le (lt_strictBound n (fun k => f k.succ) j) (le_max_right _ _)

/-- Tarski–Vaught test via `Equiv.swap`: any subset `S` containing `Set.range Sum.inl` is an
elementary substructure of `((ℕ × ℕ) ⊕ ι, clsStruct cls)` whenever `cls (Sum.inl p) = p.1`. -/
private lemma mkSub_isElementary {ι : Type 0} (cls : (ℕ × ℕ) ⊕ ι → ℕ)
    (hcls : ∀ p : ℕ × ℕ, cls (Sum.inl p) = p.1)
    (S : Set ((ℕ × ℕ) ⊕ ι)) (hS : ∀ p : ℕ × ℕ, Sum.inl p ∈ S) :
    @FirstOrder.Language.Substructure.IsElementary L_E ((ℕ × ℕ) ⊕ ι)
      (clsStruct cls) (mkSub cls S) := by
  classical
  let _ : L_E.Structure ((ℕ × ℕ) ⊕ ι) := clsStruct cls
  refine FirstOrder.Language.Substructure.isElementary_of_exists (mkSub cls S) ?_
  intro n φ x a hφ
  by_cases ha : a ∈ S
  · exact ⟨⟨a, (mem_mkSub cls S a).2 ha⟩, hφ⟩
  · let m : ℕ := strictBound n (fun i => (x i).1)
    let b : (ℕ × ℕ) ⊕ ι := Sum.inl (cls a, m)
    have hcls_b : cls b = cls a := hcls (cls a, m)
    have hswap_cls : ∀ u, cls (Equiv.swap a b u) = cls u := by
      intro u
      by_cases hua : u = a
      · subst hua
        rw [Equiv.swap_apply_left, hcls_b]
      · by_cases hub : u = b
        · subst hub
          rw [Equiv.swap_apply_right, hcls_b]
        · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
    let g := clsAut (Equiv.swap a b) hswap_cls
    have hg_apply : ∀ u, g u = Equiv.swap a b u := fun _ => rfl
    have hgx : ∀ i : Fin n, g (x i).1 = (x i).1 := by
      intro i
      rw [hg_apply]
      have hne_a : (x i).1 ≠ a := fun h => ha (h ▸ (mem_mkSub cls S _).1 (x i).2)
      have hne_b : (x i).1 ≠ b := by
        intro h
        have hlt : sndOrZero (x i).1 < m := lt_strictBound n (fun j => (x j).1) i
        have hm : sndOrZero (x i).1 = m := by
          rw [h]
          rfl
        omega
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
    have hsnoc : g ∘ Fin.snoc (Subtype.val ∘ x) a = Fin.snoc (Subtype.val ∘ x) b := by
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp only [Function.comp_apply, Fin.snoc_last, hg_apply, Equiv.swap_apply_left]
      · intro i
        simpa [Function.comp_apply] using hgx i
    have hdef : g ∘ (default : Empty → (ℕ × ℕ) ⊕ ι) = default := by
      funext e
      exact Empty.elim e
    have hφ' : φ.Realize (g ∘ default) (g ∘ Fin.snoc (Subtype.val ∘ x) a) :=
      (FirstOrder.Language.StrongHomClass.realize_boundedFormula g φ).2 hφ
    rw [hdef, hsnoc] at hφ'
    exact ⟨⟨b, (mem_mkSub cls S b).2 (hS (cls a, m))⟩, hφ'⟩

/-- Bundled elementary substructure from a subset containing `Set.range Sum.inl`. -/
private def mkElemSub {ι : Type 0} (cls : (ℕ × ℕ) ⊕ ι → ℕ)
    (hcls : ∀ p : ℕ × ℕ, cls (Sum.inl p) = p.1)
    (S : Set ((ℕ × ℕ) ⊕ ι)) (hS : ∀ p : ℕ × ℕ, Sum.inl p ∈ S) :
    @FirstOrder.Language.ElementarySubstructure L_E ((ℕ × ℕ) ⊕ ι) (clsStruct cls) :=
  @FirstOrder.Language.ElementarySubstructure.mk L_E ((ℕ × ℕ) ⊕ ι) (clsStruct cls)
    (mkSub cls S) (mkSub_isElementary cls hcls S hS)

private lemma mem_mkElemSub {ι : Type 0} (cls : (ℕ × ℕ) ⊕ ι → ℕ)
    (hcls : ∀ p : ℕ × ℕ, cls (Sum.inl p) = p.1)
    (S : Set ((ℕ × ℕ) ⊕ ι)) (hS : ∀ p : ℕ × ℕ, Sum.inl p ∈ S) (u : (ℕ × ℕ) ⊕ ι) :
    u ∈ mkElemSub cls hcls S hS ↔ u ∈ S :=
  Iff.rfl

private lemma mkElemSub_models_TE {ι : Type 0} (cls : (ℕ × ℕ) ⊕ ι → ℕ)
    (hcls : ∀ p : ℕ × ℕ, cls (Sum.inl p) = p.1)
    (S : Set ((ℕ × ℕ) ⊕ ι)) (hS : ∀ p : ℕ × ℕ, Sum.inl p ∈ S) :
    @FirstOrder.Language.Theory.Model L_E (mkElemSub cls hcls S hS)
      (@FirstOrder.Language.ElementarySubstructure.inducedStructure L_E _ (clsStruct cls)
        (mkElemSub cls hcls S hS)) T_E := by
  let _ : L_E.Structure ((ℕ × ℕ) ⊕ ι) := clsStruct cls
  let _ : L_E.Structure M0 := instM0
  let S0 : Set ((ℕ × ℕ) ⊕ ι) := Set.range Sum.inl
  let E0 := mkElemSub cls hcls S0 (fun p => ⟨p, rfl⟩)
  have hE0_mem : ∀ u, u ∈ E0 ↔ u ∈ S0 := mem_mkElemSub cls hcls S0 (fun p => ⟨p, rfl⟩)
  let eqv0 : M0 ≃ E0 :=
    { toFun := fun p => ⟨Sum.inl p, (hE0_mem (Sum.inl p)).2 ⟨p, rfl⟩⟩
      invFun := fun y =>
        match y.1, (hE0_mem y.1).1 y.2 with
        | Sum.inl p, _ => p
        | Sum.inr _, h => False.elim (by rcases h with ⟨_, h⟩; cases h)
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨u, hu⟩
        rcases (hE0_mem u).1 hu with ⟨p, rfl⟩
        rfl }
  let iso0 : M0 ≃[L_E] E0 :=
    { toEquiv := eqv0
      map_fun' := fun f _ => Empty.elim f
      map_rel' := by
        intro n r x
        cases r
        change cls (Sum.inl (x 0)) = cls (Sum.inl (x 1)) ↔ (x 0).1 = (x 1).1
        rw [hcls, hcls] }
  have hM0 : M0 ⊨ T_E := @FirstOrder.Language.model_completeTheory L_E M0 instM0
  have hE0 : E0 ⊨ T_E := FirstOrder.Language.StrongHomClass.theory_model iso0
  have hU : ((ℕ × ℕ) ⊕ ι) ⊨ T_E := (E0.theory_model_iff T_E).1 hE0
  exact ((mkElemSub cls hcls S hS).theory_model_iff T_E).2 hU

/-! ### First-order sentences in `withLe L_E` and `ω₁`-like obstructions -/

private abbrev rEq : (withLe L_E).Relations 2 := Sum.inl EqRel.eq
private abbrev rLe : (withLe L_E).Relations 2 := Sum.inr FirstOrder.Language.orderRel.le

private def eqRel {B : Type 0} (S : (withLe L_E).Structure B) (x y : B) : Prop :=
  @FirstOrder.Language.Structure.RelMap (withLe L_E) B S 2 rEq ![x, y]

private abbrev bv {n : ℕ} (k : Fin n) : (withLe L_E).Term (Empty ⊕ Fin n) :=
  FirstOrder.Language.Term.var (Sum.inr k)

/-- `σ₀`: there exists a `≤`-maximum element (`∃ a, ∀ x, x ≤ a`). -/
private def σ₀ : (withLe L_E).Sentence :=
  (rLe.boundedFormula₂ (bv (1 : Fin 2)) (bv (0 : Fin 2))).all.ex

/-- `σ₁`: every `E`-equivalence class is `≤`-bounded (`∀ x, ∃ w, ∀ y, E x y → y ≤ w`). -/
private def σ₁ : (withLe L_E).Sentence :=
  ((rEq.boundedFormula₂ (bv (0 : Fin 3)) (bv (2 : Fin 3))).imp
    (rLe.boundedFormula₂ (bv (2 : Fin 3)) (bv (1 : Fin 3)))).all.ex.all

/-- `σ₂`: some `≤`-initial segment meets every `E`-class (`∃ a, ∀ z, ∃ x, x ≤ a ∧ E x z`). -/
private def σ₂ : (withLe L_E).Sentence :=
  ((rLe.boundedFormula₂ (bv (2 : Fin 3)) (bv (0 : Fin 3))) ⊓
    (rEq.boundedFormula₂ (bv (2 : Fin 3)) (bv (1 : Fin 3)))).ex.all.ex

private lemma realize_σ₀ {B : Type 0} [S : (withLe L_E).Structure B] :
    B ⊨ σ₀ ↔ ∃ a : B, ∀ x : B, leRel S x a := by
  simp only [σ₀, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_ex, FirstOrder.Language.BoundedFormula.realize_all]
  refine exists_congr fun a => forall_congr' fun x => ?_
  rw [FirstOrder.Language.BoundedFormula.realize_rel₂]
  simp only [bv, FirstOrder.Language.Term.realize_var, Sum.elim_inr]
  have h1 : (Fin.snoc (Fin.snoc (default : Fin 0 → B) a) x : Fin 2 → B) 1 = x := by
    simp [Fin.snoc]
  have h0 : (Fin.snoc (Fin.snoc (default : Fin 0 → B) a) x : Fin 2 → B) 0 = a := by
    simp [Fin.snoc]
  rw [h1, h0]
  rfl

private lemma realize_σ₁ {B : Type 0} [S : (withLe L_E).Structure B] :
    B ⊨ σ₁ ↔ ∀ x : B, ∃ w : B, ∀ y : B, eqRel S x y → leRel S y w := by
  simp only [σ₁, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all, FirstOrder.Language.BoundedFormula.realize_ex,
    FirstOrder.Language.BoundedFormula.realize_imp]
  refine forall_congr' fun x => exists_congr fun w => forall_congr' fun y => ?_
  rw [FirstOrder.Language.BoundedFormula.realize_rel₂,
    FirstOrder.Language.BoundedFormula.realize_rel₂]
  simp only [bv, FirstOrder.Language.Term.realize_var, Sum.elim_inr]
  have h0 : (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → B) x) w) y : Fin 3 → B) 0 = x := by
    simp [Fin.snoc]
  have h1 : (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → B) x) w) y : Fin 3 → B) 1 = w := by
    simp [Fin.snoc]
  have h2 : (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → B) x) w) y : Fin 3 → B) 2 = y := by
    simp [Fin.snoc]
  rw [h0, h1, h2]
  rfl

private lemma realize_σ₂ {B : Type 0} [S : (withLe L_E).Structure B] :
    B ⊨ σ₂ ↔ ∃ a : B, ∀ z : B, ∃ x : B, leRel S x a ∧ eqRel S x z := by
  simp only [σ₂, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_ex, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_inf]
  refine exists_congr fun a => forall_congr' fun z => exists_congr fun x => ?_
  rw [FirstOrder.Language.BoundedFormula.realize_rel₂,
    FirstOrder.Language.BoundedFormula.realize_rel₂]
  simp only [bv, FirstOrder.Language.Term.realize_var, Sum.elim_inr]
  have h0 : (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → B) a) z) x : Fin 3 → B) 0 = a := by
    simp [Fin.snoc]
  have h1 : (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → B) a) z) x : Fin 3 → B) 1 = z := by
    simp [Fin.snoc]
  have h2 : (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → B) a) z) x : Fin 3 → B) 2 = x := by
    simp [Fin.snoc]
  rw [h0, h1, h2]
  rfl

private lemma leRel_chainStar {α : Ordinal.{0}} (C : ProperElementaryChain L_E T_E α)
    (x y : C.U) : leRel (chainStarStructure C) x y ↔ chainLe C x y :=
  Iff.rfl

private lemma not_omega1Like_of_σ₀ {B : Type 0} (S : (withLe L_E).Structure B)
    (h0 : @FirstOrder.Language.Sentence.Realize (withLe L_E) B S σ₀)
    (hΩ : IsOmega1Like B S) : False := by
  obtain ⟨a, ha⟩ := (realize_σ₀ (S := S)).1 h0
  let e : B ≃ {y : B // leRel S y a} :=
    { toFun := fun x => ⟨x, ha x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmk : Cardinal.mk B = Cardinal.aleph 0 := by
    rw [Cardinal.mk_congr e, hΩ.2 a]
  rw [hΩ.1, Cardinal.aleph_zero] at hmk
  exact Cardinal.aleph0_lt_aleph_one.ne' hmk

private lemma not_omega1Like_of_σ₁_σ₂ {B : Type 0} (S : (withLe L_E).Structure B)
    (h1 : @FirstOrder.Language.Sentence.Realize (withLe L_E) B S σ₁)
    (h2 : @FirstOrder.Language.Sentence.Realize (withLe L_E) B S σ₂)
    (hΩ : IsOmega1Like B S) : False := by
  have h1' := (realize_σ₁ (S := S)).1 h1
  obtain ⟨a, ha⟩ := (realize_σ₂ (S := S)).1 h2
  choose w hw using h1'
  have hseg : ∀ u : B, ({y : B | leRel S y u} : Set B).Countable := by
    intro u
    have hu : Cardinal.mk {y : B // leRel S y u} = ℵ₀ := by
      rw [hΩ.2 u, Cardinal.aleph_zero]
    exact Cardinal.le_aleph0_iff_set_countable.1 (le_of_eq hu)
  have hU_count : (⋃ x ∈ {y : B | leRel S y a}, {y : B | leRel S y (w x)}).Countable :=
    (hseg a).biUnion (fun x _ => hseg (w x))
  have hsub : (Set.univ : Set B) ⊆ ⋃ x ∈ {y : B | leRel S y a}, {y : B | leRel S y (w x)} := by
    intro z _
    obtain ⟨x, hxa, hxz⟩ := ha z
    exact Set.mem_biUnion hxa (hw x z hxz)
  have huniv_count : (Set.univ : Set B).Countable := hU_count.mono hsub
  have hle : Cardinal.mk B ≤ ℵ₀ := by
    rw [← Cardinal.mk_univ]
    exact Cardinal.le_aleph0_iff_set_countable.2 huniv_count
  rw [hΩ.1] at hle
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hle

/-! ### Countability and shrinking of initial ordinal segments -/

private lemma countable_Iio_of_card_le_aleph0 {o : Ordinal.{0}}
    (ho : o.card ≤ Cardinal.aleph 0) : Countable (Set.Iio o) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal]
  rw [Cardinal.aleph_zero] at ho
  simpa using Cardinal.lift_le.2 ho

private lemma small_of_countable {β : Type 1} [Countable β] : Small.{0} β := by
  obtain ⟨f, hf⟩ := exists_injective_nat β
  exact small_of_injective hf

/-! ### Case 1a: `α = 1` -/

private lemma refute_one :
    ¬ ∀ (C : ProperElementaryChain L_E T_E 1),
        ∃ (B : Type 0) (S : (withLe L_E).Structure B),
          @FirstOrder.Language.ElementarilyEquivalent (withLe L_E) C.U B
            (chainStarStructure C) S ∧
          IsOmega1Like B S := by
  intro h
  let cls : (ℕ × ℕ) ⊕ Empty → ℕ := Sum.elim Prod.fst Empty.elim
  have hcls : ∀ p : ℕ × ℕ, cls (Sum.inl p) = p.1 := fun _ => rfl
  let C : ProperElementaryChain L_E T_E 1 :=
    { U := (ℕ × ℕ) ⊕ Empty
      instStructure := clsStruct cls
      sub := fun _ => mkElemSub cls hcls Set.univ (fun _ => trivial)
      strictMono := fun i j hij => by
        have hi : i.1 = 0 := Order.lt_one_iff.1 i.2
        have hj : j.1 = 0 := Order.lt_one_iff.1 j.2
        exact False.elim (ne_of_lt hij (Subtype.ext (hi.trans hj.symm)))
      covers := by
        ext u
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        refine ⟨⟨0, Set.mem_Iio.2 zero_lt_one⟩, ?_⟩
        exact (mem_mkElemSub cls hcls Set.univ (fun _ => trivial) u).2 trivial
      models := fun _ => mkElemSub_models_TE cls hcls Set.univ (fun _ => trivial)
      countable := fun _ => inferInstance }
  obtain ⟨B, S, heqv, hΩ⟩ := h C
  have hC0 : @FirstOrder.Language.Sentence.Realize (withLe L_E) C.U
      (chainStarStructure C) σ₀ := by
    rw [realize_σ₀ (S := chainStarStructure C)]
    refine ⟨Sum.inl (0, 0), fun x => ?_⟩
    rw [leRel_chainStar]
    intro i _
    exact (mem_mkElemSub cls hcls Set.univ (fun _ => trivial) x).2 trivial
  have hB0 : @FirstOrder.Language.Sentence.Realize (withLe L_E) B S σ₀ :=
    (@FirstOrder.Language.elementarilyEquivalent_iff (withLe L_E) C.U B
      (chainStarStructure C) S).1 heqv σ₀ |>.1 hC0
  exact not_omega1Like_of_σ₀ S hB0 hΩ

/-! ### Case 1b: `α = Order.succ (Order.succ β)` -/

private lemma refute_succ_succ (β : Ordinal.{0})
    (hcard : (Order.succ (Order.succ β)).card ≤ Cardinal.aleph 0) :
    ¬ ∀ (C : ProperElementaryChain L_E T_E (Order.succ (Order.succ β))),
        ∃ (B : Type 0) (S : (withLe L_E).Structure B),
          @FirstOrder.Language.ElementarilyEquivalent (withLe L_E) C.U B
            (chainStarStructure C) S ∧
          IsOmega1Like B S := by
  intro h
  have hγ_card : (Order.succ β).card ≤ Cardinal.aleph 0 :=
    le_trans (Ordinal.card_le_card (Order.le_succ (Order.succ β))) hcard
  have _ : Countable (Set.Iio (Order.succ β)) := countable_Iio_of_card_le_aleph0 hγ_card
  have _ : Small.{0} (Set.Iio (Order.succ β)) := small_of_countable
  let e : Set.Iio (Order.succ β) ≃ Shrink.{0} (Set.Iio (Order.succ β)) :=
    equivShrink (Set.Iio (Order.succ β))
  have _ : Countable (Shrink.{0} (Set.Iio (Order.succ β))) := e.symm.injective.countable
  let U : Type 0 := (ℕ × ℕ) ⊕ Shrink.{0} (Set.Iio (Order.succ β))
  let cls : U → ℕ := Sum.elim Prod.fst (fun _ => 0)
  have hcls : ∀ p : ℕ × ℕ, cls (Sum.inl p) = p.1 := fun _ => rfl
  let carrier : Set.Iio (Order.succ (Order.succ β)) → Set U := fun δ =>
    {u : U | match u with
      | Sum.inl _ => True
      | Sum.inr t => (e.symm t).1 < δ.1}
  have hcar_inl : ∀ δ p, Sum.inl p ∈ carrier δ := fun _ _ => trivial
  let C : ProperElementaryChain L_E T_E (Order.succ (Order.succ β)) :=
    { U := U
      instStructure := clsStruct cls
      sub := fun δ => mkElemSub cls hcls (carrier δ) (hcar_inl δ)
      strictMono := by
        intro i j hij
        refine lt_of_le_of_ne ?_ ?_
        · intro u hu
          have hu' : u ∈ carrier i := (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) u).1 hu
          refine (mem_mkElemSub cls hcls (carrier j) (hcar_inl j) u).2 ?_
          cases u with
          | inl _ => exact trivial
          | inr t =>
            change (e.symm t).1 < i.1 at hu'
            exact lt_trans hu' hij
        · intro heq
          dsimp only at heq
          have hj_le : j.1 ≤ Order.succ β := Order.lt_succ_iff.1 j.2
          have hi_lt : i.1 < Order.succ β := lt_of_lt_of_le hij hj_le
          let t0 := e ⟨i.1, hi_lt⟩
          have hmem_j : Sum.inr t0 ∈ mkElemSub cls hcls (carrier j) (hcar_inl j) := by
            refine (mem_mkElemSub cls hcls (carrier j) (hcar_inl j) _).2 ?_
            change (e.symm (e ⟨i.1, hi_lt⟩)).1 < j.1
            simpa using hij
          have hmem_i : Sum.inr t0 ∈ mkElemSub cls hcls (carrier i) (hcar_inl i) :=
            heq.symm ▸ hmem_j
          have hmem_ci : Sum.inr t0 ∈ carrier i :=
            (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) _).1 hmem_i
          change (e.symm (e ⟨i.1, hi_lt⟩)).1 < i.1 at hmem_ci
          rw [e.symm_apply_apply] at hmem_ci
          exact lt_irrefl _ hmem_ci
      covers := by
        ext u
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        refine ⟨⟨Order.succ β, Order.lt_succ (Order.succ β)⟩, ?_⟩
        refine (mem_mkElemSub cls hcls (carrier _) (hcar_inl _) u).2 ?_
        cases u with
        | inl _ => exact trivial
        | inr t => exact (e.symm t).2
      models := fun δ => mkElemSub_models_TE cls hcls (carrier δ) (hcar_inl δ)
      countable := fun _ => inferInstance }
  obtain ⟨B, S, heqv, hΩ⟩ := h C
  have hC0 : @FirstOrder.Language.Sentence.Realize (withLe L_E) C.U
      (chainStarStructure C) σ₀ := by
    rw [realize_σ₀ (S := chainStarStructure C)]
    let a : U := Sum.inr (e ⟨β, Order.lt_succ β⟩)
    refine ⟨a, fun x => ?_⟩
    rw [leRel_chainStar]
    intro i hai
    have hai' : a ∈ carrier i := (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) a).1 hai
    change (e.symm (e ⟨β, Order.lt_succ β⟩)).1 < i.1 at hai'
    rw [e.symm_apply_apply] at hai'
    have hi_ge : Order.succ β ≤ i.1 := Order.succ_le_iff.2 hai'
    refine (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) x).2 ?_
    cases x with
    | inl _ => exact trivial
    | inr t =>
      show (e.symm t).1 < i.1
      exact lt_of_lt_of_le (e.symm t).2 hi_ge
  have hB0 : @FirstOrder.Language.Sentence.Realize (withLe L_E) B S σ₀ :=
    (@FirstOrder.Language.elementarilyEquivalent_iff (withLe L_E) C.U B
      (chainStarStructure C) S).1 heqv σ₀ |>.1 hC0
  exact not_omega1Like_of_σ₀ S hB0 hΩ

/-! ### Case 2: `α = o` or `α = Order.succ o` for a countable limit ordinal `o` -/

private lemma refute_limit_or_limit_succ (o α : Ordinal.{0})
    (ho : Order.IsSuccLimit o) (ho_card : o.card ≤ Cardinal.aleph 0)
    (hle : o ≤ α) (hα : α ≤ Order.succ o) :
    ¬ ∀ (C : ProperElementaryChain L_E T_E α),
        ∃ (B : Type 0) (S : (withLe L_E).Structure B),
          @FirstOrder.Language.ElementarilyEquivalent (withLe L_E) C.U B
            (chainStarStructure C) S ∧
          IsOmega1Like B S := by
  intro h
  have _ : Countable (Set.Iio o) := countable_Iio_of_card_le_aleph0 ho_card
  have _ : Small.{0} (Set.Iio o) := small_of_countable
  have ho_pos : 0 < o := ho.bot_lt
  have _ : Nonempty (Set.Iio o) := ⟨⟨0, ho_pos⟩⟩
  let e : Set.Iio o ≃ Shrink.{0} (Set.Iio o) := equivShrink (Set.Iio o)
  have _ : Countable (Shrink.{0} (Set.Iio o)) := e.symm.injective.countable
  obtain ⟨surj, hsurj⟩ := exists_surjective_nat (Set.Iio o)
  let seq : ℕ → Ordinal.{0} := fun n =>
    Nat.rec 0 (fun k acc => Order.succ (max acc (surj k).1)) n
  have hseq_lt : ∀ n : ℕ, seq n < o := by
    intro n
    induction n with
    | zero => exact ho_pos
    | succ k ih =>
      exact ho.succ_lt (max_lt ih (surj k).2)
  have hcof : ∀ γ : Ordinal.{0}, γ < o → ∃ n : ℕ, 1 ≤ n ∧ γ < seq n := by
    intro γ hγ
    obtain ⟨k, hk⟩ := hsurj ⟨γ, hγ⟩
    refine ⟨k + 1, Nat.succ_pos k, ?_⟩
    have hγ_eq : (surj k).1 = γ := congrArg Subtype.val hk
    have hle_max : γ ≤ max (seq k) (surj k).1 := by
      rw [← hγ_eq]
      exact le_max_right _ _
    exact lt_of_le_of_lt hle_max (Order.lt_succ _)
  let U : Type 0 := (ℕ × ℕ) ⊕ Shrink.{0} (Set.Iio o)
  let cls : U → ℕ := fun u =>
    match u with
    | Sum.inl p => p.1
    | Sum.inr t => @Nat.find _ (Classical.decPred _) (hcof (e.symm t).1 (e.symm t).2)
  have hcls : ∀ p : ℕ × ℕ, cls (Sum.inl p) = p.1 := fun _ => rfl
  have hcls_inr_spec : ∀ t : Shrink.{0} (Set.Iio o),
      1 ≤ cls (Sum.inr t) ∧ (e.symm t).1 < seq (cls (Sum.inr t)) := fun t =>
    @Nat.find_spec _ (Classical.decPred _) (hcof (e.symm t).1 (e.symm t).2)
  let carrier : Set.Iio α → Set U := fun δ =>
    {u : U | match u with
      | Sum.inl _ => True
      | Sum.inr t => (e.symm t).1 < δ.1}
  have hcar_inl : ∀ δ p, Sum.inl p ∈ carrier δ := fun _ _ => trivial
  let C : ProperElementaryChain L_E T_E α :=
    { U := U
      instStructure := clsStruct cls
      sub := fun δ => mkElemSub cls hcls (carrier δ) (hcar_inl δ)
      strictMono := by
        intro i j hij
        refine lt_of_le_of_ne ?_ ?_
        · intro u hu
          have hu' : u ∈ carrier i := (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) u).1 hu
          refine (mem_mkElemSub cls hcls (carrier j) (hcar_inl j) u).2 ?_
          cases u with
          | inl _ => exact trivial
          | inr t =>
            change (e.symm t).1 < i.1 at hu'
            exact lt_trans hu' hij
        · intro heq
          dsimp only at heq
          have hj_le : j.1 ≤ o := Order.lt_succ_iff.1 (lt_of_lt_of_le j.2 hα)
          have hi_lt : i.1 < o := lt_of_lt_of_le hij hj_le
          let t0 := e ⟨i.1, hi_lt⟩
          have hmem_j : Sum.inr t0 ∈ mkElemSub cls hcls (carrier j) (hcar_inl j) := by
            refine (mem_mkElemSub cls hcls (carrier j) (hcar_inl j) _).2 ?_
            change (e.symm (e ⟨i.1, hi_lt⟩)).1 < j.1
            simpa using hij
          have hmem_i : Sum.inr t0 ∈ mkElemSub cls hcls (carrier i) (hcar_inl i) :=
            heq.symm ▸ hmem_j
          have hmem_ci : Sum.inr t0 ∈ carrier i :=
            (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) _).1 hmem_i
          change (e.symm (e ⟨i.1, hi_lt⟩)).1 < i.1 at hmem_ci
          rw [e.symm_apply_apply] at hmem_ci
          exact lt_irrefl _ hmem_ci
      covers := by
        ext u
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        cases u with
        | inl p =>
          refine ⟨⟨0, lt_of_lt_of_le ho_pos hle⟩, ?_⟩
          exact (mem_mkElemSub cls hcls (carrier _) (hcar_inl _) (Sum.inl p)).2 trivial
        | inr t =>
          have hsucc_lt : Order.succ (e.symm t).1 < o := ho.succ_lt (e.symm t).2
          refine ⟨⟨Order.succ (e.symm t).1, lt_of_lt_of_le hsucc_lt hle⟩, ?_⟩
          refine (mem_mkElemSub cls hcls (carrier _) (hcar_inl _) (Sum.inr t)).2 ?_
          show (e.symm t).1 < Order.succ (e.symm t).1
          exact Order.lt_succ (e.symm t).1
      models := fun δ => mkElemSub_models_TE cls hcls (carrier δ) (hcar_inl δ)
      countable := fun _ => inferInstance }
  obtain ⟨B, S, heqv, hΩ⟩ := h C
  have hC1 : @FirstOrder.Language.Sentence.Realize (withLe L_E) C.U
      (chainStarStructure C) σ₁ := by
    rw [realize_σ₁ (S := chainStarStructure C)]
    intro x
    by_cases hx0 : cls x = 0
    · refine ⟨Sum.inl (0, 0), fun y hxy => ?_⟩
      rw [leRel_chainStar]
      have hy0 : cls y = 0 := by
        change cls x = cls y at hxy
        omega
      cases y with
      | inl p =>
        intro i _
        exact (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) (Sum.inl p)).2 trivial
      | inr t =>
        have hpos := (hcls_inr_spec t).1
        omega
    · let w : U := Sum.inr (e ⟨seq (cls x), hseq_lt (cls x)⟩)
      refine ⟨w, fun y hxy => ?_⟩
      rw [leRel_chainStar]
      intro i hwi
      have hwi' : w ∈ carrier i := (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) w).1 hwi
      change (e.symm (e ⟨seq (cls x), hseq_lt (cls x)⟩)).1 < i.1 at hwi'
      rw [e.symm_apply_apply] at hwi'
      refine (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) y).2 ?_
      cases y with
      | inl _ => exact trivial
      | inr t =>
        have hclsy : cls (Sum.inr t) = cls x := by
          change cls x = cls (Sum.inr t) at hxy
          exact hxy.symm
        have ht_lt : (e.symm t).1 < seq (cls x) := by
          rw [← hclsy]
          exact (hcls_inr_spec t).2
        show (e.symm t).1 < i.1
        exact lt_trans ht_lt hwi'
  have hC2 : @FirstOrder.Language.Sentence.Realize (withLe L_E) C.U
      (chainStarStructure C) σ₂ := by
    rw [realize_σ₂ (S := chainStarStructure C)]
    refine ⟨Sum.inl (0, 0), fun z => ⟨Sum.inl (cls z, 0), ?_, ?_⟩⟩
    · rw [leRel_chainStar]
      intro i _
      exact (mem_mkElemSub cls hcls (carrier i) (hcar_inl i) (Sum.inl (cls z, 0))).2 trivial
    · show cls (Sum.inl (cls z, 0)) = cls z
      exact hcls (cls z, 0)
  have hB1 : @FirstOrder.Language.Sentence.Realize (withLe L_E) B S σ₁ :=
    (@FirstOrder.Language.elementarilyEquivalent_iff (withLe L_E) C.U B
      (chainStarStructure C) S).1 heqv σ₁ |>.1 hC1
  have hB2 : @FirstOrder.Language.Sentence.Realize (withLe L_E) B S σ₂ :=
    (@FirstOrder.Language.elementarilyEquivalent_iff (withLe L_E) C.U B
      (chainStarStructure C) S).1 heqv σ₂ |>.1 hC2
  exact not_omega1Like_of_σ₁_σ₂ S hB1 hB2 hΩ

/-! ### Putting all nonzero countable ordinals together -/

private lemma refute_all_nonzero_countable :
    ¬ ∃ α : Ordinal.{0}, 0 < α ∧ α.card ≤ Cardinal.aleph 0 ∧
        ∀ (C : ProperElementaryChain L_E T_E α),
          ∃ (B : Type 0) (S : (withLe L_E).Structure B),
            @FirstOrder.Language.ElementarilyEquivalent (withLe L_E) C.U B
              (chainStarStructure C) S ∧
            IsOmega1Like B S := by
  rintro ⟨α, hα_pos, hα_card, hα⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨γ, rfl⟩ | hlim
  · exact lt_irrefl 0 hα_pos
  · rcases Ordinal.zero_or_succ_or_isSuccLimit γ with rfl | ⟨β, rfl⟩ | hγlim
    · rw [Order.succ_eq_add_one, zero_add] at hα
      exact refute_one hα
    · exact refute_succ_succ β hα_card hα
    · have hγ_card : γ.card ≤ Cardinal.aleph 0 :=
        le_trans (Ordinal.card_le_card (Order.le_succ γ)) hα_card
      exact refute_limit_or_limit_succ γ (Order.succ γ) hγlim hγ_card (Order.le_succ γ) le_rfl hα
  · exact refute_limit_or_limit_succ α α hlim hα_card le_rfl (Order.le_succ α) hα

end MO298826Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298826.main) := fun h =>
  MO298826Disproof.refute_all_nonzero_countable
    (@h MO298826Disproof.L_E MO298826Disproof.instCountableLE MO298826Disproof.T_E)
