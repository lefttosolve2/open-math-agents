import OMAStatements.S_mo_149349
import Mathlib
-- Credit: @pankajarm

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen

namespace OMA.X170w2b

open OMA.S_mo_149349

/-- vertex of a simplex -/
def vtx (K : SSet.{0}) {n : SimplexCategoryᵒᵖ} (σ : K.obj n) (k : Fin (n.unop.len + 1)) :
    K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ n.unop k).op σ

lemma tuples_map_fst {L V : Type} {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m)
    (x : (tuples L V).obj n) : ((tuples L V).map g x).1 = x.1 := rfl

lemma tuples_map_snd {L V : Type} {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m)
    (x : (tuples L V).obj n) (k : Fin (m.unop.len + 1)) :
    ((tuples L V).map g x).2 k = x.2 (g.unop.toOrderHom k) := rfl

lemma app_vtx {K : SSet.{0}} {L V : Type} (m : K ⟶ tuples L V) {n : SimplexCategoryᵒᵖ}
    (σ : K.obj n) (k : Fin (n.unop.len + 1)) :
    m.app _ (vtx K σ k) = ((m.app n σ).1, fun _ => (m.app n σ).2 k) := by
  unfold vtx
  rw [← ConcreteCategory.comp_apply, m.naturality]
  rfl

lemma tuples_hom_ext {K : SSet.{0}} {L V : Type} (m m' : K ⟶ tuples L V)
    (h : ∀ x : K _⦋0⦌, m.app _ x = m'.app _ x) : m = m' := by
  ext n σ
  have h0 := h (vtx K σ 0)
  rw [app_vtx, app_vtx] at h0
  refine Prod.ext (Prod.ext_iff.mp h0).1 ?_
  funext k
  have hk := h (vtx K σ k)
  rw [app_vtx, app_vtx] at hk
  exact congrFun (Prod.ext_iff.mp hk).2 0


lemma horn_vertex_mem {n : ℕ} (i : Fin (n + 2)) :
    (stdSimplex.obj₀Equiv.symm i : Δ[n + 1] _⦋0⦌) ∈ (Λ[n + 1, i]).obj _ := by
  rw [mem_horn_iff_notMem_range]
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨j, hj, ?_⟩
  rintro ⟨p, hp⟩
  exact hj hp.symm

lemma horn_component {L V : Type} {n : ℕ} {i : Fin (n + 2)}
    (u : (Λ[n + 1, i] : SSet) ⟶ tuples L V) (k : Fin (n + 2))
    (hs : (stdSimplex.obj₀Equiv.symm k : Δ[n + 1] _⦋0⦌) ∈ (Λ[n + 1, i]).obj _) :
    (u.app _ ⟨_, hs⟩).1 = (u.app _ ⟨_, horn_vertex_mem i⟩).1 := by
  obtain ⟨j, hji, hjk⟩ := (mem_horn_iff_notMem_range _ _).mp hs
  have hjk' : k ≠ j := fun h => hjk ⟨0, by subst h; rfl⟩
  have hτ : (stdSimplex.objEquiv.symm (SimplexCategory.δ j) : Δ[n + 1] _⦋n⦌) ∈
      (Λ[n + 1, i]).obj _ := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hji, ?_⟩
    rintro ⟨p, hp⟩
    exact Fin.succAbove_ne j p hp
  obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hjk'
  obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hji)
  let τ : (Λ[n + 1, i] : SSet) _⦋n⦌ := ⟨_, hτ⟩
  have e1 := app_vtx u τ p
  have e2 := app_vtx u τ q
  have v1 : vtx _ τ p = ⟨_, hs⟩ := by
    apply Subtype.ext
    ext a
    fin_cases a
    exact congrArg Fin.val hp
  have v2 : vtx _ τ q = ⟨_, horn_vertex_mem i⟩ := by
    apply Subtype.ext
    ext a
    fin_cases a
    exact congrArg Fin.val hq
  rw [v1] at e1
  rw [v2] at e2
  rw [e1, e2]


lemma tuples_fill {L V : Type} {n : ℕ} {i : Fin (n + 2)}
    (u : (Λ[n + 1, i] : SSet) ⟶ tuples L V) :
    ∃ a : Δ[n + 1] ⟶ tuples L V, Λ[n + 1, i].ι ≫ a = u := by
  classical
  let x0 : (Λ[n + 1, i] : SSet) _⦋0⦌ := ⟨_, horn_vertex_mem i⟩
  let v : Fin (n + 2) → V := fun k =>
    if h : (stdSimplex.obj₀Equiv.symm k : Δ[n + 1] _⦋0⦌) ∈ (Λ[n + 1, i]).obj _ then
      (u.app _ ⟨_, h⟩).2 0 else (u.app _ x0).2 0
  let s : (tuples L V) _⦋n + 1⦌ := ((u.app _ x0).1, v)
  refine ⟨yonedaEquiv.symm s, ?_⟩
  apply tuples_hom_ext
  rintro ⟨t, ht⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  refine Prod.ext ?_ ?_
  · exact (horn_component u k ht).symm
  · funext p
    fin_cases p
    show v k = _
    simp only [v, dif_pos ht]
    rfl


open modelCategoryQuillen in
lemma tuples_kan (L V : Type) : KanComplex (tuples L V) := by
  show Fibration _
  rw [fibration_iff]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ ↦ ?_⟩
  obtain ⟨a, ha⟩ := tuples_fill t
  exact ⟨⟨{ l := a, fac_left := ha, fac_right := by subsingleton }⟩⟩

open modelCategoryQuillen in
lemma project_fib : Fibration project := by
  rw [fibration_iff]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨a, ha⟩ := tuples_fill (t ≫ fst S_mo_149349.X S_mo_149349.Y)
  refine ⟨⟨{ l := lift a b, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp [ha]
    · have := sq.w
      simp only [project] at this
      simp [this]
  · simp [project]


lemma vtx_map (K : SSet.{0}) {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) (σ : K.obj n)
    (k : Fin (m.unop.len + 1)) :
    vtx K (K.map g σ) k = vtx K σ (g.unop.toOrderHom k) := by
  unfold vtx
  rw [← ConcreteCategory.comp_apply, ← K.map_comp]
  congr 2

lemma vtx_zero (K : SSet.{0}) (x : K _⦋0⦌) : vtx K x 0 = x := by
  unfold vtx
  have : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := by
    ext a : 3
    fin_cases a
    rfl
  rw [this, op_id, K.map_id]
  rfl

/-- maps into `Y` from vertex functions -/
def toY (K : SSet.{0}) (g : K _⦋0⦌ → Bool) : K ⟶ Y where
  app n := ↾fun σ => ((), fun k => g (vtx K σ k))
  naturality n m f := by
    apply TypeCat.homEquiv.injective
    funext σ
    change ((), fun k => g (vtx K (K.map f σ) k)) = ((), fun k => g (vtx K σ (f.unop.toOrderHom k)))
    simp only [vtx_map]

lemma toY_app0 (K : SSet.{0}) (g : K _⦋0⦌ → Bool) (x : K _⦋0⦌) :
    (toY K g).app _ x = ((), fun _ => g x) := by
  change ((), fun k => g (vtx K x k)) = _
  congr
  funext k
  fin_cases k
  rw [show ((⟨0, by omega⟩ : Fin 1)) = 0 from rfl, vtx_zero]


lemma Y_vertex_eq (y y' : Y _⦋0⦌) (h : y.2 0 = y'.2 0) : y = y' := by
  refine Prod.ext rfl ?_
  funext k
  fin_cases k
  exact h

/-- the homotopy -/
noncomputable def homH : E ⊗ Δ[1] ⟶ E :=
  lift (fst _ _ ≫ fst X Y) (toY (E ⊗ Δ[1]) (fun p =>
    if p.2 0 = 0 then (p.1.1).1 else (p.1.2).2 0))

noncomputable def theHomotopy : Homotopy (retract ≫ graph) (𝟙 E) where
  h := homH
  h₀ := by
    show ι₀ ≫ homH = retract ≫ graph
    apply CartesianMonoidalCategory.hom_ext
    · simp [homH, retract, graph]
    · simp only [homH, graph, retract, Category.assoc, lift_snd]
      apply tuples_hom_ext
      intro x
      apply Y_vertex_eq
      erw [NatTrans.comp_app, ConcreteCategory.comp_apply, toY_app0]
  h₁ := by
    show ι₁ ≫ homH = 𝟙 E
    apply CartesianMonoidalCategory.hom_ext
    · simp [homH]
    · simp only [homH, Category.assoc, lift_snd, Category.id_comp]
      apply tuples_hom_ext
      intro x
      apply Y_vertex_eq
      erw [NatTrans.comp_app, ConcreteCategory.comp_apply, toY_app0]
  rel := by
    ext n ⟨⟨a, ha⟩, b⟩
    · exact (ha : a ∈ (⊥ : E.Subcomplex).obj n).elim
    · exact ha.elim


lemma weak_filling : WeakFilling := by
  intro n i u b hub
  obtain ⟨a, ha⟩ := tuples_fill u
  let g : (Δ[n + 1] ⊗ Δ[1] : SSet) _⦋0⦌ → Bool := fun p =>
    if p.2 0 = 0 then (a.app _ p.1).1 else (b.app _ p.1).2 0
  refine ⟨a, toY _ g, ha, ?_, ?_, ?_⟩
  · apply tuples_hom_ext
    intro x
    apply Y_vertex_eq
    erw [NatTrans.comp_app, ConcreteCategory.comp_apply, toY_app0]
    rfl
  · apply tuples_hom_ext
    intro x
    apply Y_vertex_eq
    erw [NatTrans.comp_app, ConcreteCategory.comp_apply, toY_app0]
    rfl
  · apply tuples_hom_ext
    rintro ⟨q, t⟩
    apply Y_vertex_eq
    erw [NatTrans.comp_app, ConcreteCategory.comp_apply, toY_app0]
    by_cases ht : t 0 = 0
    · have e := congrArg (fun m => (m.app _ q).1) ha
      simp only at e
      change (if t 0 = 0 then (a.app _ q.1).1 else (b.app _ q.1).2 0) = (u.app _ q).1
      rw [if_pos ht, ← e]
      rfl
    · have e := congrArg (fun m => (m.app _ q).2 0) hub
      simp only at e
      change (if t 0 = 0 then (a.app _ q.1).1 else (b.app _ q.1).2 0) = (u.app _ q).1
      rw [if_neg ht]
      exact e.symm


/-- the first coordinate component invariant -/
noncomputable def compInv : π₀ (homotopyFiber : SSet) → Bool :=
  π₀.lift (fun z => z.1.1.1) (by
    intro x₀ x₁ e
    rcases e with ⟨ed, rfl, rfl⟩
    rfl)

lemma not_surj : ¬ Function.Surjective (mapπ₀ comparison) := by
  have hw : (((true, fun _ => false), base) : E _⦋0⦌) ∈ homotopyFiber.obj _ := by
    show project.app _ (((true, fun _ => false), base) : E _⦋0⦌) ∈ (Subcomplex.ofSimplex base).obj _
    exact Subcomplex.mem_ofSimplex_obj base
  intro hs
  obtain ⟨y, hy⟩ := hs (π₀.mk ⟨_, hw⟩)
  have h1 : compInv (π₀.mk ⟨_, hw⟩) = true := rfl
  rw [← hy] at h1
  revert h1
  induction y using π₀.rec with
  | mk z =>
    change compInv (π₀.mk (comparison.app _ z)) = true → False
    change z.1.1 = true → False
    have hz' : f.app _ z.1 ∈ (Subcomplex.ofSimplex base).obj _ := z.2
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hz'
    obtain ⟨g, hg⟩ := hz'
    have := congrArg (fun w : Y _⦋0⦌ => w.2 0) hg
    change false = z.1.1 at this
    rw [← this]
    simp

end OMA.X170w2b

theorem OMA.solution : type_of% @OMA.S_mo_149349.main :=
  ⟨OMA.X170w2b.tuples_kan _ _, OMA.X170w2b.tuples_kan _ _, OMA.X170w2b.project_fib,
    by simp [OMA.S_mo_149349.graph, OMA.S_mo_149349.project],
    by simp [OMA.S_mo_149349.graph, OMA.S_mo_149349.retract],
    ⟨OMA.X170w2b.theHomotopy⟩, OMA.X170w2b.weak_filling, OMA.X170w2b.not_surj⟩
