import OMAStatements.S_mo_212081
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.NatIso
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open CategoryTheory CategoryTheory.Limits OMA.S_mo_212081

universe u

section

private lemma fin_sum_ite_eq' {R : Type u} [AddCommMonoid R] {m : ℕ} (i : Fin m)
    (a : Fin m → R) :
    (Finset.univ.sum fun j : Fin m => if j = i then a j else 0) = a i :=
  Eq.trans (Finset.sum_ite_eq' Finset.univ i a) (if_pos (Finset.mem_univ i))

private lemma fin_sum_ite_eq {R : Type u} [AddCommMonoid R] {m : ℕ} (i : Fin m)
    (a : Fin m → R) :
    (Finset.univ.sum fun j : Fin m => if i = j then a j else 0) = a i :=
  Eq.trans (Finset.sum_ite_eq Finset.univ i a) (if_pos (Finset.mem_univ i))

private lemma linearLawvereTheory_tuple_eq (R : Type u) [CommSemiring R] {m n : ℕ}
    (f : Fin n → Fin 1 → Fin m → R) :
    ((linearLawvereTheory R).tuple f : Fin n → Fin m → R) = fun k j => f k 0 j := by
  have hspec := Classical.choose_spec ((linearLawvereTheory R).isProduct m n f)
  refine (hspec.2 _ hspec.1).trans (hspec.2 (fun k j => f k 0 j) fun i => ?_).symm
  funext d j
  rw [Subsingleton.elim d 0]
  change (Finset.univ.sum fun k : Fin n => (if i = k then (1 : R) else 0) * f k 0 j) = f i 0 j
  have hc : (Finset.univ.sum fun k : Fin n => (if i = k then (1 : R) else 0) * f k 0 j) =
      Finset.univ.sum fun k : Fin n => if i = k then f k 0 j else 0 :=
    Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [hc, fin_sum_ite_eq]

/-! ### Basic operations in a Lawvere theory -/

private abbrev lcomp (T : LawvereTheory.{u}) {l m n : ℕ}
    (f : T.HomArity l m) (g : T.HomArity m n) : T.HomArity l n :=
  T.cat.comp f g

private abbrev lid (T : LawvereTheory.{u}) (n : ℕ) : T.HomArity n n :=
  T.cat.id ⟨n⟩

private lemma lcomp_id (T : LawvereTheory.{u}) {m n : ℕ} (f : T.HomArity m n) :
    lcomp T f (lid T n) = f :=
  T.cat.comp_id f

private lemma lid_comp (T : LawvereTheory.{u}) {m n : ℕ} (f : T.HomArity m n) :
    lcomp T (lid T m) f = f :=
  T.cat.id_comp f

private lemma lassoc (T : LawvereTheory.{u}) {k l m n : ℕ}
    (f : T.HomArity k l) (g : T.HomArity l m) (h : T.HomArity m n) :
    lcomp T (lcomp T f g) h = lcomp T f (lcomp T g h) :=
  T.cat.assoc f g h

private lemma tuple_proj (T : LawvereTheory.{u}) {m n : ℕ}
    (f : Fin n → T.HomArity m 1) (i : Fin n) :
    lcomp T (T.tuple f) (T.proj n i) = f i :=
  (Classical.choose_spec (T.isProduct m n f)).1 i

private lemma hom_ext (T : LawvereTheory.{u}) {m n : ℕ} {g₁ g₂ : T.HomArity m n}
    (h : ∀ i : Fin n, lcomp T g₁ (T.proj n i) = lcomp T g₂ (T.proj n i)) :
    g₁ = g₂ := by
  have spec := (Classical.choose_spec (T.isProduct m n (fun i => lcomp T g₂ (T.proj n i)))).2
  exact (spec g₁ h).trans (spec g₂ (fun _ => rfl)).symm

private lemma comp_tuple (T : LawvereTheory.{u}) {l m n : ℕ}
    (f : T.HomArity l m) (g : Fin n → T.HomArity m 1) :
    lcomp T f (T.tuple g) = T.tuple (fun i => lcomp T f (g i)) := by
  apply hom_ext T
  intro i
  rw [lassoc, tuple_proj, tuple_proj]

private lemma tuple_proj_self (T : LawvereTheory.{u}) (n : ℕ) :
    T.tuple (T.proj n) = lid T n := by
  apply hom_ext T
  intro i
  rw [tuple_proj, lid_comp]

private lemma morph_ext {T S : LawvereTheory.{u}} {F G : T.Morphism S}
    (h : ∀ {m n : ℕ} (f : T.HomArity m n), F.map f = G.map f) : F = G := by
  cases F with | mk m₁ i₁ c₁ p₁ =>
  cases G with | mk m₂ i₂ c₂ p₂ =>
  have hm : @m₁ = @m₂ := funext fun _ => funext fun _ => funext fun f => h f
  subst hm; rfl

private lemma map_tuple {T S : LawvereTheory.{u}} (F : T.Morphism S) {m n : ℕ}
    (f : Fin n → T.HomArity m 1) :
    F.map (T.tuple f) = S.tuple (fun i => F.map (f i)) := by
  apply hom_ext S
  intro i
  rw [tuple_proj]
  exact ((congrArg (S.cat.comp (F.map (T.tuple f))) (F.map_proj n i)).symm.trans
    (F.map_comp (T.tuple f) (T.proj n i)).symm).trans (congrArg F.map (tuple_proj T f i))

/-- Reindexing an operation `f : k ⟶ 1` along `α : Fin k → Fin r`. -/
private noncomputable def pull (T : LawvereTheory.{u}) {k r : ℕ}
    (α : Fin k → Fin r) (f : T.HomArity k 1) : T.HomArity r 1 :=
  lcomp T (T.tuple (fun i => T.proj r (α i))) f

private lemma pull_id (T : LawvereTheory.{u}) {k : ℕ} (f : T.HomArity k 1) :
    pull T id f = f := by
  simp only [pull, id, tuple_proj_self, lid_comp]

private lemma pull_pull (T : LawvereTheory.{u}) {k r s : ℕ}
    (α : Fin k → Fin r) (β : Fin r → Fin s) (f : T.HomArity k 1) :
    pull T β (pull T α f) = pull T (β ∘ α) f := by
  simp only [pull, ← lassoc, comp_tuple, tuple_proj, Function.comp_apply]

private lemma pull_proj (T : LawvereTheory.{u}) {k r : ℕ}
    (α : Fin k → Fin r) (i : Fin k) :
    pull T α (T.proj k i) = T.proj r (α i) :=
  tuple_proj T _ i

private lemma pull_comp_tuple (T : LawvereTheory.{u}) {m r s : ℕ}
    (α : Fin r → Fin s) (g : Fin m → T.HomArity r 1) (h : T.HomArity m 1) :
    pull T α (lcomp T (T.tuple g) h) = lcomp T (T.tuple (fun i => pull T α (g i))) h := by
  simp only [pull, ← lassoc, comp_tuple]

private lemma map_pull {T S : LawvereTheory.{u}} (F : T ⟶ S) {k r : ℕ}
    (α : Fin k → Fin r) (f : T.HomArity k 1) :
    F.map (pull T α f) = pull S α (F.map f) := by
  simp only [pull, F.map_comp, map_tuple, F.map_proj]

/-! ### Models and free models of a Lawvere theory -/

private structure Model (T : LawvereTheory.{u}) : Type (u + 1) where
  A : Type u
  act : ∀ {m : ℕ}, T.HomArity m 1 → (Fin m → A) → A
  act_proj : ∀ {m : ℕ} (i : Fin m) (v : Fin m → A), act (T.proj m i) v = v i
  act_comp : ∀ {l m : ℕ} (g : Fin m → T.HomArity l 1) (h : T.HomArity m 1) (v : Fin l → A),
    act (lcomp T (T.tuple g) h) v = act h (fun i => act (g i) v)

private lemma Model.act_pull {T : LawvereTheory.{u}} (M : Model T) {k r : ℕ}
    (α : Fin k → Fin r) (f : T.HomArity k 1) (w : Fin r → M.A) :
    M.act (pull T α f) w = M.act f (w ∘ α) := by
  rw [pull, M.act_comp]
  congr 1
  funext i
  exact M.act_proj (α i) w

private lemma Model.act_id {T : LawvereTheory.{u}} (M : Model T) (v : Fin 1 → M.A) :
    M.act (lid T 1) v = v 0 := by
  change M.act (T.cat.id ⟨1⟩) v = v 0
  rw [← T.proj_one, M.act_proj]

private structure ModelHom {T : LawvereTheory.{u}} (M N : Model T) : Type u where
  toFun : M.A → N.A
  map_act : ∀ {m : ℕ} (f : T.HomArity m 1) (v : Fin m → M.A),
    toFun (M.act f v) = N.act f (toFun ∘ v)

private lemma ModelHom.ext {T : LawvereTheory.{u}} {M N : Model T} {φ ψ : ModelHom M N}
    (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ; cases ψ; simp only [mk.injEq]; funext x; exact h x

/-- For a commutative Lawvere theory `T`, `ModelHom M N` inherits a pointwise `T`-model
structure. -/
private noncomputable def homModel {T : LawvereTheory.{u}} (hT : T.IsCommutative)
    (M N : Model T) : Model T where
  A := ModelHom M N
  act {m} f φ :=
    { toFun := fun x => N.act f (fun i => (φ i).toFun x)
      map_act := fun {n} g y => by
        have hstep : N.act f (fun i => (φ i).toFun (M.act g y)) =
            N.act f (fun i => N.act g (fun j => (φ i).toFun (y j))) :=
          congrArg (N.act f) (funext fun i => (φ i).map_act g y)
        change N.act f (fun i => (φ i).toFun (M.act g y)) =
          N.act g (fun j => N.act f (fun i => (φ i).toFun (y j)))
        rw [hstep]
        let z : Fin (m * n) → N.A := fun p =>
          (φ (finProdFinEquiv.symm p).1).toFun (y (finProdFinEquiv.symm p).2)
        have hL : N.act f (fun i => N.act g (fun j => (φ i).toFun (y j))) =
            N.act (lcomp T (T.tuple fun i : Fin m =>
              lcomp T (T.tuple fun j : Fin n => T.proj (m * n) (finProdFinEquiv (i, j))) g) f)
              z := by
          rw [N.act_comp]
          congr 1; funext i
          rw [N.act_comp]
          congr 1; funext j
          simp only [N.act_proj, z, Equiv.symm_apply_apply]
        have hR : N.act g (fun j => N.act f (fun i => (φ i).toFun (y j))) =
            N.act (lcomp T (T.tuple fun j : Fin n =>
              lcomp T (T.tuple fun i : Fin m => T.proj (m * n) (finProdFinEquiv (i, j))) f) g)
              z := by
          rw [N.act_comp]
          congr 1; funext j
          rw [N.act_comp]
          congr 1; funext i
          simp only [N.act_proj, z, Equiv.symm_apply_apply]
        exact hL.trans ((congrArg (fun op => N.act op z) (hT m n f g)).trans hR.symm) }
  act_proj i φ := ModelHom.ext fun x => N.act_proj i (fun j => (φ j).toFun x)
  act_comp g h φ := ModelHom.ext fun x => N.act_comp g h (fun j => (φ j).toFun x)

private def evalModelHom {T : LawvereTheory.{u}} (hT : T.IsCommutative)
    (M N : Model T) (x : M.A) : ModelHom (homModel hT M N) N where
  toFun φ := φ.toFun x
  map_act _ _ := rfl

/-- Raw representatives of elements of the free `T`-model on a small type `X : Type`. -/
private def FreeRaw (T : LawvereTheory.{u}) (X : Type) : Type u :=
  Σ k : ℕ, T.HomArity k 1 × (Fin k → X)

private def FreeRel (T : LawvereTheory.{u}) (X : Type) (a b : FreeRaw T X) : Prop :=
  ∃ (r : ℕ) (w : Fin r → X) (α : Fin a.1 → Fin r) (β : Fin b.1 → Fin r),
    (∀ i, w (α i) = a.2.2 i) ∧ (∀ j, w (β j) = b.2.2 j) ∧
    pull T α a.2.1 = pull T β b.2.1

private lemma list_factor {X : Type} {L : List X} {k : ℕ} {u : Fin k → X}
    (hu : ∀ i, u i ∈ L) :
    ∃ α : Fin k → Fin L.length, ∀ i, L.get (α i) = u i :=
  ⟨fun i => Classical.choose (List.mem_iff_get.mp (hu i)),
   fun i => Classical.choose_spec (List.mem_iff_get.mp (hu i))⟩

private def freeSetoid (T : LawvereTheory.{u}) (X : Type) [DecidableEq X] :
    Setoid (FreeRaw T X) where
  r := FreeRel T X
  iseqv :=
    { refl := fun a => ⟨a.1, a.2.2, id, id, fun _ => rfl, fun _ => rfl, rfl⟩
      symm := fun ⟨r, w, α, β, hα, hβ, heq⟩ => ⟨r, w, β, α, hβ, hα, heq.symm⟩
      trans := fun {a b c} ⟨r₁, w₁, α₁, β₁, hα₁, hβ₁, h₁⟩ ⟨r₂, w₂, α₂, β₂, hα₂, hβ₂, h₂⟩ => by
        let L : List X := (List.ofFn w₁ ++ List.ofFn w₂).dedup
        have hnd : L.Nodup := List.nodup_dedup _
        obtain ⟨γ₁, hγ₁⟩ := list_factor (L := L) (u := w₁) fun p =>
          List.mem_dedup.mpr (List.mem_append_left _ (List.mem_ofFn.mpr ⟨p, rfl⟩))
        obtain ⟨γ₂, hγ₂⟩ := list_factor (L := L) (u := w₂) fun q =>
          List.mem_dedup.mpr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨q, rfl⟩))
        have hmid : γ₁ ∘ β₁ = γ₂ ∘ α₂ := by
          funext j
          apply hnd.get_inj_iff.mp
          simp only [Function.comp_apply, hγ₁, hγ₂, hβ₁, hα₂]
        refine ⟨L.length, L.get, γ₁ ∘ α₁, γ₂ ∘ β₂,
          fun i => by simp only [Function.comp_apply, hγ₁, hα₁],
          fun j => by simp only [Function.comp_apply, hγ₂, hβ₂], ?_⟩
        rw [← pull_pull, h₁, pull_pull, hmid, ← pull_pull, h₂, pull_pull] }

private abbrev FreeCarrier (T : LawvereTheory.{u}) (X : Type) [DecidableEq X] : Type u :=
  Quotient (freeSetoid T X)

private noncomputable def freeActRaw (T : LawvereTheory.{u}) (X : Type) [DecidableEq X]
    {m : ℕ} (h : T.HomArity m 1) (rep : Fin m → FreeRaw T X) : FreeCarrier T X :=
  let L : List X := ((List.finRange m).flatMap fun i => List.ofFn (rep i).2.2).dedup
  have hmem : ∀ (i : Fin m) (j : Fin (rep i).1), (rep i).2.2 j ∈ L := fun i j =>
    List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, List.mem_ofFn.mpr ⟨j, rfl⟩⟩)
  let α : ∀ i : Fin m, Fin (rep i).1 → Fin L.length := fun i =>
    Classical.choose (list_factor (hmem i))
  Quotient.mk (freeSetoid T X) ⟨L.length, lcomp T (T.tuple fun i => pull T (α i) (rep i).2.1) h,
    L.get⟩

private lemma freeActRaw_spec (T : LawvereTheory.{u}) (X : Type) [DecidableEq X]
    {m : ℕ} (h : T.HomArity m 1) (rep : Fin m → FreeRaw T X)
    {r : ℕ} (w : Fin r → X) (β : ∀ i : Fin m, Fin (rep i).1 → Fin r)
    (hβ : ∀ i j, w (β i j) = (rep i).2.2 j) :
    freeActRaw T X h rep =
      Quotient.mk (freeSetoid T X)
        ⟨r, lcomp T (T.tuple fun i => pull T (β i) (rep i).2.1) h, w⟩ := by
  dsimp only [freeActRaw]
  apply Quotient.sound
  set L : List X := ((List.finRange m).flatMap fun i => List.ofFn (rep i).2.2).dedup
  have hmem : ∀ (i : Fin m) (j : Fin (rep i).1), (rep i).2.2 j ∈ L := fun i j =>
    List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, List.mem_ofFn.mpr ⟨j, rfl⟩⟩)
  let α : ∀ i : Fin m, Fin (rep i).1 → Fin L.length := fun i =>
    Classical.choose (list_factor (hmem i))
  have hα : ∀ i j, L.get (α i j) = (rep i).2.2 j := fun i =>
    Classical.choose_spec (list_factor (hmem i))
  let M : List X := (L ++ List.ofFn w).dedup
  have hnd : M.Nodup := List.nodup_dedup _
  obtain ⟨γ₁, hγ₁⟩ := list_factor (L := M) (u := L.get) fun p =>
    List.mem_dedup.mpr (List.mem_append_left _ (List.get_mem L p))
  obtain ⟨γ₂, hγ₂⟩ := list_factor (L := M) (u := w) fun q =>
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨q, rfl⟩))
  refine ⟨M.length, M.get, γ₁, γ₂, hγ₁, hγ₂, ?_⟩
  rw [pull_comp_tuple, pull_comp_tuple]
  congr 2
  funext i
  rw [pull_pull, pull_pull]
  have heq : γ₁ ∘ α i = γ₂ ∘ β i := by
    funext j
    apply hnd.get_inj_iff.mp
    simp only [Function.comp_apply, hγ₁, hγ₂, hα, hβ]
  rw [heq]

private lemma freeActRaw_wd (T : LawvereTheory.{u}) (X : Type) [DecidableEq X]
    {m : ℕ} (h : T.HomArity m 1) {rep₁ rep₂ : Fin m → FreeRaw T X}
    (hrel : ∀ i, FreeRel T X (rep₁ i) (rep₂ i)) :
    freeActRaw T X h rep₁ = freeActRaw T X h rep₂ := by
  choose r w α β hα hβ heq using hrel
  let M : List X := ((List.finRange m).flatMap fun i => List.ofFn (w i)).dedup
  obtain ⟨γ, hγ⟩ : ∃ γ : ∀ i : Fin m, Fin (r i) → Fin M.length,
      ∀ i p, M.get (γ i p) = w i p := by
    have hex : ∀ i : Fin m, ∃ g : Fin (r i) → Fin M.length, ∀ p, M.get (g p) = w i p :=
      fun i => list_factor fun p =>
        List.mem_dedup.mpr (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, List.mem_ofFn.mpr ⟨p, rfl⟩⟩)
    exact ⟨fun i => Classical.choose (hex i), fun i => Classical.choose_spec (hex i)⟩
  rw [freeActRaw_spec T X h rep₁ M.get (fun i => γ i ∘ α i)
        (fun i j => by simp only [Function.comp_apply, hγ, hα]),
      freeActRaw_spec T X h rep₂ M.get (fun i => γ i ∘ β i)
        (fun i j => by simp only [Function.comp_apply, hγ, hβ])]
  have hfg : (fun i => pull T (γ i ∘ α i) (rep₁ i).2.1) =
      (fun i => pull T (γ i ∘ β i) (rep₂ i).2.1) := by
    funext i
    rw [← pull_pull, ← pull_pull, heq i]
  rw [hfg]

private noncomputable def freeModel (T : LawvereTheory.{u}) (X : Type) [DecidableEq X] :
    Model T where
  A := FreeCarrier T X
  act h v := freeActRaw T X h (fun i => Quotient.out (v i))
  act_proj {m} i v := by
    let rep : Fin m → FreeRaw T X := fun j => Quotient.out (v j)
    let M : List X := ((List.finRange m).flatMap fun j => List.ofFn (rep j).2.2).dedup
    have hmem : ∀ (j : Fin m) (p : Fin (rep j).1), (rep j).2.2 p ∈ M := fun j p =>
      List.mem_dedup.mpr (List.mem_flatMap.mpr
        ⟨j, List.mem_finRange j, List.mem_ofFn.mpr ⟨p, rfl⟩⟩)
    let β : ∀ j : Fin m, Fin (rep j).1 → Fin M.length := fun j =>
      Classical.choose (list_factor (hmem j))
    have hβ : ∀ j p, M.get (β j p) = (rep j).2.2 p := fun j =>
      Classical.choose_spec (list_factor (hmem j))
    rw [freeActRaw_spec T X (T.proj m i) rep M.get β hβ, tuple_proj]
    have hmk : Quotient.mk (freeSetoid T X) ⟨M.length, pull T (β i) (rep i).2.1, M.get⟩ =
        Quotient.mk (freeSetoid T X) (rep i) :=
      Quotient.sound ⟨M.length, M.get, id, β i, fun _ => rfl, hβ i, pull_id T _⟩
    exact hmk.trans (Quotient.out_eq (v i))
  act_comp {l m} g h v := by
    let rep : Fin l → FreeRaw T X := fun j => Quotient.out (v j)
    let M : List X := ((List.finRange l).flatMap fun j => List.ofFn (rep j).2.2).dedup
    have hmem : ∀ (j : Fin l) (p : Fin (rep j).1), (rep j).2.2 p ∈ M := fun j p =>
      List.mem_dedup.mpr (List.mem_flatMap.mpr
        ⟨j, List.mem_finRange j, List.mem_ofFn.mpr ⟨p, rfl⟩⟩)
    let β : ∀ j : Fin l, Fin (rep j).1 → Fin M.length := fun j =>
      Classical.choose (list_factor (hmem j))
    have hβ : ∀ j p, M.get (β j p) = (rep j).2.2 p := fun j =>
      Classical.choose_spec (list_factor (hmem j))
    let mid : Fin m → FreeRaw T X := fun i =>
      ⟨M.length, lcomp T (T.tuple fun j => pull T (β j) (rep j).2.1) (g i), M.get⟩
    have hmid : ∀ i : Fin m,
        FreeRel T X (Quotient.out (freeActRaw T X (g i) rep)) (mid i) := fun i =>
      @Quotient.exact _ (freeSetoid T X) _ _
        ((Quotient.out_eq (freeActRaw T X (g i) rep)).trans
          (freeActRaw_spec T X (g i) rep M.get β hβ))
    rw [freeActRaw_spec T X (lcomp T (T.tuple g) h) rep M.get β hβ,
        freeActRaw_wd T X h hmid,
        freeActRaw_spec T X h mid M.get (fun _ => id) (fun _ _ => rfl)]
    simp only [mid, pull_id, ← comp_tuple, lassoc]

private def freeEta (T : LawvereTheory.{u}) (X : Type) [DecidableEq X] (x : X) :
    (freeModel T X).A :=
  Quotient.mk (freeSetoid T X) ⟨1, lid T 1, fun _ => x⟩

private lemma free_mk_eq_act (T : LawvereTheory.{u}) (X : Type) [DecidableEq X]
    {k : ℕ} (f : T.HomArity k 1) (u : Fin k → X) :
    (Quotient.mk (freeSetoid T X) ⟨k, f, u⟩ : (freeModel T X).A) =
      (freeModel T X).act f (fun i => freeEta T X (u i)) := by
  let rep : Fin k → FreeRaw T X := fun i => ⟨1, lid T 1, fun _ => u i⟩
  have hrel : ∀ i, FreeRel T X (Quotient.out (freeEta T X (u i))) (rep i) := fun i =>
    Quotient.exact (Quotient.out_eq (freeEta T X (u i)))
  change Quotient.mk (freeSetoid T X) ⟨k, f, u⟩ = freeActRaw T X f _
  rw [freeActRaw_wd T X f hrel,
      freeActRaw_spec T X f rep u (fun i _ => i) (fun _ _ => rfl)]
  have hpull : (fun i : Fin k => pull T (fun _ : Fin 1 => i) (lid T 1)) = T.proj k := by
    funext i
    change pull T (fun _ : Fin 1 => i) (T.cat.id ⟨1⟩) = T.proj k i
    rw [← T.proj_one, pull_proj]
  rw [hpull, tuple_proj_self, lid_comp]

private noncomputable def freeLift {T : LawvereTheory.{u}} {X : Type} [DecidableEq X]
    {M : Model T} (σ : X → M.A) : ModelHom (freeModel T X) M where
  toFun := Quotient.lift (fun a : FreeRaw T X => M.act a.2.1 (σ ∘ a.2.2))
    fun a b ⟨r, w, α, β, hα, hβ, heq⟩ => by
      have ha : σ ∘ a.2.2 = (σ ∘ w) ∘ α := by funext i; simp only [Function.comp_apply, hα]
      have hb : σ ∘ b.2.2 = (σ ∘ w) ∘ β := by funext j; simp only [Function.comp_apply, hβ]
      rw [ha, hb, ← M.act_pull, ← M.act_pull, heq]
  map_act {m} h v := by
    let rep : Fin m → FreeRaw T X := fun i => Quotient.out (v i)
    let L : List X := ((List.finRange m).flatMap fun i => List.ofFn (rep i).2.2).dedup
    have hmem : ∀ (i : Fin m) (j : Fin (rep i).1), (rep i).2.2 j ∈ L := fun i j =>
      List.mem_dedup.mpr (List.mem_flatMap.mpr
        ⟨i, List.mem_finRange i, List.mem_ofFn.mpr ⟨j, rfl⟩⟩)
    let α : ∀ i : Fin m, Fin (rep i).1 → Fin L.length := fun i =>
      Classical.choose (list_factor (hmem i))
    have hα : ∀ i j, L.get (α i j) = (rep i).2.2 j := fun i =>
      Classical.choose_spec (list_factor (hmem i))
    change _ = _
    rw [(show (freeModel T X).act h v =
          Quotient.mk (freeSetoid T X)
            ⟨L.length, lcomp T (T.tuple fun i => pull T (α i) (rep i).2.1) h, L.get⟩ from
        freeActRaw_spec T X h rep L.get α hα)]
    change M.act (lcomp T (T.tuple fun i => pull T (α i) (rep i).2.1) h) (σ ∘ L.get) = _
    rw [M.act_comp]
    congr 1; funext i
    rw [M.act_pull]
    have hcomp : (σ ∘ L.get) ∘ α i = σ ∘ (rep i).2.2 := by
      funext j; simp only [Function.comp_apply, hα]
    have hcomp : (σ ∘ L.get) ∘ α i = σ ∘ (rep i).2.2 := by
      funext j; exact congrArg σ (hα i j)
    rw [hcomp]
    have hv : Quotient.mk (freeSetoid T X) (rep i) = v i := Quotient.out_eq (v i)
    exact congrArg (fun z : FreeCarrier T X =>
      Quotient.lift (fun a : FreeRaw T X => M.act a.2.1 (σ ∘ a.2.2)) _ z) hv

private lemma freeLift_eta {T : LawvereTheory.{u}} {X : Type} [DecidableEq X]
    {M : Model T} (σ : X → M.A) (x : X) :
    (freeLift σ).toFun (freeEta T X x) = σ x :=
  M.act_id (fun _ => σ x)

private lemma freeHom_ext {T : LawvereTheory.{u}} {X : Type} [DecidableEq X]
    {M : Model T} {φ ψ : ModelHom (freeModel T X) M}
    (h : ∀ x : X, φ.toFun (freeEta T X x) = ψ.toFun (freeEta T X x)) :
    φ = ψ := by
  apply ModelHom.ext
  intro z
  refine Quotient.inductionOn z fun ⟨k, f, u⟩ => ?_
  rw [free_mk_eq_act, φ.map_act, ψ.map_act]
  congr 1; funext i
  exact h (u i)

/-- Restriction of scalars of a `S`-model along `F : T ⟶ S`. -/
private def restrictModel {T S : LawvereTheory.{u}} (F : T ⟶ S) (N : Model S) : Model T where
  A := N.A
  act f v := N.act (F.map f) v
  act_proj i v := by rw [F.map_proj, N.act_proj]
  act_comp g h v := by rw [F.map_comp, map_tuple, N.act_comp]

/-- Functorial action of a Lawvere-theory morphism `F : T ⟶ S` on `freeModel`. -/
private noncomputable def freeMap {T S : LawvereTheory.{u}} (F : T ⟶ S)
    (X : Type) [DecidableEq X] :
    ModelHom (freeModel T X) (restrictModel F (freeModel S X)) :=
  freeLift (M := restrictModel F (freeModel S X)) (freeEta S X)

private lemma freeMap_eta {T S : LawvereTheory.{u}} (F : T ⟶ S)
    (X : Type) [DecidableEq X] (x : X) :
    (freeMap F X).toFun (freeEta T X x) = freeEta S X x :=
  freeLift_eta _ x

private lemma freeMap_mk {T S : LawvereTheory.{u}} (F : T ⟶ S)
    (X : Type) [DecidableEq X] {k : ℕ} (f : T.HomArity k 1) (u : Fin k → X) :
    (freeMap F X).toFun (Quotient.mk (freeSetoid T X) ⟨k, f, u⟩) =
      Quotient.mk (freeSetoid S X) ⟨k, F.map f, u⟩ := by
  rw [free_mk_eq_act, (freeMap F X).map_act, free_mk_eq_act]
  change (freeModel S X).act (F.map f) _ = _
  congr 1; funext i
  exact freeMap_eta F X (u i)

private lemma freeMap_act {T S : LawvereTheory.{u}} (F : T ⟶ S)
    (X : Type) [DecidableEq X] {m : ℕ} (f : T.HomArity m 1)
    (v : Fin m → (freeModel T X).A) :
    (freeMap F X).toFun ((freeModel T X).act f v) =
      (freeModel S X).act (F.map f) ((freeMap F X).toFun ∘ v) :=
  (freeMap F X).map_act f v

/-! ### The polynomial Lawvere theory functor `P : CommLawvereTheory ⥤ LawvereTheory` -/

private abbrev Monom (n : ℕ) : Type := Fin n → ℕ

private def singleMonom (n : ℕ) (i : Fin n) : Monom n :=
  fun j => if j = i then 1 else 0

/-- Wrapper around `FreeCarrier T.toLawvereTheory (Monom n)` carrying its `CommMonoid` instance. -/
private structure FreeAlg (T : CommLawvereTheory.{u}) (n : ℕ) : Type u where
  val : FreeCarrier T.toLawvereTheory (Monom n)

private noncomputable def freeMulHom (T : CommLawvereTheory.{u}) (n : ℕ) :
    ModelHom (freeModel T.toLawvereTheory (Monom n))
      (homModel T.isComm (freeModel T.toLawvereTheory (Monom n))
        (freeModel T.toLawvereTheory (Monom n))) :=
  freeLift (M := homModel T.isComm (freeModel T.toLawvereTheory (Monom n))
    (freeModel T.toLawvereTheory (Monom n)))
    fun α => freeLift (M := freeModel T.toLawvereTheory (Monom n))
      fun β => freeEta T.toLawvereTheory (Monom n) (α + β)

private noncomputable def freeMulLeft (T : CommLawvereTheory.{u}) {n : ℕ}
    (a : FreeCarrier T.toLawvereTheory (Monom n)) :
    ModelHom (freeModel T.toLawvereTheory (Monom n)) (freeModel T.toLawvereTheory (Monom n)) :=
  (freeMulHom T n).toFun a

private noncomputable def freeMulRight (T : CommLawvereTheory.{u}) {n : ℕ}
    (b : FreeCarrier T.toLawvereTheory (Monom n)) :
    ModelHom (freeModel T.toLawvereTheory (Monom n)) (freeModel T.toLawvereTheory (Monom n)) where
  toFun a := (freeMulLeft T a).toFun b
  map_act f v := congrArg (fun φ => φ.toFun b) ((freeMulHom T n).map_act f v)

private lemma freeMul_eta (T : CommLawvereTheory.{u}) {n : ℕ} (α β : Monom n) :
    (freeMulLeft T (freeEta T.toLawvereTheory (Monom n) α)).toFun
      (freeEta T.toLawvereTheory (Monom n) β) =
      freeEta T.toLawvereTheory (Monom n) (α + β) := by
  have h1 : freeMulLeft T (freeEta T.toLawvereTheory (Monom n) α) =
      freeLift (M := freeModel T.toLawvereTheory (Monom n))
        (fun γ => freeEta T.toLawvereTheory (Monom n) (α + γ)) :=
    freeLift_eta (M := homModel T.isComm _ _) _ α
  exact (congrArg (fun φ => φ.toFun (freeEta T.toLawvereTheory (Monom n) β)) h1).trans
    (freeLift_eta (M := freeModel T.toLawvereTheory (Monom n)) _ β)

private def ModelHom.comp' {T : LawvereTheory.{u}} {L M N : Model T}
    (φ : ModelHom L M) (ψ : ModelHom M N) : ModelHom L N where
  toFun x := ψ.toFun (φ.toFun x)
  map_act f v := (congrArg ψ.toFun (φ.map_act f v)).trans (ψ.map_act f (φ.toFun ∘ v))

private noncomputable instance freeAlgCommMonoid (T : CommLawvereTheory.{u}) (n : ℕ) :
    CommMonoid (FreeAlg T n) where
  mul a b := ⟨(freeMulLeft T a.val).toFun b.val⟩
  one := ⟨freeEta T.toLawvereTheory (Monom n) 0⟩
  one_mul b := congrArg FreeAlg.mk <| by
    have h : freeMulLeft T (freeEta T.toLawvereTheory (Monom n) 0) = ⟨id, fun _ _ => rfl⟩ :=
      freeHom_ext fun β =>
        (freeMul_eta T 0 β).trans (congrArg (freeEta T.toLawvereTheory (Monom n)) (zero_add β))
    exact congrArg (fun φ => φ.toFun b.val) h
  mul_one a := congrArg FreeAlg.mk <| by
    have h : freeMulRight T (freeEta T.toLawvereTheory (Monom n) 0) = ⟨id, fun _ _ => rfl⟩ :=
      freeHom_ext fun α =>
        (freeMul_eta T α 0).trans (congrArg (freeEta T.toLawvereTheory (Monom n)) (add_zero α))
    exact congrArg (fun φ => φ.toFun a.val) h
  mul_comm a b := congrArg FreeAlg.mk <| by
    have h₁ : ∀ β, freeMulRight T (freeEta T.toLawvereTheory (Monom n) β) =
        freeMulLeft T (freeEta T.toLawvereTheory (Monom n) β) := fun β =>
      freeHom_ext fun α => (freeMul_eta T α β).trans
        ((congrArg (freeEta T.toLawvereTheory (Monom n)) (add_comm α β)).trans
          (freeMul_eta T β α).symm)
    have h₂ : freeMulLeft T a.val = freeMulRight T a.val :=
      freeHom_ext fun β => (congrArg (fun φ => φ.toFun a.val) (h₁ β))
    exact congrArg (fun φ => φ.toFun b.val) h₂
  mul_assoc a b c := congrArg FreeAlg.mk <| by
    have step1 : ∀ α β,
        freeMulLeft T ((freeMulLeft T (freeEta T.toLawvereTheory (Monom n) α)).toFun
            (freeEta T.toLawvereTheory (Monom n) β)) =
          ModelHom.comp' (freeMulLeft T (freeEta T.toLawvereTheory (Monom n) β))
            (freeMulLeft T (freeEta T.toLawvereTheory (Monom n) α)) :=
      fun α β => freeHom_ext fun γ => by
        dsimp only [ModelHom.comp']
        rw [freeMul_eta, freeMul_eta, freeMul_eta, freeMul_eta, add_assoc]
    have step2 : ∀ α,
        ModelHom.comp' (freeMulLeft T (freeEta T.toLawvereTheory (Monom n) α))
          (freeMulRight T c.val) =
        ModelHom.comp' (freeMulRight T c.val)
          (freeMulLeft T (freeEta T.toLawvereTheory (Monom n) α)) :=
      fun α => freeHom_ext fun β => congrArg (fun φ => φ.toFun c.val) (step1 α β)
    have step3 : ModelHom.comp' (freeMulRight T b.val) (freeMulRight T c.val) =
        freeMulRight T ((freeMulLeft T b.val).toFun c.val) :=
      freeHom_ext fun α => congrArg (fun φ => φ.toFun b.val) (step2 α)
    exact congrArg (fun φ => φ.toFun a.val) step3

private def algEta (T : CommLawvereTheory.{u}) {n : ℕ} (α : Monom n) : FreeAlg T n :=
  ⟨freeEta T.toLawvereTheory (Monom n) α⟩

private lemma algEta_zero (T : CommLawvereTheory.{u}) (n : ℕ) :
    algEta T (0 : Monom n) = 1 :=
  rfl

private lemma algEta_add (T : CommLawvereTheory.{u}) {n : ℕ} (α β : Monom n) :
    algEta T (α + β) = algEta T α * algEta T β :=
  congrArg FreeAlg.mk (freeMul_eta T α β).symm

private lemma algEta_pow (T : CommLawvereTheory.{u}) {n : ℕ} (α : Monom n) (d : ℕ) :
    (algEta T α) ^ d = algEta T (d • α) := by
  induction d with
  | zero => rw [pow_zero, zero_smul]; rfl
  | succ d ih => rw [pow_succ, ih, succ_nsmul, algEta_add]

private lemma algEta_sum (T : CommLawvereTheory.{u}) {n : ℕ}
    {ι : Type} (s : Finset ι) (g : ι → Monom n) :
    algEta T (s.sum g) = s.prod fun i => algEta T (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, algEta_add, ih]

/-- Monomial evaluation `α ↦ ∏ i, (p i)^(α i)` in `FreeCarrier T (Monom l)`. -/
private noncomputable def evalMonom (T : CommLawvereTheory.{u}) {l m : ℕ}
    (p : Fin m → FreeCarrier T.toLawvereTheory (Monom l)) (α : Monom m) :
    FreeCarrier T.toLawvereTheory (Monom l) :=
  (Finset.univ.prod fun i : Fin m => (⟨p i⟩ : FreeAlg T l) ^ (α i)).val

/-- Generalized polynomial substitution along `p : Fin m → FreeCarrier T (Monom l)`. -/
private noncomputable def polySubst (T : CommLawvereTheory.{u}) {l m : ℕ}
    (p : Fin m → FreeCarrier T.toLawvereTheory (Monom l)) :
    ModelHom (freeModel T.toLawvereTheory (Monom m)) (freeModel T.toLawvereTheory (Monom l)) :=
  freeLift (M := freeModel T.toLawvereTheory (Monom l)) (evalMonom T p)

private lemma polySubst_eta (T : CommLawvereTheory.{u}) {l m : ℕ}
    (p : Fin m → FreeCarrier T.toLawvereTheory (Monom l)) (α : Monom m) :
    (polySubst T p).toFun (freeEta T.toLawvereTheory (Monom m) α) = evalMonom T p α :=
  freeLift_eta (M := freeModel T.toLawvereTheory (Monom l)) (evalMonom T p) α

private noncomputable def polySubstMonoidHom (T : CommLawvereTheory.{u}) {l m : ℕ}
    (p : Fin m → FreeCarrier T.toLawvereTheory (Monom l)) :
    FreeAlg T m →* FreeAlg T l where
  toFun a := ⟨(polySubst T p).toFun a.val⟩
  map_one' := congrArg FreeAlg.mk <| by
    change (polySubst T p).toFun (freeEta T.toLawvereTheory (Monom m) 0) = _
    rw [polySubst_eta]
    simp only [evalMonom, Pi.zero_apply, pow_zero, Finset.prod_const_one]; rfl
  map_mul' a b := congrArg FreeAlg.mk <| by
    have step1 : ∀ α : Monom m,
        ModelHom.comp' (freeMulLeft T (freeEta T.toLawvereTheory (Monom m) α)) (polySubst T p) =
        ModelHom.comp' (polySubst T p)
          (freeMulLeft T ((polySubst T p).toFun (freeEta T.toLawvereTheory (Monom m) α))) :=
      fun α => freeHom_ext fun β => by
        dsimp only [ModelHom.comp']
        rw [freeMul_eta, polySubst_eta, polySubst_eta, polySubst_eta]
        exact congrArg FreeAlg.val (by
          change (Finset.univ.prod fun i => (⟨p i⟩ : FreeAlg T l) ^ (α i + β i)) =
            (Finset.univ.prod fun i => (⟨p i⟩ : FreeAlg T l) ^ α i) *
              (Finset.univ.prod fun i => (⟨p i⟩ : FreeAlg T l) ^ β i)
          simp only [pow_add, Finset.prod_mul_distrib])
    have step2 : ModelHom.comp' (freeMulRight T b.val) (polySubst T p) =
        ModelHom.comp' (polySubst T p) (freeMulRight T ((polySubst T p).toFun b.val)) :=
      freeHom_ext fun α => congrArg (fun φ => φ.toFun b.val) (step1 α)
    exact congrArg (fun φ => φ.toFun a.val) step2

private lemma evalMonom_single (T : CommLawvereTheory.{u}) {l m : ℕ}
    (p : Fin m → FreeCarrier T.toLawvereTheory (Monom l)) (i : Fin m) :
    evalMonom T p (singleMonom m i) = p i := by
  unfold evalMonom singleMonom
  rw [Finset.prod_eq_single i]
  · simp only [↓reduceIte, pow_one]
  · intro j _ hj; simp only [hj, ↓reduceIte, pow_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The generalized polynomial Lawvere theory `P(T)` of a commutative Lawvere theory `T`. -/
private noncomputable def genPolyTheory (T : CommLawvereTheory.{u}) : LawvereTheory.{u} where
  cat :=
    { Hom := fun m n => Fin n.down → FreeCarrier T.toLawvereTheory (Monom m.down)
      id := fun m i => freeEta T.toLawvereTheory (Monom m.down) (singleMonom m.down i)
      comp := fun f g k => (polySubst T f).toFun (g k)
      id_comp := fun {m _} g => funext fun k => by
        have hid : polySubst T (fun i : Fin m.down =>
            freeEta T.toLawvereTheory (Monom m.down) (singleMonom m.down i)) =
            ⟨id, fun _ _ => rfl⟩ :=
          freeHom_ext fun α => by
            refine (polySubst_eta T _ α).trans ?_
            change (Finset.univ.prod fun i : Fin m.down =>
              (algEta T (singleMonom m.down i)) ^ (α i)).val = (algEta T α).val
            congr 1
            simp only [algEta_pow, ← algEta_sum]
            congr 1; funext j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singleMonom, mul_ite,
              mul_one, mul_zero]
            exact fin_sum_ite_eq j α
        exact congrArg (fun φ => φ.toFun (g k)) hid
      comp_id := fun f => funext fun k =>
        (polySubst_eta T f (singleMonom _ k)).trans (evalMonom_single T f k)
      assoc := fun {k l m _} f g h => funext fun r => by
        have hassoc : ModelHom.comp' (polySubst T g) (polySubst T f) =
            polySubst T (fun j => (polySubst T f).toFun (g j)) :=
          freeHom_ext fun α => by
            refine (congrArg (polySubst T f).toFun (polySubst_eta T g α)).trans ?_
            refine Eq.trans ?_ (polySubst_eta T _ α).symm
            exact congrArg FreeAlg.val (by
              change polySubstMonoidHom T f
                  (Finset.univ.prod fun i => (⟨g i⟩ : FreeAlg T l.down) ^ α i) =
                Finset.univ.prod fun i => (polySubstMonoidHom T f ⟨g i⟩) ^ α i
              simp only [map_prod, map_pow])
        exact (congrArg (fun φ => φ.toFun (h r)) hassoc).symm }
  proj n i _ := freeEta T.toLawvereTheory (Monom n) (singleMonom n i)
  proj_one := funext fun (a : Fin 1) => by
    change freeEta _ _ (singleMonom 1 0) = freeEta _ _ (singleMonom 1 a)
    rw [Subsingleton.elim a 0]
  isProduct m n f :=
    ⟨fun k => f k 0,
     fun i => funext fun d => by
       rw [Subsingleton.elim d 0]
       exact (polySubst_eta T (fun k => f k 0) (singleMonom n i)).trans
         (evalMonom_single T (fun k => f k 0) i),
     fun g hg => funext fun i =>
       ((polySubst_eta T g (singleMonom n i)).trans (evalMonom_single T g i)).symm.trans
         (congrFun (hg i) 0)⟩

private def ModelHom.compRestrict {T S : LawvereTheory.{u}} (F : T.Morphism S)
    {M : Model T} {N P : Model S}
    (φ : ModelHom M (restrictModel F N)) (ψ : ModelHom N P) :
    ModelHom M (restrictModel F P) where
  toFun x := ψ.toFun (φ.toFun x)
  map_act f v := (congrArg ψ.toFun (φ.map_act f v)).trans (ψ.map_act (F.map f) (φ.toFun ∘ v))

private noncomputable def freeMapMonoidHom {T S : CommLawvereTheory.{u}} (F : T ⟶ S) (n : ℕ) :
    FreeAlg T n →* FreeAlg S n where
  toFun a := ⟨(freeMap F (Monom n)).toFun a.val⟩
  map_one' := congrArg FreeAlg.mk (freeMap_eta F (Monom n) 0)
  map_mul' a b := congrArg FreeAlg.mk <| by
    have step1 : ∀ α : Monom n,
        ModelHom.comp' (freeMulLeft T (freeEta T.toLawvereTheory (Monom n) α))
          (freeMap F (Monom n)) =
        ModelHom.compRestrict F (freeMap F (Monom n))
          (freeMulLeft S (freeEta S.toLawvereTheory (Monom n) α)) :=
      fun α => freeHom_ext fun β => by
        dsimp only [ModelHom.comp', ModelHom.compRestrict]
        rw [freeMul_eta, freeMap_eta, freeMap_eta, freeMul_eta]
    have step2 :
        ModelHom.comp' (freeMulRight T b.val) (freeMap F (Monom n)) =
        ModelHom.compRestrict F (freeMap F (Monom n))
          (freeMulRight S ((freeMap F (Monom n)).toFun b.val)) :=
      freeHom_ext fun α => by
        dsimp only [ModelHom.comp', ModelHom.compRestrict, freeMulRight]
        rw [freeMap_eta]
        exact congrArg (fun φ => φ.toFun b.val) (step1 α)
    exact congrArg (fun φ => φ.toFun a.val) step2

/-- The functor `P : CommLawvereTheory.{u} ⥤ LawvereTheory.{u}`. -/
private noncomputable def genPolyFunctor : CommLawvereTheory.{u} ⥤ LawvereTheory.{u} where
  obj := genPolyTheory
  map {T S} F :=
    LawvereTheory.Morphism.mk
      (fun {m _} f k => (freeMap F (Monom m)).toFun (f k))
      (fun m => funext fun i => freeMap_eta F (Monom m) (singleMonom m i))
      (fun {l m _} f g => funext fun k => by
        have hnat : ModelHom.comp' (polySubst T f) (freeMap F (Monom l)) =
            ModelHom.compRestrict F (freeMap F (Monom m))
              (polySubst S (fun j => (freeMap F (Monom l)).toFun (f j))) :=
          freeHom_ext fun α => by
            refine (congrArg (freeMap F (Monom l)).toFun (polySubst_eta T f α)).trans ?_
            refine Eq.trans ?_
              ((congrArg (polySubst S _).toFun (freeMap_eta F (Monom m) α)).trans
                (polySubst_eta S _ α)).symm
            exact congrArg FreeAlg.val (by
              change freeMapMonoidHom F l (Finset.univ.prod fun i => (⟨f i⟩ : FreeAlg T l) ^ α i) =
                Finset.univ.prod fun i => (freeMapMonoidHom F l ⟨f i⟩) ^ α i
              simp only [map_prod, map_pow])
        exact congrArg (fun φ => φ.toFun (g k)) hnat)
      (fun n i => funext fun _ => freeMap_eta F (Monom n) (singleMonom n i))
  map_id T := morph_ext fun {m _} f => funext fun k => by
    have hid : freeMap (𝟙 T) (Monom m) = ⟨id, fun _ _ => rfl⟩ :=
      freeHom_ext fun α => freeMap_eta (𝟙 T) (Monom m) α
    exact congrArg (fun φ => φ.toFun (f k)) hid
  map_comp F G := morph_ext fun {m _} f => funext fun k => by
    have hcomp : freeMap (F ≫ G) (Monom m) =
        ModelHom.compRestrict F (freeMap F (Monom m)) (freeMap G (Monom m)) :=
      freeHom_ext fun α =>
        (freeMap_eta (F ≫ G) (Monom m) α).trans
          ((freeMap_eta G (Monom m) α).symm.trans
            (congrArg (freeMap G (Monom m)).toFun (freeMap_eta F (Monom m) α).symm))
    exact congrArg (fun φ => φ.toFun (f k)) hcomp

/-! ### Natural isomorphism `P(T^lin_R) ≅ T^poly_R` for all commutative rigs and rings -/

private noncomputable def mvPolyModel (R : Type u) [CommSemiring R] (m : ℕ) :
    Model (linearLawvereTheory R) where
  A := MvPolynomial (Fin m) R
  act {k} (a : Fin 1 → Fin k → R) v :=
    Finset.univ.sum fun i : Fin k => MvPolynomial.C (a 0 i) * v i
  act_proj i v := by
    change (Finset.univ.sum fun j => MvPolynomial.C (if i = j then (1 : R) else 0) * v j) = v i
    have hcongr : (Finset.univ.sum fun j => MvPolynomial.C (if i = j then (1 : R) else 0) * v j) =
        Finset.univ.sum fun j => if i = j then v j else 0 :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hcongr, fin_sum_ite_eq]
  act_comp {k l} (g : Fin l → Fin 1 → Fin k → R) (h : Fin 1 → Fin l → R) v := by
    have ht : ((linearLawvereTheory R).tuple g : Fin l → Fin k → R) = fun j i => g j 0 i :=
      linearLawvereTheory_tuple_eq R g
    change (Finset.univ.sum fun i : Fin k =>
        MvPolynomial.C (Finset.univ.sum fun j : Fin l => h 0 j *
          ((linearLawvereTheory R).tuple g : Fin l → Fin k → R) j i) * v i) =
      Finset.univ.sum fun j : Fin l =>
        MvPolynomial.C (h 0 j) * Finset.univ.sum fun i : Fin k => MvPolynomial.C (g j 0 i) * v i
    simp only [ht, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

private noncomputable def mvMonom (R : Type u) [CommSemiring R] {m : ℕ} (α : Monom m) :
    MvPolynomial (Fin m) R :=
  Finset.univ.prod fun i : Fin m => (MvPolynomial.X i) ^ (α i)

private noncomputable def toPolyHom (R : Type u) [CommSemiring R] (m : ℕ) :
    ModelHom (freeModel (linearLawvereTheory R) (Monom m)) (mvPolyModel R m) :=
  freeLift (M := mvPolyModel R m) (mvMonom R)

private noncomputable def toPolyFun (R : Type u) [CommSemiring R] (m : ℕ)
    (z : FreeCarrier (linearLawvereTheory R) (Monom m)) : MvPolynomial (Fin m) R :=
  (toPolyHom R m).toFun z

private lemma toPolyHom_eta (R : Type u) [CommSemiring R] {m : ℕ} (α : Monom m) :
    toPolyFun R m (freeEta (linearLawvereTheory R) (Monom m) α) = mvMonom R α :=
  freeLift_eta (M := mvPolyModel R m) (mvMonom R) α

private noncomputable def toPolyMonoidHom (R : Type u) [CommSemiring R] (m : ℕ) :
    FreeAlg (commLinearTheory R) m →* MvPolynomial (Fin m) R where
  toFun a := toPolyFun R m a.val
  map_one' := by
    refine (toPolyHom_eta R (0 : Monom m)).trans ?_
    simp only [mvMonom, Pi.zero_apply, pow_zero, Finset.prod_const_one]
  map_mul' a b := by
    let T := commLinearTheory R
    let mulL (q : MvPolynomial (Fin m) R) : ModelHom (mvPolyModel R m) (mvPolyModel R m) :=
      { toFun := fun (z : MvPolynomial (Fin m) R) => q * z
        map_act := fun {k} (f : Fin 1 → Fin k → R) (v : Fin k → MvPolynomial (Fin m) R) => by
          change q * Finset.univ.sum (fun i => MvPolynomial.C (f 0 i) * v i) =
            Finset.univ.sum fun i => MvPolynomial.C (f 0 i) * (q * v i)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ =>
            (mul_assoc q _ _).symm.trans
              ((congrArg (· * v i) (mul_comm q _)).trans (mul_assoc _ q _)) }
    let mulR (q : MvPolynomial (Fin m) R) : ModelHom (mvPolyModel R m) (mvPolyModel R m) :=
      { toFun := fun (z : MvPolynomial (Fin m) R) => z * q
        map_act := fun {k} (f : Fin 1 → Fin k → R) (v : Fin k → MvPolynomial (Fin m) R) => by
          change (Finset.univ.sum fun i => MvPolynomial.C (f 0 i) * v i) * q =
            Finset.univ.sum fun i => MvPolynomial.C (f 0 i) * (v i * q)
          simp only [Finset.sum_mul, mul_assoc] }
    have step1 : ∀ α : Monom m,
        ModelHom.comp' (freeMulLeft T (freeEta T.toLawvereTheory (Monom m) α)) (toPolyHom R m) =
        ModelHom.comp' (toPolyHom R m) (mulL (mvMonom R α)) :=
      fun α => freeHom_ext fun β => by
        change toPolyFun R m
            ((freeMulLeft T (freeEta T.toLawvereTheory (Monom m) α)).toFun
              (freeEta T.toLawvereTheory (Monom m) β)) =
          mvMonom R α * toPolyFun R m (freeEta _ _ β)
        rw [freeMul_eta T α β]
        exact (toPolyHom_eta R (α + β)).trans
          (Eq.trans (by simp only [mvMonom, Pi.add_apply, pow_add, Finset.prod_mul_distrib])
            (congrArg (mvMonom R α * ·) (toPolyHom_eta R β).symm))
    let bv : MvPolynomial (Fin m) R := toPolyFun R m b.val
    have step2 : ModelHom.comp' (freeMulRight T b.val) (toPolyHom R m) =
        ModelHom.comp' (toPolyHom R m) (mulR bv) :=
      freeHom_ext fun α => by
        have hα : toPolyFun R m
            ((freeMulLeft T (freeEta T.toLawvereTheory (Monom m) α)).toFun b.val) =
            mvMonom R α * bv :=
          congrArg (fun φ => φ.toFun b.val) (step1 α)
        exact hα.trans (congrArg (· * bv) (toPolyHom_eta R α).symm)
    exact congrArg (fun φ => φ.toFun a.val) step2

private noncomputable def fromPoly (R : Type u) [CommSemiring R] (m : ℕ)
    (p : MvPolynomial (Fin m) R) : FreeCarrier (linearLawvereTheory R) (Monom m) :=
  let L : List (Monom m) := p.support.toList.map fun s i => s i
  Quotient.mk (freeSetoid (linearLawvereTheory R) (Monom m))
    ⟨L.length,
     (fun _ j => MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (L.get j)) p :
       (linearLawvereTheory R).HomArity L.length 1),
     L.get⟩

private lemma mvMonom_eq_monomial (R : Type u) [CommSemiring R] {m : ℕ} (α : Monom m) :
    mvMonom R α = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (1 : R) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, mvMonom, Finsupp.prod]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  have h0 : (Finsupp.equivFunOnFinite.symm α) i = 0 := Finsupp.notMem_support_iff.mp hi
  change (MvPolynomial.X i : MvPolynomial (Fin m) R) ^ (α i) = 1
  have hα : α i = 0 := h0
  rw [hα, pow_zero]

private lemma toPoly_fromPoly (R : Type u) [CommSemiring R] (m : ℕ)
    (p : MvPolynomial (Fin m) R) :
    toPolyFun R m (fromPoly R m p) = p := by
  let sL := p.support.toList
  let mL := sL.map fun s (i : Fin m) => s i
  let term : Fin mL.length → MvPolynomial (Fin m) R := fun j =>
    MvPolynomial.C (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (mL.get j)) p) *
      mvMonom R (mL.get j)
  have h0 : toPolyFun R m (fromPoly R m p) = Finset.univ.sum term := rfl
  have h1 : Finset.univ.sum term =
      Finset.univ.sum fun j : Fin sL.length =>
        MvPolynomial.monomial sL[j.1] (MvPolynomial.coeff sL[j.1] p) := by
    have hlen : mL.length = sL.length := List.length_map _
    refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun j _ => ?_
    change MvPolynomial.C (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (mL.get j)) p) *
        mvMonom R (mL.get j) =
      MvPolynomial.monomial sL[j.1] (MvPolynomial.coeff sL[j.1] p)
    rw [mvMonom_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    have hkey : Finsupp.equivFunOnFinite.symm (mL.get j) = sL[j.1] := by
      ext i; simp [mL]
    simp only [hkey]
  have hlist : (Finset.univ.sum fun j : Fin sL.length =>
      MvPolynomial.monomial sL[j.1] (MvPolynomial.coeff sL[j.1] p)) =
      (sL.map fun s => MvPolynomial.monomial s (MvPolynomial.coeff s p)).sum := by
    rw [Fin.sum_univ_def]
    congr 1
    exact List.ext_getElem (by simp) fun j _ _ => by simp
  have hfs : (sL.map fun s => MvPolynomial.monomial s (MvPolynomial.coeff s p)).sum =
      p.support.sum fun s => MvPolynomial.monomial s (MvPolynomial.coeff s p) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  exact h0.trans (h1.trans (hlist.trans (hfs.trans p.as_sum.symm)))

private lemma fromPoly_toPoly (R : Type u) [CommSemiring R] (m : ℕ)
    (z : FreeCarrier (linearLawvereTheory R) (Monom m)) :
    fromPoly R m (toPolyFun R m z) = z := by
  refine Quotient.inductionOn z fun ⟨k, a, u⟩ => ?_
  set p : MvPolynomial (Fin m) R :=
    toPolyFun R m (Quotient.mk (freeSetoid (linearLawvereTheory R) (Monom m)) ⟨k, a, u⟩)
  dsimp only [fromPoly]
  apply Quotient.sound
  set L₁ : List (Monom m) := p.support.toList.map fun s i => s i
  let M : List (Monom m) := (L₁ ++ List.ofFn u).dedup
  have hndM : M.Nodup := List.nodup_dedup _
  obtain ⟨α, hα⟩ := list_factor (L := M) (u := L₁.get) fun j =>
    List.mem_dedup.mpr (List.mem_append_left _ (List.get_mem L₁ j))
  obtain ⟨β, hβ⟩ := list_factor (L := M) (u := u) fun j =>
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  have hnd₁ : L₁.Nodup := by
    refine (Finset.nodup_toList p.support).map ?_
    intro s₁ s₂ hs; ext i; exact congrFun hs i
  have hα_inj : Function.Injective α := fun j₁ j₂ hj =>
    hnd₁.get_inj_iff.mp (by rw [← hα j₁, ← hα j₂, hj])
  refine ⟨M.length, M.get, α, β, hα, hβ, ?_⟩
  funext d q
  have hd : d = 0 := Subsingleton.elim d 0
  subst hd
  have hcoeff : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (M.get q)) p =
      Finset.univ.sum fun j : Fin k => if β j = q then a 0 j else 0 := by
    change MvPolynomial.coeff _
      (Finset.univ.sum fun j : Fin k => MvPolynomial.C (a 0 j) * mvMonom R (u j)) = _
    simp only [mvMonom_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : (Finsupp.equivFunOnFinite.symm (u j) =
        Finsupp.equivFunOnFinite.symm (M.get q)) ↔ β j = q := by
      rw [EmbeddingLike.apply_eq_iff_eq, ← hβ j, hndM.get_inj_iff]
    by_cases h : β j = q
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (mt hiff.mp h)]
  have hpull_eq : ∀ {s : ℕ} (γ : Fin s → Fin M.length)
      (f : (linearLawvereTheory R).HomArity s 1),
      (pull (linearLawvereTheory R) γ f : Fin 1 → Fin M.length → R) 0 q =
        Finset.univ.sum fun j : Fin s =>
          if γ j = q then (f : Fin 1 → Fin s → R) 0 j else 0 := fun {s} γ f => by
    let tf : (linearLawvereTheory R).HomArity M.length s :=
      (linearLawvereTheory R).tuple (fun j' => (linearLawvereTheory R).proj M.length (γ j'))
    have htf : ∀ j : Fin s, (tf : Fin s → Fin M.length → R) j q =
        if γ j = q then (1 : R) else 0 := fun j =>
      congrFun (congrFun (linearLawvereTheory_tuple_eq R
        (fun j' => (linearLawvereTheory R).proj M.length (γ j'))) j) q
    change (Finset.univ.sum fun j : Fin s =>
        (f : Fin 1 → Fin s → R) 0 j * (tf : Fin s → Fin M.length → R) j q) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htf j]
    split_ifs
    · exact mul_one _
    · exact mul_zero _
  let a₁ : (linearLawvereTheory R).HomArity L₁.length 1 :=
    (fun _ j => MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (L₁.get j)) p :
      Fin 1 → Fin L₁.length → R)
  refine (hpull_eq α a₁).trans (Eq.trans ?_ (hpull_eq β a).symm)
  rw [← hcoeff]
  by_cases hmem : Finsupp.equivFunOnFinite.symm (M.get q) ∈ p.support
  · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hmem)
    let j₀ : Fin L₁.length := ⟨idx.1, by rw [List.length_map]; exact idx.2⟩
    have hj₀ : L₁.get j₀ = M.get q := by
      funext i
      have hg : L₁.get j₀ i = (p.support.toList.get idx) i := by simp [L₁, j₀]
      rw [hg, hidx]; rfl
    have hαj₀ : α j₀ = q := hndM.get_inj_iff.mp ((hα j₀).trans hj₀)
    rw [Finset.sum_eq_single j₀]
    · rw [if_pos hαj₀]; change MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (L₁.get j₀)) p = _
      rw [hj₀]
    · intro j _ hj; rw [if_neg (fun h => hj (hα_inj (h.trans hαj₀.symm)))]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · have hzero : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (M.get q)) p = 0 :=
      MvPolynomial.notMem_support_iff.mp hmem
    rw [hzero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro hαj
    apply hmem
    rw [← hαj, hα j]
    let idx : Fin p.support.toList.length := ⟨j.1, by simpa [L₁] using j.2⟩
    have hget : Finsupp.equivFunOnFinite.symm (L₁.get j) = p.support.toList.get idx := by
      ext i; simp [L₁, idx]
    rw [hget]
    exact Finset.mem_toList.mp (List.get_mem _ idx)

private lemma toPolyHom_single (R : Type u) [CommSemiring R] {m : ℕ} (i : Fin m) :
    ((toPolyHom R m).toFun (freeEta (linearLawvereTheory R) (Monom m) (singleMonom m i)) :
      MvPolynomial (Fin m) R) = MvPolynomial.X i := by
  refine (toPolyHom_eta R (singleMonom m i)).trans ?_
  simp only [mvMonom, singleMonom]
  rw [Finset.prod_eq_single i]
  · simp only [↓reduceIte, pow_one]
  · intro j _ hj; simp only [hj, ↓reduceIte, pow_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def rigPolyIsoComponent (R : Type u) [CommSemiring R] :
    genPolyTheory (commLinearTheory R) ≅ polyTheory R where
  hom :=
    LawvereTheory.Morphism.mk
      (fun {m _} f k => toPolyFun R m (f k))
      (fun m => funext fun i => toPolyHom_single R i)
      (fun {l m _} f g => funext fun k => by
        let T := commLinearTheory R
        let ff : Fin m → MvPolynomial (Fin l) R := fun j => toPolyFun R l (f j)
        let evalMod : ModelHom (mvPolyModel R m) (mvPolyModel R l) :=
          { toFun := fun (p : MvPolynomial (Fin m) R) =>
              (MvPolynomial.eval₂ MvPolynomial.C ff p : MvPolynomial (Fin l) R)
            map_act := fun {s} (a : Fin 1 → Fin s → R) (v : Fin s → MvPolynomial (Fin m) R) => by
              change MvPolynomial.eval₂ MvPolynomial.C ff
                  (Finset.univ.sum fun i => MvPolynomial.C (a 0 i) * v i) =
                Finset.univ.sum fun i =>
                  MvPolynomial.C (a 0 i) * MvPolynomial.eval₂ MvPolynomial.C ff (v i)
              simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] }
        have hcomp : ModelHom.comp' (polySubst T f) (toPolyHom R l) =
            ModelHom.comp' (toPolyHom R m) evalMod :=
          freeHom_ext fun α => by
            refine (congrArg (toPolyFun R l) (polySubst_eta T f α)).trans ?_
            refine Eq.trans ?_
              (congrArg (fun p => MvPolynomial.eval₂ MvPolynomial.C ff p)
                (toPolyHom_eta R α)).symm
            change toPolyMonoidHom R l
                (Finset.univ.prod fun i => (⟨f i⟩ : FreeAlg T l) ^ α i) =
              MvPolynomial.eval₂ MvPolynomial.C ff (mvMonom R α)
            simp only [mvMonom, map_prod, map_pow, MvPolynomial.eval₂_prod,
              MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
            rfl
        exact congrArg (fun φ => φ.toFun (g k)) hcomp)
      (fun m i => funext fun _ => toPolyHom_single R i)
  inv :=
    LawvereTheory.Morphism.mk
      (fun {m _} f k => fromPoly R m (f k))
      (fun m => funext fun i => by
        change fromPoly R m (MvPolynomial.X i) =
          freeEta (linearLawvereTheory R) (Monom m) (singleMonom m i)
        rw [← toPolyHom_single R i]; exact fromPoly_toPoly R m _)
      (fun {l m _} (f : Fin m → MvPolynomial (Fin l) R) (g : Fin _ → MvPolynomial (Fin m) R) =>
        funext fun k => by
          let lhs : FreeCarrier (linearLawvereTheory R) (Monom l) :=
            fromPoly R l (MvPolynomial.eval₂ MvPolynomial.C f (g k))
          let rhs : FreeCarrier (linearLawvereTheory R) (Monom l) :=
            (polySubst (commLinearTheory R) (fun j => fromPoly R l (f j))).toFun
              (fromPoly R m (g k))
          change lhs = rhs
          suffices h : toPolyFun R l lhs = toPolyFun R l rhs by
            exact (fromPoly_toPoly R l lhs).symm.trans
              ((congrArg (fromPoly R l) h).trans (fromPoly_toPoly R l rhs))
          dsimp only [lhs, rhs]
          rw [toPoly_fromPoly]
          let T := commLinearTheory R
          let evalMod : ModelHom (mvPolyModel R m) (mvPolyModel R l) :=
            { toFun := fun (p : MvPolynomial (Fin m) R) =>
                (MvPolynomial.eval₂ MvPolynomial.C f p : MvPolynomial (Fin l) R)
              map_act := fun {s} (a : Fin 1 → Fin s → R) (v : Fin s → MvPolynomial (Fin m) R) => by
                change MvPolynomial.eval₂ MvPolynomial.C f
                    (Finset.univ.sum fun i => MvPolynomial.C (a 0 i) * v i) =
                  Finset.univ.sum fun i =>
                    MvPolynomial.C (a 0 i) * MvPolynomial.eval₂ MvPolynomial.C f (v i)
                simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] }
          have hcomp : ModelHom.comp' (polySubst T (fun j => fromPoly R l (f j))) (toPolyHom R l) =
              ModelHom.comp' (toPolyHom R m) evalMod :=
            freeHom_ext fun α => by
              refine (congrArg (toPolyFun R l) (polySubst_eta T _ α)).trans ?_
              refine Eq.trans ?_
                (congrArg (fun p => MvPolynomial.eval₂ MvPolynomial.C f p)
                  (toPolyHom_eta R α)).symm
              change toPolyMonoidHom R l
                  (Finset.univ.prod fun i => (⟨fromPoly R l (f i)⟩ : FreeAlg T l) ^ α i) =
                MvPolynomial.eval₂ MvPolynomial.C f (mvMonom R α)
              simp only [mvMonom, map_prod, map_pow, MvPolynomial.eval₂_prod,
                MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
              refine Finset.prod_congr rfl fun j _ => ?_
              exact congrArg (· ^ α j) (toPoly_fromPoly R l (f j))
          have hk : toPolyFun R l
              ((polySubst T (fun j => fromPoly R l (f j))).toFun (fromPoly R m (g k))) =
              MvPolynomial.eval₂ MvPolynomial.C f (toPolyFun R m (fromPoly R m (g k))) :=
            congrArg (fun φ => φ.toFun (fromPoly R m (g k))) hcomp
          rw [toPoly_fromPoly] at hk
          exact hk.symm)
      (fun m i => funext fun _ => by
        change fromPoly R m (MvPolynomial.X i) =
          freeEta (linearLawvereTheory R) (Monom m) (singleMonom m i)
        rw [← toPolyHom_single R i]; exact fromPoly_toPoly R m _)
  hom_inv_id := morph_ext fun {m _} f => funext fun k => fromPoly_toPoly R m (f k)
  inv_hom_id := morph_ext fun {m _} f => funext fun k => toPoly_fromPoly R m (f k)

private noncomputable def rigPolyNatIso :
    rigLinearFunctor.{u} ⋙ genPolyFunctor.{u} ≅ rigPolyFunctor.{u} :=
  NatIso.ofComponents (fun R => rigPolyIsoComponent R.carrier)
    fun {R S} (φ : R.carrier →+* S.carrier) =>
    morph_ext fun {m _} f => funext fun k => by
      let mapMod : ModelHom (mvPolyModel R.carrier m)
          (restrictModel (rigLinearFunctor.map φ) (mvPolyModel S.carrier m)) :=
        { toFun := MvPolynomial.map φ
          map_act := fun {s} (a : Fin 1 → Fin s → R.carrier)
              (v : Fin s → MvPolynomial (Fin m) R.carrier) => by
            change MvPolynomial.map φ
                (Finset.univ.sum fun i => MvPolynomial.C (a 0 i) * v i) =
              Finset.univ.sum fun i =>
                MvPolynomial.C (φ (a 0 i)) * MvPolynomial.map φ (v i)
            simp only [map_sum, map_mul, MvPolynomial.map_C] }
      have hnat :
          ModelHom.compRestrict (rigLinearFunctor.map φ)
            (freeMap (rigLinearFunctor.map φ) (Monom m)) (toPolyHom S.carrier m) =
          ModelHom.comp' (toPolyHom R.carrier m) mapMod :=
        freeHom_ext fun α => by
          refine (congrArg (toPolyFun S.carrier m) (freeMap_eta _ _ α)).trans ?_
          refine (toPolyHom_eta S.carrier α).trans ?_
          refine Eq.trans ?_ (congrArg (MvPolynomial.map φ) (toPolyHom_eta R.carrier α)).symm
          simp only [mvMonom, map_prod, map_pow, MvPolynomial.map_X]
      exact congrArg (fun ψ => ψ.toFun (f k)) hnat

private noncomputable def ringPolyNatIso :
    ringLinearFunctor.{u} ⋙ genPolyFunctor.{u} ≅ ringPolyFunctor.{u} :=
  NatIso.ofComponents (fun R => rigPolyIsoComponent R.carrier) fun {R S} φ =>
    rigPolyNatIso.hom.naturality (X := ⟨R.carrier⟩) (Y := ⟨S.carrier⟩) φ

/-! ### Part 2a: No such functor is a left adjoint -/

private structure IntHomOps (A : Type u) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

private noncomputable def intHomAddCommGroup {T : LawvereTheory.{u}}
    (H : (linearLawvereTheory (ULift.{u} ℤ)).Morphism T) (m : ℕ) :
    IntHomOps (T.HomArity m 1) := by
  let Z := linearLawvereTheory (ULift.{u} ℤ)
  let linEq : ∀ {k : ℕ} {a b : Z.HomArity k 1},
      (∀ j : Fin k, (a : Fin 1 → Fin k → ULift.{u} ℤ) 0 j =
        (b : Fin 1 → Fin k → ULift.{u} ℤ) 0 j) → a = b := fun h =>
    funext fun d => funext fun j => by rw [Subsingleton.elim d 0]; exact h j
  let zOp : Z.HomArity 0 1 := (fun _ i => Fin.elim0 i : Fin 1 → Fin 0 → ULift.{u} ℤ)
  let addOp : Z.HomArity 2 1 := (fun _ _ => ⟨1⟩ : Fin 1 → Fin 2 → ULift.{u} ℤ)
  let negOp : Z.HomArity 1 1 := (fun _ _ => ⟨-1⟩ : Fin 1 → Fin 1 → ULift.{u} ℤ)
  let evalZ : ∀ {k : ℕ}, Z.HomArity k 1 → (Fin k → T.HomArity m 1) → T.HomArity m 1 :=
    fun op v => lcomp T (T.tuple v) (H.map op)
  have heval_proj : ∀ {k : ℕ} (i : Fin k) (v : Fin k → T.HomArity m 1),
      evalZ (Z.proj k i) v = v i := fun i v => by
    dsimp only [evalZ]; rw [H.map_proj, tuple_proj]
  have heval_comp : ∀ {k l : ℕ} (g : Fin l → Z.HomArity k 1) (op : Z.HomArity l 1)
      (v : Fin k → T.HomArity m 1),
      evalZ (lcomp Z (Z.tuple g) op) v = evalZ op (fun j => evalZ (g j) v) := fun g op v => by
    dsimp only [evalZ]; rw [H.map_comp, map_tuple, ← lassoc, comp_tuple]
  have hval : ∀ {k l : ℕ} (g : Fin l → Z.HomArity k 1) (op : Fin 1 → Fin l → ULift.{u} ℤ)
      (j : Fin k),
      (lcomp Z (Z.tuple g) op : Fin 1 → Fin k → ULift.{u} ℤ) 0 j =
        Finset.univ.sum fun r : Fin l =>
          op 0 r * (g r : Fin 1 → Fin k → ULift.{u} ℤ) 0 j := fun {k l} g op j => by
    change Finset.univ.sum (fun r : Fin l =>
      op 0 r * (Z.tuple g : Fin l → Fin k → ULift.{u} ℤ) r j) = _
    rw [linearLawvereTheory_tuple_eq (ULift.{u} ℤ) g]
  let zeroT : T.HomArity m 1 := evalZ zOp Fin.elim0
  let addT (a b : T.HomArity m 1) : T.HomArity m 1 := evalZ addOp ![a, b]
  let negT (a : T.HomArity m 1) : T.HomArity m 1 := evalZ negOp ![a]
  have hz_pull : ∀ {k : ℕ} (v : Fin k → T.HomArity m 1),
      evalZ (lcomp Z (Z.tuple Fin.elim0) zOp) v = zeroT := fun v => by
    rw [heval_comp]; congr 1; funext i; exact Fin.elim0 i
  have hadd_assoc : ∀ a b c, addT (addT a b) c = addT a (addT b c) := fun a b c => by
    have hid : lcomp Z (Z.tuple ![lcomp Z (Z.tuple ![Z.proj 3 0, Z.proj 3 1]) addOp,
        Z.proj 3 2]) addOp =
        lcomp Z (Z.tuple ![Z.proj 3 0,
          lcomp Z (Z.tuple ![Z.proj 3 1, Z.proj 3 2]) addOp]) addOp :=
      linEq fun j => by
        rw [hval, hval, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hval, hval, Fin.sum_univ_two, Fin.sum_univ_two]
        ext
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change 1 * (1 * _ + 1 * _) + 1 * _ = 1 * _ + 1 * (1 * _ + 1 * _)
        omega
    have h := congrArg (fun op => evalZ op ![a, b, c]) hid
    simp only [heval_comp] at h
    have hp : ∀ (p q : Fin 3),
        (fun j : Fin 2 => evalZ (![Z.proj 3 p, Z.proj 3 q] j) ![a, b, c]) =
          ![(![a, b, c] : Fin 3 → _) p, (![a, b, c] : Fin 3 → _) q] := fun p q => by
      funext j; fin_cases j <;> simp [heval_proj]
    have hL : (fun j : Fin 2 => evalZ
        (![lcomp Z (Z.tuple ![Z.proj 3 0, Z.proj 3 1]) addOp, Z.proj 3 2] j) ![a, b, c]) =
        ![addT a b, c] := by
      funext j; fin_cases j <;> simp [heval_comp, heval_proj, hp, addT]
    have hR : (fun j : Fin 2 => evalZ
        (![Z.proj 3 0, lcomp Z (Z.tuple ![Z.proj 3 1, Z.proj 3 2]) addOp] j) ![a, b, c]) =
        ![a, addT b c] := by
      funext j; fin_cases j <;> simp [heval_comp, heval_proj, hp, addT]
    simpa only [hL, hR] using h
  have hadd_comm : ∀ a b, addT a b = addT b a := fun a b => by
    have hid : lcomp Z (Z.tuple ![Z.proj 2 0, Z.proj 2 1]) addOp =
        lcomp Z (Z.tuple ![Z.proj 2 1, Z.proj 2 0]) addOp :=
      linEq fun j => by
        rw [hval, hval, Fin.sum_univ_two, Fin.sum_univ_two]
        ext; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change 1 * _ + 1 * _ = 1 * _ + 1 * _; omega
    have h := congrArg (fun op => evalZ op ![a, b]) hid
    simp only [heval_comp] at h
    have h1 : (fun j : Fin 2 => evalZ (![Z.proj 2 0, Z.proj 2 1] j) ![a, b]) = ![a, b] := by
      funext j; fin_cases j <;> simp [heval_proj]
    have h2 : (fun j : Fin 2 => evalZ (![Z.proj 2 1, Z.proj 2 0] j) ![a, b]) = ![b, a] := by
      funext j; fin_cases j <;> simp [heval_proj]
    simpa only [h1, h2] using h
  have hzero_add : ∀ a, addT zeroT a = a := fun a => by
    let z1 : Z.HomArity 1 1 := lcomp Z (Z.tuple Fin.elim0) zOp
    have hid : lcomp Z (Z.tuple ![z1, Z.proj 1 0]) addOp = Z.proj 1 0 :=
      linEq fun j => by
        rw [hval, Fin.sum_univ_two]
        ext; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change 1 * (0 : ℤ) + 1 * _ = _; omega
    have h := congrArg (fun op => evalZ op ![a]) hid
    rw [heval_comp, heval_proj] at h
    have h1 : (fun j : Fin 2 => evalZ (![z1, Z.proj 1 0] j) ![a]) = ![zeroT, a] := by
      funext j; fin_cases j <;> simp [heval_proj, hz_pull, z1]
    rw [h1] at h; exact h
  have hneg_add : ∀ a, addT (negT a) a = zeroT := fun a => by
    let z1 : Z.HomArity 1 1 := lcomp Z (Z.tuple Fin.elim0) zOp
    have hid : lcomp Z (Z.tuple ![negOp, Z.proj 1 0]) addOp = z1 :=
      linEq fun j => by
        rw [Subsingleton.elim j 0, hval, Fin.sum_univ_two]
        ext; change (1 : ℤ) * (-1) + 1 * 1 = 0; omega
    have h := congrArg (fun op => evalZ op ![a]) hid
    rw [heval_comp, hz_pull] at h
    have h1 : (fun j : Fin 2 => evalZ (![negOp, Z.proj 1 0] j) ![a]) = ![negT a, a] := by
      funext j; fin_cases j <;> simp [heval_proj, negT]
    simpa only [h1] using h
  exact ⟨zeroT, addT, negT, hadd_assoc, hzero_add,
    fun a => (hadd_comm a zeroT).trans (hzero_add a), hneg_add, hadd_comm⟩

/-- By Eckmann-Hilton, any two morphisms `T^lin_Z ⟶ T` into a commutative Lawvere theory are
equal. -/
private lemma commLinearInt_hom_subsingleton (T : CommLawvereTheory.{u})
    (F G : commLinearTheory (ULift.{u} ℤ) ⟶ T) : F = G := by
  let Z := linearLawvereTheory (ULift.{u} ℤ)
  let T0 := T.toLawvereTheory
  let linEq : ∀ {k : ℕ} {a b : Z.HomArity k 1},
      (∀ j : Fin k, (a : Fin 1 → Fin k → ULift.{u} ℤ) 0 j =
        (b : Fin 1 → Fin k → ULift.{u} ℤ) 0 j) → a = b := fun h =>
    funext fun d => funext fun j => by rw [Subsingleton.elim d 0]; exact h j
  let zOp : Z.HomArity 0 1 := (fun _ i => Fin.elim0 i : Fin 1 → Fin 0 → ULift.{u} ℤ)
  let addOp : Z.HomArity 2 1 := (fun _ _ => ⟨1⟩ : Fin 1 → Fin 2 → ULift.{u} ℤ)
  let negOp : Z.HomArity 1 1 := (fun _ _ => ⟨-1⟩ : Fin 1 → Fin 1 → ULift.{u} ℤ)
  let gF (m : ℕ) := intHomAddCommGroup F m
  let gG (m : ℕ) := intHomAddCommGroup G m
  have hz : F.map zOp = G.map zOp := by
    have hc := T.isComm 0 0 (F.map zOp) (G.map zOp)
    have ht : ∀ f : Fin 0 → T0.HomArity 0 1, T0.tuple f = lid T0 0 := fun _ =>
      hom_ext T0 fun i => Fin.elim0 i
    change lcomp T0 (T0.tuple _) (F.map zOp) = lcomp T0 (T0.tuple _) (G.map zOp) at hc
    rw [ht, ht, lid_comp, lid_comp] at hc
    exact hc
  have hzero_eq : ∀ m : ℕ, (gF m).zero = (gG m).zero := fun m => by
    change lcomp T0 (T0.tuple Fin.elim0) (F.map zOp) = lcomp T0 (T0.tuple Fin.elim0) (G.map zOp)
    rw [hz]
  have hadd : F.map addOp = G.map addOp := by
    let z2 : T0.HomArity 2 1 := (gF 2).zero
    have hz2G : (gG 2).zero = z2 := (hzero_eq 2).symm
    let mat : Fin (2 * 2) → T0.HomArity 2 1 := fun p =>
      let ij : Fin 2 × Fin 2 := finProdFinEquiv.symm p
      if ij.1 = 0 then (if ij.2 = 0 then T0.proj 2 0 else z2)
      else (if ij.2 = 0 then z2 else T0.proj 2 1)
    have eh := congrArg (lcomp T0 (T0.tuple mat)) (T.isComm 2 2 (F.map addOp) (G.map addOp))
    have ehL : lcomp T0 (T0.tuple mat)
        (lcomp T0 (T0.tuple fun i : Fin 2 =>
          lcomp T0 (T0.tuple fun j : Fin 2 => T0.proj (2 * 2) (finProdFinEquiv (i, j)))
            (G.map addOp)) (F.map addOp)) = F.map addOp := by
      simp only [← lassoc, comp_tuple, tuple_proj]
      have hrow0 : (fun j : Fin 2 => mat (finProdFinEquiv (0, j))) = ![T0.proj 2 0, z2] := by
        funext j; fin_cases j <;> simp [mat]
      have hrow1 : (fun j : Fin 2 => mat (finProdFinEquiv (1, j))) = ![z2, T0.proj 2 1] := by
        funext j; fin_cases j <;> simp [mat]
      have hrows : (fun i : Fin 2 =>
          lcomp T0 (T0.tuple fun j : Fin 2 => mat (finProdFinEquiv (i, j))) (G.map addOp)) =
          T0.proj 2 := by
        funext i; fin_cases i
        · simp only [Fin.zero_eta, hrow0]; rw [← hz2G]; exact (gG 2).add_zero _
        · simp only [Fin.mk_one, hrow1]; rw [← hz2G]; exact (gG 2).zero_add _
      rw [hrows, tuple_proj_self, lid_comp]
    have ehR : lcomp T0 (T0.tuple mat)
        (lcomp T0 (T0.tuple fun j : Fin 2 =>
          lcomp T0 (T0.tuple fun i : Fin 2 => T0.proj (2 * 2) (finProdFinEquiv (i, j)))
            (F.map addOp)) (G.map addOp)) = G.map addOp := by
      simp only [← lassoc, comp_tuple, tuple_proj]
      have hcol0 : (fun i : Fin 2 => mat (finProdFinEquiv (i, 0))) = ![T0.proj 2 0, z2] := by
        funext i; fin_cases i <;> simp [mat]
      have hcol1 : (fun i : Fin 2 => mat (finProdFinEquiv (i, 1))) = ![z2, T0.proj 2 1] := by
        funext i; fin_cases i <;> simp [mat]
      have hcols : (fun j : Fin 2 =>
          lcomp T0 (T0.tuple fun i : Fin 2 => mat (finProdFinEquiv (i, j))) (F.map addOp)) =
          T0.proj 2 := by
        funext j; fin_cases j
        · simp only [Fin.zero_eta, hcol0]; exact (gF 2).add_zero _
        · simp only [Fin.mk_one, hcol1]; exact (gF 2).zero_add _
      rw [hcols, tuple_proj_self, lid_comp]
    exact ehL.symm.trans (eh.trans ehR)
  have hneg : F.map negOp = G.map negOp := by
    have ht : T0.tuple ![T0.proj 1 0] = lid T0 1 := by
      apply hom_ext T0; intro i; rw [Subsingleton.elim i 0, tuple_proj, lid_comp]; rfl
    have hinvF : (gF 1).add (F.map negOp) (T0.proj 1 0) = (gF 1).zero := by
      have h1 : (gF 1).neg (T0.proj 1 0) = F.map negOp := by
        change lcomp T0 (T0.tuple ![T0.proj 1 0]) (F.map negOp) = F.map negOp
        rw [ht, lid_comp]
      rw [← h1]; exact (gF 1).neg_add (T0.proj 1 0)
    have hinvG : (gF 1).add (T0.proj 1 0) (G.map negOp) = (gF 1).zero := by
      have h1 : (gG 1).neg (T0.proj 1 0) = G.map negOp := by
        change lcomp T0 (T0.tuple ![T0.proj 1 0]) (G.map negOp) = G.map negOp
        rw [ht, lid_comp]
      have h2 : (gG 1).add (T0.proj 1 0) (G.map negOp) = (gG 1).zero := by
        rw [(gG 1).add_comm, ← h1]; exact (gG 1).neg_add (T0.proj 1 0)
      have h3 : (gF 1).add (T0.proj 1 0) (G.map negOp) = (gG 1).add (T0.proj 1 0) (G.map negOp) :=
        congrArg (lcomp T0 _) hadd
      rw [h3, h2, ← hzero_eq 1]
    calc F.map negOp
        = (gF 1).add (F.map negOp) (gF 1).zero := ((gF 1).add_zero _).symm
      _ = (gF 1).add (F.map negOp) ((gF 1).add (T0.proj 1 0) (G.map negOp)) := by rw [hinvG]
      _ = (gF 1).add ((gF 1).add (F.map negOp) (T0.proj 1 0)) (G.map negOp) :=
          ((gF 1).add_assoc _ _ _).symm
      _ = (gF 1).add (gF 1).zero (G.map negOp) := by rw [hinvF]
      _ = G.map negOp := (gF 1).zero_add _
  have hmk0 : ∀ m : ℕ,
      F.map ((fun _ _ => ⟨0⟩ : Fin 1 → Fin m → ULift.{u} ℤ) : Z.HomArity m 1) =
        G.map ((fun _ _ => ⟨0⟩ : Fin 1 → Fin m → ULift.{u} ℤ) : Z.HomArity m 1) := fun m => by
    have heq : ((fun _ _ => ⟨0⟩ : Fin 1 → Fin m → ULift.{u} ℤ) : Z.HomArity m 1) =
        lcomp Z (Z.tuple Fin.elim0) zOp := linEq fun _ => rfl
    exact (congrArg F.map heq).trans
      ((F.map_comp _ _).trans
        ((congrArg₂ (lcomp T0)
            ((map_tuple F _).trans
              ((congrArg T0.tuple (funext fun i => Fin.elim0 i)).trans (map_tuple G _).symm))
            hz).trans
          ((G.map_comp _ _).symm.trans (congrArg G.map heq.symm))))
  have hadd_map : ∀ {m : ℕ} (u v : Fin 1 → Fin m → ULift.{u} ℤ),
      F.map (u : Z.HomArity m 1) = G.map (u : Z.HomArity m 1) →
      F.map (v : Z.HomArity m 1) = G.map (v : Z.HomArity m 1) →
      F.map ((fun d i => ⟨(u d i).down + (v d i).down⟩ : Fin 1 → Fin m → ULift.{u} ℤ) :
          Z.HomArity m 1) =
        G.map ((fun d i => ⟨(u d i).down + (v d i).down⟩ : Fin 1 → Fin m → ULift.{u} ℤ) :
          Z.HomArity m 1) := fun {m} u v hu hv => by
    let uv : Fin 2 → Z.HomArity m 1 := ![(u : Z.HomArity m 1), (v : Z.HomArity m 1)]
    have heq : ((fun d i => ⟨(u d i).down + (v d i).down⟩ : Fin 1 → Fin m → ULift.{u} ℤ) :
        Z.HomArity m 1) = lcomp Z (Z.tuple uv) addOp := linEq fun j => by
      change (⟨(u 0 j).down + (v 0 j).down⟩ : ULift.{u} ℤ) =
        Finset.univ.sum fun r : Fin 2 => (⟨1⟩ : ULift.{u} ℤ) * (Z.tuple uv : Fin 2 → _) r j
      rw [linearLawvereTheory_tuple_eq (ULift.{u} ℤ) uv, Fin.sum_univ_two]
      ext; change (u 0 j).down + (v 0 j).down = 1 * (u 0 j).down + 1 * (v 0 j).down; omega
    have hp : (fun r : Fin 2 => F.map (uv r)) = (fun r : Fin 2 => G.map (uv r)) := by
      funext r; fin_cases r <;> simp [uv, hu, hv]
    exact (congrArg F.map heq).trans
      ((F.map_comp _ _).trans
        ((congrArg₂ (lcomp T0)
            ((map_tuple F uv).trans ((congrArg T0.tuple hp).trans (map_tuple G uv).symm))
            hadd).trans
          ((G.map_comp _ _).symm.trans (congrArg G.map heq.symm))))
  have hneg_map : ∀ {m : ℕ} (u : Fin 1 → Fin m → ULift.{u} ℤ),
      F.map (u : Z.HomArity m 1) = G.map (u : Z.HomArity m 1) →
      F.map ((fun d i => ⟨-(u d i).down⟩ : Fin 1 → Fin m → ULift.{u} ℤ) : Z.HomArity m 1) =
        G.map ((fun d i => ⟨-(u d i).down⟩ : Fin 1 → Fin m → ULift.{u} ℤ) : Z.HomArity m 1) :=
    fun {m} u hu => by
      let u1 : Fin 1 → Z.HomArity m 1 := ![(u : Z.HomArity m 1)]
      have heq : ((fun d i => ⟨-(u d i).down⟩ : Fin 1 → Fin m → ULift.{u} ℤ) : Z.HomArity m 1) =
          lcomp Z (Z.tuple u1) negOp := linEq fun j => by
        change (⟨-(u 0 j).down⟩ : ULift.{u} ℤ) =
          Finset.univ.sum fun r : Fin 1 => (⟨-1⟩ : ULift.{u} ℤ) * (Z.tuple u1 : Fin 1 → _) r j
        rw [linearLawvereTheory_tuple_eq (ULift.{u} ℤ) u1, Fin.sum_univ_one]
        ext; change -(u 0 j).down = (-1) * (u 0 j).down; omega
      have hp : (fun r : Fin 1 => F.map (u1 r)) = (fun r : Fin 1 => G.map (u1 r)) := by
        funext r; rw [Subsingleton.elim r 0]; exact hu
      exact (congrArg F.map heq).trans
        ((F.map_comp _ _).trans
          ((congrArg₂ (lcomp T0)
              ((map_tuple F u1).trans ((congrArg T0.tuple hp).trans (map_tuple G u1).symm))
              hneg).trans
            ((G.map_comp _ _).symm.trans (congrArg G.map heq.symm))))
  have hnat_single : ∀ {m : ℕ} (i₀ : Fin m) (c : ℕ),
      F.map ((fun _ j => ⟨if i₀ = j then (c : ℤ) else 0⟩ : Fin 1 → Fin m → ULift.{u} ℤ) :
          Z.HomArity m 1) =
        G.map ((fun _ j => ⟨if i₀ = j then (c : ℤ) else 0⟩ : Fin 1 → Fin m → ULift.{u} ℤ) :
          Z.HomArity m 1) := by
    intro m i₀ c
    induction c with
    | zero =>
      have h0 : (fun (_ : Fin 1) (j : Fin m) =>
          (⟨if i₀ = j then ((0 : ℕ) : ℤ) else 0⟩ : ULift.{u} ℤ)) = fun _ _ => ⟨0⟩ := by
        funext _ j; split_ifs <;> rfl
      rw [h0]; exact hmk0 m
    | succ c ih =>
      have h1 : F.map (Z.proj m i₀) = G.map (Z.proj m i₀) :=
        (F.map_proj m i₀).trans (G.map_proj m i₀).symm
      have hstep := hadd_map _ (Z.proj m i₀) ih h1
      have heq : (fun (d : Fin 1) (j : Fin m) =>
          (⟨(if i₀ = j then (c : ℤ) else 0) + ((Z.proj m i₀ : Fin 1 → _) d j).down⟩ :
            ULift.{u} ℤ)) =
          fun _ j => ⟨if i₀ = j then ((c + 1 : ℕ) : ℤ) else 0⟩ := by
        funext d j
        by_cases h : i₀ = j
        · have hp : ((Z.proj m i₀ : Fin 1 → Fin m → ULift.{u} ℤ) d j).down = 1 := by
            change (if i₀ = j then (1 : ULift.{u} ℤ) else 0).down = 1; rw [if_pos h]; rfl
          rw [if_pos h, if_pos h, hp]; ext; push_cast; rfl
        · have hp : ((Z.proj m i₀ : Fin 1 → Fin m → ULift.{u} ℤ) d j).down = 0 := by
            change (if i₀ = j then (1 : ULift.{u} ℤ) else 0).down = 0; rw [if_neg h]; rfl
          rw [if_neg h, if_neg h, hp]; rfl
      simpa only [heq] using hstep
  have hint_single : ∀ {m : ℕ} (i₀ : Fin m) (z : ℤ),
      F.map ((fun _ j => ⟨if i₀ = j then z else 0⟩ : Fin 1 → Fin m → ULift.{u} ℤ) :
          Z.HomArity m 1) =
        G.map ((fun _ j => ⟨if i₀ = j then z else 0⟩ : Fin 1 → Fin m → ULift.{u} ℤ) :
          Z.HomArity m 1) := by
    intro m i₀ z
    cases z with
    | ofNat c => exact hnat_single i₀ c
    | negSucc c =>
      have hstep := hneg_map _ (hnat_single i₀ (c + 1))
      have heq : (fun (_ : Fin 1) (j : Fin m) =>
          (⟨-(if i₀ = j then ((c + 1 : ℕ) : ℤ) else 0)⟩ : ULift.{u} ℤ)) =
          fun _ j => ⟨if i₀ = j then Int.negSucc c else 0⟩ := by
        funext _ j; split_ifs <;> rfl
      simpa only [heq] using hstep
  have h1 : ∀ {m : ℕ} (f : Z.HomArity m 1), F.map f = G.map f := by
    intro m (f : Fin 1 → Fin m → ULift.{u} ℤ)
    have hsum : ∀ s : Finset (Fin m),
        F.map ((fun _ j =>
            ⟨s.sum fun i => if i = j then (f 0 i).down else 0⟩ : Fin 1 → Fin m → ULift.{u} ℤ) :
            Z.HomArity m 1) =
          G.map ((fun _ j =>
            ⟨s.sum fun i => if i = j then (f 0 i).down else 0⟩ : Fin 1 → Fin m → ULift.{u} ℤ) :
            Z.HomArity m 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact hmk0 m
      | @insert a s ha ih =>
        have hstep := hadd_map _ _ (hint_single a (f 0 a).down) ih
        have heq : (fun (_ : Fin 1) (j : Fin m) =>
            (⟨(if a = j then (f 0 a).down else 0) +
              s.sum fun i => if i = j then (f 0 i).down else 0⟩ : ULift.{u} ℤ)) =
            fun _ j => ⟨(insert a s).sum fun i => if i = j then (f 0 i).down else 0⟩ := by
          funext _ j; ext
          exact (Finset.sum_insert (f := fun i => if i = j then (f 0 i).down else 0) ha).symm
        simpa only [heq] using hstep
    have htot : ((fun _ j =>
        ⟨Finset.univ.sum fun i : Fin m => if i = j then (f 0 i).down else 0⟩ :
          Fin 1 → Fin m → ULift.{u} ℤ) : Z.HomArity m 1) = f :=
      linEq fun j => by ext; exact fin_sum_ite_eq' j (fun i => (f 0 i).down)
    simpa only [htot] using hsum Finset.univ
  apply morph_ext
  intro m n f
  apply hom_ext T0
  intro i
  exact ((congrArg (lcomp T0 (F.map f)) (F.map_proj n i).symm).trans
    ((F.map_comp f (Z.proj n i)).symm.trans (h1 _))).trans
    ((G.map_comp f (Z.proj n i)).trans (congrArg (lcomp T0 (G.map f)) (G.map_proj n i)))

/-- Endomorphism Lawvere theory of `ULift.{u} Bool`. -/
private def endBoolTheory : LawvereTheory.{u} where
  cat :=
    { Hom := fun m n => (Fin m.down → ULift.{u} Bool) → (Fin n.down → ULift.{u} Bool)
      id := fun _ v => v
      comp := fun f g v => g (f v)
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  proj := fun _ i v _ => v i
  proj_one := funext fun v => funext fun a => congrArg v (Subsingleton.elim 0 a)
  isProduct := fun _ _ f =>
    ⟨fun v k => f k v 0,
     fun i => funext fun v => funext fun d => congrArg (f i v) (Subsingleton.elim 0 d),
     fun _ hg => funext fun v => funext fun i => congrFun (congrFun (hg i) v) 0⟩

private def uliftIntToZMod2 : ULift.{u} ℤ →+* ZMod 2 where
  toFun z := Int.castRingHom (ZMod 2) z.down
  map_one' := rfl
  map_mul' a b := map_mul (Int.castRingHom (ZMod 2)) a.down b.down
  map_zero' := rfl
  map_add' a b := map_add (Int.castRingHom (ZMod 2)) a.down b.down

/-- Induced morphism `polyTheory (ULift ℤ) ⟶ endBoolTheory` from an identification
`ULift Bool ≃ ZMod 2`. -/
private noncomputable def polyIntToBool (e : ULift.{u} Bool ≃ ZMod 2) :
    polyTheory (ULift.{u} ℤ) ⟶ endBoolTheory.{u} where
  map f v k := e.symm (MvPolynomial.eval₂Hom uliftIntToZMod2.{u} (e ∘ v) (f k))
  map_id _ := funext fun v => funext fun i => by
    change e.symm (MvPolynomial.eval₂Hom uliftIntToZMod2.{u} (e ∘ v) (MvPolynomial.X i)) = v i
    simp
  map_comp {l m _} (f : Fin m → MvPolynomial (Fin l) (ULift.{u} ℤ))
      (g : Fin _ → MvPolynomial (Fin m) (ULift.{u} ℤ)) := funext fun v => funext fun k => by
    let evL : MvPolynomial (Fin l) (ULift.{u} ℤ) →+* ZMod 2 :=
      MvPolynomial.eval₂Hom uliftIntToZMod2.{u} (e ∘ v)
    let lhs : MvPolynomial (Fin m) (ULift.{u} ℤ) →+* ZMod 2 :=
      evL.comp (MvPolynomial.eval₂Hom MvPolynomial.C f)
    let rhs : MvPolynomial (Fin m) (ULift.{u} ℤ) →+* ZMod 2 :=
      MvPolynomial.eval₂Hom uliftIntToZMod2.{u} (fun j => evL (f j))
    have heq : lhs = rhs := MvPolynomial.ringHom_ext
      (fun r => by simp [lhs, rhs, evL])
      (fun j => by simp [lhs, rhs, evL])
    have hfun : (e ∘ fun j => e.symm (evL (f j))) = fun j => evL (f j) :=
      funext fun j => e.apply_symm_apply _
    exact (congrArg e.symm (RingHom.congr_fun heq (g k))).trans
      (congrArg (fun fn => e.symm (MvPolynomial.eval₂Hom uliftIntToZMod2.{u} fn (g k))) hfun.symm)
  map_proj _ i := funext fun v => funext fun _ => by
    change e.symm (MvPolynomial.eval₂Hom uliftIntToZMod2.{u} (e ∘ v) (MvPolynomial.X i)) = v i
    simp

private lemma not_isLeftAdjoint_of_maps_linear (P : CommLawvereTheory.{u} ⥤ LawvereTheory.{u})
    (hP : ∀ (R : Type u) [CommRing R], Nonempty (P.obj (commLinearTheory R) ≅ polyTheory R)) :
    ¬ P.IsLeftAdjoint := by
  intro hL
  let _ : P.IsLeftAdjoint := hL
  let Z : CommLawvereTheory.{u} := commLinearTheory (ULift.{u} ℤ)
  let c : BinaryCofan Z Z := BinaryCofan.mk (𝟙 Z) (𝟙 Z)
  have hc : IsColimit c := BinaryCofan.IsColimit.mk c
    (fun f _ => f)
    (fun _ _ => Category.id_comp _)
    (fun f g => (Category.id_comp f).trans (commLinearInt_hom_subsingleton _ f g))
    (fun _ _ m hm _ => (Category.id_comp m).symm.trans hm)
  have hPc : IsColimit (P.mapCocone c) := isColimitOfPreserves P hc
  obtain ⟨isoZ⟩ := hP (ULift.{u} ℤ)
  let e₁ : ULift.{u} Bool ≃ ZMod 2 :=
    { toFun := fun b => if b.down then 1 else 0
      invFun := fun x => ⟨x ≠ 0⟩
      left_inv := fun ⟨b⟩ => by cases b <;> rfl
      right_inv := fun x => by fin_cases x <;> rfl }
  let e₂ : ULift.{u} Bool ≃ ZMod 2 :=
    { toFun := fun b => if b.down then 0 else 1
      invFun := fun x => ⟨x = 0⟩
      left_inv := fun ⟨b⟩ => by cases b <;> rfl
      right_inv := fun x => by fin_cases x <;> rfl }
  let g₁ : P.obj Z ⟶ endBoolTheory.{u} := isoZ.hom ≫ polyIntToBool e₁
  let g₂ : P.obj Z ⟶ endBoolTheory.{u} := isoZ.hom ≫ polyIntToBool e₂
  let coc : Cocone (pair Z Z ⋙ P) :=
    { pt := endBoolTheory.{u}
      ι :=
        { app := fun j => match j with | ⟨WalkingPair.left⟩ => g₁ | ⟨WalkingPair.right⟩ => g₂
          naturality := fun ⟨i⟩ ⟨j⟩ f => by
            rcases Discrete.eq_of_hom f with rfl
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            subst hf
            cases i <;> simp } }
  have hd1 : P.map (𝟙 Z) ≫ hPc.desc coc = g₁ := hPc.fac coc ⟨WalkingPair.left⟩
  have hd2 : P.map (𝟙 Z) ≫ hPc.desc coc = g₂ := hPc.fac coc ⟨WalkingPair.right⟩
  have hg : g₁ = g₂ := hd1.symm.trans hd2
  have hpoly : polyIntToBool e₁ = polyIntToBool e₂ := (cancel_epi isoZ.hom).mp hg
  let zeroConst : (polyTheory (ULift.{u} ℤ)).HomArity 0 1 :=
    (fun _ => 0 : Fin 1 → MvPolynomial (Fin 0) (ULift.{u} ℤ))
  have hval := congrFun (congrFun
    (congrArg (fun H : polyTheory (ULift.{u} ℤ) ⟶ endBoolTheory.{u} =>
      (LawvereTheory.Morphism.map H zeroConst :
        (Fin 0 → ULift.{u} Bool) → (Fin 1 → ULift.{u} Bool))) hpoly) Fin.elim0) 0
  have hv1 : ((polyIntToBool e₁).map zeroConst :
      (Fin 0 → ULift.{u} Bool) → (Fin 1 → ULift.{u} Bool)) Fin.elim0 0 = ⟨false⟩ := by
    change e₁.symm 0 = ⟨false⟩; rfl
  have hv2 : ((polyIntToBool e₂).map zeroConst :
      (Fin 0 → ULift.{u} Bool) → (Fin 1 → ULift.{u} Bool)) Fin.elim0 0 = ⟨true⟩ := by
    change e₂.symm 0 = ⟨true⟩; rfl
  rw [hv1, hv2] at hval
  exact Bool.false_ne_true (congrArg ULift.down hval)

/-! ### Part 2b: No such functor is a right adjoint -/

/-- Product of an `I`-indexed family of Lawvere theories in universe `u`. -/
private noncomputable def piLawvereTheory {I : Type u} (F : I → LawvereTheory.{u}) :
    LawvereTheory.{u} where
  cat :=
    { Hom := fun m n => ∀ i : I, (F i).HomArity m.down n.down
      id := fun m i => lid (F i) m.down
      comp := fun f g i => lcomp (F i) (f i) (g i)
      id_comp := fun g => funext fun i => lid_comp (F i) (g i)
      comp_id := fun f => funext fun i => lcomp_id (F i) (f i)
      assoc := fun f g h => funext fun i => lassoc (F i) (f i) (g i) (h i) }
  proj n k i := (F i).proj n k
  proj_one := funext fun i => (F i).proj_one
  isProduct m n f :=
    ⟨fun i => (F i).tuple (fun k => f k i),
     fun k => funext fun i => tuple_proj (F i) (fun k' => f k' i) k,
     fun g hg => funext fun i => hom_ext (F i) fun k => by
       rw [tuple_proj]; exact congrFun (hg k) i⟩

private noncomputable def piLawvereProj {I : Type u} (F : I → LawvereTheory.{u}) (i : I) :
    piLawvereTheory F ⟶ F i :=
  LawvereTheory.Morphism.mk (fun f => f i) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private noncomputable def piLawvereIsLimit {I : Type u} (F : I → LawvereTheory.{u}) :
    IsLimit (Fan.mk (piLawvereTheory F) (piLawvereProj F)) :=
  Fan.IsLimit.mk (Fan.mk (piLawvereTheory F) (piLawvereProj F))
    (fun s => LawvereTheory.Morphism.mk
      (fun f i => (s.proj i).map f)
      (fun n => funext fun i => (s.proj i).map_id n)
      (fun f g => funext fun i => (s.proj i).map_comp f g)
      (fun n k => funext fun i => (s.proj i).map_proj n k))
    (fun _ _ => rfl)
    (fun s _ hm => morph_ext fun f => funext fun i =>
      congrArg (fun H : s.pt ⟶ F i => LawvereTheory.Morphism.map H f) (hm i))

/-- In `CommLawvereTheory`, `T^lin_{∏ i, R i}` is the categorical product `∏ i, T^lin_{R i}`. -/
private def commLinearPiIsLimit {I : Type u} (R : I → Type u) [∀ i, CommRing (R i)] :
    IsLimit (Fan.mk (commLinearTheory (∀ i : I, R i))
      (fun i : I => rigLinearFunctor.map (X := CommRig.mk (∀ j, R j)) (Y := CommRig.mk (R i))
        (Pi.evalRingHom R i))) :=
  Fan.IsLimit.mk _
    (fun s => LawvereTheory.Morphism.mk
      (fun f k j i => (s.proj i).map f k j)
      (fun n => funext fun k => funext fun j => funext fun i => by
        have h : ((s.proj i).map (s.pt.toLawvereTheory.cat.id ⟨n⟩) : Fin n → Fin n → R i) k j =
            if k = j then (1 : R i) else 0 :=
          congrFun (congrFun ((s.proj i).map_id n) k) j
        rw [h]
        change (if k = j then (1 : R i) else 0) = (if k = j then (1 : ∀ r, R r) else 0) i
        split_ifs <;> rfl)
      (fun {l m n} f g => funext fun k => funext fun j => funext fun i => by
        have h : ((s.proj i).map (lcomp s.pt.toLawvereTheory f g) : Fin n → Fin l → R i) k j =
            Finset.univ.sum fun r : Fin m =>
              ((s.proj i).map g : Fin n → Fin m → R i) k r *
                ((s.proj i).map f : Fin m → Fin l → R i) r j :=
          congrFun (congrFun ((s.proj i).map_comp f g) k) j
        refine h.trans ?_
        change _ = (Finset.univ.sum fun r : Fin m =>
          (fun i' => ((s.proj i').map g : Fin n → Fin m → R i') k r) *
            (fun i' => ((s.proj i').map f : Fin m → Fin l → R i') r j)) i
        rw [Finset.sum_apply]; rfl)
      (fun n k => funext fun d => funext fun j => funext fun i => by
        have h : ((s.proj i).map (s.pt.toLawvereTheory.proj n k) : Fin 1 → Fin n → R i) d j =
            if k = j then (1 : R i) else 0 :=
          congrFun (congrFun ((s.proj i).map_proj n k) d) j
        rw [h]
        change (if k = j then (1 : R i) else 0) = (if k = j then (1 : ∀ r, R r) else 0) i
        split_ifs <;> rfl))
    (fun _ _ => rfl)
    (fun s m hm => morph_ext fun f =>
      funext fun k => funext fun j => funext fun i =>
        congrFun (congrFun
          (congrArg (fun H : s.pt ⟶ commLinearTheory (R i) =>
            LawvereTheory.Morphism.map H f) (hm i)) k) j)

/-- Monoid of univariate polynomials under composition `p * q = q.comp p`. -/
private structure CompPoly (R : Type*) [CommSemiring R] where
  val : Polynomial R

private noncomputable instance compPolyMonoid (R : Type*) [CommSemiring R] :
    Monoid (CompPoly R) where
  mul p q := ⟨q.val.comp p.val⟩
  one := ⟨Polynomial.X⟩
  one_mul p := congrArg CompPoly.mk p.val.comp_X
  mul_one p := congrArg CompPoly.mk p.val.X_comp
  mul_assoc p q r := congrArg CompPoly.mk (Polynomial.comp_assoc r.val q.val p.val).symm

/-- Endomorphism monoid of arity `1` in a Lawvere theory `T`. -/
private structure EndOne (T : LawvereTheory.{u}) : Type u where
  val : T.HomArity 1 1

private instance endOneMonoid (T : LawvereTheory.{u}) : Monoid (EndOne T) where
  mul f g := ⟨lcomp T f.val g.val⟩
  one := ⟨lid T 1⟩
  one_mul f := congrArg EndOne.mk (lid_comp T f.val)
  mul_one f := congrArg EndOne.mk (lcomp_id T f.val)
  mul_assoc f g h := congrArg EndOne.mk (lassoc T f.val g.val h.val)

private noncomputable def endOneEquivCompPoly (R : Type u) [CommSemiring R] :
    EndOne (polyTheory R) ≃* CompPoly R where
  toFun f := ⟨MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
    ((f.val : Fin 1 → MvPolynomial (Fin 1) R) 0)⟩
  invFun p := ⟨(fun _ => Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) p.val :
    Fin 1 → MvPolynomial (Fin 1) R)⟩
  left_inv f := congrArg EndOne.mk <| funext fun (d : Fin 1) => by
    rw [Subsingleton.elim d 0]
    let toU : MvPolynomial (Fin 1) R →+* Polynomial R :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
    let fromU : Polynomial R →+* MvPolynomial (Fin 1) R :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    have hid : fromU.comp toU = RingHom.id _ :=
      MvPolynomial.ringHom_ext
        (fun r => by simp [fromU, toU])
        (fun j => by rw [Subsingleton.elim j 0]; simp [fromU, toU])
    exact RingHom.congr_fun hid ((f.val : Fin 1 → MvPolynomial (Fin 1) R) 0)
  right_inv p := congrArg CompPoly.mk <| by
    let toU : MvPolynomial (Fin 1) R →+* Polynomial R :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
    let fromU : Polynomial R →+* MvPolynomial (Fin 1) R :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    have hid : toU.comp fromU = RingHom.id _ :=
      Polynomial.ringHom_ext
        (fun r => by simp [fromU, toU])
        (by simp [fromU, toU])
    exact RingHom.congr_fun hid p.val
  map_mul' f g := congrArg CompPoly.mk <| by
    let fv : Fin 1 → MvPolynomial (Fin 1) R := f.val
    let gv : Fin 1 → MvPolynomial (Fin 1) R := g.val
    let toU : MvPolynomial (Fin 1) R →+* Polynomial R :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
    let lhs : MvPolynomial (Fin 1) R →+* Polynomial R :=
      toU.comp (MvPolynomial.eval₂Hom MvPolynomial.C fv)
    let rhs : MvPolynomial (Fin 1) R →+* Polynomial R :=
      (Polynomial.eval₂RingHom Polynomial.C (toU (fv 0))).comp toU
    have heq : lhs = rhs :=
      MvPolynomial.ringHom_ext
        (fun r => by simp [lhs, rhs, toU])
        (fun j => by rw [Subsingleton.elim j 0]; simp [lhs, rhs, toU])
    exact RingHom.congr_fun heq (gv 0)

private noncomputable def compPolyMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) : CompPoly R →* CompPoly S where
  toFun p := ⟨Polynomial.map φ p.val⟩
  map_one' := by change (⟨Polynomial.map φ Polynomial.X⟩ : CompPoly S) = ⟨Polynomial.X⟩; simp
  map_mul' p q := by
    change (⟨Polynomial.map φ (q.val.comp p.val)⟩ : CompPoly S) =
      ⟨(Polynomial.map φ q.val).comp (Polynomial.map φ p.val)⟩
    simp [Polynomial.map_comp]

private lemma poly_zmod2_two : (2 : Polynomial (ZMod 2)) = 0 := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  change ((2 : ℕ) : Polynomial (ZMod 2)) = 0
  rw [← map_natCast Polynomial.C, h2, map_zero]

private lemma poly_zmod2_add_sq (a b : Polynomial (ZMod 2)) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [poly_zmod2_two, zero_mul, add_zero]

private lemma poly_zmod2_sub_sq (a b : Polynomial (ZMod 2)) : (a - b) ^ 2 = a ^ 2 - b ^ 2 := by
  calc (a - b) ^ 2 = a ^ 2 - 2 * (a * b) + 2 * b ^ 2 - b ^ 2 := by ring
    _ = a ^ 2 - b ^ 2 := by rw [poly_zmod2_two, zero_mul, zero_mul, sub_zero, add_zero]

private lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (h : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl h
  · rfl

private lemma zmod2_comp_X_pow_two_pow (d : ℕ) (q : Polynomial (ZMod 2)) :
    q.comp (Polynomial.X ^ (2 ^ d)) = q ^ (2 ^ d) := by
  have step : ∀ r : Polynomial (ZMod 2), r.comp (Polynomial.X ^ 2) = r ^ 2 := fun r =>
    Polynomial.induction_on' r
      (fun a b ha hb => by rw [Polynomial.add_comp, ha, hb, poly_zmod2_add_sq])
      (fun n c => by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.X_pow_comp, mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
        congr 1
        rw [← map_pow]
        congr 1
        fin_cases c <;> rfl)
  induction d with
  | zero => simp
  | succ d ih =>
    have hxp : (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (d + 1)) =
        (Polynomial.X ^ 2).comp (Polynomial.X ^ (2 ^ d)) := by
      rw [Polynomial.X_pow_comp, ← pow_mul, ← pow_succ]
    rw [hxp, ← Polynomial.comp_assoc, step, Polynomial.pow_comp, ih, ← pow_mul, pow_succ]

/-- The center of `(Polynomial (ZMod 2), comp)` is `{X^(2^d) | d : ℕ}`. -/
private lemma center_compPoly_zmod2 (p : CompPoly (ZMod 2)) :
    p ∈ Submonoid.center (CompPoly (ZMod 2)) ↔ ∃ d : ℕ, p.val = Polynomial.X ^ (2 ^ d) := by
  rw [Submonoid.mem_center_iff]
  constructor
  · intro hp
    have hcomm : ∀ q : Polynomial (ZMod 2), p.val.comp q = q.comp p.val := fun q =>
      congrArg CompPoly.val (hp ⟨q⟩)
    have h0 : p.val.coeff 0 = 0 := by
      have h := hcomm 0
      rw [Polynomial.zero_comp, Polynomial.comp, Polynomial.eval₂_at_zero] at h
      exact Polynomial.C_eq_zero.mp h
    have hp_ne : p.val ≠ 0 := by
      intro hz
      have h := hcomm 1
      rw [hz, Polynomial.zero_comp, Polynomial.one_comp] at h
      exact zero_ne_one h
    set b := p.val.natDegree
    have hlead : p.val.coeff b = 1 :=
      zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
    have hmonom : p.val = Polynomial.X ^ b := by
      set r := p.val - Polynomial.X ^ b
      have hpr : p.val = r + Polynomial.X ^ b := (sub_add_cancel _ _).symm
      have hr0 : r = 0 := by
        by_contra hr_ne
        have ha_lt : r.natDegree < b := by
          apply (Polynomial.natDegree_lt_iff_degree_lt hr_ne).mpr
          refine (Polynomial.degree_lt_iff_coeff_zero r b).mpr fun m hm => ?_
          simp only [r, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
          rcases lt_or_eq_of_le hm with hlt | rfl
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, if_neg (ne_of_gt hlt), sub_zero]
          · rw [hlead, if_pos rfl, sub_self]
        set a := r.natDegree
        have hrlead : r.coeff a = 1 :=
          zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr_ne)
        have hodd := hcomm (Polynomial.X ^ (2 * b + 1))
        rw [Polynomial.X_pow_comp] at hodd
        let idx : ℕ := 2 * b * b + a
        have hR : (p.val.comp (Polynomial.X ^ (2 * b + 1))).coeff idx = 0 := by
          rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]
          simp only [← pow_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          refine Finset.sum_eq_zero fun k _ => ?_
          suffices hne : idx ≠ (2 * b + 1) * k by rw [if_neg hne]
          intro heq
          have hsum_eq : idx + (b - a) = (2 * b + 1) * b := by
            have h1 : 2 * b * b + b = (2 * b + 1) * b := by ring
            have h2 : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt ha_lt)
            dsimp only [idx]; linarith
          have hdvd : (2 * b + 1) ∣ b - a := by
            have h3 : (b - a) = (2 * b + 1) * b - (2 * b + 1) * k := by omega
            rw [h3, ← Nat.mul_sub_left_distrib]
            exact dvd_mul_right (2 * b + 1) (b - k)
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hL : (p.val ^ (2 * b + 1)).coeff idx = 1 := by
          have hpow : p.val ^ (2 * b + 1) =
              (r + Polynomial.X ^ b) * (r ^ 2 + Polynomial.X ^ (2 * b)) ^ b := by
            rw [hpr, pow_succ, mul_comm, pow_mul, poly_zmod2_add_sq, ← pow_mul, mul_comm b 2]
          rw [hpow, add_pow]
          simp only [Finset.mul_sum, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single 0]
          · simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
              ← pow_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
              Polynomial.coeff_X_pow]
            have h1 : 2 * b * b ≤ idx := by dsimp only [idx]; omega
            have h2 : idx - 2 * b * b = a := by dsimp only [idx]; omega
            rw [if_pos h1, h2, hrlead, if_pos h1, if_neg (ne_of_lt ha_lt), add_zero]
          · intro j hj hj0
            have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj0
            have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hdeg1 : (r + Polynomial.X ^ b).natDegree ≤ b := by rw [← hpr]
            have hdeg2 : ((r ^ 2) ^ j).natDegree ≤ 2 * j * a := by
              rw [← pow_mul]
              exact Polynomial.natDegree_pow_le.trans (by
                have heq : 2 * j * a = 2 * j * r.natDegree := rfl; rw [heq])
            have hdeg3 : (((Polynomial.X : Polynomial (ZMod 2)) ^ (2 * b)) ^ (b - j)).natDegree ≤
                2 * b * (b - j) := by
              rw [← pow_mul, Polynomial.natDegree_X_pow]
            have hdeg23 : (((r ^ 2) ^ j * (Polynomial.X ^ (2 * b)) ^ (b - j)) *
                (b.choose j : Polynomial (ZMod 2))).natDegree ≤
                2 * j * a + 2 * b * (b - j) := by
              refine Polynomial.natDegree_mul_le.trans ?_
              rw [Polynomial.natDegree_natCast, add_zero]
              exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg2 hdeg3)
            refine lt_of_le_of_lt
              (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg1 hdeg23)) ?_
            have hsub : 2 * j * a + 2 * b * (b - j) + 2 * j * (b - a) = 2 * b * b := by
              have hjb : 2 * b * (b - j) + 2 * b * j = 2 * b * b := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hj_le]
              have hja : 2 * j * a + 2 * j * (b - a) = 2 * j * b := by
                rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt ha_lt)]
              linarith
            have hge : 2 * (b - a) ≤ 2 * j * (b - a) := by
              have h2j : 2 ≤ 2 * j := by omega
              exact Nat.mul_le_mul_right (b - a) h2j
            dsimp only [idx]; omega
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ b)) h
        rw [← hodd, hR] at hL
        exact zero_ne_one hL
      rw [hpr, hr0, zero_add]
    have hb_pos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with hbz | hpos
      · exfalso; rw [hmonom, hbz, pow_zero, Polynomial.coeff_one_zero] at h0; exact one_ne_zero h0
      · exact hpos
    have hshift := hcomm (Polynomial.X + 1)
    rw [hmonom, Polynomial.X_pow_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp] at hshift
    have hpow2 : ∀ n : ℕ, 0 < n →
        ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ n = Polynomial.X ^ n + 1) →
        ∃ d : ℕ, n = 2 ^ d := by
      intro n
      refine Nat.strong_induction_on n fun n ih hn hsn => ?_
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm_pos : 0 < m := by omega
        have hsq : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ m) ^ 2 =
            (Polynomial.X ^ m + 1) ^ 2 := by
          rw [← pow_mul, mul_comm m 2, two_mul, hsn, poly_zmod2_add_sq, ← pow_mul, mul_comm m 2,
            two_mul, one_pow]
        have hdiff : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ m - (Polynomial.X ^ m + 1)) ^ 2 =
            0 := by
          rw [poly_zmod2_sub_sq, hsq, sub_self]
        have hdiff0 :
            (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ m - (Polynomial.X ^ m + 1) = 0 := by
          set q : Polynomial (ZMod 2) := (Polynomial.X + 1) ^ m - (Polynomial.X ^ m + 1)
          by_contra hnz
          have hlc : q.leadingCoeff = 1 :=
            zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hnz)
          have hmc : (q * q).coeff (q.natDegree + q.natDegree) = 1 := by
            rw [Polynomial.coeff_mul_degree_add_degree, hlc, mul_one]
          rw [← sq, hdiff, Polynomial.coeff_zero] at hmc
          exact zero_ne_one hmc
        obtain ⟨d, hd⟩ := ih m (by omega) hm_pos (sub_eq_zero.mp hdiff0)
        exact ⟨d + 1, by rw [hd, pow_succ]; ring⟩
      · rcases eq_or_ne m 0 with rfl | hm
        · exact ⟨0, rfl⟩
        · exfalso
          have hcoeffL : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 * m + 1)).coeff (2 * m) =
              1 := by
            rw [add_pow]
            simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
              Polynomial.coeff_X_pow]
            rw [Finset.sum_eq_single (2 * m)]
            · simp only [↓reduceIte, one_mul, Nat.choose_succ_self_right]
              rw [Nat.cast_add, Nat.cast_mul, (show ((2 : ℕ) : ZMod 2) = 0 from rfl), zero_mul,
                zero_add, Nat.cast_one]
            · intro j _ hj; rw [if_neg hj.symm, zero_mul]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          have hcoeffR : ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 * m + 1) + 1).coeff (2 * m) =
              0 := by
            rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega),
              Polynomial.coeff_one, if_neg (by omega), add_zero]
          rw [hsn, hcoeffR] at hcoeffL
          exact one_ne_zero hcoeffL.symm
    obtain ⟨d, hd⟩ := hpow2 b hb_pos hshift
    exact ⟨d, by rw [hmonom, hd]⟩
  · rintro ⟨d, hd⟩ ⟨q⟩
    apply congrArg CompPoly.mk
    rw [hd, Polynomial.X_pow_comp, zmod2_comp_X_pow_two_pow]

/-- Bounded sequences `ℕ → ℕ` under pointwise addition. -/
private def BddSeq : Type := { f : ℕ → ℕ // ∃ B : ℕ, ∀ n : ℕ, f n ≤ B }

private instance : AddCommMonoid BddSeq where
  add a b := ⟨a.1 + b.1,
    let ⟨B₁, h₁⟩ := a.2; let ⟨B₂, h₂⟩ := b.2
    ⟨B₁ + B₂, fun n => Nat.add_le_add (h₁ n) (h₂ n)⟩⟩
  zero := ⟨0, ⟨0, fun _ => Nat.zero_le _⟩⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  nsmul k a := ⟨k • a.1, let ⟨B, h⟩ := a.2; ⟨k * B, fun n => Nat.mul_le_mul_left k (h n)⟩⟩
  nsmul_zero _ := Subtype.ext (zero_smul _ _)
  nsmul_succ k a := Subtype.ext (succ_nsmul a.1 k)

private abbrev Idx : Type u := ULift.{u} ℕ
private abbrev F2 : Type u := ULift.{u} (ZMod 2)

private def f2RingEquiv : F2.{u} ≃+* ZMod 2 where
  toFun x := x.down
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def evalF2 (n : ℕ) : (Idx.{u} → F2.{u}) →+* ZMod 2 :=
  f2RingEquiv.toRingHom.comp (Pi.evalRingHom (fun _ : Idx.{u} => F2.{u}) ⟨n⟩)

private noncomputable def bddPoly (a : BddSeq) : Polynomial (Idx.{u} → F2.{u}) :=
  let B := Classical.choose a.2
  (Finset.range (2 ^ B + 1)).sum fun k =>
    Polynomial.C (fun i : Idx.{u} => (⟨if k = 2 ^ (a.1 i.down) then 1 else 0⟩ : F2.{u})) *
      Polynomial.X ^ k

private lemma map_bddPoly (a : BddSeq) (n : ℕ) :
    Polynomial.map (evalF2.{u} n) (bddPoly.{u} a) = Polynomial.X ^ (2 ^ (a.1 n)) := by
  dsimp only [bddPoly]
  have hB : a.1 n ≤ Classical.choose a.2 := Classical.choose_spec a.2 n
  have hpow : 2 ^ (a.1 n) < 2 ^ (Classical.choose a.2) + 1 :=
    Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) hB)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  rw [Finset.sum_eq_single (2 ^ (a.1 n))]
  · have h1 : evalF2.{u} n (fun i : Idx.{u} =>
        (⟨if 2 ^ (a.1 n) = 2 ^ (a.1 i.down) then 1 else 0⟩ : F2.{u})) = 1 := if_pos rfl
    rw [h1, map_one, one_mul]
  · intro k _ hk
    have h0 : evalF2.{u} n (fun i : Idx.{u} =>
        (⟨if k = 2 ^ (a.1 i.down) then 1 else 0⟩ : F2.{u})) = 0 := if_neg hk
    rw [h0, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hpow) h

private lemma compPoly_pi_ext {p q : CompPoly (Idx.{u} → F2.{u})}
    (h : ∀ n : ℕ, compPolyMap (evalF2.{u} n) p = compPolyMap (evalF2.{u} n) q) :
    p = q := by
  cases p with | mk p => cases q with | mk q =>
  simp only [CompPoly.mk.injEq]
  ext k ⟨n⟩
  have hk : (Polynomial.map (evalF2.{u} n) p).coeff k =
      (Polynomial.map (evalF2.{u} n) q).coeff k :=
    congrArg (fun r : CompPoly (ZMod 2) => r.val.coeff k) (h n)
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at hk
  exact hk

private lemma evalF2_surj (n : ℕ) (q : CompPoly (ZMod 2)) :
    ∃ r : CompPoly (Idx.{u} → F2.{u}), compPolyMap (evalF2.{u} n) r = q := by
  let liftHom : ZMod 2 →+* (Idx.{u} → F2.{u}) :=
    { toFun := fun c _ => ⟨c⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨compPolyMap liftHom q, ?_⟩
  apply congrArg CompPoly.mk
  change Polynomial.map (evalF2.{u} n) (Polynomial.map liftHom q.val) = q.val
  rw [Polynomial.map_map]
  have hid : (evalF2.{u} n).comp liftHom = RingHom.id (ZMod 2) := by ext; rfl
  rw [hid, Polynomial.map_id]

private noncomputable def centerPiPolyEquiv :
    Multiplicative BddSeq ≃* Submonoid.center (CompPoly (Idx.{u} → F2.{u})) := by
  have hmem : ∀ a : BddSeq,
      (⟨bddPoly.{u} a⟩ : CompPoly (Idx.{u} → F2.{u})) ∈
        Submonoid.center (CompPoly (Idx.{u} → F2.{u})) := fun a => by
    rw [Submonoid.mem_center_iff]
    intro q
    apply compPoly_pi_ext
    intro n
    rw [map_mul, map_mul]
    have ha : compPolyMap (evalF2.{u} n) ⟨bddPoly.{u} a⟩ = ⟨Polynomial.X ^ (2 ^ (a.1 n))⟩ :=
      congrArg CompPoly.mk (map_bddPoly.{u} a n)
    have hc : (⟨Polynomial.X ^ (2 ^ (a.1 n))⟩ : CompPoly (ZMod 2)) ∈
        Submonoid.center (CompPoly (ZMod 2)) :=
      (center_compPoly_zmod2 _).mpr ⟨a.1 n, rfl⟩
    rw [ha]
    exact Submonoid.mem_center_iff.mp hc _
  have hsurj : ∀ p : Submonoid.center (CompPoly (Idx.{u} → F2.{u})),
      ∃ a : BddSeq, (⟨bddPoly.{u} a⟩ : CompPoly (Idx.{u} → F2.{u})) = p.1 := fun ⟨p, hp⟩ => by
    have hn : ∀ n : ℕ, ∃ d : ℕ,
        (compPolyMap (evalF2.{u} n) p).val = Polynomial.X ^ (2 ^ d) := fun n => by
      apply (center_compPoly_zmod2 _).mp
      rw [Submonoid.mem_center_iff]
      intro q
      obtain ⟨r, rfl⟩ := evalF2_surj.{u} n q
      rw [← map_mul, ← map_mul, Submonoid.mem_center_iff.mp hp r]
    choose f hf using hn
    have hbdd : ∀ n : ℕ, f n ≤ p.val.natDegree := fun n => by
      have hdeg : 2 ^ (f n) ≤ p.val.natDegree := by
        have h1 : ((compPolyMap (evalF2.{u} n) p).val).natDegree ≤ p.val.natDegree :=
          Polynomial.natDegree_map_le
        rwa [hf n, Polynomial.natDegree_X_pow] at h1
      exact (Nat.lt_two_pow_self (n := f n)).le.trans hdeg
    let a₀ : BddSeq := ⟨f, ⟨p.val.natDegree, hbdd⟩⟩
    refine ⟨a₀, compPoly_pi_ext fun n => ?_⟩
    apply congrArg CompPoly.mk
    exact (map_bddPoly.{u} a₀ n).trans (hf n).symm
  have hinj : ∀ a b : BddSeq,
      (⟨bddPoly.{u} a⟩ : CompPoly (Idx.{u} → F2.{u})) = ⟨bddPoly.{u} b⟩ → a = b := by
    intro a b hab
    apply Subtype.ext; funext n
    have hn := congrArg (fun r : CompPoly (Idx.{u} → F2.{u}) =>
      (compPolyMap (evalF2.{u} n) r).val.natDegree) hab
    change (Polynomial.map (evalF2.{u} n) (bddPoly.{u} a)).natDegree =
      (Polynomial.map (evalF2.{u} n) (bddPoly.{u} b)).natDegree at hn
    rw [map_bddPoly, map_bddPoly, Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hn
    exact Nat.pow_right_injective (by omega) hn
  let hom : Multiplicative BddSeq →* Submonoid.center (CompPoly (Idx.{u} → F2.{u})) :=
    { toFun := fun a => ⟨⟨bddPoly.{u} (Multiplicative.toAdd a)⟩, hmem (Multiplicative.toAdd a)⟩
      map_one' := by
        apply Subtype.ext; apply compPoly_pi_ext; intro n
        apply congrArg CompPoly.mk
        have hL : Polynomial.map (evalF2.{u} n) (bddPoly.{u} 0) = Polynomial.X := by
          rw [map_bddPoly]
          change (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (0 : ℕ)) = Polynomial.X
          simp
        exact hL.trans (Polynomial.map_X (evalF2.{u} n)).symm
      map_mul' := fun a b => by
        let a' : BddSeq := Multiplicative.toAdd a
        let b' : BddSeq := Multiplicative.toAdd b
        apply Subtype.ext; apply compPoly_pi_ext; intro n
        have hL : (compPolyMap (evalF2.{u} n) ⟨bddPoly.{u} (a' + b')⟩).val =
            Polynomial.X ^ (2 ^ (a'.1 n + b'.1 n)) := map_bddPoly.{u} (a' + b') n
        have hR : (compPolyMap (evalF2.{u} n) (⟨bddPoly.{u} a'⟩ * ⟨bddPoly.{u} b'⟩)).val =
            Polynomial.X ^ (2 ^ (a'.1 n + b'.1 n)) := by
          rw [map_mul]
          change (Polynomial.map (evalF2.{u} n) (bddPoly.{u} b')).comp
              (Polynomial.map (evalF2.{u} n) (bddPoly.{u} a')) = _
          rw [map_bddPoly, map_bddPoly, Polynomial.X_pow_comp, ← pow_mul, ← pow_add, add_comm]
        exact congrArg CompPoly.mk (hL.trans hR.symm) }
  exact MulEquiv.ofBijective hom
    ⟨fun a b h => hinj _ _ (congrArg Subtype.val h),
     fun p => let ⟨a, ha⟩ := hsurj p; ⟨Multiplicative.ofAdd a, Subtype.ext ha⟩⟩

private noncomputable def centerProdPolyEquiv :
    Multiplicative (ℕ → ℕ) ≃* Submonoid.center (Idx.{u} → CompPoly (ZMod 2)) := by
  have hmem : ∀ f : ℕ → ℕ,
      (fun i : Idx.{u} => (⟨Polynomial.X ^ (2 ^ (f i.down))⟩ : CompPoly (ZMod 2))) ∈
        Submonoid.center (Idx.{u} → CompPoly (ZMod 2)) := fun f => by
    rw [Submonoid.mem_center_iff]
    intro q; funext i
    exact Submonoid.mem_center_iff.mp ((center_compPoly_zmod2 _).mpr ⟨f i.down, rfl⟩) (q i)
  let hom : Multiplicative (ℕ → ℕ) →* Submonoid.center (Idx.{u} → CompPoly (ZMod 2)) :=
    { toFun := fun f =>
        ⟨fun i => ⟨Polynomial.X ^ (2 ^ (Multiplicative.toAdd f i.down))⟩,
         hmem (Multiplicative.toAdd f)⟩
      map_one' := by apply Subtype.ext; funext i; exact congrArg CompPoly.mk (by simp)
      map_mul' := fun f g => by
        apply Subtype.ext; funext i; apply congrArg CompPoly.mk
        change Polynomial.X ^ (2 ^ (Multiplicative.toAdd f i.down +
            Multiplicative.toAdd g i.down)) =
          (Polynomial.X ^ (2 ^ (Multiplicative.toAdd g i.down))).comp
            (Polynomial.X ^ (2 ^ (Multiplicative.toAdd f i.down)))
        rw [Polynomial.X_pow_comp, ← pow_mul, ← pow_add, add_comm] }
  exact MulEquiv.ofBijective hom
    ⟨fun f g h => by
       funext n
       have hn :
           ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (Multiplicative.toAdd f n))).natDegree =
           ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (Multiplicative.toAdd g n))).natDegree :=
         congrArg (fun x : Submonoid.center (Idx.{u} → CompPoly (ZMod 2)) =>
           (x.1 ⟨n⟩).val.natDegree) h
       rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hn
       exact Nat.pow_right_injective (by omega) hn,
     fun ⟨p, hp⟩ => by
       have hn : ∀ n : ℕ, ∃ d : ℕ, (p ⟨n⟩).val = Polynomial.X ^ (2 ^ d) := fun n => by
         apply (center_compPoly_zmod2 _).mp
         rw [Submonoid.mem_center_iff]
         intro q
         exact congrFun (Submonoid.mem_center_iff.mp hp (fun _ => q)) ⟨n⟩
       choose f hf using hn
       refine ⟨Multiplicative.ofAdd f, Subtype.ext (funext fun ⟨n⟩ => ?_)⟩
       change (⟨Polynomial.X ^ (2 ^ f n)⟩ : CompPoly (ZMod 2)) = p ⟨n⟩
       exact (congrArg CompPoly.mk (hf n)).symm⟩

private def isAddAtom {M : Type*} [AddCommMonoid M] (x : M) : Prop :=
  x ≠ 0 ∧ ∀ u v : M, u + v = x → u = 0 ∨ v = 0

private def seqSingle (n : ℕ) : ℕ → ℕ := fun k => if k = n then 1 else 0

private lemma isAddAtom_seq_single (n : ℕ) : isAddAtom (seqSingle n) := by
  refine ⟨fun h => Nat.one_ne_zero (by simpa [seqSingle] using congrFun h n), fun u v huv => ?_⟩
  have hn : u n + v n = 1 := by simpa [seqSingle] using congrFun huv n
  have hother : ∀ k, k ≠ n → u k = 0 ∧ v k = 0 := fun k hk => by
    have hk' : u k + v k = 0 := by simpa [seqSingle, hk] using congrFun huv k
    exact ⟨by omega, by omega⟩
  rcases (show (u n = 0 ∧ v n = 1) ∨ (u n = 1 ∧ v n = 0) by omega) with ⟨hu, _⟩ | ⟨_, hv⟩
  · left; funext k; by_cases hk : k = n; · subst hk; exact hu
    · exact (hother k hk).1
  · right; funext k; by_cases hk : k = n; · subst hk; exact hv
    · exact (hother k hk).2

private lemma isAddAtom_bddSeq_iff (a : BddSeq) :
    isAddAtom a ↔ ∃ n : ℕ, a.1 = seqSingle n := by
  constructor
  · rintro ⟨hne, hatom⟩
    have hex : ∃ n, a.1 n ≠ 0 := by
      by_contra hall
      exact hne (Subtype.ext (funext fun n => Classical.not_not.mp fun hn => hall ⟨n, hn⟩))
    obtain ⟨n, hn⟩ := hex
    let u : BddSeq := ⟨seqSingle n, ⟨1, fun k => by simp only [seqSingle]; split_ifs <;> omega⟩⟩
    let v : BddSeq := ⟨fun k => a.1 k - seqSingle n k,
      let ⟨B, hB⟩ := a.2; ⟨B, fun k => (Nat.sub_le _ _).trans (hB k)⟩⟩
    have huv : u + v = a := Subtype.ext (funext fun k => by
      change seqSingle n k + (a.1 k - seqSingle n k) = a.1 k
      simp only [seqSingle]; split_ifs with hk
      · subst hk; omega
      · omega)
    rcases hatom u v huv with hu | hv
    · exfalso
      exact Nat.one_ne_zero (by simpa [u, seqSingle] using congrFun (congrArg Subtype.val hu) n)
    · exact ⟨n, by rw [← huv, hv, add_zero]⟩
  · rintro ⟨n, hn⟩
    refine ⟨fun h => (isAddAtom_seq_single n).1 (hn.symm.trans (congrArg Subtype.val h)),
      fun u v huv => ?_⟩
    have h := congrArg Subtype.val huv
    rw [hn] at h
    exact ((isAddAtom_seq_single n).2 u.1 v.1 h).imp Subtype.ext Subtype.ext

private lemma no_bddSeq_addEquiv (e : BddSeq ≃+ (ℕ → ℕ)) : False := by
  have hatom : ∀ n : ℕ, ∃ m : ℕ, (e.symm (seqSingle n)).1 = seqSingle m := fun n => by
    apply (isAddAtom_bddSeq_iff _).mp
    obtain ⟨hne, hsplit⟩ := isAddAtom_seq_single n
    refine ⟨fun h => hne (e.symm.injective (h.trans (map_zero e.symm).symm)), fun u v huv => ?_⟩
    have h : e u + e v = seqSingle n := by
      rw [← map_add, huv, AddEquiv.apply_symm_apply]
    exact (hsplit (e u) (e v) h).imp
      (fun hu => e.injective (hu.trans (map_zero e).symm))
      (fun hv => e.injective (hv.trans (map_zero e).symm))
  choose σ hσ using hatom
  let w : ℕ → ℕ := fun k => k
  obtain ⟨B, hB⟩ := (e.symm w).2
  let n : ℕ := B + 1
  let rest : ℕ → ℕ := fun k => if k = n then 0 else k
  have hw : w = n • seqSingle n + rest := by
    funext k
    simp only [w, rest, seqSingle, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hk <;> omega
  have hval := congrFun (congrArg Subtype.val (congrArg e.symm hw)) (σ n)
  simp only [map_add, map_nsmul] at hval
  change (e.symm w).1 (σ n) = n * (e.symm (seqSingle n)).1 (σ n) + (e.symm rest).1 (σ n) at hval
  rw [hσ n] at hval
  have h1 : seqSingle (σ n) (σ n) = 1 := if_pos rfl
  rw [h1, mul_one] at hval
  have hle : (e.symm w).1 (σ n) ≤ B := hB (σ n)
  omega

private def lawvereIsoEndOne {T S : LawvereTheory.{u}} (iso : T ≅ S) :
    EndOne T ≃* EndOne S where
  toFun f := ⟨iso.hom.map f.val⟩
  invFun g := ⟨iso.inv.map g.val⟩
  left_inv f := congrArg EndOne.mk (congrArg (fun H => H.map f.val) iso.hom_inv_id)
  right_inv g := congrArg EndOne.mk (congrArg (fun H => H.map g.val) iso.inv_hom_id)
  map_mul' f g := congrArg EndOne.mk (iso.hom.map_comp f.val g.val)

private lemma not_isRightAdjoint_of_maps_linear (P : CommLawvereTheory.{u} ⥤ LawvereTheory.{u})
    (hP : ∀ (R : Type u) [CommRing R], Nonempty (P.obj (commLinearTheory R) ≅ polyTheory R)) :
    ¬ P.IsRightAdjoint := by
  intro hR
  let _ : P.IsRightAdjoint := hR
  let fam : Idx.{u} → Type u := fun _ => F2.{u}
  let c := Fan.mk (commLinearTheory (∀ i : Idx.{u}, fam i))
    (fun i : Idx.{u} => rigLinearFunctor.map (X := ⟨∀ j, fam j⟩) (Y := ⟨fam i⟩)
      (Pi.evalRingHom fam i))
  have hc : IsLimit c := commLinearPiIsLimit fam
  have hPc : IsLimit (P.mapCone c) := isLimitOfPreserves P hc
  obtain ⟨isoPi⟩ := hP (Idx.{u} → F2.{u})
  obtain ⟨isoF2⟩ := hP F2.{u}
  let d := Fan.mk (piLawvereTheory (fun _ : Idx.{u} => polyTheory F2.{u}))
    (piLawvereProj (fun _ : Idx.{u} => polyTheory F2.{u}))
  have hd : IsLimit d := piLawvereIsLimit _
  let d' : Fan (fun _ : Idx.{u} => P.obj (commLinearTheory F2.{u})) :=
    Fan.mk d.pt (fun i : Idx.{u} => d.proj i ≫ isoF2.inv)
  have hd' : IsLimit d' := Fan.IsLimit.mk d'
    (fun s => hd.lift (Fan.mk s.pt (fun i => s.proj i ≫ isoF2.hom)))
    (fun s i => by
      have hf : hd.lift (Fan.mk s.pt (fun j => s.proj j ≫ isoF2.hom)) ≫ d.proj i =
          s.proj i ≫ isoF2.hom :=
        hd.fac (Fan.mk s.pt (fun j => s.proj j ≫ isoF2.hom)) ⟨i⟩
      change hd.lift (Fan.mk s.pt (fun j => s.proj j ≫ isoF2.hom)) ≫ d.proj i ≫ isoF2.inv =
        s.proj i
      rw [← Category.assoc, hf, Category.assoc, isoF2.hom_inv_id, Category.comp_id])
    (fun s m hm => hd.uniq (Fan.mk s.pt (fun i => s.proj i ≫ isoF2.hom)) m fun ⟨i⟩ => by
      have hi : (m ≫ d.proj i ≫ isoF2.inv) ≫ isoF2.hom = s.proj i ≫ isoF2.hom :=
        congrArg (· ≫ isoF2.hom) (hm i)
      rw [Category.assoc, Category.assoc, isoF2.inv_hom_id, Category.comp_id] at hi
      exact hi)
  let liftCone (s : Fan (fun _ : Idx.{u} => P.obj (commLinearTheory F2.{u}))) :
      Cone (Discrete.functor (fun i : Idx.{u} =>
        rigLinearFunctor.obj (CommRig.mk (fam i))) ⋙ P) :=
    { pt := s.pt
      π :=
        { app := fun ⟨i⟩ => s.proj i
          naturality := fun ⟨i⟩ ⟨j⟩ f => by
            rcases Discrete.eq_of_hom f with rfl
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            subst hf; simp
            exact (Category.id_comp _).trans (Category.comp_id _).symm } }
  have hPc' : IsLimit (Fan.mk (P.obj c.pt) (fun i : Idx.{u} => P.map (c.proj i))) :=
    Fan.IsLimit.mk _
      (fun s => hPc.lift (liftCone s))
      (fun s i => hPc.fac (liftCone s) ⟨i⟩)
      (fun s m hm => hPc.uniq (liftCone s) m fun ⟨i⟩ => hm i)
  let isoP : P.obj c.pt ≅ d.pt := hPc'.conePointUniqueUpToIso hd'
  let isoLaw : polyTheory (Idx.{u} → F2.{u}) ≅
      piLawvereTheory (fun _ : Idx.{u} => polyTheory F2.{u}) :=
    isoPi.symm.trans isoP
  let e1 : CompPoly (Idx.{u} → F2.{u}) ≃* EndOne (polyTheory (Idx.{u} → F2.{u})) :=
    (endOneEquivCompPoly (Idx.{u} → F2.{u})).symm
  let e2 : EndOne (piLawvereTheory (fun _ : Idx.{u} => polyTheory F2.{u})) ≃*
      (Idx.{u} → CompPoly (ZMod 2)) :=
    { toFun := fun f i =>
        compPolyMap f2RingEquiv.toRingHom ((endOneEquivCompPoly F2.{u}) ⟨f.val i⟩)
      invFun := fun g => ⟨fun i =>
        ((endOneEquivCompPoly F2.{u}).symm
          (compPolyMap f2RingEquiv.symm.toRingHom (g i))).val⟩
      left_inv := fun f => congrArg EndOne.mk (funext fun i => by
        let q : CompPoly F2.{u} := (endOneEquivCompPoly F2.{u}) ⟨f.val i⟩
        suffices h : compPolyMap f2RingEquiv.symm.toRingHom
            (compPolyMap f2RingEquiv.toRingHom q) = q by
          change ((endOneEquivCompPoly F2.{u}).symm
            (compPolyMap f2RingEquiv.symm.toRingHom
              (compPolyMap f2RingEquiv.toRingHom q))).val = f.val i
          rw [h, MulEquiv.symm_apply_apply]
        apply congrArg CompPoly.mk
        change Polynomial.map _ (Polynomial.map _ q.val) = q.val
        rw [Polynomial.map_map]
        have hid : f2RingEquiv.symm.toRingHom.comp f2RingEquiv.toRingHom = RingHom.id F2.{u} :=
          by ext; rfl
        rw [hid, Polynomial.map_id])
      right_inv := fun g => funext fun i => by
        change compPolyMap f2RingEquiv.toRingHom
            ((endOneEquivCompPoly F2.{u})
              ((endOneEquivCompPoly F2.{u}).symm
                (compPolyMap f2RingEquiv.symm.toRingHom (g i)))) = g i
        rw [MulEquiv.apply_symm_apply]
        apply congrArg CompPoly.mk
        change Polynomial.map _ (Polynomial.map _ _) = _
        rw [Polynomial.map_map]
        have hid : f2RingEquiv.toRingHom.comp f2RingEquiv.symm.toRingHom = RingHom.id (ZMod 2) :=
          by ext; rfl
        rw [hid, Polynomial.map_id]
      map_mul' := fun f g => funext fun i => by
        change compPolyMap f2RingEquiv.toRingHom
            ((endOneEquivCompPoly F2.{u}) (⟨f.val i⟩ * ⟨g.val i⟩)) = _
        simp only [map_mul]; rfl }
  let bigMul : CompPoly (Idx.{u} → F2.{u}) ≃* (Idx.{u} → CompPoly (ZMod 2)) :=
    e1.trans ((lawvereIsoEndOne isoLaw).trans e2)
  let centerMul : Submonoid.center (CompPoly (Idx.{u} → F2.{u})) ≃*
      Submonoid.center (Idx.{u} → CompPoly (ZMod 2)) :=
    { toFun := fun ⟨x, hx⟩ => ⟨bigMul x, Submonoid.mem_center_iff.mpr fun y => by
        obtain ⟨x', rfl⟩ := bigMul.surjective y
        rw [← map_mul, ← map_mul, Submonoid.mem_center_iff.mp hx x']⟩
      invFun := fun ⟨y, hy⟩ => ⟨bigMul.symm y, Submonoid.mem_center_iff.mpr fun x => by
        obtain ⟨y', rfl⟩ := bigMul.symm.surjective x
        rw [← map_mul, ← map_mul, Submonoid.mem_center_iff.mp hy y']⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (bigMul.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (bigMul.apply_symm_apply y)
      map_mul' := fun ⟨x₁, _⟩ ⟨x₂, _⟩ => Subtype.ext (map_mul bigMul x₁ x₂) }
  let seqMul : Multiplicative BddSeq ≃* Multiplicative (ℕ → ℕ) :=
    centerPiPolyEquiv.{u}.trans (centerMul.trans centerProdPolyEquiv.{u}.symm)
  let seqAdd : BddSeq ≃+ (ℕ → ℕ) :=
    { toFun := fun a => Multiplicative.toAdd (seqMul (Multiplicative.ofAdd a))
      invFun := fun f => Multiplicative.toAdd (seqMul.symm (Multiplicative.ofAdd f))
      left_inv := fun a => seqMul.symm_apply_apply (Multiplicative.ofAdd a)
      right_inv := fun f => seqMul.apply_symm_apply (Multiplicative.ofAdd f)
      map_add' := fun a b => map_mul seqMul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) }
  exact no_bddSeq_addEquiv seqAdd

end

theorem OMA.solution : type_of% @OMA.S_mo_212081.main :=
  ⟨⟨genPolyFunctor, ⟨rigPolyNatIso⟩, ⟨ringPolyNatIso⟩⟩,
   fun P hP => ⟨not_isLeftAdjoint_of_maps_linear P hP,
                not_isRightAdjoint_of_maps_linear P hP⟩⟩
