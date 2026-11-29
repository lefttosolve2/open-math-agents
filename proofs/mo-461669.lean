import OMAStatements.S_mo_461669

/-!
# Regularizing a graph while preserving its adjacency spectrum

We embed a finite graph `G` of maximum degree at most `d` (`d ≥ 2`) as an
induced subgraph of a `d`-regular graph `H` on `W` with an injective linear
intertwiner `T : (V → ℝ) →ₗ[ℝ] (W → ℝ)`.

We take two disjoint copies of `G` (`G⁺` and `G⁻`), and for each vertex `v`
attach `d - G.degree v` copies of a `2d`-vertex gadget obtained from `K_{d,d}`
by deleting two edges incident to a root vertex and adding the edge between
their other endpoints. Each gadget root connects to both copies of `v`. The
intertwiner maps `f` to `+f` on `G⁺`, `-f` on `G⁻`, and `0` on all gadget
vertices.
-/

namespace OMA.S_mo_461669

open Matrix

private def gadAdj (d : ℕ) : Bool × Fin d → Bool × Fin d → Prop
  | (false, i), (true, j) => ¬(i.val = 0 ∧ j.val < 2)
  | (true, i), (false, j) => ¬(j.val = 0 ∧ i.val < 2)
  | (true, i), (true, j) => (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)
  | (false, _), (false, _) => False

private instance instDecidableRelGadAdj (d : ℕ) : DecidableRel (gadAdj d)
  | (false, _), (true, _) => by dsimp [gadAdj]; infer_instance
  | (true, _), (false, _) => by dsimp [gadAdj]; infer_instance
  | (true, _), (true, _) => by dsimp [gadAdj]; infer_instance
  | (false, _), (false, _) => by dsimp [gadAdj]; infer_instance

private lemma gadAdj_symm (d : ℕ) {x y : Bool × Fin d} (h : gadAdj d x y) :
    gadAdj d y x := by
  rcases x with ⟨_ | _, i⟩ <;> rcases y with ⟨_ | _, j⟩ <;> simp [gadAdj] at h ⊢
  · exact h
  · exact h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private lemma gadAdj_loopless (d : ℕ) (x : Bool × Fin d) : ¬gadAdj d x x := by
  rcases x with ⟨_ | _, i⟩
  · simp [gadAdj]
  · simp [gadAdj]; omega

private lemma card_filter_prod_bool {d : ℕ} (p : Bool × Fin d → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun j : Fin d => p (false, j))).card +
      (Finset.univ.filter (fun j : Fin d => p (true, j))).card := by
  have hdisj : Disjoint
      ((Finset.univ.filter (fun j : Fin d => p (false, j))).image (Prod.mk false))
      ((Finset.univ.filter (fun j : Fin d => p (true, j))).image (Prod.mk true)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨_, _, h⟩
    cases h
  have hunion : Finset.univ.filter p =
      ((Finset.univ.filter (fun j : Fin d => p (false, j))).image (Prod.mk false)) ∪
      ((Finset.univ.filter (fun j : Fin d => p (true, j))).image (Prod.mk true)) := by
    ext ⟨b, j⟩
    cases b <;> simp
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by injection h),
    Finset.card_image_of_injective _ (fun _ _ h => by injection h)]

private lemma card_filter_fin_lt_two {d : ℕ} (hd : 2 ≤ d) :
    (Finset.univ.filter (fun j : Fin d => j.val < 2)).card = 2 := by
  have h : Finset.univ.filter (fun j : Fin d => j.val < 2) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [h, Finset.card_pair]
  simp [Fin.ext_iff]

private lemma card_filter_fin_eq {d : ℕ} (k : ℕ) (hk : k < d) :
    (Finset.univ.filter (fun j : Fin d => j.val = k)).card = 1 := by
  have h : Finset.univ.filter (fun j : Fin d => j.val = k) = ({⟨k, hk⟩} : Finset (Fin d)) := by
    ext j
    simp [Fin.ext_iff]
  rw [h, Finset.card_singleton]

private lemma gadAdj_degree {d : ℕ} (hd : 2 ≤ d) (x : Bool × Fin d) :
    (Finset.univ.filter (gadAdj d x)).card =
      if x.1 = false ∧ x.2.val = 0 then d - 2 else d := by
  rw [card_filter_prod_bool]
  rcases x with ⟨_ | _, i⟩
  · by_cases hi : i.val = 0
    · simp only [gadAdj, hi, true_and, ↓reduceIte]
      have h0 : (Finset.univ.filter (fun _ : Fin d => False)).card = 0 := by simp
      rw [h0, zero_add]
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun j : Fin d => j.val < 2)
      rw [card_filter_fin_lt_two hd, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    · simp [gadAdj, hi]
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
    by_cases hi0 : i.val = 0
    · have h1 : (Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (false, j))).card =
          d - 1 := by
        have hEq : Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (false, j)) =
            Finset.univ.filter (fun j : Fin d => ¬(j.val = 0)) := by
          ext j; simp [gadAdj, hi0]
        rw [hEq]
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
          (p := fun j : Fin d => j.val = 0)
        rw [card_filter_fin_eq 0 (by omega), Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have h2 : (Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (true, j))).card = 1 := by
        have hEq : Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (true, j)) =
            Finset.univ.filter (fun j : Fin d => j.val = 1) := by
          ext j; simp [gadAdj, hi0]
        rw [hEq, card_filter_fin_eq 1 (by omega)]
      rw [h1, h2]; omega
    · by_cases hi1 : i.val = 1
      · have h1 : (Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (false, j))).card =
            d - 1 := by
          have hEq : Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (false, j)) =
              Finset.univ.filter (fun j : Fin d => ¬(j.val = 0)) := by
            ext j; simp [gadAdj, hi1]
          rw [hEq]
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
            (p := fun j : Fin d => j.val = 0)
          rw [card_filter_fin_eq 0 (by omega), Finset.card_univ, Fintype.card_fin] at hsum
          omega
        have h2 : (Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (true, j))).card = 1 := by
          have hEq : Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (true, j)) =
              Finset.univ.filter (fun j : Fin d => j.val = 0) := by
            ext j; simp [gadAdj, hi1]
          rw [hEq, card_filter_fin_eq 0 (by omega)]
        rw [h1, h2]; omega
      · have hlt : ¬(i.val < 2) := by omega
        have h1 : (Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (false, j))).card = d := by
          simp [gadAdj, hlt]
        have h2 : (Finset.univ.filter (fun j : Fin d => gadAdj d (true, i) (true, j))).card = 0 := by
          simp [gadAdj, hi0, hi1]
        rw [h1, h2, add_zero]

private abbrev GadV {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :=
  (v : V) × Fin (d - G.degree v) × (Bool × Fin d)

private abbrev FullV {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :=
  (V × Bool) ⊕ GadV G d

private def fullAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    FullV G d → FullV G d → Prop
  | Sum.inl (v₁, b₁), Sum.inl (v₂, b₂) => b₁ = b₂ ∧ G.Adj v₁ v₂
  | Sum.inl (v₁, _), Sum.inr ⟨v₂, _, x⟩ => v₁ = v₂ ∧ x.1 = false ∧ x.2.val = 0
  | Sum.inr ⟨v₂, _, x⟩, Sum.inl (v₁, _) => v₁ = v₂ ∧ x.1 = false ∧ x.2.val = 0
  | Sum.inr ⟨v₁, k₁, x⟩, Sum.inr ⟨v₂, k₂, y⟩ => v₁ = v₂ ∧ k₁.val = k₂.val ∧ gadAdj d x y

private instance instDecidableRelFullAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : DecidableRel (fullAdj G d)
  | Sum.inl (_, _), Sum.inl (_, _) => by dsimp [fullAdj]; infer_instance
  | Sum.inl (_, _), Sum.inr ⟨_, _, _⟩ => by dsimp [fullAdj]; infer_instance
  | Sum.inr ⟨_, _, _⟩, Sum.inl (_, _) => by dsimp [fullAdj]; infer_instance
  | Sum.inr ⟨_, _, _⟩, Sum.inr ⟨_, _, _⟩ => by dsimp [fullAdj]; infer_instance

private def fullGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : SimpleGraph (FullV G d) where
  Adj := fullAdj G d
  symm := ⟨by
    intro u w h
    rcases u with ⟨v₁, b₁⟩ | ⟨v₁, k₁, x⟩ <;> rcases w with ⟨v₂, b₂⟩ | ⟨v₂, k₂, y⟩
    · exact ⟨h.1.symm, G.adj_comm _ _ |>.mp h.2⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, gadAdj_symm d h.2.2⟩⟩
  loopless := ⟨by
    intro u h
    rcases u with ⟨v, b⟩ | ⟨v, k, x⟩
    · exact G.loopless.irrefl v h.2
    · exact gadAdj_loopless d x h.2.2⟩

private instance instDecidableRelFullGraphAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    DecidableRel (fullGraph G d).Adj :=
  instDecidableRelFullAdj G d

private lemma degree_eq_card_filter {α : Type} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    G.degree v = (Finset.univ.filter (G.Adj v)).card := by
  rw [SimpleGraph.degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma card_filter_sum {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun a => p (Sum.inl a))).card +
      (Finset.univ.filter (fun b => p (Sum.inr b))).card := by
  have hdisj : Disjoint
      ((Finset.univ.filter (fun a => p (Sum.inl a))).image Sum.inl)
      ((Finset.univ.filter (fun b => p (Sum.inr b))).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨_, _, h⟩
    cases h
  have hunion : Finset.univ.filter p =
      ((Finset.univ.filter (fun a => p (Sum.inl a))).image Sum.inl) ∪
      ((Finset.univ.filter (fun b => p (Sum.inr b))).image Sum.inr) := by
    ext x
    cases x <;> simp
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

private lemma fullGraph_degree_inl {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d) (v : V) (b : Bool) :
    (fullGraph G d).degree (Sum.inl (v, b)) = d := by
  rw [degree_eq_card_filter]
  change (Finset.univ.filter (fullAdj G d (Sum.inl (v, b)))).card = d
  rw [card_filter_sum]
  have h1 : (Finset.univ.filter (fun p : V × Bool =>
      fullAdj G d (Sum.inl (v, b)) (Sum.inl p))).card = G.degree v := by
    have hEq : Finset.univ.filter (fun p : V × Bool =>
        fullAdj G d (Sum.inl (v, b)) (Sum.inl p)) =
        (Finset.univ.filter (G.Adj v)).image (fun w => (w, b)) := by
      ext ⟨w, c⟩
      rw [Finset.mem_filter, Finset.mem_image]
      simp [fullAdj, eq_comm, and_comm]
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => by injection h),
      ← degree_eq_card_filter]
  have h2 : (Finset.univ.filter (fun q : GadV G d =>
      fullAdj G d (Sum.inl (v, b)) (Sum.inr q))).card = d - G.degree v := by
    have hEq : Finset.univ.filter (fun q : GadV G d =>
        fullAdj G d (Sum.inl (v, b)) (Sum.inr q)) =
        Finset.univ.image (fun k : Fin (d - G.degree v) =>
          (⟨v, k, (false, ⟨0, by omega⟩)⟩ : GadV G d)) := by
      ext ⟨w, k, c, i⟩
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, fullAdj]
      constructor
      · rintro ⟨rfl, rfl, hi⟩
        exact ⟨k, by congr 1; congr 1; congr 1; exact Fin.ext hi.symm⟩
      · rintro ⟨k', h⟩
        have hw : v = w := congrArg Sigma.fst h
        subst hw
        have hc : false = c := congrArg (fun q : GadV G d => q.2.2.1) h
        have hi : (0 : ℕ) = i.val := congrArg (fun q : GadV G d => q.2.2.2.val) h
        exact ⟨rfl, hc.symm, hi.symm⟩
    have hinj : Function.Injective (fun k : Fin (d - G.degree v) =>
        (⟨v, k, (false, ⟨0, by omega⟩)⟩ : GadV G d)) := by
      intro k₁ k₂ h
      exact Fin.ext (congrArg (fun q : GadV G d => q.2.1.val) h)
    rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]
  have := hdeg v
  omega

private lemma fullGraph_degree_inr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (q : GadV G d) :
    (fullGraph G d).degree (Sum.inr q) = d := by
  rw [degree_eq_card_filter]
  change (Finset.univ.filter (fullAdj G d (Sum.inr q))).card = d
  rw [card_filter_sum]
  rcases q with ⟨v, k, x⟩
  have h2 : (Finset.univ.filter (fun q' : GadV G d =>
      fullAdj G d (Sum.inr ⟨v, k, x⟩) (Sum.inr q'))).card =
      (Finset.univ.filter (gadAdj d x)).card := by
    have hEq : Finset.univ.filter (fun q' : GadV G d =>
        fullAdj G d (Sum.inr ⟨v, k, x⟩) (Sum.inr q')) =
        (Finset.univ.filter (gadAdj d x)).image (fun y => (⟨v, k, y⟩ : GadV G d)) := by
      ext ⟨v', k', y⟩
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, fullAdj]
      constructor
      · rintro ⟨rfl, hk, hy⟩
        have hk' : k = k' := Fin.ext hk
        subst hk'
        exact ⟨y, by simp [hy], rfl⟩
      · rintro ⟨y', hy', h⟩
        have hv : v = v' := congrArg Sigma.fst h
        subst hv
        have hk : k.val = k'.val := congrArg (fun q' : GadV G d => q'.2.1.val) h
        have hy : y' = y := congrArg (fun q' : GadV G d => q'.2.2) h
        subst hy
        rw [Finset.mem_filter] at hy'
        exact ⟨rfl, hk, hy'.2⟩
    have hinj : Function.Injective (fun y : Bool × Fin d => (⟨v, k, y⟩ : GadV G d)) := by
      intro y₁ y₂ h
      exact congrArg (fun q' : GadV G d => q'.2.2) h
    rw [hEq, Finset.card_image_of_injective _ hinj]
  rw [h2, gadAdj_degree hd]
  rcases x with ⟨_ | _, i⟩
  · by_cases hi : i.val = 0
    · have h1 : (Finset.univ.filter (fun p : V × Bool =>
          fullAdj G d (Sum.inr ⟨v, k, (false, i)⟩) (Sum.inl p))).card = 2 := by
        have hEq : Finset.univ.filter (fun p : V × Bool =>
            fullAdj G d (Sum.inr ⟨v, k, (false, i)⟩) (Sum.inl p)) =
            ({(v, false), (v, true)} : Finset (V × Bool)) := by
          ext ⟨w, b⟩
          cases b <;> simp [fullAdj, hi, eq_comm]
        rw [hEq, Finset.card_pair]
        simp
      rw [h1]
      simp [hi]
      omega
    · have h1 : (Finset.univ.filter (fun p : V × Bool =>
          fullAdj G d (Sum.inr ⟨v, k, (false, i)⟩) (Sum.inl p))).card = 0 := by
        simp [fullAdj, hi]
      rw [h1]
      simp [hi]
  · have h1 : (Finset.univ.filter (fun p : V × Bool =>
        fullAdj G d (Sum.inr ⟨v, k, (true, i)⟩) (Sum.inl p))).card = 0 := by
      simp [fullAdj]
    rw [h1]
    simp

private def intertwiner {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    (V → ℝ) →ₗ[ℝ] (FullV G d → ℝ) where
  toFun f
    | Sum.inl (v, true) => f v
    | Sum.inl (v, false) => -f v
    | Sum.inr _ => 0
  map_add' f g := by
    ext u
    rcases u with ⟨v, _ | _⟩ | q <;> simp [add_comm]
  map_smul' c f := by
    ext u
    rcases u with ⟨v, _ | _⟩ | q <;> simp

private lemma intertwiner_inl_true {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (f : V → ℝ) (v : V) :
    intertwiner G d f (Sum.inl (v, true)) = f v := rfl

private lemma intertwiner_inl_false {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (f : V → ℝ) (v : V) :
    intertwiner G d f (Sum.inl (v, false)) = -f v := rfl

private lemma intertwiner_inr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (f : V → ℝ) (q : GadV G d) :
    intertwiner G d f (Sum.inr q) = 0 := rfl

private lemma intertwiner_mulVec {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (f : V → ℝ) :
    (fullGraph G d).adjMatrix ℝ *ᵥ intertwiner G d f =
      intertwiner G d (G.adjMatrix ℝ *ᵥ f) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Fintype.sum_sum_type]
  have hgad : ∑ q : GadV G d,
      (if (fullGraph G d).Adj u (Sum.inr q) then (1 : ℝ) else 0) *
        intertwiner G d f (Sum.inr q) = 0 := by
    simp [intertwiner_inr]
  rw [hgad, add_zero, Fintype.sum_prod_type]
  rcases u with ⟨v, _ | _⟩ | q
  · rw [intertwiner_inl_false]
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, fullGraph, fullAdj,
      Fintype.sum_bool, intertwiner_inl_true, intertwiner_inl_false, Bool.false_eq_true,
      false_and, ↓reduceIte, zero_mul, true_and, one_mul, zero_add, ite_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  · rw [intertwiner_inl_true]
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, fullGraph, fullAdj,
      Fintype.sum_bool, intertwiner_inl_true, intertwiner_inl_false, Bool.true_eq_false,
      false_and, ↓reduceIte, zero_mul, true_and, one_mul, add_zero, ite_mul]
  · rw [intertwiner_inr]
    simp only [fullGraph, Fintype.sum_bool, intertwiner_inl_true, intertwiner_inl_false]
    refine Finset.sum_eq_zero fun w _ => ?_
    rcases q with ⟨v, k, x⟩
    simp [fullAdj]

end OMA.S_mo_461669

theorem OMA.solution : type_of% @OMA.S_mo_461669.main := by
  intro V _ _ G _ d hd hdeg
  refine ⟨OMA.S_mo_461669.FullV G d, inferInstance, OMA.S_mo_461669.fullGraph G d,
    OMA.S_mo_461669.instDecidableRelFullGraphAdj G d,
    ⟨fun v => Sum.inl (v, true), fun _ _ h => by injection h with h; injection h⟩,
    OMA.S_mo_461669.intertwiner G d, ?_, ?_, ?_, ?_⟩
  · intro v w
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rintro (⟨v, b⟩ | q)
    · exact OMA.S_mo_461669.fullGraph_degree_inl G hd hdeg v b
    · exact OMA.S_mo_461669.fullGraph_degree_inr G hd q
  · intro f g hfg
    ext v
    have := congrFun hfg (Sum.inl (v, true))
    simpa [OMA.S_mo_461669.intertwiner_inl_true] using this
  · exact OMA.S_mo_461669.intertwiner_mulVec G d
