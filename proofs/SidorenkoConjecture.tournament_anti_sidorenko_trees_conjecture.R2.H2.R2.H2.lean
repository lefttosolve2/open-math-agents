import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R2
-- Credit: @billylubanski

/-! Split a tree at the first edge on which a vertex-fixing symmetry moves a child.
The two branches are disjoint because the edge to the first child is a bridge. -/
open scoped Classical
open SimpleGraph

namespace TwinBranch
variable {V : Type} {T : SimpleGraph V} {a b x : V}

lemma boundary (ht : T.IsTree) (e : T ≃g T) (u v : V) (hu : e u = u) (hv : e v ≠ v) :
    ∃ a b, e a = a ∧ e b ≠ b ∧ T.Adj a b := by
  by_contra h
  apply hv
  clear hv
  have p := (reachable_iff_reflTransGen _ _).mp (ht.connected u v)
  induction p with
  | refl => exact hu
  | tail _ hxy ih => exact by_contra fun hn => h ⟨_, _, ih, hn, hxy⟩

def limb (T : SimpleGraph V) (a b : V) : Set V :=
  {v | Relation.ReflTransGen (fun i j => T.Adj i j ∧ i ≠ a ∧ j ≠ a) b v}

lemma avoids (h : T.Adj a b) (hx : x ∈ limb T a b) : x ≠ a := by
  unfold limb at hx
  cases hx with
  | refl => exact h.ne.symm
  | tail _ hxy => exact hxy.2.2

lemma grow (h : T.Adj a b) (hx : x ∈ limb T a b) {y} (hxy : T.Adj x y) (hy : y ≠ a) :
    y ∈ limb T a b :=
  Relation.ReflTransGen.tail hx ⟨hxy, avoids h hx, hy⟩

lemma transport (e : T ≃g T) (ha : e a = a) (hx : x ∈ limb T a b) :
    e x ∈ limb T a (e b) := by
  change Relation.ReflTransGen _ _ _ at hx
  have ne (i : V) (hi : i ≠ a) : e i ≠ a := fun he => hi (e.injective (he.trans ha.symm))
  induction hx with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hij ih =>
    exact Relation.ReflTransGen.tail ih ⟨e.map_rel_iff.mpr hij.1, ne _ hij.2.1, ne _ hij.2.2⟩

lemma separate (ht : T.IsTree) (h : T.Adj a b) {c} (hc : T.Adj a c) (hne : c ≠ b)
    (hx : x ∈ limb T a b) (hy : x ∈ limb T a c) : False := by
  let F := T.deleteEdges {s(a,b)}
  have path {d z : V} (hz : z ∈ limb T a d) : F.Reachable d z := by
    change Relation.ReflTransGen _ _ _ at hz
    induction hz with
    | refl => exact Reachable.refl _
    | @tail i j _ hij ih =>
      have edge : F.Adj i j := by
        rw [deleteEdges_adj]
        exact ⟨hij.1, by simp [hij.2.1, hij.2.2]⟩
      exact ih.trans edge.reachable
  have edge : F.Adj a c := by
    rw [deleteEdges_adj]
    exact ⟨hc, by simp [hne, hc.ne.symm]⟩
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic h))
    ((edge.reachable.trans (path hy)).trans (path hx).symm)

lemma limbTree (ht : T.IsTree) : (T.induce (limb T a b)).IsTree := by
  let r : ↥(limb T a b) := ⟨b, Relation.ReflTransGen.refl⟩
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨r, ?_⟩, ht.isAcyclic.induce _⟩
  rintro ⟨v,hv⟩
  change Relation.ReflTransGen _ _ _ at hv
  induction hv with
  | refl => exact Reachable.refl _
  | @tail i j hi hij ih =>
    exact ih.trans (Adj.reachable (G := T.induce (limb T a b)) hij.1)

lemma coreTree (ht : T.IsTree) (S : Set V) (ha : a ∈ S)
    (step : ∀ i j, T.Adj i j → j ∈ S → j ≠ a → i ∈ S) : (T.induce S).IsTree := by
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨⟨a,ha⟩, ?_⟩, ht.isAcyclic.induce _⟩
  rintro ⟨v,hv⟩
  have p := (reachable_iff_reflTransGen _ _).mp (ht.connected a v)
  induction p with
  | refl => exact Reachable.refl _
  | @tail i j _ hij ih =>
    by_cases eq : j = a
    · subst j
      exact Reachable.refl _
    · exact (ih (step i j hij hv eq)).trans (Adj.reachable (G := T.induce S) hij)

-- Direct every cross edge from the first copy toward the core or second copy,
-- and every edge between the core and second copy toward the second copy.
def arcs {A B : Type} (P : Digraph A) (Q : Digraph B) :
    (A ⊕ B ⊕ B) → (A ⊕ B ⊕ B) → Prop
  | .inl x, .inl y => P.Adj x y
  | .inr (.inl x), .inr (.inl y) => Q.Adj x y
  | .inr (.inr x), .inr (.inr y) => Q.Adj x y
  | .inl _, .inr (.inl _) => False
  | .inl _, .inr (.inr _) => True
  | .inr (.inl _), _ => True
  | .inr (.inr _), _ => False

lemma orient {A B : Type} (E : (A ⊕ B ⊕ B) ≃ V) (U : SimpleGraph A) (J : SimpleGraph B)
    (core : ∀ x y, T.Adj (E (.inl x)) (E (.inl y)) ↔ U.Adj x y)
    (left : ∀ x y, T.Adj (E (.inr (.inl x))) (E (.inr (.inl y))) ↔ J.Adj x y)
    (right : ∀ x y, T.Adj (E (.inr (.inr x))) (E (.inr (.inr y))) ↔ J.Adj x y)
    (a : A) (b : B) (ab : T.Adj (E (.inl a)) (E (.inr (.inl b))))
    (ac : T.Adj (E (.inl a)) (E (.inr (.inr b))))
    (P : Digraph A) (Q : Digraph B) (hp : P.IsOrientation U) (hq : Q.IsOrientation J) :
    ∃ D : Digraph V, D.IsOrientation T ∧
      (∀ x y, P.Adj x y → D.Adj (E (.inl x)) (E (.inl y))) ∧
      (∀ x y, Q.Adj x y → D.Adj (E (.inr (.inl x))) (E (.inr (.inl y)))) ∧
      (∀ x y, Q.Adj x y → D.Adj (E (.inr (.inr x))) (E (.inr (.inr y)))) ∧
      D.Adj (E (.inr (.inl b))) (E (.inl a)) ∧ D.Adj (E (.inl a)) (E (.inr (.inr b))) := by
  let D : Digraph V := ⟨fun x y => T.Adj x y ∧ arcs P Q (E.symm x) (E.symm y)⟩
  have spec (x y) : D.Adj (E x) (E y) ↔ T.Adj (E x) (E y) ∧ arcs P Q x y := by
    simp [D]
  refine ⟨D, ⟨fun _ _ h => h.1, ?_⟩, fun x y h => (spec _ _).mpr ⟨(core x y).mpr (hp.1 x y h), h⟩,
    fun x y h => (spec _ _).mpr ⟨(left x y).mpr (hq.1 x y h), h⟩,
    fun x y h => (spec _ _).mpr ⟨(right x y).mpr (hq.1 x y h), h⟩,
    (spec _ _).mpr ⟨ab.symm, trivial⟩, (spec _ _).mpr ⟨ac, trivial⟩⟩
  intro i j
  obtain ⟨x,rfl⟩ := E.surjective i
  obtain ⟨y,rfl⟩ := E.surjective j
  intro h
  rw [spec, spec, and_iff_right h, and_iff_right h.symm]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp only [arcs, not_true_eq_false,
    not_false_eq_true, iff_self] <;> try trivial
  · exact hp.2 x y ((core x y).mp h)
  · exact hq.2 x y ((left x y).mp h)
  · exact hq.2 x y ((right x y).mp h)

end TwinBranch
open TwinBranch

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R2.H2 := by
  intro V _ _ T _ ht symm
  obtain ⟨e,u,v,hu,hv⟩ := symm
  obtain ⟨a,b,ha,hb,hab⟩ := boundary ht e u v hu hv
  have hac : T.Adj a (e b) := by simpa only [ha] using e.map_rel_iff.mpr hab
  let L := limb T a b
  let R := limb T a (e b)
  let S := {x | x ∉ L ∧ x ∉ R}
  have root : a ∈ S := ⟨fun h => avoids hab h rfl, fun h => avoids hac h rfl⟩
  have mapped (x : ↥L) : e x.val ∈ R := transport e ha x.property
  have inv (x : V) (h : x ∈ R) : e.symm x ∈ L := by
    have h' : e.symm a = a := by rw [← ha, e.symm_apply_apply, ha]
    simpa only [L, e.symm_apply_apply] using transport e.symm h' h
  have dis {x} (h : x ∈ L) (k : x ∈ R) : False := separate ht hab hac hb h k
  have ts : (T.induce S).IsTree := by
    apply coreTree ht S root
    intro i j hij hj ne
    exact ⟨fun h => hj.1 (grow hab h hij ne), fun h => hj.2 (grow hac h hij ne)⟩
  let f : (↥S ⊕ ↥L ⊕ ↥L) → V := Sum.elim Subtype.val (Sum.elim Subtype.val (fun z => e z.val))
  have inj : Function.Injective f := by
    rintro (x|x|x) (y|y|y) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (x.property.1 (h.symm ▸ y.property)).elim
    · exact (x.property.2 (h.symm ▸ mapped y)).elim
    · exact (y.property.1 (h ▸ x.property)).elim
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) (Subtype.ext h)
    · exact (dis x.property (h.symm ▸ mapped y)).elim
    · exact (y.property.2 (h ▸ mapped x)).elim
    · exact (dis y.property (h ▸ mapped x)).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext (e.injective h))
  have sur : Function.Surjective f := by
    intro x
    by_cases l : x ∈ L
    · exact ⟨.inr (.inl ⟨x,l⟩), rfl⟩
    by_cases r : x ∈ R
    · exact ⟨.inr (.inr ⟨e.symm x,inv x r⟩), e.apply_symm_apply x⟩
    exact ⟨.inl ⟨x,l,r⟩, rfl⟩
  let E := Equiv.ofBijective f ⟨inj,sur⟩
  let s : ↥S := ⟨a,root⟩
  let t : ↥L := ⟨b,Relation.ReflTransGen.refl⟩
  refine ⟨↥S, ↥L, inferInstance, inferInstance, inferInstance, inferInstance,
    T.induce S, T.induce L, inferInstance, inferInstance, ts, limbTree ht, ?_,
    Subtype.val, Subtype.val, fun z => e z.val, s, t, ?_, ?_⟩
  · rw [← Fintype.card_congr E, Fintype.card_sum, Fintype.card_sum, two_mul]
  · intro x
    obtain ⟨y|y|y,h⟩ := sur x
    · exact .inl ⟨y,h⟩
    · exact .inr (.inl ⟨y,h⟩)
    · exact .inr (.inr ⟨y,h⟩)
  · exact orient (T := T) E (T.induce S) (T.induce L) (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) (fun _ _ => e.map_rel_iff) s t hab hac

