import OMAStatements.S_oeis_a255517
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-!
# Growth of rigid rooted trees with colored non-root vertices (OEIS A255517)

The labeled upper bound comes from parent maps. A fixed-overhead graft realizes
the inner growth limit. Trees with injective colors on each fixed-width level
give a matching large-color lower bound.
-/

open OMA.S_oeis_a255517

namespace A255517Certificate

abbrev RigidPresentation (n k : ℕ) := { t : Presentation n k // Rigid t }

private theorem presentation_ext {n k} {t s : Presentation n k}
    (hg : t.graph = s.graph) (hr : t.root = s.root) (hc : t.color = s.color) : t = s := by
  cases t
  cases s
  congr

instance {n k} : Finite (Presentation n k) := by
  let enc (t : Presentation n k) := (t.graph, t.root, t.color)
  apply Finite.of_injective enc
  intro t s h
  exact presentation_ext (congrArg Prod.fst h)
    (congrArg (fun a => a.2.1) h) (congrArg (fun a => a.2.2) h)

/-- A permutation transports all vertices, including the uniquely uncolored root. -/
def relabel {n k} (p : Equiv.Perm (Fin n)) (t : Presentation n k) : Presentation n k where
  graph := t.graph.comap p.symm
  tree := (SimpleGraph.Iso.comap p.symm t.graph).isTree_iff.mpr t.tree
  root := p t.root
  color v := t.color (p.symm v)
  uncolored v := by rw [t.uncolored]; exact p.symm_apply_eq

theorem rigid_relabel {n k} (p : Equiv.Perm (Fin n)) {t : Presentation n k} (ht : Rigid t) :
    Rigid (relabel p t) := by
  intro q hroot hcolor hadj
  let f := (p.trans q).trans p.symm
  have hr : f t.root = t.root := by
    change p.symm (q (p t.root)) = t.root
    change q (p t.root) = p t.root at hroot
    simp [hroot]
  have hc : ∀ v, t.color (f v) = t.color v := by
    intro v
    have h := hcolor (p v)
    simpa [relabel, f] using h
  have ha : ∀ v w, t.graph.Adj (f v) (f w) ↔ t.graph.Adj v w := by
    intro v w
    have h := hadj (p v) (p w)
    simpa [relabel, f, SimpleGraph.comap_adj] using h
  intro v
  have h := congrArg p (ht f hr hc ha (p.symm v))
  simpa [f] using h

instance {n k} : MulAction (Equiv.Perm (Fin n)) (RigidPresentation n k) where
  smul p t := ⟨relabel p t.val, rigid_relabel p t.property⟩
  one_smul t := by
    apply Subtype.ext
    exact presentation_ext (by ext; rfl) rfl rfl
  mul_smul p q t := by
    apply Subtype.ext
    exact presentation_ext (by ext; rfl) rfl rfl

theorem rigid_stabilizer {n k} (t : RigidPresentation n k) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) t = ⊥ := by
  apply le_antisymm _ bot_le
  intro p hp
  have ht : relabel p t.val = t.val := congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hp)
  have hr := congrArg Presentation.root ht
  have hc := congrArg Presentation.color ht
  have hg := congrArg Presentation.graph ht
  have hcolor (v) : t.val.color (p v) = t.val.color v := by
    have h := congrFun hc (p v)
    simpa [relabel] using h.symm
  have hadj (v w) : t.val.graph.Adj (p v) (p w) ↔ t.val.graph.Adj v w := by
    change t.val.graph.comap p.symm = t.val.graph at hg
    conv_lhs => rw [← hg]
    simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]
  change p = 1
  apply Equiv.ext
  intro v
  exact t.property p hr hcolor hadj v

/-- Isomorphism classes for exactly the colored rooted presentations of #106390. -/
abbrev TreeClass (n k : ℕ) := Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))
  (RigidPresentation n k))

theorem A_eq_card_classes (n k : ℕ) : A n k = Nat.card (TreeClass n k) := by
  have h := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd
    (fun t : RigidPresentation n k => rigid_stabilizer t))
  rw [Nat.card_prod] at h
  have hc : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [hc] at h
  unfold A
  rw [show Nat.card {t : Presentation n k // Rigid t} =
    Nat.card (TreeClass n k) * n.factorial from h, Nat.mul_div_cancel _ (Nat.factorial_pos _)]


end A255517Certificate

open OMA.S_oeis_a255517
namespace A255517Certificate

structure TreeModel (V : Type) (k : ℕ) where
  graph : SimpleGraph V
  tree : graph.IsTree
  root : V
  color : V → Option (Fin k)
  uncolored : ∀ v, color v = none ↔ v = root

structure ModelIso {V W : Type} {k : ℕ} (a : TreeModel V k) (b : TreeModel W k) where
  equiv : V ≃ W
  root_eq : equiv a.root = b.root
  color_eq : ∀ v, b.color (equiv v) = a.color v
  adj_iff : ∀ v w, b.graph.Adj (equiv v) (equiv w) ↔ a.graph.Adj v w

namespace ModelIso
variable {V W U : Type} {k : ℕ} {a : TreeModel V k} {b : TreeModel W k} {c : TreeModel U k}

def symm (f : ModelIso a b) : ModelIso b a where
  equiv := f.equiv.symm
  root_eq := f.equiv.symm_apply_eq.mpr f.root_eq.symm
  color_eq w := by simpa using (f.color_eq (f.equiv.symm w)).symm
  adj_iff v w := by simpa using (f.adj_iff (f.equiv.symm v) (f.equiv.symm w)).symm

def trans (f : ModelIso a b) (g : ModelIso b c) : ModelIso a c where
  equiv := f.equiv.trans g.equiv
  root_eq := by simp [f.root_eq, g.root_eq]
  color_eq v := (g.color_eq _).trans (f.color_eq v)
  adj_iff v w := (g.adj_iff _ _).trans (f.adj_iff v w)

end ModelIso

def ModelRigid {V : Type} {k : ℕ} (a : TreeModel V k) : Prop :=
  ∀ f : ModelIso a a, ∀ v, f.equiv v = v

theorem ModelIso.rigid {V W : Type} {k} {a : TreeModel V k} {b : TreeModel W k}
    (f : ModelIso a b) (ha : ModelRigid a) : ModelRigid b := by
  intro g v
  have h := congrArg f.equiv (ha ((f.trans g).trans f.symm) (f.equiv.symm v))
  simpa [ModelIso.trans, ModelIso.symm] using h

def modelOfPresentation {n k} (a : Presentation n k) : TreeModel (Fin n) k :=
  ⟨a.graph, a.tree, a.root, a.color, a.uncolored⟩

def presentationOfModel {n k} (a : TreeModel (Fin n) k) : Presentation n k :=
  ⟨a.graph, a.tree, a.root, a.color, a.uncolored⟩

theorem rigid_iff_model {n k} (t : Presentation n k) : Rigid t ↔ ModelRigid (modelOfPresentation t) :=
  ⟨fun h f => h f.equiv f.root_eq f.color_eq f.adj_iff,
    fun h p hr hc hg => h ⟨p, hr, hc, hg⟩⟩

def reindex {V W : Type} {k} (e : V ≃ W) (a : TreeModel V k) : TreeModel W k where
  graph := a.graph.comap e.symm
  tree := (SimpleGraph.Iso.comap e.symm a.graph).isTree_iff.mpr a.tree
  root := e a.root
  color v := a.color (e.symm v)
  uncolored v := by rw [a.uncolored]; exact e.symm_apply_eq

def reindexIso {V W : Type} {k} (e : V ≃ W) (a : TreeModel V k) : ModelIso a (reindex e a) where
  equiv := e
  root_eq := rfl
  color_eq _ := by simp [reindex]
  adj_iff _ _ := by simp [reindex, SimpleGraph.comap_adj]

def classOfModel {V : Type} {n k} (e : V ≃ Fin n) (a : TreeModel V k) (ha : ModelRigid a) :
    TreeClass n k :=
  Quotient.mk _ ⟨presentationOfModel (reindex e a), (rigid_iff_model _).2 ((reindexIso e a).rigid ha)⟩

def labeledIso {n k} {x y : RigidPresentation n k} (p : Equiv.Perm (Fin n)) (h : p • x = y) :
    ModelIso (modelOfPresentation x.val) (modelOfPresentation y.val) := by
  have he : relabel p x.val = y.val := congrArg Subtype.val h
  refine ⟨p, congrArg Presentation.root he, ?_, ?_⟩
  · intro v
    change y.val.color (p v) = x.val.color v
    rw [← he]
    simp [relabel]
  · intro v w
    change y.val.graph.Adj (p v) (p w) ↔ x.val.graph.Adj v w
    rw [← he]
    simp [relabel, SimpleGraph.comap_adj]

theorem iso_of_class_eq {V W : Type} {n k} {e : V ≃ Fin n} {e' : W ≃ Fin n}
    {a : TreeModel V k} {b : TreeModel W k} {ha : ModelRigid a} {hb : ModelRigid b}
    (h : classOfModel e a ha = classOfModel e' b hb) : Nonempty (ModelIso a b) := by
  obtain ⟨p, hp⟩ := Quotient.exact h
  exact ⟨((reindexIso e a).trans (labeledIso p hp).symm).trans (reindexIso e' b).symm⟩

theorem class_eq_of_iso {V W : Type} {n k} {e : V ≃ Fin n} {e' : W ≃ Fin n}
    {a : TreeModel V k} {b : TreeModel W k} {ha : ModelRigid a} {hb : ModelRigid b}
    (f : ModelIso a b) : classOfModel e a ha = classOfModel e' b hb := by
  let g := ((reindexIso e' b).symm.trans f.symm).trans (reindexIso e a)
  apply Quotient.sound
  refine ⟨g.equiv, Subtype.ext ?_⟩
  change relabel g.equiv (presentationOfModel (reindex e' b)) = presentationOfModel (reindex e a)
  have hg : (reindex e' b).graph.comap g.equiv.symm = (reindex e a).graph := by
    ext v w
    simpa [SimpleGraph.comap_adj] using (g.adj_iff (g.equiv.symm v) (g.equiv.symm w)).symm
  have hc : (fun x => (reindex e' b).color (g.equiv.symm x)) = (reindex e a).color := by
    funext v
    simpa using (g.color_eq (g.equiv.symm v)).symm
  have aux {u v : Presentation n k} (hg : u.graph = v.graph)
      (hr : u.root = v.root) (hc : u.color = v.color) : u = v := by cases u; cases v; congr
  exact aux hg g.root_eq hc


end A255517Certificate

open SimpleGraph OMA.S_oeis_a255517

namespace A255517Certificate

/-- The unique path from the root to a vertex in the input presentation. -/
private noncomputable def rootPath {n k} (t : Presentation n k) (v : Fin n) :
    t.graph.Walk t.root v := (t.tree.existsUnique_path t.root v).exists.choose

private theorem rootPath_isPath {n k} (t : Presentation n k) (v : Fin n) :
    (rootPath t v).IsPath := (t.tree.existsUnique_path t.root v).exists.choose_spec

/-- The root is its own parent. -/
noncomputable def parent {n k} (t : Presentation n k) (v : Fin n) : Fin n :=
  (rootPath t v).penultimate

private theorem parent_root {n k} (t : Presentation n k) : parent t t.root = t.root := by
  have he := (t.tree.existsUnique_path t.root t.root).unique
    (rootPath_isPath t t.root) (show (SimpleGraph.Walk.nil : t.graph.Walk t.root t.root).IsPath by simp)
  simp [parent, he]

private theorem adj_parent {n k} (t : Presentation n k) {v : Fin n} (hv : v ≠ t.root) :
    t.graph.Adj (parent t v) v := by
  apply SimpleGraph.Walk.adj_penultimate
  exact fun h => hv (SimpleGraph.Walk.exists_nil_iff.mp ⟨_, h⟩).symm

/-- The parent chosen from the unique root path decreases ordinary graph depth
by exactly one. Thus every original presentation itself is a leveled parent tree. -/
theorem depth_parent {n k} (t : Presentation n k) {v : Fin n} (hv : v ≠ t.root) :
    t.graph.dist t.root (parent t v) + 1 = t.graph.dist t.root v := by
  have length_eq {w : Fin n} (q : t.graph.Walk t.root w) (hq : q.IsPath) :
      q.length = t.graph.dist t.root w := by
    obtain ⟨other, ho, hl⟩ := t.tree.connected.exists_path_of_dist t.root w
    rw [(t.tree.existsUnique_path t.root w).unique hq ho]
    exact hl
  have hne : ¬ (rootPath t v).Nil := fun h =>
    hv (SimpleGraph.Walk.exists_nil_iff.mp ⟨_, h⟩).symm
  exact (congrArg (· + 1) (length_eq _ (rootPath_isPath t v).dropLast).symm).trans
    ((SimpleGraph.Walk.length_dropLast_add_one hne).trans
      (length_eq _ (rootPath_isPath t v)))

theorem parent_fixed_iff {n k} (t : Presentation n k) (v : Fin n) :
    parent t v = v ↔ v = t.root := by
  constructor
  · intro h
    by_contra hn
    exact (adj_parent t hn).ne h
  · rintro rfl
    exact parent_root t

/-- Every edge is recovered from the parent of one of its two ends. -/
theorem adj_iff_parent {n k} (t : Presentation n k) (v w : Fin n) :
    t.graph.Adj v w ↔ v ≠ w ∧ (parent t v = w ∨ parent t w = v) := by
  constructor
  · intro h
    refine ⟨h.ne, ?_⟩
    by_cases hw : w ∈ (rootPath t v).support
    · exact Or.inl (t.tree.isAcyclic.eq_penultimate_of_adj_end (rootPath_isPath t v) h hw).symm
    · have hv := t.tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (rootPath_isPath t w) (rootPath_isPath t v) h.symm hw
      exact Or.inr (t.tree.isAcyclic.eq_penultimate_of_adj_end (rootPath_isPath t w) h.symm hv).symm
  · rintro ⟨hne, hw | hv⟩
    · have hr : v ≠ t.root := by
        rintro rfl
        exact hne ((parent_root t).symm.trans hw)
      rw [← hw]
      exact (adj_parent t hr).symm
    · have hr : w ≠ t.root := by
        rintro rfl
        exact hne (hv.symm.trans (parent_root t))
      rw [← hv]
      exact adj_parent t hr

private noncomputable def treeCode {n k} (hk : 0 < k) (t : Presentation n k) :
    (Fin n → Fin n) × (Fin n → Fin k) :=
  (parent t, fun v => (t.color v).getD ⟨0, hk⟩)

private theorem treeCode_injective {n k} (hk : 0 < k) :
    Function.Injective (@treeCode n k hk) := by
  intro t s he
  have par : parent t = parent s := congrArg Prod.fst he
  have rt : t.root = s.root :=
    (parent_fixed_iff s t.root).1 (par ▸ parent_root t)
  have gr : t.graph = s.graph := by
    ext v w
    rw [adj_iff_parent, adj_iff_parent, par]
  have co : t.color = s.color := by
    funext v
    have h := congrFun (congrArg Prod.snd he) v
    change (t.color v).getD ⟨0, hk⟩ = (s.color v).getD ⟨0, hk⟩ at h
    have zeros : t.color v = none ↔ s.color v = none := by
      rw [t.uncolored, s.uncolored, rt]
    cases ht : t.color v <;> cases hs : s.color v <;> simp_all
  cases t
  cases s
  congr

/-- A direct labeled count gives the sharp exponential base without using
Cayley's exact tree formula. The input is precisely the A of statement #106390. -/
theorem count_upper {n k : ℕ} (hk : 0 < k) :
    A n k ≤ (n ^ n * k ^ n) / n.factorial := by
  let f : {t : Presentation n k // Rigid t} → (Fin n → Fin n) × (Fin n → Fin k) :=
    fun t => treeCode hk t.val
  have inj : Function.Injective f := (treeCode_injective hk).comp Subtype.val_injective
  have h := Nat.card_le_card_of_injective f inj
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin] at h
  exact Nat.div_le_div_right h

/-- The nth exponential-series term suffices for the uniform bound, including
at small n; Stirling's formula is unnecessary. -/
theorem count_upper_exp {n k : ℕ} (hk : 0 < k) :
    (A n k : ℝ) ≤ ((k : ℝ) * Real.exp 1) ^ n := by
  have hn : A n k * n.factorial ≤ n ^ n * k ^ n :=
    (Nat.mul_le_mul_right _ (count_upper hk)).trans (Nat.div_mul_le_self _ _)
  have hr : (A n k : ℝ) * n.factorial ≤ (n : ℝ) ^ n * (k : ℝ) ^ n := by
    exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have ht := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have h : (n : ℝ) ^ n / n.factorial ≤ Real.exp 1 ^ n := by
    simpa only [← Real.exp_nat_mul, mul_one] using ht
  calc
    (A n k : ℝ) ≤ (n : ℝ) ^ n * (k : ℝ) ^ n / n.factorial := (le_div_iff₀ hf).2 hr
    _ = (k : ℝ) ^ n * ((n : ℝ) ^ n / n.factorial) := by ring
    _ ≤ (k : ℝ) ^ n * Real.exp 1 ^ n := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := (mul_pow _ _ _).symm

/-- Any growth constant from the actual statement is bounded by k e. -/
theorem growth_upper {k : ℕ} (hk : 0 < k) {d : ℝ}
    (hlim : Filter.Tendsto (fun n : ℕ => (A n k : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds d)) : d ≤ (k : ℝ) * Real.exp 1 := by
  apply le_of_tendsto hlim
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ A n k by positivity)
    (count_upper_exp (n := n) hk) (show (0 : ℝ) ≤ 1 / n by positivity)
  have hpos : (0 : ℝ) ≤ k * Real.exp 1 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa [← Real.rpow_natCast, ← Real.rpow_mul hpos, hn'] using h


end A255517Certificate

open SimpleGraph
open scoped Sym2

namespace A255517Certificate

/-- Undirected edges are the non-loop arcs from a vertex to its parent. -/
def parentGraph {V : Type*} (p : V → V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ (p v = w ∨ p w = v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A finite parent encoding really presents a tree if every vertex other than
the fixed root has strictly greater depth than its parent. -/
theorem isTree_parentGraph {V : Type*} [Finite V] (r : V) (p : V → V) (depth : V → ℕ)
    (hr : p r = r) (hd : ∀ v, v ≠ r → depth (p v) < depth v) :
    (parentGraph p).IsTree := by
  classical
  let G := parentGraph p
  have hp {v : V} (hv : v ≠ r) : v ≠ p v := by
    intro h
    have ht := hd v hv
    rw [← h] at ht
    omega
  have adj {v : V} (hv : v ≠ r) : G.Adj v (p v) := ⟨hp hv, Or.inl rfl⟩
  have reach (v : V) : G.Reachable v r := by
    induction v using (measure depth).wf.induction with
    | h v ih =>
      by_cases hv : v = r
      · subst v
        exact Reachable.rfl
      · exact (adj hv).reachable.trans (ih (p v) (hd v hv))
  have : Nonempty V := ⟨r⟩
  have conn : G.Connected := ⟨fun v w => (reach v).trans (reach w).symm⟩
  let edge : {v : V // v ≠ r} → G.edgeSet :=
    fun v => ⟨s(v.val, p v.val), G.mem_edgeSet.mpr (adj v.property)⟩
  have onto : Function.Surjective edge := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨hne, hw | hv⟩ := G.mem_edgeSet.mp he
      · have h : v ≠ r := fun hv => hne (by simpa [hv, hr] using hw)
        exact ⟨⟨v, h⟩, Subtype.ext (by simp [edge, hw])⟩
      · have h : w ≠ r := fun hw => hne (by simpa [hw, hr] using hv.symm)
        exact ⟨⟨w, h⟩, Subtype.ext (by simp [edge, hv, Sym2.eq_swap])⟩
  have count := Nat.card_le_card_of_surjective edge onto
  have nonroot : Nat.card {v : V // v ≠ r} + 1 = Nat.card V := by
    let := Fintype.ofFinite V
    have hpos := Fintype.card_pos_iff.mpr ⟨r⟩
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype_compl] using
      (Nat.sub_add_cancel hpos : Fintype.card V - 1 + 1 = Fintype.card V)
  change G.IsTree
  exact isTree_iff_connected_and_card.mpr
    ⟨conn, le_antisymm (by omega) conn.card_vert_le_card_edgeSet_add_one⟩

/-- Each graph step changes the level by at most one. This works for walks
with repeats, and hence applies to arbitrary relabelings of shortest paths. -/
theorem level_le_walk {V : Type*} (r : V) (p : V → V) (depth : V → ℕ)
    (hr : p r = r) (hd : ∀ v, v ≠ r → depth (p v) + 1 = depth v)
    {v w : V} (path : (parentGraph p).Walk v w) : depth w ≤ depth v + path.length := by
  induction path with
  | nil => simp
  | @cons v w z edge tail ih =>
    have step : depth w ≤ depth v + 1 := by
      rcases edge with ⟨hne, hw | hv⟩
      · have hvr : v ≠ r := by
          rintro rfl
          exact hne (hr.symm.trans hw)
        have h := hd v hvr
        rw [hw] at h
        omega
      · have hwr : w ≠ r := by
          rintro rfl
          exact hne (hv.symm.trans hr)
        have h := hd w hwr
        rw [hv] at h
        omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem exists_level_walk {V : Type*} (r : V) (p : V → V) (depth : V → ℕ)
    (hzero : depth r = 0) (hd : ∀ v, v ≠ r → depth (p v) + 1 = depth v) (v : V) :
    ∃ walk : (parentGraph p).Walk r v, walk.length = depth v := by
  induction v using (measure depth).wf.induction with
  | h v ih =>
    by_cases he : v = r
    · subst v
      exact ⟨.nil, hzero.symm⟩
    · have h := hd v he
      have hne : p v ≠ v := by
        intro e
        rw [e] at h
        omega
      obtain ⟨walk, hl⟩ := ih (p v) (show depth (p v) < depth v by omega)
      exact ⟨walk.concat (show (parentGraph p).Adj (p v) v from ⟨hne, Or.inr rfl⟩),
        by simpa [hl] using h⟩

/-- Every root-preserving graph isomorphism preserves levels, even between
trees built from different parent rules. -/
theorem level_iso {V W : Type*} {p : V → V} {q : W → W} {r : V} {s : W}
    {d : V → ℕ} {e : W → ℕ} (hr : p r = r) (hs : q s = s)
    (h0 : d r = 0) (h0' : e s = 0)
    (hd : ∀ v, v ≠ r → d (p v) + 1 = d v)
    (he : ∀ v, v ≠ s → e (q v) + 1 = e v)
    (f : (parentGraph p) ≃g (parentGraph q)) (hf : f r = s) (v : V) : e (f v) = d v := by
  obtain ⟨a, ha⟩ := exists_level_walk r p d h0 hd v
  obtain ⟨b, hb⟩ := exists_level_walk s q e h0' he (f v)
  have l := level_le_walk s q e hs he (a.map f.toHom)
  have u := level_le_walk r p d hr hd (b.map f.symm.toHom)
  have hfs : f.symm s = r := by rw [← hf]; exact f.symm_apply_apply r
  simp [hf, h0', ha] at l
  simp [hfs, h0, hb] at u
  omega


end A255517Certificate

open OMA.S_oeis_a255517
namespace A255517Certificate

structure ParentTree (V : Type) (k : ℕ) where
  root : V
  par : V → V
  dep : V → ℕ
  color : V → Option (Fin k)
  fixed : par root = root
  zero : dep root = 0
  step : ∀ v, v ≠ root → dep (par v) + 1 = dep v
  uncolored : ∀ v, color v = none ↔ v = root

namespace ParentTree

def model {V : Type} [Finite V] {k} (a : ParentTree V k) : TreeModel V k where
  graph := parentGraph a.par
  tree := isTree_parentGraph a.root a.par a.dep a.fixed (fun v hv => by have := a.step v hv; omega)
  root := a.root
  color := a.color
  uncolored := a.uncolored

noncomputable def ofPresentation {n k} (t : Presentation n k) : ParentTree (Fin n) k where
  root := t.root
  par := parent t
  dep := t.graph.dist t.root
  color := t.color
  fixed := (parent_fixed_iff t _).2 rfl
  zero := t.graph.dist_self
  step _ := depth_parent t
  uncolored := t.uncolored

noncomputable def ofPresentationIso {n k} (t : Presentation n k) :
    ModelIso (modelOfPresentation t) (ofPresentation t).model where
  equiv := Equiv.refl _
  root_eq := rfl
  color_eq _ := rfl
  adj_iff v w := (adj_iff_parent t v w).symm

theorem iso_depth {V W : Type} [Finite V] [Finite W] {k} {a : ParentTree V k} {b : ParentTree W k}
    (f : ModelIso a.model b.model) (v : V) : b.dep (f.equiv v) = a.dep v := by
  let g : (parentGraph a.par) ≃g (parentGraph b.par) := ⟨f.equiv, f.adj_iff _ _⟩
  exact level_iso a.fixed b.fixed a.zero b.zero a.step b.step g f.root_eq v

theorem iso_parent {V W : Type} [Finite V] [Finite W] {k} {a : ParentTree V k} {b : ParentTree W k}
    (f : ModelIso a.model b.model) (v : V) : b.par (f.equiv v) = f.equiv (a.par v) := by
  have hroot : f.equiv a.root = b.root := f.root_eq
  by_cases hv : v = a.root
  · subst v
    rw [a.fixed, hroot, b.fixed]
  · have hd := a.step v hv
    have hp : a.par v ≠ v := by intro e; rw [e] at hd; omega
    have adj : a.model.graph.Adj (a.par v) v := ⟨hp, Or.inr rfl⟩
    obtain ⟨_, bad | good⟩ := (f.adj_iff _ _).mpr adj
    · have h : f.equiv (a.par v) ≠ b.root := by
        intro he
        have hp' : a.par v = a.root := f.equiv.injective (he.trans hroot.symm)
        rw [he, b.fixed] at bad
        exact hv (f.equiv.injective (bad.symm.trans hroot.symm))
      have hs := b.step _ h
      rw [bad, iso_depth f, iso_depth f] at hs
      omega
    · exact good

end ParentTree

/-- The fixed points of a forest parent map are the roots of its components. -/
structure ParentForest (V : Type) (k : ℕ) where
  par : V → V
  dep : V → ℕ
  color : V → Option (Fin k)
  zero : ∀ v, par v = v → dep v = 0
  step : ∀ v, par v ≠ v → dep (par v) + 1 = dep v
  uncolored : ∀ v, color v = none ↔ par v = v

namespace ParentTree

theorem par_eq_self_iff {V : Type} {k} (a : ParentTree V k) (v : V) :
    a.par v = v ↔ v = a.root := by
  constructor
  · intro he
    by_contra h
    have hs := a.step v h
    rw [he] at hs
    omega
  · rintro rfl
    exact a.fixed

def forest {V : Type} {k} (a : ParentTree V k) : ParentForest V k where
  par := a.par
  dep := a.dep
  color := a.color
  zero v hv := by rw [(a.par_eq_self_iff v).1 hv]; exact a.zero
  step v h := a.step v (fun hv => h ((a.par_eq_self_iff v).2 hv))
  uncolored v := (a.uncolored v).trans (a.par_eq_self_iff v).symm

end ParentTree

namespace ParentForest

def sum {V W : Type} {k} (a : ParentForest V k) (b : ParentForest W k) : ParentForest (V ⊕ W) k where
  par := Sum.map a.par b.par
  dep := Sum.elim a.dep b.dep
  color := Sum.elim a.color b.color
  zero v := by cases v <;> simpa using (by first | apply a.zero | apply b.zero)
  step v := by cases v <;> simp_all [a.step, b.step]
  uncolored v := by cases v <;> simp [a.uncolored, b.uncolored]

/-- Add one common root above the roots of all components, giving each
former root the same distinguished non-root color. -/
noncomputable def plant {V : Type} {k} (a : ParentForest V k) (c : Fin k) :
    ParentTree (Option V) k := by
  classical
  let up (v : Option V) : Option V := v.bind fun x =>
    if a.par x = x then none else some (a.par x)
  let d (v : Option V) : ℕ := v.elim 0 (fun x => a.dep x + 1)
  let co (v : Option V) : Option (Fin k) := v.map fun x => (a.color x).getD c
  refine ⟨none, up, d, co, rfl, rfl, ?_, ?_⟩
  · rintro (_ | v) hv
    · contradiction
    · by_cases h : a.par v = v
      · simp [up, d, h, a.zero v h]
      · simp [up, d, h, a.step v h]
  · rintro (_ | v) <;> simp [co]

structure Iso {V W : Type} {k} (a : ParentForest V k) (b : ParentForest W k) where
  equiv : V ≃ W
  parent_eq : ∀ v, b.par (equiv v) = equiv (a.par v)
  color_eq : ∀ v, b.color (equiv v) = a.color v

private theorem some_remove {V W : Type} (e : Option V ≃ Option W) (hn : e none = none) (v : V) :
    e (some v) = some (e.removeNone v) := by
  apply (e.removeNone_some ?_).symm
  cases h : e (some v) with
  | none => exact False.elim ((Option.some_ne_none v) (e.injective (h.trans hn.symm)))
  | some w => exact ⟨w, rfl⟩

/-- Removing the new root recovers the entire forest isomorphism, including
the original absence of colors on the roots of its different components. -/
noncomputable def unplant {V W : Type} [Finite V] [Finite W] {k}
    {a : ParentForest V k} {b : ParentForest W k} {c : Fin k}
    (f : ModelIso (a.plant c).model (b.plant c).model) : Iso a b := by
  classical
  let e := f.equiv.removeNone
  have hn : f.equiv none = none := f.root_eq
  have hs (v : V) : f.equiv (some v) = some (e v) := some_remove _ hn _
  have keep (v : V) : (b.par (e v) = e v) ↔ a.par v = v := by
    have h := ParentTree.iso_parent f (some v)
    rw [hs] at h
    by_cases ha : a.par v = v <;> by_cases hb : b.par (e v) = e v <;>
      simp_all [plant]
  refine ⟨e, ?_, ?_⟩
  · intro v
    by_cases ha : a.par v = v
    · rw [ha]; exact (keep v).2 ha
    · have hb := (keep v).not.mpr ha
      have h := ParentTree.iso_parent f (some v)
      rw [hs] at h
      simpa [plant, ha, hb, hs] using h
  · intro v
    by_cases ha : a.par v = v
    · rw [(a.uncolored v).2 ha, (b.uncolored (e v)).2 ((keep v).2 ha)]
    · have hb := (keep v).not.mpr ha
      have ca := (a.uncolored v).not.mpr ha
      have cb := (b.uncolored (e v)).not.mpr hb
      have h := f.color_eq (some v)
      rw [hs] at h
      change some ((b.color (e v)).getD c) = some ((a.color v).getD c) at h
      cases hca : a.color v <;> cases hcb : b.color (e v) <;> simp_all

theorem unplant_apply {V W : Type} [Finite V] [Finite W] {k}
    {a : ParentForest V k} {b : ParentForest W k} {c : Fin k}
    (f : ModelIso (a.plant c).model (b.plant c).model) (v : V) :
    f.equiv (some v) = some ((unplant f).equiv v) := some_remove _ f.root_eq _

namespace Iso

def symm {V W : Type} {k} {a : ParentForest V k} {b : ParentForest W k} (f : Iso a b) : Iso b a where
  equiv := f.equiv.symm
  parent_eq v := by apply f.equiv.injective; simpa using (f.parent_eq (f.equiv.symm v)).symm
  color_eq v := by simpa using (f.color_eq (f.equiv.symm v)).symm

def treeIso {V W : Type} [Finite V] [Finite W] {k} {a : ParentTree V k} {b : ParentTree W k}
    (f : Iso a.forest b.forest) : ModelIso a.model b.model where
  equiv := f.equiv
  root_eq := by
    apply (b.par_eq_self_iff _).1
    exact (f.parent_eq a.root).trans (congrArg f.equiv a.fixed)
  color_eq := f.color_eq
  adj_iff v w := by
    change (f.equiv v ≠ f.equiv w ∧ (b.par (f.equiv v) = f.equiv w ∨
      b.par (f.equiv w) = f.equiv v)) ↔ (v ≠ w ∧ (a.par v = w ∨ a.par w = v))
    have hp (i : V) : b.par (f.equiv i) = f.equiv (a.par i) := f.parent_eq i
    simp [hp]

end Iso
end ParentForest
end A255517Certificate

open scoped BigOperators
namespace A255517Certificate.Layers

abbrev Palette (m k : ℕ) := {s : Finset (Fin k) // s.card = m}
abbrev V (h m : ℕ) := Option (Fin (h + 1) × Fin m)
abbrev Colors (h m k : ℕ) := Fin (h+1) → Palette m k
abbrev Parents (h m : ℕ) := Fin h → Fin m → Fin m

def paint {m k : ℕ} (s : Palette m k) (j : Fin m) : Fin k :=
  (s.val.orderIsoOfFin s.property j).val

theorem paint_mem {m k : ℕ} (s : Palette m k) (j : Fin m) : paint s j ∈ s.val :=
  (s.val.orderIsoOfFin s.property j).property

theorem paint_injective {m k : ℕ} (s : Palette m k) : Function.Injective (paint s) := by
  intro i j hij
  exact (s.val.orderIsoOfFin s.property).injective (Subtype.ext hij)

theorem exists_paint {m k : ℕ} (s : Palette m k) (c : Fin k) (hc : c ∈ s.val) :
    ∃ j : Fin m, paint s j = c := by
  refine ⟨(s.val.orderIsoOfFin s.property).symm ⟨c, hc⟩, ?_⟩
  simp [paint]

def parent {h m : ℕ} (P : Parents h m) : V h m → V h m
  | none => none
  | some (i,j) => Fin.cases none (fun t => some (t.castSucc, P t j)) i

def depth {h m : ℕ} : V h m → ℕ
  | none => 0
  | some (i,_) => i.val + 1

def color {h m k : ℕ} (C : Colors h m k) : V h m → Option (Fin k)
  | none => none
  | some (i,j) => some (paint (C i) j)

theorem parent_depth {h m : ℕ} (P : Parents h m) (v : V h m) (hv : v ≠ none) :
    depth (parent P v) + 1 = depth v := by
  cases v with
  | none => exact (hv rfl).elim
  | some a =>
    rcases a with ⟨i,j⟩
    refine Fin.cases ?_ (fun t => ?_) i <;> simp [parent, depth]

theorem tree {h m : ℕ} (P : Parents h m) : (parentGraph (parent P)).IsTree :=
  isTree_parentGraph none (parent P) depth rfl (fun v hv => by have := parent_depth P v hv; omega)

/-- A color- and root-preserving isomorphism recovers every palette and parent
choice, and fixes each vertex after the labels are put in color order. -/
theorem recover {h m k : ℕ} {C D : Colors h m k} {P Q : Parents h m}
    (f : V h m ≃ V h m) (hr : f none = none)
    (hc : ∀ v, color D (f v) = color C v)
    (ha : ∀ v w, (parentGraph (parent Q)).Adj (f v) (f w) ↔
      (parentGraph (parent P)).Adj v w) :
    C = D ∧ P = Q ∧ ∀ v, f v = v := by
  let F : (parentGraph (parent P)) ≃g (parentGraph (parent Q)) :=
    { toEquiv := f, map_rel_iff' := ha _ _ }
  have level (v : V h m) : depth (f v) = depth v :=
    level_iso (p := parent P) (q := parent Q) (r := none) (s := none)
      (d := depth) (e := depth) rfl rfl rfl rfl (parent_depth P) (parent_depth Q) F hr v
  have layer (i : Fin (h+1)) (j : Fin m) :
      ∃ z : Fin m, f (some (i,j)) = some (i,z) := by
    have hl := level (some (i,j))
    cases he : f (some (i,j)) with
    | none => simp [he, depth] at hl
    | some a =>
      rcases a with ⟨b,z⟩
      have hb : b = i := Fin.ext (by simpa [he, depth] using hl)
      exact ⟨z, by simpa [hb] using he⟩
  have same : C = D := by
    funext i
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro c hmem
      obtain ⟨j,hj⟩ := exists_paint (C i) c hmem
      obtain ⟨z,hz⟩ := layer i j
      have he : paint (D i) z = paint (C i) j := by
        simpa [hz, color] using hc (some (i,j))
      exact (he.trans hj) ▸ paint_mem (D i) z
    · simp [(C i).property, (D i).property]
  subst D
  have fix (v : V h m) : f v = v := by
    cases v with
    | none => exact hr
    | some a =>
      rcases a with ⟨i,j⟩
      obtain ⟨z,hz⟩ := layer i j
      have e : paint (C i) z = paint (C i) j := by
        simpa [hz, color] using hc (some (i,j))
      simpa [(paint_injective (C i)) e] using hz
  refine ⟨rfl, ?_, fix⟩
  funext t j
  let v : V h m := some (t.succ,j)
  let w : V h m := some (t.castSucc, P t j)
  have hd : depth v = depth w + 1 := by simp [v,w,depth]
  have ne : v ≠ w := by intro h; rw [h] at hd; omega
  have ap : (parentGraph (parent P)).Adj v w :=
    ⟨ne, Or.inl (by simp [v, w, parent])⟩
  have aq := (ha v w).2 ap
  rw [fix v,fix w] at aq
  rcases aq.2 with good | bad
  · simpa [v,w,parent] using good.symm
  · have lo := parent_depth Q w (by simp [w])
    rw [bad] at lo
    omega

end A255517Certificate.Layers

open OMA.S_oeis_a255517
namespace A255517Certificate.Layers

def model {h m k : ℕ} (C : Colors h m k) (P : Parents h m) : TreeModel (V h m) k where
  graph := parentGraph (parent P)
  tree := tree P
  root := none
  color := color C
  uncolored v := by cases v <;> simp [color]

theorem model_rigid {h m k : ℕ} (C : Colors h m k) (P : Parents h m) :
    ModelRigid (model C P) := fun f =>
  (recover f.equiv f.root_eq f.color_eq f.adj_iff).2.2

noncomputable def indexing (h m : ℕ) : V h m ≃ Fin (1+(h+1)*m) :=
  Fintype.equivFinOfCardEq (by simp [V, Nat.add_comm])

noncomputable def encode {h m k : ℕ} (x : Colors h m k × Parents h m) :
    TreeClass (1+(h+1)*m) k :=
  classOfModel (indexing h m) (model x.1 x.2) (model_rigid x.1 x.2)

theorem encode_injective {h m k : ℕ} : Function.Injective (@encode h m k) := by
  intro x y hxy
  obtain ⟨f⟩ := iso_of_class_eq hxy
  obtain ⟨hc,hp,_⟩ := recover f.equiv f.root_eq f.color_eq f.adj_iff
  exact Prod.ext hc hp

/-- An independent m-color palette in every level and an independent parent
at each vertex above level one give distinct rigid, unlabeled trees. -/
theorem layer_count_lower (h m k : ℕ) :
    (k.choose m)^(h+1) * m^(h*m) ≤ A (1+(h+1)*m) k := by
  classical
  have hcard : Fintype.card (Palette m k) = k.choose m := by
    simpa [Palette] using (Fintype.card_finset_len (α := Fin k) m)
  have hle := Nat.card_le_card_of_injective (@encode h m k) encode_injective
  rw [A_eq_card_classes]
  calc
    (k.choose m)^(h+1) * m^(h*m) = Nat.card (Colors h m k × Parents h m) := by
      simp [Colors, Parents, Nat.card_eq_fintype_card, Fintype.card_fun, hcard, ← Nat.pow_mul,
        Nat.mul_comm]
    _ ≤ _ := hle

end A255517Certificate.Layers

open Filter Topology
open scoped Real

namespace A255517LayerLimit

private theorem factorial_root_constant :
    Tendsto (fun m : ℕ => (m : ℝ) / (m.factorial : ℝ) ^ ((m : ℝ)⁻¹))
      atTop (𝓝 (Real.exp 1)) := by
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ) / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hroot : Tendsto (fun m : ℕ => (Real.sqrt (2 * m : ℝ)) ^ ((m : ℝ)⁻¹))
      atTop (𝓝 1) := by
    have h := ((hinv.const_mul (Real.log 2)).add hlog).div_const 2
    have he := Real.continuous_exp.continuousAt.tendsto.comp h
    apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from by simpa using he).congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [Real.rpow_def_of_pos (Real.sqrt_pos.2 (by positivity)), Real.log_sqrt (by positivity),
      Real.log_mul (by norm_num) hp.ne']
    dsimp
    congr 1
    ring
  have hs : Tendsto (fun m : ℕ => (Stirling.stirlingSeq m) ^ ((m : ℝ)⁻¹))
      atTop (𝓝 1) := by
    simpa using Stirling.tendsto_stirlingSeq_sqrt_pi.rpow hinv (Or.inl (by positivity))
  have h := (tendsto_const_nhds (x := Real.exp 1)).div (hs.mul hroot) (by norm_num)
  apply (show Tendsto _ _ (𝓝 (Real.exp 1)) from by simpa using h).congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hsq : 0 < Real.sqrt (2 * m : ℝ) := Real.sqrt_pos.2 (by positivity)
  dsimp
  rw [Stirling.stirlingSeq, Real.div_rpow hfac.le (by positivity),
    Real.mul_rpow hsq.le (by positivity), Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  have h1 : 0 < (m.factorial : ℝ) ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos hfac _
  have h2 : 0 < (Real.sqrt (2 * m : ℝ)) ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos hsq _
  field_simp [h1.ne', h2.ne', hm0.ne', Real.exp_ne_zero]
  rw [mul_comm (m : ℝ) 2, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]

private theorem fixed_layer_limit (m : ℕ) (hm : 0 < m) :
    Tendsto (fun k : ℕ => (m : ℝ) * (k.choose m : ℝ) ^ ((m : ℝ)⁻¹) / k)
      atTop (𝓝 ((m : ℝ) / (m.factorial : ℝ) ^ ((m : ℝ)⁻¹))) := by
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he := (Asymptotics.isEquivalent_iff_tendsto_one (v := fun k : ℕ => (k : ℝ)^m / m.factorial)
    (by filter_upwards [eventually_ge_atTop 1] with k hk; positivity)).1 (isEquivalent_choose m)
  have h := (he.rpow_const (p := (m : ℝ)⁻¹) (Or.inl one_ne_zero)).const_mul
      ((m : ℝ) / (m.factorial : ℝ) ^ ((m : ℝ)⁻¹))
  apply (show Tendsto _ _ (𝓝 ((m : ℝ) / (m.factorial : ℝ) ^ ((m : ℝ)⁻¹))) from
    by simpa using h).congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  change (m : ℝ) / (m.factorial : ℝ)^((m : ℝ)⁻¹) *
      (((k.choose m : ℝ) / ((k : ℝ)^m / m.factorial)) ^ ((m : ℝ)⁻¹)) = _
  rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) hfac.le,
    Real.pow_rpow_inv_natCast hk0.le hm.ne']
  have hf : 0 < (m.factorial : ℝ) ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos hfac _
  field_simp [hf.ne', hk0.ne']

/-- If every fixed layer supplies its binomial lower bound, the linear upper
bound forces the colour-normalized growth constant to converge to exp 1. -/
theorem growth_ratio_of_layer_bounds (d : ℕ → ℝ)
    (lower : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, m ≤ k →
      (m : ℝ) * (k.choose m : ℝ) ^ ((m : ℝ)⁻¹) ≤ d k)
    (upper : ∀ k : ℕ, 1 ≤ k → d k ≤ Real.exp 1 * k) :
    Tendsto (fun k : ℕ => d k / k) atTop (𝓝 (Real.exp 1)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨m, hm, ham⟩ := ((eventually_ge_atTop 1).and
      (factorial_root_constant.eventually (lt_mem_nhds ha))).exists
    filter_upwards [eventually_ge_atTop m,
      (fixed_layer_limit m hm).eventually (lt_mem_nhds ham)] with k hk hak
    exact lt_of_lt_of_le hak (div_le_div_of_nonneg_right (lower m hm k hk) (Nat.cast_nonneg k))
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    exact lt_of_le_of_lt ((div_le_iff₀ hk0).2 (upper k hk)) hb

end A255517LayerLimit

open OMA.S_oeis_a255517 Filter Topology
namespace A255517Certificate

/-- Fixed-width constructed trees give a bound for each actual inner limit. -/
theorem layer_growth_lower {d : ℝ} {m k : ℕ} (hm : 0 < m) (hk : m ≤ k)
    (hlim : Tendsto (fun n : ℕ => (A n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 d)) :
    (m : ℝ) * (k.choose m : ℝ) ^ ((m : ℝ)⁻¹) ≤ d := by
  let N (h : ℕ) := 1+(h+1)*m
  have hN : Tendsto N atTop atTop := tendsto_atTop.2 fun l => by
    filter_upwards [eventually_ge_atTop l] with h hh
    have := Nat.le_mul_of_pos_right (h+1) hm
    dsimp [N]
    omega
  have hp (h : ℕ) : 0 < (N h : ℝ) := by dsimp [N]; positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hB : 0 < (k.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hi : Tendsto (fun h : ℕ => (N h : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hN
  have hu : Tendsto (fun h : ℕ => ((h : ℝ)+1)/(N h : ℝ)) atTop (𝓝 ((m : ℝ)⁻¹)) := by
    have t := ((tendsto_const_nhds (x := (1 : ℝ))).sub hi).div_const (m : ℝ)
    apply (show Tendsto _ _ (𝓝 ((m : ℝ)⁻¹)) from by simpa [one_div] using t).congr'
    filter_upwards with h
    field_simp [(hp h).ne', hm'.ne']
    simp [N]
    ring
  have hv : Tendsto (fun h : ℕ => ((h : ℝ)*m)/(N h : ℝ)) atTop (𝓝 1) := by
    have t := (tendsto_const_nhds (x := (1 : ℝ))).sub (hi.const_mul (1+(m : ℝ)))
    apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from by simpa using t).congr'
    filter_upwards with h
    field_simp [(hp h).ne']
    simp [N]
    ring
  have hu' := (tendsto_const_nhds (x := (k.choose m : ℝ))).rpow hu (Or.inl hB.ne')
  have hv' := (tendsto_const_nhds (x := (m : ℝ))).rpow hv (Or.inl hm'.ne')
  have low : Tendsto (fun h : ℕ => (k.choose m : ℝ)^(((h : ℝ)+1)/(N h : ℝ)) *
      (m : ℝ)^(((h : ℝ)*m)/(N h : ℝ))) atTop
      (𝓝 ((m : ℝ) * (k.choose m : ℝ) ^ ((m : ℝ)⁻¹))) := by
    simpa only [Real.rpow_one, mul_comm ((k.choose m : ℝ) ^ ((m : ℝ)⁻¹)) (m : ℝ)] using hu'.mul hv'
  apply le_of_tendsto_of_tendsto low (hlim.comp hN)
  filter_upwards with h
  dsimp [Function.comp_def]
  have hn := Layers.layer_count_lower h m k
  have hn' : (k.choose m : ℝ)^(h+1)*(m : ℝ)^(h*m) ≤ (A (N h) k : ℝ) := by
    exact_mod_cast hn
  have h := Real.rpow_le_rpow (by positivity) hn' (show 0 ≤ 1/(N h : ℝ) by positivity)
  simpa only [Real.mul_rpow (by positivity : 0 ≤ (k.choose m : ℝ)^(_+1))
    (by positivity : 0 ≤ (m : ℝ)^(_*_)), ← Real.rpow_natCast_mul hB.le,
    ← Real.rpow_natCast_mul hm'.le, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    mul_one_div] using h

/-- This is exactly the claimed outer limit for the original sequence,
assuming only existence of the individual inner limits. -/
theorem outer_limit_of_inner (d : ℕ → ℝ)
    (inner : ∀ k : ℕ, 0 < k → Tendsto (fun n : ℕ => (A n k : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (d k))) :
    Tendsto (fun k : ℕ => d k / ((k : ℝ) * Real.exp 1)) atTop (𝓝 1) := by
  have h := A255517LayerLimit.growth_ratio_of_layer_bounds d
    (fun m hm k hk => layer_growth_lower hm hk (inner k (by omega)))
    (fun k hk => by simpa [mul_comm] using growth_upper hk (inner k hk))
  simpa only [div_div, div_self (Real.exp_ne_zero _)] using h.div_const (Real.exp 1)

end A255517Certificate

namespace A255517Certificate.ParentForest

private def side {V W : Type} : V ⊕ W → Bool := Sum.elim (fun _ => true) (fun _ => false)

private theorem const_of_parent {V : Type} {k : ℕ} (a : ParentTree V k) (g : V → Bool)
    (hg : ∀ v, g (a.par v) = g v) (v : V) : g v = g a.root := by
  induction v using (measure a.dep).wf.induction with
  | h v ih =>
    by_cases hv : v = a.root
    · rw [hv]
    · exact (hg v).symm.trans (ih _ (by have := a.step v hv; change a.dep (a.par v) < a.dep v; omega))

private theorem pick_left {X Y Z : Type} (f : X → Y ⊕ Z) (hf : ∀ x, side (f x) = true) :
    ∃ g : X → Y, ∀ x, f x = .inl (g x) := by
  classical
  have one (x : X) : ∃ y, f x = .inl y := by
    cases he : f x with
    | inl y => exact ⟨y,rfl⟩
    | inr z => simpa [he,side] using hf x
  choose g hg using one
  exact ⟨g,hg⟩

private theorem pick_right {X Y Z : Type} (f : X → Y ⊕ Z) (hf : ∀ x, side (f x) = false) :
    ∃ g : X → Z, ∀ x, f x = .inr (g x) := by
  classical
  have one (x : X) : ∃ z, f x = .inr z := by
    cases he : f x with
    | inl y => simpa [he,side] using hf x
    | inr z => exact ⟨z,rfl⟩
  choose g hg using one
  exact ⟨g,hg⟩

/-- An isomorphism between two unions of unequal-sized trees preserves each
component, even when a component has only one vertex. -/
theorem split_unequal {V W : Type} [Finite V] [Finite W] {k : ℕ}
    {a a' : ParentTree V k} {b b' : ParentTree W k}
    (hsize : Nat.card V ≠ Nat.card W)
    (f : Iso (a.forest.sum b.forest) (a'.forest.sum b'.forest)) :
    ∃ (l : Iso a.forest a'.forest) (r : Iso b.forest b'.forest),
      (∀ v, f.equiv (.inl v) = .inl (l.equiv v)) ∧
      (∀ w, f.equiv (.inr w) = .inr (r.equiv w)) := by
  classical
  have par (z : V ⊕ W) : side ((a'.forest.sum b'.forest).par z) = side z := by
    cases z <;> rfl
  have sameL (v : V) : side (f.equiv (.inl v)) = side (f.equiv (.inl a.root)) :=
    const_of_parent a (fun x => side (f.equiv (.inl x))) (fun x => by
      exact ((congrArg side (f.parent_eq (.inl x))).symm.trans (par _))) v
  have sameR (w : W) : side (f.equiv (.inr w)) = side (f.equiv (.inr b.root)) :=
    const_of_parent b (fun x => side (f.equiv (.inr x))) (fun x => by
      exact ((congrArg side (f.parent_eq (.inr x))).symm.trans (par _))) w
  have sep : side (f.equiv (.inl a.root)) ≠ side (f.equiv (.inr b.root)) := by
    intro eq
    have all (z : V ⊕ W) : side z = side (f.equiv (.inl a.root)) := by
      obtain ⟨u, rfl⟩ := f.equiv.surjective z
      cases u with
      | inl v => exact sameL v
      | inr w => exact (sameR w).trans eq.symm
    have bad := (all (.inl a'.root)).trans (all (.inr b'.root)).symm
    contradiction
  have orientL : side (f.equiv (.inl a.root)) = true := by
    by_contra hl
    have hl' : side (f.equiv (.inl a.root)) = false := by cases h : side (f.equiv (.inl a.root)) <;> simp_all
    have hr' : side (f.equiv (.inr b.root)) = true := by cases h : side (f.equiv (.inr b.root)) <;> simp_all
    obtain ⟨u,hu⟩ := pick_right (fun v => f.equiv (.inl v)) (fun v => (sameL v).trans hl')
    obtain ⟨v,hv⟩ := pick_left (fun w => f.equiv (.inr w)) (fun w => (sameR w).trans hr')
    have iu : Function.Injective u := fun x y he =>
      Sum.inl.inj (f.equiv.injective ((hu x).trans ((congrArg Sum.inr he).trans (hu y).symm)))
    have iv : Function.Injective v := fun x y he =>
      Sum.inr.inj (f.equiv.injective ((hv x).trans ((congrArg Sum.inl he).trans (hv y).symm)))
    exact hsize (le_antisymm (Nat.card_le_card_of_injective u iu)
      (Nat.card_le_card_of_injective v iv))
  have orientR : side (f.equiv (.inr b.root)) = false := by
    cases h : side (f.equiv (.inr b.root)) <;> simp_all
  obtain ⟨l,hl⟩ := pick_left (fun v => f.equiv (.inl v)) (fun v => (sameL v).trans orientL)
  obtain ⟨r,hr⟩ := pick_right (fun w => f.equiv (.inr w)) (fun w => (sameR w).trans orientR)
  have il : Function.Injective l := fun x y he =>
    Sum.inl.inj (f.equiv.injective ((hl x).trans ((congrArg Sum.inl he).trans (hl y).symm)))
  have ir : Function.Injective r := fun x y he =>
    Sum.inr.inj (f.equiv.injective ((hr x).trans ((congrArg Sum.inr he).trans (hr y).symm)))
  let L : V ≃ V := Equiv.ofBijective l ⟨il,Finite.surjective_of_injective il⟩
  let R : W ≃ W := Equiv.ofBijective r ⟨ir,Finite.surjective_of_injective ir⟩
  refine ⟨⟨L, ?_, ?_⟩, ⟨R, ?_, ?_⟩, hl, hr⟩
  · intro v
    have hh := f.parent_eq (.inl v)
    change (a'.forest.sum b'.forest).par (f.equiv (.inl v)) = f.equiv (.inl (a.par v)) at hh
    rw [hl,hl] at hh
    exact Sum.inl.inj hh
  · intro v
    have hh := f.color_eq (.inl v)
    rw [hl] at hh
    exact hh
  · intro w
    have hh := f.parent_eq (.inr w)
    change (a'.forest.sum b'.forest).par (f.equiv (.inr w)) = f.equiv (.inr (b.par w)) at hh
    rw [hr,hr] at hh
    exact Sum.inr.inj hh
  · intro w
    have hh := f.color_eq (.inr w)
    rw [hr] at hh
    exact hh

end A255517Certificate.ParentForest

open Filter Topology Set

namespace A255517Certificate

/-- Reindex positive-size counts so that grafting with a fixed overhead becomes
ordinary supermultiplicativity. For small indices the artificial count is one. -/
private def padded (A : ℕ → ℕ) (c n : ℕ) : ℕ :=
  if c < n then A (n - c) else 1

/-- The overhead can be arbitrary; the A255517 construction uses five vertices. -/
theorem root_limit_of_grafting (A : ℕ → ℕ) (c : ℕ)
    (positive : ∀ n, 0 < n → 0 < A n)
    (mono : ∀ n m, 0 < n → n ≤ m → A n ≤ A m)
    (graft : ∀ n m, 0 < n → 0 < m → A n * A m ≤ A (n + m + c))
    (C : ℝ) (hC : 0 ≤ C)
    (bound : ∀ n : ℕ, 0 < n → Real.log (A n) ≤ n * C) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n : ℕ => (A n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 d) := by
  let b := padded A c
  have bp (n : ℕ) : 0 < b n := by
    dsimp [b, padded]
    split_ifs with h
    · exact positive _ (by omega)
    · decide
  have bm (n m : ℕ) (hnm : n ≤ m) : b n ≤ b m := by
    dsimp [b, padded]
    split_ifs with hn hm hm
    · exact mono _ _ (by omega) (by omega)
    · omega
    · exact positive _ (by omega)
    · rfl
  have bmul (n m : ℕ) : b n * b m ≤ b (n + m) := by
    by_cases hn : c < n
    · by_cases hm : c < m
      · have hnm : c < n + m := by omega
        simp only [b, padded, if_pos hn, if_pos hm, if_pos hnm]
        have h := graft (n-c) (m-c) (by omega) (by omega)
        convert h using 2
        omega
      · have he : b m = 1 := by simp [b, padded, hm]
        simpa only [he, mul_one] using bm n (n+m) (by omega)
    · have he : b n = 1 := by simp [b, padded, hn]
      simpa only [he, one_mul] using bm m (n+m) (by omega)
  let u : ℕ → ℝ := fun n => -Real.log (b n)
  have sub : Subadditive u := by
    intro n m
    have h : (b n : ℝ) * b m ≤ b (n + m) := by exact_mod_cast bmul n m
    have hp (i : ℕ) : (0 : ℝ) < b i := by exact_mod_cast bp i
    have hl := Real.log_le_log (mul_pos (hp n) (hp m)) h
    rw [Real.log_mul (hp n).ne' (hp m).ne'] at hl
    dsimp [u]
    linarith
  have bd : BddBelow (range fun n : ℕ => u n / n) := by
    use -C
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simpa [hn] using hC
    have np : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (le_div_iff₀ np).2
    by_cases hc : c < n
    · have hh := bound (n-c) (by omega)
      have hle : ((n-c : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n c
      have hu : u n = -Real.log (A (n-c)) := by simp [u, b, padded, hc]
      rw [hu]
      nlinarith [mul_le_mul_of_nonneg_right hle hC]
    · simp [u, b, padded, hc]
      positivity
  have hshift : Tendsto (fun n : ℕ => n + c) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n hn => by omega
  have logShift : Tendsto (fun n : ℕ => Real.log (A n) / ((n : ℝ) + c))
      atTop (𝓝 (-sub.lim)) := by
    apply ((sub.tendsto_lim bd).comp hshift).neg.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he : c < n+c := by omega
    simp [u, b, padded, he, neg_div]
  have ratio : Tendsto (fun n : ℕ => ((n : ℝ) + c) / n) atTop (𝓝 1) := by
    have hz : Tendsto (fun n : ℕ => (c : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hz
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div, div_self (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  have logLimit : Tendsto (fun n : ℕ => Real.log (A n) / n) atTop (𝓝 (-sub.lim)) := by
    have h := logShift.mul ratio
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have np : 0 < (n : ℝ) := by exact_mod_cast hn
    have hp : (n : ℝ) + c ≠ 0 := by positivity
    field_simp
  refine ⟨Real.exp (-sub.lim), Real.exp_pos _, ?_⟩
  apply (Real.continuous_exp.continuousAt.tendsto.comp logLimit).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0 : ℝ) < A n := by exact_mod_cast positive n hn
  simp [Real.rpow_def_of_pos hp, div_eq_mul_inv]

/-- Positive counts and a fixed-overhead gluing suffice. Taking prefix maxima
removes the monotonicity hypothesis: a small tree can be padded to any size
at least c+1 larger than itself. -/
theorem root_limit_of_grafting_only (A : ℕ → ℕ) (c : ℕ)
    (positive : ∀ n, 0 < n → 0 < A n)
    (graft : ∀ n m, 0 < n → 0 < m → A n * A m ≤ A (n+m+c))
    (C : ℝ) (hC : 0 ≤ C)
    (bound : ∀ n : ℕ, 0 < n → Real.log (A n) ≤ n * C) :
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun n : ℕ => (A n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 d) := by
  let B (n : ℕ) := (Finset.Icc 1 n).sup A
  have major {i n : ℕ} (hi : 0 < i) (hin : i ≤ n) : A i ≤ B n :=
    Finset.le_sup (f := A) (Finset.mem_Icc.mpr ⟨hi, hin⟩)
  have witness (n : ℕ) (hn : 0 < n) : ∃ i, 0 < i ∧ i ≤ n ∧ B n = A i := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 n)
      ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ A
    exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, he⟩
  have bp (n : ℕ) (hn : 0 < n) := (positive n hn).trans_le (major hn (le_refl n))
  have bm (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) : B n ≤ B m := by
    obtain ⟨i, hi, hin, he⟩ := witness n hn
    exact he ▸ major hi (hin.trans hnm)
  have bg (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : B n * B m ≤ B (n+m+c) := by
    obtain ⟨i, hi, hin, he⟩ := witness n hn
    obtain ⟨j, hj, hjm, hf⟩ := witness m hm
    rw [he,hf]
    exact (graft i j hi hj).trans (major (by omega) (by omega))
  have bb (n : ℕ) (hn : 0 < n) : Real.log (B n) ≤ n * C := by
    obtain ⟨i, hi, hin, he⟩ := witness n hn
    rw [he]
    exact (bound i hi).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hin) hC)
  obtain ⟨d, hd, hlim⟩ := root_limit_of_grafting B c bp bm bg C hC bb
  have pad (n : ℕ) (hn : 0 < n) : B n ≤ A (n+(c+1)) := by
    obtain ⟨i, hi, hin, he⟩ := witness n hn
    let j := n+1-i
    have hj : 0 < j := by dsimp [j]; omega
    have one := Nat.mul_le_mul_left (A i) (positive j hj)
    rw [Nat.mul_one] at one
    have indices : i+j+c = n+(c+1) := by dsimp [j]; omega
    rw [he, ← indices]
    exact one.trans (graft i j hi hj)
  let s := c+1
  have hshift : Tendsto (fun n : ℕ => n+s) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n hn => by omega
  have z : Tendsto (fun n : ℕ => (s : ℝ) / ((n+s : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hshift)
  have rat : Tendsto (fun n : ℕ => (n : ℝ) / (n+s : ℕ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub z
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
    ring
  have lower : Tendsto (fun n : ℕ => (B n : ℝ) ^ (1 / (n+s : ℕ) : ℝ)) atTop (𝓝 d) := by
    have h := hlim.rpow rat (Or.inl hd.ne')
    rw [Real.rpow_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ B n)]
    congr 1
    field_simp
  refine ⟨d, hd, (tendsto_add_atTop_iff_nat s).mp ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower (hlim.comp hshift)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast pad n hn) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hns : 0 < n+s := by omega
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast major hns (le_refl _)) (by positivity)


end A255517Certificate

open OMA.S_oeis_a255517 Filter Topology

namespace A255517Certificate

/-- A differently colored root at the end of a path on every positive number
of vertices witnesses positivity even when only one non-root color exists. -/
theorem count_positive {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : 0 < A n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let p (v : Fin (m+1)) : Fin (m+1) := ⟨v.val - 1, by have := v.isLt; omega⟩
  have h0 : p 0 = 0 := by apply Fin.ext; simp [p]
  have hd (v : Fin (m+1)) (hv : v ≠ 0) : (p v).val + 1 = v.val := by
    have h : v.val ≠ 0 := by
      intro h
      exact hv (Fin.ext h)
    dsimp [p]
    omega
  let t : Presentation (m+1) k := {
    graph := parentGraph p
    tree := isTree_parentGraph 0 p Fin.val h0 (fun v hv => by have := hd v hv; omega)
    root := 0
    color := fun v => if v = 0 then none else some ⟨0, hk⟩
    uncolored := by intro v; by_cases h : v = 0 <;> simp [h] }
  have rigid : Rigid t := by
    intro q hroot _ hadj v
    let f : (parentGraph p) ≃g (parentGraph p) := { toEquiv := q, map_rel_iff' := hadj _ _ }
    exact Fin.ext (level_iso h0 h0 (d := Fin.val) (e := Fin.val) rfl rfl hd hd f hroot v)
  rw [A_eq_card_classes]
  have : Nonempty (TreeClass (m+1) k) := ⟨Quotient.mk _ ⟨t, rigid⟩⟩
  exact Nat.card_pos

/-- One graft injection with any fixed cost is sufficient for the exact
fixed-color limit. No monotonicity of the actual counts is assumed. -/
theorem inner_limit_of_class_grafting {k : ℕ} (hk : 0 < k) (c : ℕ)
    (graft : ∀ n m, 0 < n → 0 < m → A n k * A m k ≤ A (n + m + c) k) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun n : ℕ => (A n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 d) := by
  let base := (k : ℝ) * Real.exp 1
  have hb : 1 ≤ base := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast hk
    · exact Real.one_le_exp (by norm_num)
  apply root_limit_of_grafting_only _ c (fun n hn => count_positive hn hk) graft
    (Real.log base) (Real.log_nonneg hb)
  intro n hn
  have hp : (0 : ℝ) < A n k := by exact_mod_cast count_positive hn hk
  have h := Real.log_le_log hp (count_upper_exp (n := n) hk)
  simpa [base, Real.log_pow] using h


end A255517Certificate

open OMA.S_oeis_a255517 Filter Topology
namespace A255517Certificate

/-- The larger branch receives an extra unary root before the pair is planted. -/
noncomputable def graftLarge {V W : Type} {k} (c : Fin k) (a : ParentTree V k) (b : ParentTree W k) :
    ParentTree (Option (Option V ⊕ W)) k :=
  (((a.forest.plant c).forest).sum b.forest).plant c

private def BranchSplit : Prop :=
  ∀ {V W : Type} [Finite V] [Finite W] {k : ℕ}
    {a a' : ParentTree V k} {b b' : ParentTree W k},
    Nat.card V ≠ Nat.card W →
    ∀ f : ParentForest.Iso (a.forest.sum b.forest) (a'.forest.sum b'.forest),
    ∃ (l : ParentForest.Iso a.forest a'.forest) (r : ParentForest.Iso b.forest b'.forest),
      (∀v, f.equiv (.inl v) = .inl (l.equiv v)) ∧
      (∀w, f.equiv (.inr w) = .inr (r.equiv w))

private theorem rigid_unary {V : Type} [Finite V] {k} {a : ParentTree V k}
    (ha : ModelRigid a.model) (c : Fin k) : ModelRigid (a.forest.plant c).model := by
  intro f v
  cases v with
  | none => exact f.root_eq
  | some v =>
    have h := ha (ParentForest.unplant f).treeIso v
    exact (ParentForest.unplant_apply f v).trans (congrArg some h)

private theorem graft_rigid (split : BranchSplit) {V W : Type} [Finite V] [Finite W] {k}
    {a : ParentTree V k} {b : ParentTree W k} (c : Fin k)
    (ha : ModelRigid a.model) (hb : ModelRigid b.model) (hn : Nat.card (Option V) ≠ Nat.card W) :
    ModelRigid (graftLarge c a b).model := by
  intro f x
  cases x with
  | none => exact f.root_eq
  | some u =>
    let g := ParentForest.unplant f
    obtain ⟨l, r, hl, hr⟩ := split hn g
    rw [ParentForest.unplant_apply f]
    apply congrArg some
    cases u with
    | inl v => exact (hl v).trans (congrArg Sum.inl (rigid_unary ha c l.treeIso v))
    | inr w => exact (hr w).trans (congrArg Sum.inr (hb r.treeIso w))

private theorem recover_graft (split : BranchSplit) {V W : Type} [Finite V] [Finite W] {k}
    {a a' : ParentTree V k} {b b' : ParentTree W k} {c : Fin k}
    (hn : Nat.card (Option V) ≠ Nat.card W)
    (f : ModelIso (graftLarge c a b).model (graftLarge c a' b').model) :
    Nonempty (ModelIso a.model a'.model) ∧ Nonempty (ModelIso b.model b'.model) := by
  obtain ⟨l, r, _, _⟩ := split hn (ParentForest.unplant f)
  exact ⟨⟨(ParentForest.unplant l.treeIso).treeIso⟩, ⟨r.treeIso⟩⟩

private noncomputable def chosen {n k} (q : TreeClass n k) := ParentTree.ofPresentation q.out.val

private theorem rigid_chosen {n k} (q : TreeClass n k) : ModelRigid (chosen q).model :=
  (ParentTree.ofPresentationIso _).rigid ((rigid_iff_model _).1 q.out.property)

private theorem equal_chosen {n k} {a b : TreeClass n k}
    (f : ModelIso (chosen a).model (chosen b).model) : a = b := by
  let g := (((ParentTree.ofPresentationIso a.out.val).trans f).trans
    (ParentTree.ofPresentationIso b.out.val).symm)
  have h := class_eq_of_iso (e := Equiv.refl (Fin n)) (e' := Equiv.refl (Fin n))
    (ha := (rigid_iff_model _).1 a.out.property) (hb := (rigid_iff_model _).1 b.out.property) g
  change Quotient.mk _ a.out = Quotient.mk _ b.out at h
  simpa only [Quotient.out_eq] using h

private theorem graft_card_large (split : BranchSplit) {n m k : ℕ} (hmn : m ≤ n) (hk : 0 < k) :
    A n k * A m k ≤ A (n + m + 2) k := by
  classical
  let c : Fin k := ⟨0, hk⟩
  let e : Option (Option (Fin n) ⊕ Fin m) ≃ Fin (n+m+2) :=
    Fintype.equivFinOfCardEq (by simp; omega)
  have hsize : Nat.card (Option (Fin n)) ≠ Nat.card (Fin m) := by
    simp [Nat.card_eq_fintype_card]; omega
  let F (z : TreeClass n k × TreeClass m k) : TreeClass (n+m+2) k :=
    classOfModel e (graftLarge c (chosen z.1) (chosen z.2)).model
      (graft_rigid split c (rigid_chosen _) (rigid_chosen _) hsize)
  have inj : Function.Injective F := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ H
    obtain ⟨f⟩ := iso_of_class_eq H
    obtain ⟨⟨l⟩, ⟨r⟩⟩ := recover_graft split hsize f
    exact Prod.ext (equal_chosen l) (equal_chosen r)
  simpa only [A_eq_card_classes, Nat.card_prod] using Nat.card_le_card_of_injective F inj

private theorem graft_card (split : BranchSplit) {k} (hk : 0 < k) (n m : ℕ) :
    A n k * A m k ≤ A (n+m+2) k := by
  rcases le_total m n with h|h
  · exact graft_card_large split h hk
  · simpa only [Nat.mul_comm, Nat.add_comm m n] using graft_card_large split h hk

private theorem solve_with_split (split : BranchSplit) :
    ∃ d : ℕ → ℝ,
      (∀ k : ℕ, 0 < k → Tendsto (fun n : ℕ => (A n k : ℝ) ^ (1 / (n : ℝ)))
        atTop (𝓝 (d k))) ∧
      Tendsto (fun k : ℕ => d k / ((k : ℝ) * Real.exp 1)) atTop (𝓝 1) := by
  classical
  have exists_d (k : ℕ) (hk : 0 < k) := inner_limit_of_class_grafting hk 2
    (fun n m _ _ => graft_card split hk n m)
  let d (k : ℕ) := if hk : 0 < k then (exists_d k hk).choose else 1
  have inner (k : ℕ) (hk : 0 < k) : Tendsto
      (fun n : ℕ => (A n k : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 (d k)) := by
    simpa [d, hk] using (exists_d k hk).choose_spec.2
  exact ⟨d, inner, outer_limit_of_inner d inner⟩

end A255517Certificate

/-- Kotešovec's growth conjecture for the original rigid colored rooted trees. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a255517.main := by
  apply A255517Certificate.solve_with_split
  intro V W _ _ k a a' b b' hn f
  exact A255517Certificate.ParentForest.split_unequal hn f
