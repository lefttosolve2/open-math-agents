import Mathlib

/-!
# OEIS A341941: alternating counts of unlabeled even graphs

Peter Luschny's conjecture. Sources: https://oeis.org/A341941 and
https://oeis.org/A263626.

Graphs are binary functions on unordered distinct pairs of vertices.
A cut toggles precisely those pairs whose endpoint labels differ. The
switching group acts by relabeling vertices and toggling a cut. A switching
class is self-complementary when it contains the complement of a representative.

A graph has even degree at each vertex exactly when its dot product with
every cut vanishes. For a singleton vertex label the dot product is that
vertex's degree modulo two, and all vertex labelings are sums of singleton
labelings. Taking permutation orbits then counts the unlabeled graphs.
-/

namespace OMA.S_oeis_a341941

open scoped Classical Sym2
open MulAction

abbrev GraphVector (E : Type*) := E → ZMod 2

section DotProduct
variable {E : Type*} [Fintype E]

def dot (h x : GraphVector E) : ZMod 2 := ∑ i, h i * x i

theorem dot_comm (h x : GraphVector E) : dot h x = dot x h := by
  simp only [dot, mul_comm]

end DotProduct

variable {α : Type*}

abbrev Edge (α : Type*) := {e : Sym2 α // ¬ e.IsDiag}
abbrev Labels (α : Type*) := α → ZMod 2

def edgePerm (p : Equiv.Perm α) : Equiv.Perm (Edge α) where
  toFun e := ⟨e.1.map p, fun h => e.2 ((Sym2.isDiag_map p.injective).mp h)⟩
  invFun e := ⟨e.1.map p.symm, fun h => e.2 ((Sym2.isDiag_map p.symm.injective).mp h)⟩
  left_inv e := by
    apply Subtype.ext
    change Sym2.map p.symm (Sym2.map p e.1) = e.1
    rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id]
    rfl
  right_inv e := by
    apply Subtype.ext
    change Sym2.map p (Sym2.map p.symm e.1) = e.1
    rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id]
    rfl

@[simp] theorem edgePerm_one (e : Edge α) : edgePerm (1 : Equiv.Perm α) e = e := by
  apply Subtype.ext
  change Sym2.map id e.1 = e.1
  simp

theorem edgePerm_mul (p q : Equiv.Perm α) (e : Edge α) :
    edgePerm (p * q) e = edgePerm p (edgePerm q e) := by
  apply Subtype.ext
  change Sym2.map (p ∘ q) e.1 = Sym2.map p (Sym2.map q e.1)
  rw [Sym2.map_map]

def relabel (p : Equiv.Perm α) : GraphVector (Edge α) ≃+ GraphVector (Edge α) where
  toFun x e := x (edgePerm p.symm e)
  invFun x e := x (edgePerm p e)
  left_inv x := by
    funext e
    change x ((edgePerm p).symm (edgePerm p e)) = x e
    rw [Equiv.symm_apply_apply]
  right_inv x := by
    funext e
    change x (edgePerm p ((edgePerm p).symm e)) = x e
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl

@[simp] theorem relabel_one (x : GraphVector (Edge α)) :
    relabel (1 : Equiv.Perm α) x = x := by
  funext e
  change x (edgePerm 1 e) = x e
  rw [edgePerm_one]

theorem relabel_mul (p q : Equiv.Perm α) (x : GraphVector (Edge α)) :
    relabel (p * q) x = relabel p (relabel q x) := by
  funext e
  change x (edgePerm (q.symm * p.symm) e) = x (edgePerm q.symm (edgePerm p.symm e))
  rw [edgePerm_mul]

def relabelVertices (p : Equiv.Perm α) : MulAut (Multiplicative (Labels α)) where
  toFun t := Multiplicative.ofAdd (fun i => t.toAdd (p.symm i))
  invFun t := Multiplicative.ofAdd (fun i => t.toAdd (p i))
  left_inv t := by
    change Multiplicative.ofAdd (fun i => t.toAdd (p.symm (p i))) = t
    simp
  right_inv t := by
    change Multiplicative.ofAdd (fun i => t.toAdd (p (p.symm i))) = t
    simp
  map_mul' _ _ := rfl

def vertexPermHom : Equiv.Perm α →* MulAut (Multiplicative (Labels α)) where
  toFun := relabelVertices
  map_one' := rfl
  map_mul' _ _ := rfl

private def endpointSum (t : Labels α) : Sym2 α → ZMod 2 :=
  Sym2.lift ⟨fun a b => t a + t b, fun _ _ => add_comm _ _⟩

def cut : Labels α →+ GraphVector (Edge α) where
  toFun t e := endpointSum t e.1
  map_zero' := by
    funext e
    change endpointSum 0 e.1 = 0
    induction e.1 using Sym2.inductionOn with
    | _ a b => rfl
  map_add' t s := by
    funext e
    change endpointSum (t+s) e.1 = endpointSum t e.1 + endpointSum s e.1
    induction e.1 using Sym2.inductionOn with
    | _ a b =>
      change (t a + s a) + (t b + s b) = (t a + t b) + (s a + s b)
      abel

theorem relabel_cut (p : Equiv.Perm α) (t : Labels α) :
    relabel p (cut t) = cut ((relabelVertices p (Multiplicative.ofAdd t)).toAdd) := by
  funext e
  change endpointSum t (e.1.map p.symm) = endpointSum (fun i => t (p.symm i)) e.1
  induction e.1 using Sym2.inductionOn with
  | _ a b => rfl

variable [Fintype α] [DecidableEq α]

abbrev Graph (α : Type*) := GraphVector (Edge α)
abbrev SwitchGroup (α : Type*) :=
  SemidirectProduct (Multiplicative (Labels α)) (Equiv.Perm α) vertexPermHom

noncomputable instance : Fintype (SwitchGroup α) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

instance : MulAction (SwitchGroup α) (Graph α) where
  smul g x := relabel g.right x + cut g.left.toAdd
  one_smul x := by
    change relabel 1 x + cut 0 = x
    simp
  mul_smul g h x := by
    change relabel (g.right * h.right) x +
        cut (g.left.toAdd + (vertexPermHom g.right h.left).toAdd) =
      relabel g.right (relabel h.right x + cut h.left.toAdd) + cut g.left.toAdd
    rw [relabel_mul, map_add, map_add, relabel_cut]
    abel

def allEdges : Graph α := fun _ => 1

def complement (x : Graph α) : Graph α := x + allEdges

theorem dot_relabel (p : Equiv.Perm α) (h x : Graph α) :
    dot h (relabel p x) = dot (relabel p.symm h) x := by
  unfold dot
  apply Fintype.sum_equiv (edgePerm p.symm)
  intro e
  change h e * x (edgePerm p.symm e) =
    h (edgePerm p (edgePerm p.symm e)) * x (edgePerm p.symm e)
  rw [← edgePerm_mul]
  rw [show p * p.symm = 1 from mul_inv_cancel p, edgePerm_one]

abbrev EvenGraph (α : Type*) [Fintype α] [DecidableEq α] :=
  {x : Graph α // ∀ t, dot x (cut t) = 0}

instance : MulAction (Equiv.Perm α) (EvenGraph α) where
  smul p x := ⟨relabel p x.1, fun t => by
    rw [dot_comm, dot_relabel, relabel_cut, dot_comm]
    exact x.2 _⟩
  one_smul x := Subtype.ext (relabel_one x.1)
  mul_smul p q x := Subtype.ext (relabel_mul p q x.1)

abbrev SwitchingClasses (α : Type*) [Fintype α] [DecidableEq α] :=
  orbitRel.Quotient (SwitchGroup α) (Graph α)

abbrev EvenClasses (α : Type*) [Fintype α] [DecidableEq α] :=
  orbitRel.Quotient (Equiv.Perm α) (EvenGraph α)

noncomputable instance : Fintype (SwitchingClasses α) := Fintype.ofFinite _
noncomputable instance : Fintype (EvenClasses α) := Fintype.ofFinite _

abbrev orbitClass {G X : Type*} [Group G] [MulAction G X] (x : X) :
    orbitRel.Quotient G X := @Quotient.mk'' X (orbitRel G X) x

def SelfComplementary (q : SwitchingClasses α) : Prop :=
  orbitClass (G := SwitchGroup α) (complement q.out) = q

noncomputable def numberSelfComplementary (α : Type*) [Fintype α] [DecidableEq α] : ℕ :=
  Fintype.card {q : SwitchingClasses α // SelfComplementary q}

def edgeCount (x : Graph α) : ℕ := (Finset.univ.filter (fun e => x e ≠ 0)).card

noncomputable def rowEntry (n k : ℕ) : ℕ :=
  Fintype.card {q : EvenClasses (Fin n) // edgeCount q.out.1 = k}

def Conjecture : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range (n.choose 2 + 1), (-1 : ℤ)^k * (rowEntry n k : ℤ)) =
    (numberSelfComplementary (Fin n) : ℤ)

theorem main : Conjecture := by
  sorry

end OMA.S_oeis_a341941
