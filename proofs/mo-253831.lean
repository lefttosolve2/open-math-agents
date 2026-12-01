import OMAStatements.S_mo_253831
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Disjoint
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
Correctness and output bounds for MathOverflow 253831.

The state stores a basis with both root boundary coordinates zero, together
with one active vector. The active coordinate is either the value at the
root or the sum of its neighbors. Grafting enforces one scalar equation
at the new child root. When both active directions contribute to the new
boundary sum, keep the shorter support and emit the difference of the two.

The invariant is the size of all closed rows plus twice the active support.
It is at most twice the number of vertices. The proof also identifies the
actual signed rows written by the executable program with the semantic
basis and counts the work of expanding them, including repeated visits.
-/

namespace OMA.S_mo_253831

def rootValue : (t : Tree) → Val t → ℚ
  | .leaf, x => x ()
  | .graft p _, x => rootValue p (fun i => x (.inl i))

def rootSum : (t : Tree) → Val t → ℚ
  | .leaf, _ => 0
  | .graft p c, x => rootSum p (fun i => x (.inl i)) + rootValue c (fun i => x (.inr i))

def passive : (t : Tree) → Val t → Prop
  | .leaf, _ => True
  | .graft p c, x => passive p (fun i => x (.inl i)) ∧ passive c (fun i => x (.inr i)) ∧
      rootSum c (fun i => x (.inr i)) + rootValue p (fun i => x (.inl i)) = 0

def kernel (t : Tree) (x : Val t) : Prop := passive t x ∧ rootSum t x = 0

end OMA.S_mo_253831

namespace OMA.S_mo_253831



def Mode.v : Mode → ℚ → ℚ
  | .V, a => a
  | .S, _ => 0

def Mode.s : Mode → ℚ → ℚ
  | .V, _ => 0
  | .S, a => a



namespace Step

def pm : Step → Mode
  | .vv | .vs => .V
  | .svP | .svC | .ss => .S

def cm : Step → Mode
  | .vv | .svP | .svC => .V
  | .vs | .ss => .S



def Extra : Step → Type
  | .svP | .svC => Unit
  | .vv | .vs | .ss => Empty

instance extraFintype : (z : Step) → Fintype z.Extra
  | .svP | .svC => inferInstanceAs (Fintype Unit)
  | .vv | .vs | .ss => inferInstanceAs (Fintype Empty)

def active : Step → ℚ × ℚ
  | .vv | .svC => (0, 1)
  | .vs => (1, -1)
  | .svP | .ss => (1, 0)

def delta : (z : Step) → z.Extra → ℚ × ℚ
  | .svP, _ => (-1, 1)
  | .svC, _ => (1, -1)
  | .vv, e | .vs, e | .ss, e => nomatch e

def apply (z : Step) (d : z.Extra → ℚ) (a : ℚ) : ℚ × ℚ :=
  ((∑ i, d i * (z.delta i).1) + a * z.active.1,
   (∑ i, d i * (z.delta i).2) + a * z.active.2)

@[simp] theorem apply_vv (d : vv.Extra → ℚ) (a : ℚ) :
    vv.apply d a = (0, a) := by
  rw [apply]
  change (0 + a * 0, 0 + a * 1) = _
  simp

@[simp] theorem apply_vs (d : vs.Extra → ℚ) (a : ℚ) :
    vs.apply d a = (a, -a) := by
  rw [apply]
  change (0 + a * 1, 0 + a * (-1)) = _
  simp

@[simp] theorem apply_ss (d : ss.Extra → ℚ) (a : ℚ) :
    ss.apply d a = (a, 0) := by
  rw [apply]
  change (0 + a * 1, 0 + a * 0) = _
  simp

@[simp] theorem apply_svP (d : svP.Extra → ℚ) (a : ℚ) :
    svP.apply d a = (a - d (), d ()) := by
  change ((∑ i : Unit, d i * (-1)) + a * 1, (∑ i : Unit, d i * 1) + a * 0) = _
  simp [sub_eq_add_neg, add_comm]
  exact Finset.sum_singleton _ _

@[simp] theorem apply_svC (d : svC.Extra → ℚ) (a : ℚ) :
    svC.apply d a = (d (), a - d ()) := by
  change ((∑ i : Unit, d i * 1) + a * 0, (∑ i : Unit, d i * (-1)) + a * 1) = _
  simp [sub_eq_add_neg, add_comm]
  exact Finset.sum_singleton _ _

theorem laws (z : Step) (d : z.Extra → ℚ) (a : ℚ) :
    let w := z.apply d a
    z.cm.s w.2 + z.pm.v w.1 = 0 ∧
      z.pm.v w.1 = z.om.v a ∧ z.pm.s w.1 + z.cm.v w.2 = z.om.s a := by
  cases z <;> simp [pm, cm, om, Mode.s, Mode.v]

/-- Recover the free coordinates from the old active coefficients. -/
def decode : (z : Step) → ℚ × ℚ → (z.Extra → ℚ) × ℚ
  | .vv, w => (Empty.elim, w.2)
  | .vs, w => (Empty.elim, w.1)
  | .svP, w => (fun _ => w.2, w.1 + w.2)
  | .svC, w => (fun _ => w.1, w.1 + w.2)
  | .ss, w => (Empty.elim, w.1)

theorem decode_apply (z : Step) (d : z.Extra → ℚ) (a : ℚ) :
    z.decode (z.apply d a) = (d, a) := by
  cases z <;> apply Prod.ext
  all_goals first
    | (funext i; cases i <;> simp [decode])
    | simp [decode]

theorem onto (z : Step) (u v : ℚ) (h : z.cm.s v + z.pm.v u = 0) :
    ∃ d a, z.apply d a = (u, v) := by
  refine ⟨(z.decode (u,v)).1, (z.decode (u,v)).2, ?_⟩
  cases z <;> simp [decode, pm, cm, Mode.s, Mode.v] at h ⊢
  case vv => exact (apply_vv Empty.elim v).trans (Prod.ext h.symm rfl)
  case vs =>
    exact (apply_vs Empty.elim u).trans
      (Prod.ext rfl (neg_eq_of_add_eq_zero_right (add_comm v u ▸ h)))
  case ss => exact (apply_ss Empty.elim u).trans (Prod.ext rfl h.symm)

theorem oneToOne (z : Step) (d : z.Extra → ℚ) (a : ℚ) (d' : z.Extra → ℚ) (a' : ℚ)
    (h : z.apply d a = z.apply d' a') : d = d' ∧ a = a' := by
  have he := congrArg z.decode h
  rw [decode_apply, decode_apply] at he
  exact Prod.mk.inj he

end Step
end OMA.S_mo_253831

namespace OMA.S_mo_253831

open scoped BigOperators

structure Frame (t : Tree) where
  I : Type
  [finI : Fintype I]
  row : I → Val t
  act : Val t
  mode : Mode
  size : ℕ

instance frameIndexFintype {t : Tree} (F : Frame t) : Fintype F.I := F.finI

def Frame.eval {t : Tree} (F : Frame t) (k : F.I → ℚ) (a : ℚ) : Val t :=
  fun j => (∑ i, k i * F.row i j) + a * F.act j

structure Frame.OK {t : Tree} (F : Frame t) : Prop where
  sound (k : F.I → ℚ) (a : ℚ) :
    passive t (F.eval k a) ∧ rootValue t (F.eval k a) = F.mode.v a ∧
      rootSum t (F.eval k a) = F.mode.s a
  onto (x : Val t) : passive t x → ∃ k a, F.eval k a = x
  inj (k : F.I → ℚ) (a : ℚ) (k' : F.I → ℚ) (a' : ℚ) :
    F.eval k a = F.eval k' a' → k = k' ∧ a = a'

def leafFrame : Frame .leaf where
  I := Empty
  row := Empty.elim
  act := fun _ => 1
  mode := .V
  size := 1

theorem leafEval (k : leafFrame.I → ℚ) (a : ℚ) (j : Tree.leaf.Vertex) :
    leafFrame.eval k a j = a := by
  change (∑ i : Empty, k i * _) + a * 1 = a
  simp

theorem leafOK : leafFrame.OK where
  sound := by intro k a; exact ⟨True.intro, leafEval k a (), rfl⟩
  onto := by
    intro x _
    refine ⟨Empty.elim, x (), ?_⟩
    funext i
    cases i
    exact leafEval _ _ _
  inj := by
    intro k a k' a' h
    exact ⟨funext (fun i => nomatch i), (leafEval k a ()).symm.trans ((congrFun h ()).trans (leafEval k' a' ()))⟩

def scaledPair {p c : Tree} (x : Val p) (y : Val c) (w : ℚ × ℚ) : Val (.graft p c) :=
  Sum.elim (fun j => w.1 * x j) (fun j => w.2 * y j)

def Step.activeSize : Step → ℕ → ℕ → ℕ
  | .vv, _, c | .svC, _, c => c
  | .vs, p, c => p + c
  | .svP, p, _ | .ss, p, _ => p

def graftFrame {p c : Tree} (P : Frame p) (C : Frame c) (z : Step) : Frame (.graft p c) where
  I := (P.I ⊕ C.I) ⊕ z.Extra
  row := Sum.elim (Sum.elim (fun i => Sum.elim (P.row i) (fun _ => 0))
      (fun i => Sum.elim (fun _ => 0) (C.row i)))
    (fun i => scaledPair P.act C.act (z.delta i))
  act := scaledPair P.act C.act z.active
  mode := z.om
  size := z.activeSize P.size C.size

def graftLeft {p c : Tree} {P : Frame p} {C : Frame c} {z : Step}
    (k : (graftFrame P C z).I → ℚ) (i : P.I) := k (.inl (.inl i))
def graftRight {p c : Tree} {P : Frame p} {C : Frame c} {z : Step}
    (k : (graftFrame P C z).I → ℚ) (i : C.I) := k (.inl (.inr i))
def graftDelta {p c : Tree} {P : Frame p} {C : Frame c} {z : Step}
    (k : (graftFrame P C z).I → ℚ) (i : z.Extra) := k (.inr i)

theorem graftEvalLeft {p c : Tree} (P : Frame p) (C : Frame c) (z : Step)
    (k : (graftFrame P C z).I → ℚ) (a : ℚ) :
    (fun j => (graftFrame P C z).eval k a (.inl j)) =
      P.eval (graftLeft k) (z.apply (graftDelta k) a).1 := by
  funext j
  change (∑ i : (P.I ⊕ C.I) ⊕ z.Extra, k i * (graftFrame P C z).row i (.inl j)) +
    a * (graftFrame P C z).act (.inl j) = _
  simp [Frame.eval, graftFrame, scaledPair, Sum.elim, Fintype.sum_sum_type,
    Step.apply, graftLeft, graftDelta, add_mul, Finset.sum_mul, mul_assoc, add_assoc]

theorem graftEvalRight {p c : Tree} (P : Frame p) (C : Frame c) (z : Step)
    (k : (graftFrame P C z).I → ℚ) (a : ℚ) :
    (fun j => (graftFrame P C z).eval k a (.inr j)) =
      C.eval (graftRight k) (z.apply (graftDelta k) a).2 := by
  funext j
  change (∑ i : (P.I ⊕ C.I) ⊕ z.Extra, k i * (graftFrame P C z).row i (.inr j)) +
    a * (graftFrame P C z).act (.inr j) = _
  simp [Frame.eval, graftFrame, scaledPair, Sum.elim, Fintype.sum_sum_type,
    Step.apply, graftRight, graftDelta, add_mul, Finset.sum_mul, mul_assoc, add_assoc]

theorem graftOK {p c : Tree} {P : Frame p} {C : Frame c} (z : Step)
    (hp : P.mode = z.pm) (hc : C.mode = z.cm) (hP : P.OK) (hC : C.OK) :
    (graftFrame P C z).OK where
  sound := by
    intro k a
    obtain ⟨p₁,p₂,p₃⟩ := hP.sound (graftLeft k) (z.apply (graftDelta k) a).1
    obtain ⟨c₁,c₂,c₃⟩ := hC.sound (graftRight k) (z.apply (graftDelta k) a).2
    have h := z.laws (graftDelta k) a
    simp only [passive, rootValue, rootSum, graftEvalLeft, graftEvalRight]
    exact ⟨⟨p₁,c₁, by simpa only [c₃,p₂,hp,hc] using h.1⟩,
      by rw [p₂,hp]; exact h.2.1, by rw [p₃,c₂,hp,hc]; exact h.2.2⟩
  onto := by
    intro x hx
    obtain ⟨hkP,hkC,he⟩ := hx
    obtain ⟨k,u,hu⟩ := hP.onto _ hkP
    obtain ⟨l,v,hv⟩ := hC.onto _ hkC
    have he' : z.cm.s v + z.pm.v u = 0 := by
      rw [← hc, ← hp, ← (hC.sound l v).2.2, ← (hP.sound k u).2.1, hu, hv]
      exact he
    obtain ⟨d,a,ha⟩ := z.onto u v he'
    let f : (graftFrame P C z).I → ℚ := Sum.elim (Sum.elim k l) d
    refine ⟨f,a,?_⟩
    funext j
    cases j with
    | inl i =>
      have h := congrFun (graftEvalLeft P C z f a) i
      change (graftFrame P C z).eval f a (.inl i) = P.eval k (z.apply d a).1 i at h
      rw [ha] at h
      exact h.trans (congrFun hu i)
    | inr i =>
      have h := congrFun (graftEvalRight P C z f a) i
      change (graftFrame P C z).eval f a (.inr i) = C.eval l (z.apply d a).2 i at h
      rw [ha] at h
      exact h.trans (congrFun hv i)
  inj := by
    intro k a l b h
    have eP := hP.inj _ _ _ _ ((graftEvalLeft P C z k a).symm.trans
      ((congrArg (fun f : Val (.graft p c) => fun i => f (.inl i)) h).trans
        (graftEvalLeft P C z l b)))
    have eC := hC.inj _ _ _ _ ((graftEvalRight P C z k a).symm.trans
      ((congrArg (fun f : Val (.graft p c) => fun i => f (.inr i)) h).trans
        (graftEvalRight P C z l b)))
    obtain ⟨ed, ea⟩ := z.oneToOne _ _ _ _ (Prod.ext eP.2 eC.2)
    refine ⟨?_,ea⟩
    funext i
    rcases i with ((i|i)|i)
    · exact congrFun eP.1 i
    · exact congrFun eC.1 i
    · exact congrFun ed i

end OMA.S_mo_253831

namespace OMA.S_mo_253831

open scoped BigOperators

def Mode.FinalExtra : Mode → Type
  | .V => Unit
  | .S => Empty

instance Mode.finalFintype : (m : Mode) → Fintype m.FinalExtra
  | .V => inferInstanceAs (Fintype Unit)
  | .S => inferInstanceAs (Fintype Empty)

abbrev FinalI {t : Tree} (F : Frame t) := F.I ⊕ F.mode.FinalExtra

def finalRow {t : Tree} (F : Frame t) : FinalI F → Val t :=
  Sum.elim F.row (fun _ => F.act)

theorem finalEval {t : Tree} (F : Frame t) (k : FinalI F → ℚ) :
    ∑ i, k i • finalRow F i = F.eval (fun i => k (.inl i)) (∑ i, k (.inr i)) := by
  funext j
  simp [Frame.eval, Fintype.sum_sum_type, finalRow, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]

theorem Mode.finalZero (m : Mode) (k : m.FinalExtra → ℚ) : m.s (∑ i, k i) = 0 := by
  cases m
  · rfl
  · change Empty → ℚ at k
    change (∑ i : Empty, k i) = 0
    simp

theorem Mode.finalOnto (m : Mode) (a : ℚ) (h : m.s a = 0) :
    ∃ k : m.FinalExtra → ℚ, ∑ i, k i = a := by
  cases m
  · exact ⟨fun _ => a, by change (∑ _ : Unit, a) = a; simp⟩
  · exact ⟨Empty.elim, by change a = 0 at h; subst a; change (∑ i : Empty, Empty.elim i) = (0 : ℚ); simp⟩

theorem Mode.finalInj (m : Mode) (k l : m.FinalExtra → ℚ) (h : ∑ i, k i = ∑ i, l i) :
    k = l := by
  cases m
  · change Unit → ℚ at k l
    change (∑ i : Unit, k i) = ∑ i : Unit, l i at h
    funext i
    cases i
    simpa using h
  · exact funext (fun i => nomatch i)

theorem finalIndependent {t : Tree} {F : Frame t} (hF : F.OK) :
    LinearIndependent ℚ (finalRow F) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro k l e
  change (∑ i, k i • finalRow F i) = ∑ i, l i • finalRow F i at e
  rw [finalEval, finalEval] at e
  obtain ⟨hL,hR⟩ := hF.inj _ _ _ _ e
  have hE := F.mode.finalInj (fun i => k (.inr i)) (fun i => l (.inr i)) hR
  funext i
  cases i with
  | inl i => exact congrFun hL i
  | inr i => exact congrFun hE i

theorem finalSpan {t : Tree} {F : Frame t} (hF : F.OK) (x : Val t) :
    x ∈ Submodule.span ℚ (Set.range (finalRow F)) ↔ kernel t x := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨k, rfl⟩
    rw [finalEval]
    have h := hF.sound (fun i => k (.inl i)) (∑ i, k (.inr i))
    exact ⟨h.1, h.2.2.trans (F.mode.finalZero _)⟩
  · intro hx
    obtain ⟨k,a,ha⟩ := hF.onto x hx.1
    have hs : F.mode.s a = 0 := by rw [← (hF.sound k a).2.2, ha]; exact hx.2
    obtain ⟨e,he⟩ := F.mode.finalOnto a hs
    refine ⟨Sum.elim k e, ?_⟩
    rw [finalEval]
    change F.eval k (∑ i, e i) = x
    rw [he]
    exact ha

end OMA.S_mo_253831

namespace OMA.S_mo_253831

/-- The number of nonzero coordinates of a vector. -/
def weight {t : Tree} (x : Val t) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- In the step adding a new row, retain a lighter active vector. -/
def chooseStep {p c : Tree} (P : Frame p) (C : Frame c) : Step :=
  match P.mode, C.mode with
  | .V, .V => .vv
  | .V, .S => .vs
  | .S, .V => if P.size ≤ C.size then .svP else .svC
  | .S, .S => .ss

theorem chooseStep_pm {p c : Tree} (P : Frame p) (C : Frame c) :
    P.mode = (chooseStep P C).pm := by
  by_cases h : P.size ≤ C.size <;> cases hP : P.mode <;> cases hC : C.mode <;>
    simp [chooseStep, hP, hC, h, Step.pm]

theorem chooseStep_cm {p c : Tree} (P : Frame p) (C : Frame c) :
    C.mode = (chooseStep P C).cm := by
  by_cases h : P.size ≤ C.size <;> cases hP : P.mode <;> cases hC : C.mode <;>
    simp [chooseStep, hP, hC, h, Step.cm]

end OMA.S_mo_253831

namespace OMA.S_mo_253831

/-- A postorder elimination chart for the rooted tree. -/
def solve : (t : Tree) → Frame t
  | .leaf => leafFrame
  | .graft p c =>
    let P := solve p
    let C := solve c
    graftFrame P C (chooseStep P C)

theorem solveOK : (t : Tree) → (solve t).OK
  | .leaf => leafOK
  | .graft p c => graftOK (chooseStep (solve p) (solve c)) (chooseStep_pm _ _)
      (chooseStep_cm _ _) (solveOK p) (solveOK c)

theorem solveIndependent (t : Tree) : LinearIndependent ℚ (finalRow (solve t)) :=
  finalIndependent (solveOK t)

theorem solveSpan (t : Tree) (x : Val t) :
    x ∈ Submodule.span ℚ (Set.range (finalRow (solve t))) ↔ kernel t x :=
  finalSpan (solveOK t) x

end OMA.S_mo_253831

namespace OMA.S_mo_253831

/-- The values of a finite family, with one occurrence for each index. -/
def indexedRows {I A : Type*} [Fintype I] (f : I → A) : Multiset A :=
  Finset.univ.val.map f

@[simp] theorem indexedRows_sum {I J A : Type*} [Fintype I] [Fintype J]
    (f : I → A) (g : J → A) :
    indexedRows (Sum.elim f g) = indexedRows f + indexedRows g := by
  exact Multiset.map_disjSum _

@[simp] theorem indexedRows_empty {A : Type*} (f : Empty → A) : indexedRows f = 0 := by
  rfl

@[simp] theorem indexedRows_unit {A : Type*} (f : Unit → A) :
    indexedRows f = {f ()} := by
  rfl

theorem indexedRows_map {I A B : Type*} [Fintype I] (f : I → A) (g : A → B) :
    (indexedRows f).map g = indexedRows (g ∘ f) := by
  exact Multiset.map_map _ _ _

theorem mem_indexedRows {I A : Type*} [Fintype I] (f : I → A) (a : A) :
    a ∈ indexedRows f ↔ a ∈ Set.range f := by
  simp [indexedRows, Multiset.mem_map, Set.mem_range]

theorem listRange_eq_of_indexedRows {I A : Type*} [Fintype I] {f : I → A} {l : List A}
    (h : (l : Multiset A) = indexedRows f) : Set.range l.get = Set.range f := by
  ext a
  rw [← mem_indexedRows f a, ← h, Multiset.mem_coe, List.mem_iff_get]
  rfl

theorem listLinearIndependent_of_indexedRows {I R M : Type*} [Fintype I] [Semiring R]
    [Nontrivial R] [AddCommMonoid M] [Module R M] {f : I → M} {l : List M}
    (h : (l : Multiset M) = indexedRows f) (hf : LinearIndependent R f) :
    LinearIndependent R l.get := by
  have hd : l.Nodup :=
    Multiset.coe_nodup.mp (h.symm ▸ Finset.univ.nodup.map hf.injective)
  have hr (i : Fin l.length) : ∃ j, f j = l.get i := by
    have hi : l.get i ∈ Set.range l.get := ⟨i, rfl⟩
    rwa [listRange_eq_of_indexedRows h] at hi
  choose g hg using hr
  have hinj : Function.Injective g := by
    intro i j e
    exact (List.nodup_iff_injective_get.mp hd) ((hg i).symm.trans (e ▸ hg j))
  have he : f ∘ g = l.get := funext hg
  rw [← he]
  exact hf.comp g hinj

end OMA.S_mo_253831

namespace OMA.S_mo_253831

open scoped BigOperators Matrix

variable {I V K : Type*} [Fintype I] [Fintype V] [Field K] [CharZero K]

/-- Each rational coordinate of an extension-field element commutes with rational matrices. -/
private theorem rationalProduct (L : K →ₗ[ℚ] ℚ) (x : K) (q : ℚ) :
    L (x * (q : K)) = L x * q := by
  rw [mul_comm x, ← Rat.smul_def, L.map_smul, smul_eq_mul, mul_comm]

omit [Fintype V] in
theorem independent_extendField (r : I → V → ℚ) (hr : LinearIndependent ℚ r) :
    LinearIndependent K (fun i j => (r i j : K)) := by
  rw [Fintype.linearIndependent_iff] at hr ⊢
  intro f hf i
  let b := Module.Basis.ofVectorSpace ℚ K
  apply b.forall_coord_eq_zero_iff.mp
  intro w
  apply hr (fun s => b.coord w (f s)) _ i
  funext j
  have h := congrArg (b.coord w) (congrFun hf j)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, rationalProduct,
    Pi.zero_apply, map_zero] using h

theorem span_extendField (A : Matrix V V ℚ) (r : I → V → ℚ)
    (hr : ∀ x, x ∈ Submodule.span ℚ (Set.range r) ↔ A *ᵥ x = 0) (x : V → K) :
    x ∈ Submodule.span K (Set.range (fun (i : I) (j : V) => (r i j : K))) ↔
      A.map (Rat.castHom K) *ᵥ x = 0 := by
  classical
  let S := Submodule.span K (Set.range (fun (i : I) (j : V) => (r i j : K)))
  have liftMem (u : V → ℚ) (hu : u ∈ Submodule.span ℚ (Set.range r)) :
      (fun j => (u j : K)) ∈ S := by
    obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hu
    apply (Submodule.mem_span_range_iff_exists_fun K).2
    refine ⟨fun i => (g i : K), ?_⟩
    funext j
    simp [Finset.sum_apply]
  constructor
  · intro hx
    obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
    change (A.map (Rat.castHom K)).mulVecLin (∑ i, g i • _) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    have hz := (hr (r i)).1 (Submodule.subset_span ⟨i,rfl⟩)
    have hcast : (A.map (Rat.castHom K)).mulVecLin (fun j => (r i j : K)) = 0 := by
      funext j
      change (A.map (Rat.castHom K) *ᵥ ((Rat.castHom K) ∘ r i)) j = 0
      rw [← RingHom.map_mulVec, hz]
      exact map_zero _
    rw [hcast, smul_zero]
  · intro hx
    let b := Module.Basis.ofVectorSpace ℚ K
    let s := Finset.univ.biUnion (fun j => (b.repr (x j)).support)
    have liftCoord (w) : (fun j => (b.coord w (x j) : K)) ∈ S := by
      apply liftMem
      apply (hr _).2
      funext j
      have h := congrArg (b.coord w) (congrFun hx j)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom, Pi.zero_apply,
        map_zero, map_sum] at h ⊢
      convert h using 1
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm (A j k : K), rationalProduct, mul_comm]
    have recov : (∑ w ∈ s, b w • (fun j => (b.coord w (x j) : K))) = x := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
      have hs : (b.repr (x j)).support ⊆ s := by
        intro w hw
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hw⟩
      calc
        _ = ∑ w ∈ (b.repr (x j)).support, b w * ((b.repr (x j) w : ℚ) : K) := by
          symm
          apply Finset.sum_subset hs
          intro i _ hi
          simp [Finsupp.notMem_support_iff.mp hi]
        _ = x j := by
          simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def, mul_comm]
            using b.linearCombination_repr (x j)
    rw [← recov]
    exact S.sum_mem fun w _ => S.smul_mem _ (liftCoord w)

/-- A rational nullspace basis has the same spanning property for the adjacency
matrix over every field of characteristic zero. -/
theorem span_adjMatrix_extendField (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : I → V → ℚ) (hr : ∀ x, x ∈ Submodule.span ℚ (Set.range r) ↔
      G.adjMatrix ℚ *ᵥ x = 0) (x : V → K) :
    x ∈ Submodule.span K (Set.range (fun (i : I) (j : V) => (r i j : K))) ↔
      G.adjMatrix K *ᵥ x = 0 := by
  have h : (G.adjMatrix ℚ).map (Rat.castHom K) = G.adjMatrix K := by
    ext i j
    by_cases e : G.Adj i j <;> simp [Matrix.map_apply, SimpleGraph.adjMatrix_apply, e]
  rw [← h]
  exact span_extendField _ _ hr x

end OMA.S_mo_253831

namespace OMA.S_mo_253831

open scoped BigOperators Matrix

instance Tree.decRel : (t : Tree) → DecidableRel t.rel
  | .leaf, _, _ => isFalse id
  | .graft p _, .inl i, .inl j => p.decRel i j
  | .graft _ c, .inr i, .inr j => c.decRel i j
  | .graft p c, .inl i, .inr j =>
    inferInstanceAs (Decidable (i = p.rootVertex ∧ j = c.rootVertex))
  | .graft p c, .inr j, .inl i =>
    inferInstanceAs (Decidable (i = p.rootVertex ∧ j = c.rootVertex))

instance Tree.graphDec (t : Tree) : DecidableRel t.graph.Adj := t.decRel

theorem rootValue_eq (t : Tree) (x : Val t) : rootValue t x = x t.rootVertex := by
  induction t with
  | leaf => rfl
  | graft p c hp _ => exact hp (fun i => x (.inl i))

def adjApply (t : Tree) (x : Val t) (v : t.Vertex) : ℚ :=
  ∑ w : t.Vertex, if t.rel v w then x w else 0

theorem adjApply_eq_mulVec (t : Tree) (x : Val t) :
    adjApply t x = t.graph.adjMatrix ℚ *ᵥ x := by
  funext v
  simp only [adjApply, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
    ite_mul, one_mul, zero_mul]
  rfl

@[simp] theorem adjApply_leaf (x : Val .leaf) (v : Tree.leaf.Vertex) :
    adjApply .leaf x v = 0 := by simp [adjApply, Tree.rel]

private theorem graft_left_apply (p c : Tree) (x : Val (.graft p c)) (i : p.Vertex) :
    adjApply (.graft p c) x (.inl i) =
    adjApply p (fun j => x (.inl j)) i +
      if i = p.rootVertex then rootValue c (fun j => x (.inr j)) else 0 := by
  rw [adjApply]
  change (∑ w : p.Vertex ⊕ c.Vertex, _) = _
  rw [Fintype.sum_sum_type]
  by_cases h : i = p.rootVertex <;>
    simp [Tree.rel, h, rootValue_eq]

private theorem graft_right_apply (p c : Tree) (x : Val (.graft p c)) (i : c.Vertex) :
    adjApply (.graft p c) x (.inr i) =
    adjApply c (fun j => x (.inr j)) i +
      if i = c.rootVertex then rootValue p (fun j => x (.inl j)) else 0 := by
  rw [adjApply]
  change (∑ w : p.Vertex ⊕ c.Vertex, _) = _
  rw [Fintype.sum_sum_type]
  by_cases h : i = c.rootVertex <;>
    simp [Tree.rel, h, rootValue_eq, add_comm]

theorem rootSum_eq (t : Tree) (x : Val t) :
    rootSum t x = adjApply t x t.rootVertex := by
  induction t with
  | leaf => simp [rootSum]
  | graft p c hp _ =>
    simp [rootSum, Tree.rootVertex, graft_left_apply, hp]

theorem passive_iff (t : Tree) (x : Val t) :
    passive t x ↔ ∀ i, i ≠ t.rootVertex → adjApply t x i = 0 := by
  induction t with
  | leaf => simp [passive]
  | graft p c hp hc =>
    let xp : Val p := fun i => x (.inl i)
    let xc : Val c := fun i => x (.inr i)
    change (passive p xp ∧ passive c xc ∧ rootSum c xc + rootValue p xp = 0) ↔ _
    rw [hp, hc, rootSum_eq]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩ (i | i) hi
      · have ne : i ≠ p.rootVertex := fun eq => hi (congrArg Sum.inl eq)
        simpa [graft_left_apply, ne, xp] using h₁ i ne
      · by_cases eq : i = c.rootVertex
        · subst i
          simpa [graft_right_apply, xc, xp] using h₃
        · simpa [graft_right_apply, eq, xc] using h₂ i eq
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have ne : (Sum.inl i : (Tree.graft p c).Vertex) ≠ (Tree.graft p c).rootVertex :=
          fun eq => hi (Sum.inl.inj eq)
        simpa [graft_left_apply, hi, xp] using h (.inl i) ne
      · intro i hi
        simpa [graft_right_apply, hi, xc] using h (.inr i) (fun e => by cases e)
      · simpa [graft_right_apply, xc, xp] using h (.inr c.rootVertex) (fun e => by cases e)

/-- The recursive equations characterize the ordinary adjacency-matrix nullspace. -/
theorem kernel_iff_adjMatrix (t : Tree) (x : Val t) :
    kernel t x ↔ t.graph.adjMatrix ℚ *ᵥ x = 0 := by
  rw [kernel, passive_iff, rootSum_eq, ← adjApply_eq_mulVec]
  constructor
  · rintro ⟨away, atRoot⟩
    funext i
    by_cases hi : i = t.rootVertex
    · simpa [hi] using atRoot
    · exact away i hi
  · intro h
    exact ⟨fun i _ => congrFun h i, congrFun h t.rootVertex⟩

end OMA.S_mo_253831

namespace OMA.S_mo_253831

open SimpleGraph

universe u

private def moveLeafLeft (P C : Type) : (P ⊕ C) ⊕ Unit ≃ (P ⊕ Unit) ⊕ C :=
  (Equiv.sumAssoc P C Unit).trans
    (((Equiv.refl P).sumCongr (Equiv.sumComm C Unit)).trans (Equiv.sumAssoc P Unit C).symm)

/-- Attach one new leaf to any vertex of an encoded tree, preserving the old root. -/
private theorem growLeaf (t : Tree) (v : t.Vertex) :
    ∃ s : Tree, ∃ e : t.Vertex ⊕ Unit ≃ s.Vertex,
      e (.inl t.rootVertex) = s.rootVertex ∧
      (∀ a b, s.rel (e (.inl a)) (e (.inl b)) ↔ t.rel a b) ∧
      (∀ a, s.rel (e (.inr ())) (e (.inl a)) ↔ a = v) := by
  induction t with
  | leaf =>
    refine ⟨.graft .leaf .leaf, Equiv.refl _, rfl, ?_, ?_⟩
    · exact fun _ _ => Iff.rfl
    · intro a
      change (() = () ∧ () = ()) ↔ a = v
      exact iff_of_true ⟨rfl, rfl⟩ (by cases a; cases v; rfl)
  | graft p c hp hc =>
    rcases v with v | v
    · obtain ⟨p', ep, eRoot, eOld, eNew⟩ := hp v
      let e : (p.Vertex ⊕ c.Vertex) ⊕ Unit ≃ p'.Vertex ⊕ c.Vertex :=
        (moveLeafLeft _ _).trans (ep.sumCongr (Equiv.refl _))
      have oldRoot (x : p.Vertex) : ep (.inl x) = p'.rootVertex ↔ x = p.rootVertex := by
        rw [← eRoot, ep.injective.eq_iff, Sum.inl.injEq]
      have newNeRoot : ep (.inr ()) ≠ p'.rootVertex := by
        rw [← eRoot]
        exact fun he => Sum.inr_ne_inl (ep.injective he)
      refine ⟨.graft p' c, e, ?_, ?_, ?_⟩
      · exact congrArg (Sum.inl (β := c.Vertex)) eRoot
      · rintro (a | a) (b | b)
        · exact eOld a b
        · change (ep (.inl a) = p'.rootVertex ∧ b = c.rootVertex) ↔
            (a = p.rootVertex ∧ b = c.rootVertex)
          rw [oldRoot]
        · change (ep (.inl b) = p'.rootVertex ∧ a = c.rootVertex) ↔
            (b = p.rootVertex ∧ a = c.rootVertex)
          rw [oldRoot]
        · rfl
      · rintro (a | a)
        · change p'.rel (ep (.inr ())) (ep (.inl a)) ↔
            (Sum.inl a : p.Vertex ⊕ c.Vertex) = Sum.inl v
          rw [Sum.inl.injEq]
          exact eNew a
        · exact iff_of_false (fun h => newNeRoot h.1) Sum.inr_ne_inl
    · obtain ⟨c', ec, eRoot, eOld, eNew⟩ := hc v
      let e : (p.Vertex ⊕ c.Vertex) ⊕ Unit ≃ p.Vertex ⊕ c'.Vertex :=
        (Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr ec)
      have oldRoot (x : c.Vertex) : ec (.inl x) = c'.rootVertex ↔ x = c.rootVertex := by
        rw [← eRoot, ec.injective.eq_iff, Sum.inl.injEq]
      have newNeRoot : ec (.inr ()) ≠ c'.rootVertex := by
        rw [← eRoot]
        exact fun he => Sum.inr_ne_inl (ec.injective he)
      refine ⟨.graft p c', e, rfl, ?_, ?_⟩
      · rintro (a | a) (b | b)
        · rfl
        · change (a = p.rootVertex ∧ ec (.inl b) = c'.rootVertex) ↔
            (a = p.rootVertex ∧ b = c.rootVertex)
          rw [oldRoot]
        · change (b = p.rootVertex ∧ ec (.inl a) = c'.rootVertex) ↔
            (b = p.rootVertex ∧ a = c.rootVertex)
          rw [oldRoot]
        · exact eOld a b
      · rintro (a | a)
        · exact iff_of_false (fun h => newNeRoot h.2) Sum.inl_ne_inr
        · change c'.rel (ec (.inr ())) (ec (.inl a)) ↔
            (Sum.inr a : p.Vertex ⊕ c.Vertex) = Sum.inr v
          rw [Sum.inr.injEq]
          exact eNew a

private noncomputable def restoreVertex {V : Type u} (z : V) :
    {v : V // v ≠ z} ⊕ Unit ≃ V := by
  classical
  exact ((Equiv.refl _).sumCongr (Equiv.ofUnique Unit PUnit.{1})).trans
    (((Equiv.optionEquivSumPUnit {v : V // v ≠ z}).symm).trans (Equiv.optionSubtypeNe z))

private theorem rootedGraphIsoAtCard (n : ℕ) :
    ∀ {V : Type u} [Fintype V], Fintype.card V = n →
      ∀ {G : SimpleGraph V}, G.IsTree → ∀ r : V,
      ∃ t : Tree, ∃ e : t.graph ≃g G, e t.rootVertex = r := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ hcard G hG r
    rcases subsingleton_or_nontrivial V with hs | hn
    · let := hs
      let : Unique V := uniqueOfSubsingleton r
      refine ⟨.leaf, ⟨Equiv.ofUnique Unit V, ?_⟩, rfl⟩
      intro a b
      change G.Adj r r ↔ False
      exact iff_false_intro G.irrefl
    · let := hn
      obtain ⟨x, y, hxy, hx, hy⟩ := hG.exists_ne_and_degree_eq_one
      have ⟨z, hrz, hz⟩ : ∃ z : V, r ≠ z ∧ G.degree z = 1 := by
        by_cases h : r = x
        · exact ⟨y, h.trans_ne hxy, hy⟩
        · exact ⟨x, h, hx⟩
      obtain ⟨w, hzw, hUnique⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
      let W := {v : V // v ≠ z}
      let : Fintype W := Fintype.ofFinite _
      let H : SimpleGraph W := G.induce ({z}ᶜ : Set V)
      let oldRoot : W := ⟨r, hrz⟩
      let neighbor : W := ⟨w, G.ne_of_adj hzw.symm⟩
      have hH : H.IsTree :=
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hz, hG.isAcyclic.induce _⟩
      have hlt : Fintype.card W < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective
          (Subtype.val : W → V) Subtype.val_injective
          (fun h => let ⟨a, ha⟩ := h z; a.property ha)
      obtain ⟨t, e, eRoot⟩ := ih (Fintype.card W) hlt rfl hH oldRoot
      obtain ⟨s, f, fRoot, fOld, fNew⟩ := growLeaf t (e.symm neighbor)
      let forward : t.Vertex ⊕ Unit ≃ V :=
        (e.toEquiv.sumCongr (Equiv.refl Unit)).trans (restoreVertex z)
      have forwardOld (a : t.Vertex) : forward (.inl a) = (e a).val := rfl
      have forwardNew : forward (.inr ()) = z := rfl
      have newAdj (a : t.Vertex) : G.Adj z (e a).val ↔ a = e.symm neighbor := by
        constructor
        · intro ha
          calc
            a = e.symm (e a) := (e.symm_apply_apply a).symm
            _ = e.symm neighbor := congrArg e.symm (Subtype.ext (hUnique _ ha))
        · rintro rfl
          rw [e.apply_symm_apply]
          exact hzw
      have adj (a b : t.Vertex ⊕ Unit) :
          G.Adj (forward a) (forward b) ↔ s.graph.Adj (f a) (f b) := by
        rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
        · rw [forwardOld, forwardOld]
          exact (e.map_rel_iff (a := a) (b := b)).trans (fOld a b).symm
        · rw [forwardOld, forwardNew, G.adj_comm, s.graph.adj_comm]
          exact (newAdj a).trans (fNew a).symm
        · rw [forwardNew, forwardOld]
          exact (newAdj b).trans (fNew b).symm
        · exact iff_of_false (by simp [forwardNew]) s.graph.irrefl
      refine ⟨s, ⟨f.symm.trans forward, ?_⟩, ?_⟩
      · simpa using fun {a b} => adj (f.symm a) (f.symm b)
      · change forward (f.symm s.rootVertex) = r
        rw [← fRoot, f.symm_apply_apply, forwardOld, eRoot]

/-- Every finite tree is isomorphic to a graft tree, with any chosen root. -/
theorem exists_rooted_graph_iso {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : ∃ t : Tree, ∃ e : t.graph ≃g G, e t.rootVertex = r :=
  rootedGraphIsoAtCard (Fintype.card V) rfl hG r

/-- Every finite tree is isomorphic to a graft tree. -/
theorem exists_graph_iso {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) : ∃ t : Tree, Nonempty (t.graph ≃g G) := by
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨t, e, _⟩ := exists_rooted_graph_iso hG r
  exact ⟨t, ⟨e⟩⟩

end OMA.S_mo_253831

namespace OMA.S_mo_253831

open scoped Matrix BigOperators

variable {I V W K : Type*} [Fintype I] [Field K]

/-- Relabeling vertices does not introduce a relation among basis vectors. -/
theorem independent_relabel (e : V ≃ W) (r : I → V → K)
    (hr : LinearIndependent K r) :
    LinearIndependent K (fun i j => r i (e.symm j)) := by
  rw [Fintype.linearIndependent_iff] at hr ⊢
  intro c hc i
  apply hr c _ i
  funext v
  have h := congrFun hc (e v)
  simpa only [Finset.sum_apply, Pi.smul_apply, Equiv.symm_apply_apply, Pi.zero_apply] using h

/-- Pulling back a linear combination pulls back each individual vector. -/
theorem mem_span_relabel (e : V ≃ W) (r : I → V → K) (x : W → K) :
    x ∈ Submodule.span K (Set.range (fun i j => r i (e.symm j))) ↔
      x ∘ e ∈ Submodule.span K (Set.range r) := by
  rw [Submodule.mem_span_range_iff_exists_fun K, Submodule.mem_span_range_iff_exists_fun K]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext v
    simpa only [Finset.sum_apply, Pi.smul_apply, Equiv.symm_apply_apply, Function.comp_apply]
      using congrFun hc (e v)
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext v
    simpa only [Finset.sum_apply, Pi.smul_apply, Equiv.apply_symm_apply, Function.comp_apply]
      using congrFun hc (e.symm v)

theorem adj_zero_relabel [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (x : W → K) :
    G.adjMatrix K *ᵥ (x ∘ e) = 0 ↔ H.adjMatrix K *ᵥ x = 0 := by
  have he := Matrix.submatrix_mulVec_equiv (H.adjMatrix K) (x ∘ e) e e.toEquiv
  have hm : (H.adjMatrix K).submatrix e e = G.adjMatrix K :=
    e.toEmbedding.submatrix_adjMatrix K
  have hx : (x ∘ e) ∘ e.toEquiv.symm = x := by
    funext w
    exact congrArg x (e.toEquiv.apply_symm_apply w)
  change (H.adjMatrix K).submatrix e e *ᵥ (x ∘ e) = _ at he
  rw [hm, hx] at he
  rw [he]
  constructor
  · intro h
    funext w
    obtain ⟨v, rfl⟩ := e.surjective w
    exact congrFun h v
  · intro h
    rw [h]
    rfl

end OMA.S_mo_253831

namespace OMA.S_mo_253831.RAM

theorem Rope.write_length (r : Rope) (s : Bool) (tail : Row) :
    (r.write s tail).length = r.leaves + tail.length := by
  induction r generalizing s tail with
  | leaf => simp [write, leaves, Nat.add_comm]
  | diff p c hp hc => simp [write, leaves, hp, hc, Nat.add_assoc]

theorem Rope.full (r : Rope) : r.visits + 1 = 2 * r.leaves := by
  induction r <;> simp_all [visits, leaves]
  omega

theorem Rows.write_entries (rs : Rows) (tail : List Row) :
    RAM.entries (rs.write tail) = rs.entries + RAM.entries tail := by
  induction rs generalizing tail with
  | nil => simp [write, Rows.entries]
  | branch l r x hl hr =>
    cases x <;> simp [write, Rows.entries, hl, hr, RAM.entries, Rope.write_length] <;> omega

theorem Rows.visits_le (rs : Rows) : rs.ropeVisits ≤ 2 * rs.entries := by
  induction rs with
  | nil => simp [ropeVisits, Rows.entries]
  | branch l r x hl hr =>
    cases x with
    | none => simp [ropeVisits, Rows.entries]; omega
    | some v => have h := Rope.full v; simp [ropeVisits, Rows.entries]; omega

theorem build_cache {t : Tree} (u : Input t) : (build u).size = (build u).act.leaves := by
  induction u with
  | leaf => rfl
  | graft p c hp hc =>
    simp only [build]
    cases step (build p) (build c) <;> simp [join, Rope.leaves, hp, hc]

theorem build_cells {t : Tree} (u : Input t) : (build u).closed.cells + 1 = 2 * vertices t := by
  induction u with
  | leaf => rfl
  | graft p c hp hc =>
    simp only [build, vertices]
    cases step (build p) (build c) <;> simp [join, Rows.cells] <;> omega

theorem join_budget (P C : State) (hP : P.size = P.act.leaves) (hC : C.size = C.act.leaves) :
    let q := join P C (step P C)
    q.closed.entries + 2 * q.size ≤
      (P.closed.entries + 2 * P.size) + (C.closed.entries + 2 * C.size) := by
  cases mp : P.mode <;> cases mc : C.mode <;>
    simp [step, mp, mc, join, Rows.entries] <;>
    first | omega | (split <;> simp_all [Rope.leaves] <;> omega)

theorem potential {t : Tree} (u : Input t) :
    (build u).closed.entries + 2 * (build u).size ≤ 2 * vertices t := by
  induction u with
  | leaf => exact Nat.le_refl 2
  | graft p c hp hc =>
    have h := join_budget (build p) (build c) (build_cache p) (build_cache c)
    simp only [build, vertices]
    omega

theorem finish_entries (P : State) : entries (finish P) = printed P := by
  cases h : P.mode <;> simp [finish, printed, h, Rows.write_entries, entries, Rope.write_length]

theorem printed_bound {t : Tree} (u : Input t) : printed (build u) ≤ 2 * vertices t := by
  have h := potential u
  have hs := build_cache u
  cases hm : (build u).mode <;> simp [printed, hm] <;> omega

theorem output_entries {t : Tree} (u : Input t) :
    entries (output u) ≤ 2 * vertices t := by
  exact (finish_entries (build u)).le.trans (printed_bound u)

theorem printVisits_le (P : State) : printVisits P ≤ 2 * printed P := by
  have hr := P.closed.visits_le
  have ha := P.act.full
  cases hm : P.mode <;> simp [printVisits, printed, hm] <;> omega

theorem work_linear {t : Tree} (u : Input t) : work (build u) ≤ 10 * vertices t := by
  have h₁ := build_cells u
  have h₂ := printVisits_le (build u)
  have h₃ := printed_bound u
  unfold work
  omega

end OMA.S_mo_253831.RAM

namespace OMA.S_mo_253831.RAM

theorem Rope.writeMeter_eq (r : Rope) (s : Bool) (tail : Row) :
    r.writeMeter s tail = (r.write s tail, r.visits + r.leaves) := by
  induction r generalizing s tail with
  | leaf => rfl
  | diff p c hp hc =>
    simp [writeMeter, write, hp, hc, visits, leaves]
    omega

theorem Rows.writeMeter_eq (rs : Rows) (tail : List Row) :
    rs.writeMeter tail = (rs.write tail, rs.cells + rs.ropeVisits + rs.entries) := by
  induction rs generalizing tail with
  | nil => rfl
  | branch l r x hl hr =>
    cases x <;>
      simp [writeMeter, Rows.write, emitMeter, hl, hr, Rope.writeMeter_eq,
        cells, ropeVisits, Rows.entries] <;> omega

theorem buildMeter_eq {t : Tree} (u : Input t) :
    buildMeter u = (build u, (build u).closed.cells) := by
  induction u with
  | leaf => rfl
  | graft p c hp hc =>
    simp only [buildMeter, hp, hc, build]
    cases step (build p) (build c) <;> rfl

theorem execute_eq {t : Tree} (u : Input t) : execute u = (output u, work (build u)) := by
  simp only [execute, buildMeter_eq]
  cases hm : (build u).mode <;>
    simp [emitMeter, Rope.writeMeter_eq, Rows.writeMeter_eq, output, finish,
      work, printed, printVisits, hm] <;> omega

theorem execute_linear {t : Tree} (u : Input t) : (execute u).2 ≤ 10 * vertices t := by
  rw [execute_eq]
  exact work_linear u

end OMA.S_mo_253831.RAM

namespace OMA.S_mo_253831.RAM

@[simp] theorem Input.label_fromLabels (t : Tree) (f : t.Vertex → Nat) :
    (Input.fromLabels t f).label = f := by
  induction t with
  | leaf => funext i; cases i; rfl
  | graft p c hp hc =>
    funext i
    rcases i with i | i
    · exact congrFun (hp (fun j => f (.inl j))) i
    · exact congrFun (hc (fun j => f (.inr j))) i

def Rope.form : Rope → Nat → ℚ
  | .leaf v, k => if v = k then 1 else 0
  | .diff p c, k => p.form k - c.form k

theorem Rope.write_coeff (r : Rope) (s : Bool) (tail : Row) (k : Nat) :
    coeff (r.write s tail) k = (if s then -r.form k else r.form k) + coeff tail k := by
  induction r generalizing s tail with
  | leaf v => cases s <;> by_cases h : v = k <;> simp [write, coeff, form, h]
  | diff p c hp hc => cases s <;> simp [write, form, hp, hc] <;> ring

@[simp] theorem Rope.coeff_print (r : Rope) : coeff (r.write false []) = r.form := by
  funext k
  simp [write_coeff, coeff]

def Rows.forms : Rows → Multiset (Nat → ℚ)
  | .nil => 0
  | .branch l r x => l.forms + r.forms + match x with | none => 0 | some v => {v.form}

theorem Rows.write_forms (rs : Rows) (tail : List Row) :
    ((rs.write tail).map coeff : Multiset (Nat → ℚ)) =
      rs.forms + (tail.map coeff : Multiset (Nat → ℚ)) := by
  induction rs generalizing tail with
  | nil => simp [Rows.write, forms]
  | branch l r x hl hr =>
    cases x <;> simp [Rows.write, forms, hl, hr, add_assoc]

/-- Pushes an abstract coordinate vector onto the machine's global labels. -/
def push {t : Tree} (u : Input t) (x : Val t) (k : Nat) : ℚ :=
  ∑ i, if u.label i = k then x i else 0

theorem push_pair {p c : Tree} (u : Input p) (v : Input c) (x : Val p) (y : Val c)
    (w : ℚ × ℚ) :
    push (.graft u v) (scaledPair x y w) = w.1 • push u x + w.2 • push v y := by
  funext k
  change (∑ i : p.Vertex ⊕ c.Vertex, if Sum.elim u.label v.label i = k then
    Sum.elim (fun j => w.1 * x j) (fun j => w.2 * y j) i else 0) = _
  simp only [push, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> split <;> simp_all

@[simp] theorem push_left {p c : Tree} (u : Input p) (v : Input c) (x : Val p) :
    push (.graft u v) (Sum.elim x (fun _ => 0)) = push u x := by
  funext k
  change (∑ i : p.Vertex ⊕ c.Vertex, if Sum.elim u.label v.label i = k then Sum.elim x (fun _ => 0) i else 0) = _
  simp [push, Fintype.sum_sum_type]
  have hz : (∑ i, if v.label i = k then (0 : ℚ) else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => by split <;> rfl)
  exact (congrArg (fun z => push u x k + z) hz).trans (add_zero _)

@[simp] theorem push_right {p c : Tree} (u : Input p) (v : Input c) (y : Val c) :
    push (.graft u v) (Sum.elim (fun _ => 0) y) = push v y := by
  funext k
  change (∑ i : p.Vertex ⊕ c.Vertex, if Sum.elim u.label v.label i = k then Sum.elim (fun _ => 0) y i else 0) = _
  simp [push, Fintype.sum_sum_type]
  have hz : (∑ i, if u.label i = k then (0 : ℚ) else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => by split <;> rfl)
  exact (congrArg (fun z => z + push v y k) hz).trans (zero_add _)

theorem pull_push {t : Tree} (u : Input t) (hu : Function.Injective u.label) (x : Val t) :
    (fun i => push u x (u.label i)) = x := by
  funext i
  simp [push, hu.eq_iff]

/-- The multiset formulation retains row multiplicity without selecting an arbitrary
    enumeration of the mathematical basis. -/
structure Agrees {t : Tree} (u : Input t) (P : State) (F : Frame t) : Prop where
  mode : P.mode = F.mode
  size : P.size = F.size
  act : P.act.form = push u F.act
  closed : P.closed.forms = indexedRows (fun i => push u (F.row i))

theorem sameStep {p c : Tree} {u : Input p} {v : Input c} {P C : State} {F : Frame p} {G : Frame c}
    (hp : Agrees u P F) (hc : Agrees v C G) : step P C = chooseStep F G := by
  simp [step, chooseStep, hp.mode, hc.mode, hp.size, hc.size]
  cases F.mode <;> cases G.mode <;> rfl

theorem push_closed_graft {p c : Tree} (u : Input p) (v : Input c) (F : Frame p) (G : Frame c)
    (z : Step) :
    indexedRows (fun i => push (.graft u v) ((graftFrame F G z).row i)) =
      indexedRows (fun i => push u (F.row i)) + indexedRows (fun i => push v (G.row i)) +
      indexedRows (fun i => push (.graft u v) (scaledPair F.act G.act (z.delta i))) := by
  let l := fun i => push u (F.row i)
  let r := fun i => push v (G.row i)
  let e := fun i => push (.graft u v) (scaledPair F.act G.act (z.delta i))
  have h : (fun i => push (.graft u v) ((graftFrame F G z).row i)) =
      Sum.elim (Sum.elim l r) e := by
    funext i
    rcases i with ((i | i) | i)
    · exact push_left u v (F.row i)
    · exact push_right u v (G.row i)
    · rfl
  rw [h]
  change indexedRows (I := (F.I ⊕ G.I) ⊕ z.Extra) (Sum.elim (Sum.elim l r) e) = _
  rw [indexedRows_sum, indexedRows_sum]

theorem join_agrees {p c : Tree} {u : Input p} {v : Input c} {P C : State}
    {F : Frame p} {G : Frame c} (hp : Agrees u P F) (hc : Agrees v C G) (z : Step) :
    Agrees (.graft u v) (join P C z) (graftFrame F G z) := by
  constructor
  · cases z <;> rfl
  · cases z <;> simp [join, graftFrame, Step.activeSize, hp.size, hc.size]
  · change (join P C z).act.form = push _ (scaledPair _ _ _)
    rw [push_pair]
    cases z <;> funext k <;> simp [join, Step.active, Rope.form, hp.act, hc.act, sub_eq_add_neg]
  · rw [push_closed_graft]
    cases z <;> simp [join, Rows.forms, Step.delta, Step.Extra, hp.closed, hc.closed,
      push_pair, ← hp.act, ← hc.act]
    all_goals first
      | (congr 2; funext k; simp [Rope.form, sub_eq_add_neg, add_comm])
      | rfl

theorem build_agrees {t : Tree} (u : Input t) : Agrees u (build u) (solve t) := by
  induction u with
  | leaf v =>
    refine ⟨rfl, rfl, ?_, ?_⟩
    · funext k
      change (if v = k then (1 : ℚ) else 0) = ∑ i : Unit, _
      simp [Input.label, solve, leafFrame]
      rfl
    · change 0 = indexedRows (fun i : Empty => _)
      simp
  | graft p c hp hc =>
    simp only [build, solve, sameStep hp hc]
    exact join_agrees hp hc _

theorem output_forms {t : Tree} (u : Input t) :
    ((output u).map coeff : Multiset (Nat → ℚ)) =
      indexedRows (fun i => push u (finalRow (solve t) i)) := by
  let F := solve t
  have h := build_agrees u
  let l := fun i => push u (F.row i)
  let r := fun _ : F.mode.FinalExtra => push u F.act
  have e : (fun i => push u (finalRow F i)) = Sum.elim l r := by
    funext i; cases i <;> rfl
  change _ = indexedRows (fun i => push u (finalRow F i))
  rw [e, indexedRows_sum]
  simp only [output, finish, Rows.write_forms]
  rw [h.closed]
  congr 1
  change ((List.map coeff (match (build u).mode with
    | .V => [(build u).act.write false []] | .S => []) : List _) : Multiset _) =
      indexedRows (fun _ : F.mode.FinalExtra => push u F.act)
  rw [h.mode]
  have aux (m : Mode) (a : Rope) (f : Nat → ℚ) (hf : a.form = f) :
      ((List.map coeff (match m with | .V => [a.write false []] | .S => []) : List _) :
        Multiset _) = indexedRows (fun _ : m.FinalExtra => f) := by
    cases m
    · change _ = indexedRows (fun _ : Unit => f)
      simp [hf]
    · rfl
  exact aux _ _ _ h.act

theorem output_multiset {t : Tree} (u : Input t) (hu : Function.Injective u.label) :
    (((output u).map (decoded u) : List _) : Multiset _) = indexedRows (finalRow (solve t)) := by
  let pull := fun f : Nat → ℚ => fun i => f (u.label i)
  have h := congrArg (Multiset.map pull) (output_forms u)
  rw [indexedRows_map] at h
  have e : (pull ∘ fun i => push u (finalRow (solve t) i)) = finalRow (solve t) :=
    funext fun i => pull_push u hu _
  rw [e] at h
  change (List.map (fun r i => coeff r (u.label i)) (output u) : Multiset (t.Vertex → ℚ)) = _
  simpa [pull, decoded, Function.comp_def] using h

theorem output_independent {t : Tree} (u : Input t) (hu : Function.Injective u.label) :
    LinearIndependent ℚ ((output u).map (decoded u)).get :=
  listLinearIndependent_of_indexedRows (output_multiset u hu) (solveIndependent t)

theorem output_span {t : Tree} (u : Input t) (hu : Function.Injective u.label) (x : Val t) :
    x ∈ Submodule.span ℚ (Set.range ((output u).map (decoded u)).get) ↔ kernel t x := by
  rw [listRange_eq_of_indexedRows (output_multiset u hu)]
  exact solveSpan t x

theorem output_coord_independent {t : Tree} (u : Input t) (hu : Function.Injective u.label) :
    LinearIndependent ℚ (fun i : Fin (output u).length => decoded u ((output u).get i)) := by
  let e : Fin (output u).length ≃ Fin ((output u).map (decoded u)).length := finCongr (by simp)
  have h := (output_independent u hu).comp e e.injective
  simpa [e, Function.comp_def, List.get_eq_getElem] using h

theorem output_coord_span {t : Tree} (u : Input t) (hu : Function.Injective u.label) (x : Val t) :
    x ∈ Submodule.span ℚ (Set.range (fun i : Fin (output u).length =>
      decoded u ((output u).get i))) ↔ kernel t x := by
  have he : Set.range (fun i : Fin (output u).length => decoded u ((output u).get i)) =
      Set.range ((output u).map (decoded u)).get := by
    ext y
    simp only [Set.mem_range, ← List.mem_iff_get, List.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.get_mem _ _, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      exact ⟨i, rfl⟩
  rw [he]
  exact output_span u hu x

end OMA.S_mo_253831.RAM

namespace OMA.S_mo_253831.RAM

private def Rope.labels : Rope → List Nat
  | .leaf v => [v]
  | .diff p c => p.labels ++ c.labels

private theorem Rope.write_labels (r : Rope) (sign : Bool) (tail : Row) :
    (r.write sign tail).map Prod.fst = r.labels ++ tail.map Prod.fst := by
  induction r generalizing sign tail with
  | leaf _ => rfl
  | diff p c hp hc => simp [Rope.write, Rope.labels, hp, hc, List.append_assoc]

private def LabelsWithin (labels : Set Nat) (ks : List Nat) : Prop :=
  ks.Nodup ∧ ∀ k ∈ ks, k ∈ labels

private theorem LabelsWithin.mono {labels larger : Set Nat} {ks : List Nat}
    (h : LabelsWithin labels ks) (hs : labels ⊆ larger) : LabelsWithin larger ks :=
  ⟨h.1, fun k hk => hs (h.2 k hk)⟩

private theorem LabelsWithin.append {A B : Set Nat} {p c : List Nat}
    (hp : LabelsWithin A p) (hc : LabelsWithin B c) (hd : Disjoint A B) :
    LabelsWithin (A ∪ B) (p ++ c) := by
  constructor
  · apply hp.1.append hc.1
    exact List.disjoint_left.mpr (fun k hkp hkc =>
      Set.disjoint_left.mp hd (hp.2 k hkp) (hc.2 k hkc))
  · intro k hk
    rcases List.mem_append.mp hk with hkp | hkc
    · exact Or.inl (hp.2 k hkp)
    · exact Or.inr (hc.2 k hkc)

private theorem Rope.print_within (r : Rope) (sign : Bool) {A : Set Nat}
    (h : LabelsWithin A r.labels) : LabelsWithin A ((r.write sign []).map Prod.fst) := by
  simpa [Rope.write_labels] using h

private theorem Rows.write_append (rs : Rows) (tail : List Row) :
    rs.write tail = rs.write [] ++ tail := by
  induction rs generalizing tail with
  | nil => rfl
  | branch l r x hl hr =>
    let extra := match x with | none => [] | some a => [a.write false []]
    have h (ys : List Row) : (Rows.branch l r x).write ys = l.write (r.write (extra ++ ys)) := by
      cases x <;> rfl
    rw [h tail, h [], List.append_nil, hl (r.write (extra ++ tail)), hr (extra ++ tail),
      hl (r.write extra), hr extra]
    simp [List.append_assoc]

private theorem Rows.branch_within {A : Set Nat} {p c : Rows} {r : Option Rope}
    (hp : ∀ row ∈ p.write [], LabelsWithin A (row.map Prod.fst))
    (hc : ∀ row ∈ c.write [], LabelsWithin A (row.map Prod.fst))
    (hh : ∀ x ∈ r, LabelsWithin A x.labels) :
    ∀ row ∈ (Rows.branch p c r).write [], LabelsWithin A (row.map Prod.fst) := by
  let extra := match r with | none => [] | some a => [a.write false []]
  have hwrite : (Rows.branch p c r).write [] = p.write (c.write extra) := by
    cases r <;> rfl
  intro row hrow
  rw [hwrite, p.write_append, c.write_append] at hrow
  rcases List.mem_append.mp hrow with hl | hr
  · exact hp row hl
  · rcases List.mem_append.mp hr with hr | he
    · exact hc row hr
    · cases r with
      | none => exact False.elim (List.not_mem_nil he)
      | some x =>
        have e : row = x.write false [] := List.mem_singleton.mp he
        rw [e]
        exact x.print_within false (hh x (by simp))

private def State.LabelsWithin (A : Set Nat) (P : State) : Prop :=
  OMA.S_mo_253831.RAM.LabelsWithin A P.act.labels ∧
    ∀ row ∈ P.closed.write [], OMA.S_mo_253831.RAM.LabelsWithin A (row.map Prod.fst)

private theorem join_within {A B D : Set Nat} {P C : State} (z : Step)
    (hp : P.LabelsWithin A) (hc : C.LabelsWithin B) (hd : Disjoint A B)
    (ha : A ⊆ D) (hb : B ⊆ D) : (join P C z).LabelsWithin D := by
  have hl := hp.1.mono ha
  have hr := hc.1.mono hb
  have hlr : LabelsWithin D (Rope.diff P.act C.act).labels :=
    (hp.1.append hc.1 hd).mono (Set.union_subset ha hb)
  have hrl : LabelsWithin D (Rope.diff C.act P.act).labels :=
    (hc.1.append hp.1 hd.symm).mono (Set.union_subset hb ha)
  have hpc (row) (h : row ∈ P.closed.write []) := (hp.2 row h).mono ha
  have hcc (row) (h : row ∈ C.closed.write []) := (hc.2 row h).mono hb
  constructor
  · cases z
    · exact hr
    · exact hlr
    · exact hl
    · exact hr
    · exact hl
  · cases z <;> apply Rows.branch_within hpc hcc <;> simp [hlr, hrl]

private theorem build_within {t : Tree} (u : Input t) (hu : Function.Injective u.label) :
    (build u).LabelsWithin (Set.range u.label) := by
  induction u with
  | leaf v =>
    constructor
    · change LabelsWithin (Set.range (Input.leaf v).label) [v]
      refine ⟨by simp, ?_⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      exact ⟨(), rfl⟩
    · intro row hrow
      exact False.elim (List.not_mem_nil hrow)
  | graft p c hp hc =>
    have hleft : Function.Injective p.label := by
      intro i j hij
      exact Sum.inl.inj (hu (show (Input.graft p c).label (.inl i) = _ from hij))
    have hright : Function.Injective c.label := by
      intro i j hij
      exact Sum.inr.inj (hu (show (Input.graft p c).label (.inr i) = _ from hij))
    have hd : Disjoint (Set.range p.label) (Set.range c.label) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, hi⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (hu (show (Input.graft p c).label (.inl i) =
        (Input.graft p c).label (.inr j) from hi.trans hj.symm))
    apply join_within _ (hp hleft) (hc hright) hd
    · rintro _ ⟨i, rfl⟩
      exact ⟨.inl i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨.inr i, rfl⟩

/-- Each emitted row lists a subset of input labels, with each label used once. -/
theorem output_labels {t : Tree} (u : Input t) (hu : Function.Injective u.label) :
    ∀ row ∈ output u, (row.map Prod.fst).Nodup ∧
      ∀ k ∈ row.map Prod.fst, k ∈ Set.range u.label := by
  have h := build_within u hu
  intro row hr
  change row ∈ (build u).closed.write _ at hr
  rw [(build u).closed.write_append] at hr
  rcases List.mem_append.mp hr with hc | ha
  · exact h.2 row hc
  · cases hm : (build u).mode with
    | S => simp [hm] at ha
    | V =>
      have e : row = (build u).act.write false [] := by simpa [hm] using ha
      rw [e]
      exact (build u).act.print_within false h.1

end OMA.S_mo_253831.RAM

namespace OMA.S_mo_253831

open scoped Matrix

private theorem vertices_eq_card (t : Tree) : RAM.vertices t = Fintype.card t.Vertex := by
  induction t with
  | leaf => exact Fintype.card_unit.symm
  | graft p c hp hc =>
    change RAM.vertices p + RAM.vertices c = Fintype.card (p.Vertex ⊕ c.Vertex)
    rw [Fintype.card_sum, hp, hc]

theorem encoded_exists (n : ℕ) (G : SimpleGraph (Fin n)) (h : G.IsTree) :
    ∃ (t : Tree) (e : t.graph ≃g G) (u : RAM.Input t), ∀ v, u.label v = (e v).val := by
  obtain ⟨t, ⟨e⟩⟩ := exists_graph_iso h
  exact ⟨t, e, RAM.Input.fromLabels t (fun v => (e v).val), fun v => by simp⟩

theorem encoded_solves (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Tree) (e : t.graph ≃g G) (u : RAM.Input t)
    (lab : ∀ v, u.label v = (e v).val) :
    IsOutputBasis G (RAM.output u) ∧ RAM.entries (RAM.output u) ≤ 2*n ∧
      RAM.work (RAM.build u) ≤ 10*n := by
  classical
  have hu : Function.Injective u.label := by
    intro i j h
    apply e.injective
    apply Fin.ext
    simpa only [lab] using h
  have hn : RAM.vertices t = n :=
    (vertices_eq_card t).trans ((Fintype.card_congr e.toEquiv).trans (Fintype.card_fin n))
  refine ⟨?_, by simpa only [← hn] using RAM.output_entries u,
    by simpa only [← hn] using RAM.work_linear u⟩
  let r : Fin (RAM.output u).length → Val t := fun i => RAM.decoded u ((RAM.output u).get i)
  have hq : LinearIndependent ℚ r := RAM.output_coord_independent u hu
  have hspan : ∀ x, x ∈ Submodule.span ℚ (Set.range r) ↔ t.graph.adjMatrix ℚ *ᵥ x = 0 :=
    fun x => (RAM.output_coord_span u hu x).trans (kernel_iff_adjMatrix t x)
  let R : Fin (RAM.output u).length → t.Vertex → ℝ := fun i j => (r i j : ℝ)
  have hR : LinearIndependent ℝ R := independent_extendField r hq
  have hsR : ∀ x, x ∈ Submodule.span ℝ (Set.range R) ↔ t.graph.adjMatrix ℝ *ᵥ x = 0 :=
    span_adjMatrix_extendField t.graph r hspan
  have hrows : outputVector (n := n) (RAM.output u) = fun i j => R i (e.symm j) := by
    funext i j
    simp [outputVector, R, r, RAM.decoded, lab]
  unfold IsOutputBasis
  rw [hrows]
  refine ⟨independent_relabel e.toEquiv R hR, ?_⟩
  intro x
  exact (mem_span_relabel e.toEquiv R x).trans ((hsR _).trans (adj_zero_relabel e x))

theorem execute_solves (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Tree) (e : t.graph ≃g G) (u : RAM.Input t) (lab : ∀ v, u.label v = (e v).val) :
    IsOutputBasis G (RAM.execute u).1 ∧
    (∀ row ∈ (RAM.execute u).1, (row.map Prod.fst).Nodup ∧
      ∀ k ∈ row.map Prod.fst, k < n) ∧
    RAM.entries (RAM.execute u).1 ≤ 2 * n ∧ (RAM.execute u).2 ≤ 10 * n := by
  rw [RAM.execute_eq]
  obtain ⟨basisOK, entryBound, timeBound⟩ := encoded_solves n G t e u lab
  refine ⟨basisOK, ?_, entryBound, timeBound⟩
  have hinj : Function.Injective u.label :=
    fun i j h => e.injective (Fin.ext (by simpa only [lab] using h))
  intro row hrow
  obtain ⟨distinct, included⟩ := RAM.output_labels u hinj row hrow
  refine ⟨distinct, ?_⟩
  intro k hk
  obtain ⟨v, hv⟩ := included k hk
  rw [← hv, lab]
  exact (e v).isLt

end OMA.S_mo_253831

open OMA.S_mo_253831 in
theorem OMA.solution : type_of% @OMA.S_mo_253831.main := by
  exact ⟨encoded_exists, execute_solves⟩
