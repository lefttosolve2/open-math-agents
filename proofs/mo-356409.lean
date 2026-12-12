import OMAStatements.S_mo_356409
import Mathlib

/-!
Use a binary relation R and a quaternary relation S. The formula
∀ a b, R(a,b) → S(x,y,a,b) defines an intersection of closed sections.

On infinite binary sequences put R(a,b) iff the tails agree. Let S hold
when a = b, or when x and y have different first bits and R(a,b) holds.
Then the displayed formula detects different first bits.

Deleting the first bit gives a surjective endomorphism. It preserves S
because it identifies every R-related pair. Independent bit flips are
automorphisms acting transitively. Thus every unary formula has the same
truth value at a point and its image. This handles arbitrary guards in
the preservation induction. Sentence truth is fixed in this one structure,
so every proposed disjunction is preserved. Different first bits can
disappear after a shift.
-/

open OMA.S_mo_356409 FirstOrder FirstOrder.Language

namespace ClosedForm

variable {L : Language} {X : Type*} [L.Structure X]

theorem preserve (f : X →[L] X) (onto : Function.Surjective f)
    (homog : ∀ x : X, ∃ e : X ≃[L] X, e x = f x) {V : Type} {p : L.Formula V}
    (hp : GP L p) (v : V → X) : p.Realize v → p.Realize (f ∘ v) := by
  induction hp with
  | yes => simp
  | no => simp
  | eqn s t =>
    simp only [Formula.realize_equal, HomClass.realize_term]
    exact congrArg f
  | atom r t =>
    simp only [Formula.realize_rel, HomClass.realize_term]
    exact HomClass.map_rel f r (fun i => (t i).realize v)
  | meet _ _ ih ik =>
    simp only [Formula.realize_inf]
    exact fun h => ⟨ih v h.1, ik v h.2⟩
  | join _ _ ih ik =>
    simp only [Formula.realize_sup]
    exact Or.imp (ih v) (ik v)
  | subst g _ ih =>
    rw [Formula.realize_relabel, Formula.realize_relabel]
    exact ih _
  | some _ ih =>
    rw [Formula.realize_iExs, Formula.realize_iExs]
    rintro ⟨w,hw⟩
    exact ⟨f ∘ w, by simpa only [Sum.comp_elim] using ih _ hw⟩
  | every _ ih =>
    rw [Formula.realize_iAlls, Formula.realize_iAlls]
    intro h w
    obtain ⟨x,hx⟩ := onto (w ())
    have hw : f ∘ (fun _ : Unit => x) = w := funext fun _ => hx
    simpa only [Sum.comp_elim, hw] using ih _ (h (fun _ => x))
  | guard q _ ih =>
    simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel,
      Sum.elim_comp_inr]
    intro h w hq
    obtain ⟨x,hx⟩ := onto (w ())
    obtain ⟨e,he⟩ := homog x
    have hw : f ∘ (fun _ : Unit => x) = w := funext fun _ => hx
    have ew : e ∘ (fun _ : Unit => x) = w := funext fun _ => he.trans hx
    have hq' := (StrongHomClass.realize_formula e q (v := fun _ => x)).mp
      (by rwa [ew])
    simpa only [Sum.comp_elim, hw] using ih _ (h _ hq')

inductive Sym : ℕ → Type
  | pair : Sym 2
  | quad : Sym 4

def sig : Language := ⟨fun _ => Empty, Sym⟩

def R : sig.Relations 2 := Sym.pair
def S : sig.Relations 4 := Sym.quad

noncomputable def test : sig.Formula Bool :=
  let x : sig.Term (Bool ⊕ Bool) := .var (.inl false)
  let y : sig.Term (Bool ⊕ Bool) := .var (.inl true)
  let a : sig.Term (Bool ⊕ Bool) := .var (.inr false)
  let b : sig.Term (Bool ⊕ Bool) := .var (.inr true)
  ((R.formula ![a,b]).imp (S.formula ![x,y,a,b])).iAlls Bool

theorem test_iff {M : Type*} [sig.Structure M] (v : Bool → M) :
    test.Realize v ↔ ∀ a b : M, Structure.RelMap R ![a,b] →
      Structure.RelMap S ![v false,v true,a,b] := by
  have pairEval (u : Bool ⊕ Bool → M) (a b : sig.Term (Bool ⊕ Bool)) :
      (fun i => Term.realize u (![a,b] i)) = ![a.realize u,b.realize u] := by
    funext i
    fin_cases i <;> rfl
  have quadEval (u : Bool ⊕ Bool → M) (x y a b : sig.Term (Bool ⊕ Bool)) :
      (fun i => Term.realize u (![x,y,a,b] i)) =
      ![x.realize u,y.realize u,a.realize u,b.realize u] := by
    funext i
    fin_cases i <;> rfl
  simp only [test, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel,
    pairEval, quadEval, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h a b
    exact h (fun t => if t then b else a)
  · intro h w
    exact h (w false) (w true)

theorem test_closed {M : Type*} [TopologicalSpace M] [sig.Structure M]
    (h : ClosedAtoms sig M) : IsClosed {v : Bool → M | test.Realize v} := by
  have ident : {v : Bool → M | test.Realize v} =
      ⋂ (a : M) (b : M) (_ : Structure.RelMap R ![a,b]),
        {v | Structure.RelMap S ![v false, v true, a, b]} := by
    ext
    simp only [Set.mem_ofPred_eq, test_iff, Set.mem_iInter]
  rw [ident]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  have cont : Continuous (fun v : Bool → M => ![v false, v true, a, b]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply false
    · exact continuous_apply true
    · exact continuous_const
    · exact continuous_const
  exact (h S).preimage cont

abbrev Bits := ℕ → Bool

def tail (x : Bits) : Bits := fun n => x (n+1)

def interp : {n : ℕ} → Sym n → (Fin n → Bits) → Prop
  | _, .pair, v => tail (v 0) = tail (v 1)
  | _, .quad, v => v 2 = v 3 ∨ ((v 0) 0 ≠ (v 1) 0 ∧ tail (v 2) = tail (v 3))

scoped instance : sig.Structure Bits where
  funMap f := Empty.elim f
  RelMap := interp

theorem tail_cont : Continuous tail := continuous_pi fun i => continuous_apply (i+1)

theorem closed_rel : ClosedAtoms sig Bits := by
  intro n r
  change Sym n at r
  cases r with
  | pair =>
    exact isClosed_eq (tail_cont.comp (continuous_apply 0)) (tail_cont.comp (continuous_apply 1))
  | quad =>
    have hh : IsClosed {v : Fin 4 → Bits | v 0 0 ≠ v 1 0} := by
      have hh' : IsClosed {x : Bool × Bool | x.1 ≠ x.2} := isClosed_discrete _
      exact hh'.preimage (f := fun v : Fin 4 → Bits => (v 0 0, v 1 0)) (by fun_prop)
    exact (isClosed_eq (continuous_apply 2) (continuous_apply 3)).union
      (hh.inter (isClosed_eq (tail_cont.comp (continuous_apply 2))
        (tail_cont.comp (continuous_apply 3))))

def shift : Bits →[sig] Bits where
  toFun := tail
  map_fun' f := Empty.elim f
  map_rel' := by
    intro n r v h
    change Sym n at r
    cases r with
    | pair => exact congrArg tail (show tail (v 0) = tail (v 1) from h)
    | quad =>
      change v 2 = v 3 ∨ ((v 0) 0 ≠ (v 1) 0 ∧ tail (v 2) = tail (v 3)) at h
      exact Or.inl (h.elim (congrArg tail) And.right)

theorem onto : Function.Surjective shift := by
  intro y
  exact ⟨(fun n => Nat.casesOn n false y), rfl⟩

theorem homogeneous (x : Bits) : ∃ e : Bits ≃[sig] Bits, e x = shift x := by
  classical
  let flip := fun n => _root_.Equiv.swap (x n) (shift x n)
  let e : Bits ≃ Bits := _root_.Equiv.piCongrRight flip
  have head (u v : Bits) : e u 0 = e v 0 ↔ u 0 = v 0 := (flip 0).injective.eq_iff
  have tails (u v : Bits) : tail (e u) = tail (e v) ↔ tail u = tail v := by
    rw [funext_iff, funext_iff]
    exact forall_congr' fun n => (flip (n+1)).injective.eq_iff
  have hm : ∀ {n} (r : sig.Relations n) (v : Fin n → Bits),
      Structure.RelMap r (e ∘ v) ↔ Structure.RelMap r v := by
    intro n r v
    change Sym n at r
    cases r with
    | pair => exact tails _ _
    | quad =>
      exact or_congr e.injective.eq_iff (and_congr (not_congr (head _ _)) (tails _ _))
  refine ⟨{ toEquiv := e, map_fun' := fun f => Empty.elim f, map_rel' := hm },?_⟩
  funext n
  exact _root_.Equiv.swap_apply_left _ _

def two (b : Bool) : Bits := fun n => if n = 0 then b else false

theorem two_test : test.Realize two := by
  rw [test_iff]
  intro a b h
  exact Or.inr ⟨Bool.false_ne_true, h⟩

theorem shifted_test : ¬ test.Realize (shift ∘ two) := by
  intro h
  have hf := (test_iff _).mp h (two false) (two true) rfl
  change two false = two true ∨
    ((shift (two false)) 0 ≠ (shift (two true)) 0 ∧ _) at hf
  rcases hf with h₁|h₂
  · exact Bool.false_ne_true (congrFun h₁ 0)
  · exact h₂.1 rfl

theorem separation : Separates sig test Bits := by
  intro k s q hq h
  obtain ⟨i,hs,hi⟩ := (h _).mp two_test
  exact shifted_test ((h _).mpr ⟨i, hs, preserve shift onto homogeneous (hq i) _ hi⟩)

end ClosedForm

open ClosedForm

theorem OMA.solution : type_of% @OMA.S_mo_356409.main := by
  refine ⟨sig, test, fun _ => (inferInstance : IsEmpty Empty), ?_, ?_⟩
  · intro X _ _
    exact test_closed
  · exact ⟨Bits, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, closed_rel, separation⟩
