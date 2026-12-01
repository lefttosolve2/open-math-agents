import OMAStatements.S_mo_492009
import Mathlib.Combinatorics.Colex
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Preorder.Finite

/-!
The models at each finite stage represent hereditarily finite sets by binary integers.
They realize every fixed level of the finite construction once the stage is large enough.
In a finite universe, a strict partial order on a nonempty definable set has a maximal
element. Thus the premise of the infinite construction forces its predicate to be empty.
Łoś's theorem transfers both construction schemata and extensionality to a nonprincipal
ultraproduct of the finite stages.
-/

open Filter
open OMA.S_mo_492009

namespace Construction492

def tower : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ tower n

private theorem tower_mono : Monotone tower :=
  monotone_nat_of_le_succ fun n => Nat.le_of_lt (Nat.lt_two_pow_self (n := tower n))

abbrev M (i : ℕ) := Fin (tower i + 1)

def mem (i : ℕ) (x y : M i) : Prop := y.val.testBit x.val = true

private theorem index_lt {x k : ℕ} (h : x.testBit k = true) : k < x :=
  (Nat.lt_two_pow_self (n := k)).trans_le (Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr h))

theorem extensional (i : ℕ) (x y : M i)
    (h : ∀ z, mem i z x ↔ mem i z y) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < tower i + 1
  · exact Bool.eq_iff_iff.mpr (h ⟨j, hj⟩)
  · have hx : x.val.testBit j = false := by
      cases h : x.val.testBit j
      · rfl
      · exact (hj ((index_lt h).trans x.isLt)).elim
    have hy : y.val.testBit j = false := by
      cases h : y.val.testBit j
      · rfl
      · exact (hj ((index_lt h).trans y.isLt)).elim
    rw [hx, hy]

theorem empty (i : ℕ) : ∃ s : M i, ∀ y, ¬ mem i y s := by
  refine ⟨0, ?_⟩
  simp [mem]

private def level (n i : ℕ) (h : n + 1 ≤ i) : M i :=
  ⟨2 ^ tower n - 1, by
    have := tower_mono h
    change 2 ^ tower n ≤ tower i at this
    omega⟩

private lemma mem_level {n i : ℕ} (h : n + 1 ≤ i) (y : M i) :
    mem i y (level n i h) ↔ y.val < tower n := by
  simp [mem, level]

private lemma bits_below {i : ℕ} (x : M i) (k : ℕ) :
    x.val < 2 ^ k ↔ ∀ b : M i, mem i b x → b.val < k := by
  constructor
  · intro hx b hb
    by_contra! h
    have hle : 2 ^ b.val ≤ x.val := Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr hb)
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0 < 2) h).trans hle)) hx
  · intro h
    have hle : x.val ≤ 2 ^ k - 1 := by
      apply Nat.le_of_testBit
      intro j hj
      have hmem := h ⟨j, (index_lt hj).trans x.isLt⟩ hj
      simpa using hmem
    have := Nat.two_pow_pos k
    omega

private theorem level_correct (n i : ℕ) (h : n + 1 ≤ i) :
    atLevel (mem i) n (level n i h) := by
  induction n with
  | zero => intro y; simp [mem_level, tower]
  | succ n ih =>
    have h' : n + 1 ≤ i := by omega
    refine ⟨level n i h', ih h', fun y => ?_⟩
    simpa only [mem_level, tower] using bits_below y (tower n)

private theorem separate (i : ℕ) (x : M i) (P : M i → Prop) :
    ∃ s : M i, ∀ y, mem i y s ↔ mem i y x ∧ P y := by
  classical
  let A : Finset ℕ := (Finset.equivBitIndices x.val).filter (fun j => ∃ y : M i, y.val = j ∧ P y)
  let k : ℕ := Finset.equivBitIndices.symm A
  have hk (j : ℕ) : k.testBit j = true ↔ j ∈ A := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
    change j ∈ (Finset.equivBitIndices k) ↔ _
    simp [k]
  have hle : k ≤ x.val := by
    apply Nat.le_of_testBit
    intro j hj
    have H := (Finset.mem_filter.mp ((hk j).mp hj)).1
    exact Nat.mem_bitIndices.mp (List.mem_toFinset.mp H)
  refine ⟨⟨k, hle.trans_lt x.isLt⟩, fun y => ?_⟩
  change k.testBit y.val = true ↔ x.val.testBit y.val = true ∧ P y
  rw [hk, Finset.mem_filter]
  change (y.val ∈ x.val.bitIndices.toFinset ∧ _) ↔ _
  simp only [List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · rintro ⟨hm,z,hz,hP⟩
    exact ⟨hm, Fin.ext hz ▸ hP⟩
  · exact fun ⟨hm,hP⟩ => ⟨hm,y,rfl,hP⟩

theorem sep_level (n : ℕ) : ∀ᶠ i in atTop, ∀ P : M i → M i → Prop,
    ∃ x s, atLevel (mem i) n x ∧ ∀ y, mem i y s ↔ mem i y x ∧ P y x := by
  filter_upwards [eventually_ge_atTop (n+1)] with i hi
  intro P
  let x := level n i hi
  obtain ⟨s, hs⟩ := separate i x (fun y => P y x)
  exact ⟨x, s, level_correct n i hi, hs⟩

end Construction492

open Filter FirstOrder FirstOrder.Language OMA.S_mo_492009
noncomputable section
namespace Transfer492

variable {u : Ultrafilter ℕ} {A : ℕ → Type} [∀ i, Inhabited (A i)]

private abbrev U (u : Ultrafilter ℕ) (A : ℕ → Type) := (u : Filter ℕ).Product A

private abbrev Lifts (u : Ultrafilter ℕ) (P : Prop) (Q : ℕ → Prop) :=
  P ↔ ∀ᶠ i in u, Q i

private theorem land {p q : Prop} {P Q : ℕ → Prop} (h : Lifts u p P) (k : Lifts u q Q) :
    Lifts u (p ∧ q) (fun i => P i ∧ Q i) := by
  exact (and_congr h k).trans eventually_and.symm

private theorem limp {p q : Prop} {P Q : ℕ → Prop} (h : Lifts u p P) (k : Lifts u q Q) :
    Lifts u (p → q) (fun i => P i → Q i) :=
  (imp_congr h k).trans u.eventually_imp.symm

private theorem liff {p q : Prop} {P Q : ℕ → Prop} (h : Lifts u p P) (k : Lifts u q Q) :
    Lifts u (p ↔ q) (fun i => P i ↔ Q i) := by
  simpa only [iff_iff_implies_and_implies] using land (limp h k) (limp k h)

private theorem lnot {p : Prop} {P : ℕ → Prop} (h : Lifts u p P) :
    Lifts u (¬ p) (fun i => ¬ P i) := (not_congr h).trans u.eventually_not.symm

private theorem lall {p : U u A → Prop} {q : ∀ i, A i → Prop}
    (h : ∀ x : ∀ i, A i, Lifts u (p (x : U u A)) (fun i => q i (x i))) :
    Lifts u (∀ x, p x) (fun i => ∀ x, q i x) := by
  classical
  constructor
  · intro H
    let bad (i : ℕ) := Classical.epsilon fun z : A i => ¬ q i z
    filter_upwards [(h bad).1 (H _)] with i hi x
    by_contra hx
    exact (Classical.epsilon_spec (p := fun z : A i => ¬ q i z) ⟨x,hx⟩) hi
  · intro H x
    induction x using Quotient.inductionOn with
    | _ a => exact (h a).2 (H.mono fun i hi => hi (a i))

private theorem lexists {p : U u A → Prop} {q : ∀ i, A i → Prop}
    (h : ∀ x : ∀ i, A i, Lifts u (p (x : U u A)) (fun i => q i (x i))) :
    Lifts u (∃ x, p x) (fun i => ∃ x, q i x) := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    induction x using Quotient.inductionOn with
    | _ a => exact ((h a).1 hx).mono fun i hi => ⟨a i,hi⟩
  · intro H
    let x (i : ℕ) := Classical.epsilon (q i)
    exact ⟨(x : U u A), (h x).2 (H.mono fun _ hi => Classical.epsilon_spec hi)⟩

private theorem leq (x y : ∀ i, A i) :
    Lifts u ((x : U u A) = (y : U u A)) (fun i => x i = y i) :=
  Quotient.eq

private theorem finite_no_chain {X : Type} [Finite X] {P : X → Prop} {R : X → X → Prop}
    (irr : ∀ a, ¬ R a a) (tr : ∀ a b c, R a b → R b c → R a c)
    (up : ∀ a, P a → ∃ b, P b ∧ R a b) : ∀ a, ¬ P a := by
  intro x hx
  let : Preorder X := {
    le := fun a b => a = b ∨ R a b
    le_refl := fun a => Or.inl rfl
    le_trans := fun a b c ab bc => by
      rcases ab with rfl|ab
      · exact bc
      rcases bc with rfl|bc
      · exact Or.inr ab
      exact Or.inr (tr _ _ _ ab bc) }
  obtain ⟨a, ha, hm⟩ := (Set.toFinite {x | P x}).exists_maximal ⟨x,hx⟩
  obtain ⟨b,hb,hab⟩ := up a ha
  rcases hm hb (Or.inr hab) with rfl | hba
  · exact irr _ hab
  · exact irr a (tr _ _ _ hab hba)

private theorem rebuild {X : Type} (s : lang.Structure X) :
    membershipStructure (fun a b => s.RelMap MemRel.mem ![a,b]) = s := by
  ext n f t
  · nomatch f
  · cases f with
    | mem =>
      change s.RelMap MemRel.mem ![t 0,t 1] ↔ s.RelMap MemRel.mem t
      have ht : ![t 0,t 1] = t := by funext i; fin_cases i <;> rfl
      rw [ht]

private theorem vector_args {A : ℕ → Type} (x y : ∀ i, A i) (w : ℕ → ∀ i, A i) (i k : ℕ) :
    args x y w k i = args (x i) (y i) (fun j => w j i) k := by
  cases k with | zero => rfl | succ k => cases k <;> rfl

private theorem cast_args (x y : ∀ i, A i) (w : ℕ → ∀ i, A i) (k : ℕ) :
    (↑(args (M := ∀ i, A i) x y w k) : U u A) = args (x : U u A) (y : U u A) (fun j => (w j : U u A)) k := by
  cases k with | zero => rfl | succ k => cases k <;> rfl

theorem construction (A : ℕ → Type) [∀ i, Inhabited (A i)] [∀ i, Finite (A i)]
    (m : ∀ i, A i → A i → Prop)
    (hext : ∀ i (x y : A i), (∀ z, m i z x ↔ m i z y) → x = y)
    (hemp : ∀ i, ∃ s : A i, ∀ y, ¬ m i y s)
    (hsep : ∀ n, ∀ᶠ i : ℕ in atTop, ∀ P : A i → A i → Prop, ∃ x s,
      atLevel (m i) n x ∧ ∀ y, m i y s ↔ m i y x ∧ P y x) :
    ¬ Inconsistent := by
  classical
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  letI : ∀ i, lang.Structure (A i) := fun i => membershipStructure (m i)
  let st : lang.Structure (U u A) := inferInstance
  let e : U u A → U u A → Prop := fun a b => st.RelMap MemRel.mem ![a,b]
  have lm (x y : ∀ i, A i) : Lifts u (e (x : U u A) (y : U u A)) (fun i => m i (x i) (y i)) := by
    let v : Fin 2 → ∀ i, A i := ![x,y]
    have h := FirstOrder.Language.relMap_quotient_mk' ((u : Filter ℕ).productSetoid A)
      (L := lang) MemRel.mem v
    have hv : (fun k => (v k : U u A)) = ![(x : U u A), (y : U u A)] := by
      funext k; fin_cases k <;> rfl
    change (st.RelMap MemRel.mem (fun k => (v k : U u A))) ↔ (∀ᶠ i in u, m i (x i) (y i)) at h
    rw [hv] at h
    exact h
  have lv (n : ℕ) (x : ∀ i, A i) : Lifts u (atLevel e n (x : U u A))
      (fun i => atLevel (m i) n (x i)) := by
    induction n generalizing x with
    | zero => exact lall (fun y => lnot (lm y x))
    | succ n ih =>
      exact lexists (fun z => land (ih z)
        (lall fun y => liff (lm y x) (lall fun t => limp (lm t y) (lm t z))))
  have form {β : Type} (ψ : lang.Formula β) (w : β → ∀ i, A i) :
      Lifts u (ψ.Realize (fun j => (w j : U u A))) (fun i => ψ.Realize (fun j => w j i)) :=
    Ultraproduct.realize_formula_cast ψ w
  have binary (ψ : lang.Formula ℕ) (w : ℕ → ∀ i, A i) (x y : ∀ i, A i) :
      Lifts u (ψ.Realize (args (x : U u A) (y : U u A) (fun j => (w j : U u A))))
        (fun i => ψ.Realize (args (x i) (y i) (fun j => w j i))) := by
    simpa only [cast_args, vector_args] using form ψ (args x y w)
  apply not_not_intro
  refine ⟨U u A,e,inferInstance,?_⟩
  unfold ModelsConstruction
  have hst : membershipStructure e = st := rebuild st
  rw [hst]
  have reps (v : ℕ → U u A) : ∃ w : ℕ → ∀ i, A i, v = fun j => (w j : U u A) :=
    ⟨fun j => Quotient.out (v j), funext fun j => (Quotient.out_eq _).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (lall fun x => lall fun y => limp (lall fun z => liff (lm z x) (lm z y)) (leq x y)).2
      (Eventually.of_forall hext)
  · intro n φ v
    obtain ⟨w, rfl⟩ := reps v
    apply (lexists (q := fun i x => ∃ s, atLevel (m i) n x ∧ ∀ y, m i y s ↔ m i y x ∧
        φ.Realize (args y x (fun j => w j i))) fun x => lexists fun s => land (lv n x)
      (lall fun y => liff (lm y s) (land (lm y x) (binary φ w y x)))).2
    exact ((hsep n).filter_mono hu).mono fun i hi => hi _
  · intro φ ψ v
    obtain ⟨w, rfl⟩ := reps v
    have unary (x : ∀ i, A i) := form φ (fun _ : Fin 1 => x)
    let rel := binary ψ w
    let Ri (i : ℕ) (a b : A i) := @Formula.Realize lang (A i) _ _ ψ (args a b (fun j => w j i))
    apply (limp (lall (q := fun i a => ¬ Ri i a a) fun a => lnot (rel a a))
      (limp (lall (q := fun i a => ∀ b c, Ri i a b → Ri i b c → Ri i a c) fun a => lall fun b => lall fun c => limp (rel a b) (limp (rel b c) (rel a c)))
      (limp (lall (q := fun i a => φ.Realize (fun _ => a) → ∃ b, φ.Realize (fun _ => b) ∧
          ψ.Realize (args a b (fun j => w j i)))
        fun a => limp (unary a) (lexists fun b => land (unary b) (rel a b)))
      (lexists (q := fun i x => ∀ y, m i y x ↔ φ.Realize (fun _ => y) ∧ y ≠ x)
        fun x => lall fun y => liff (lm y x) (land (unary y) (lnot (leq y x))))))).2
    apply Eventually.of_forall
    intro i irr tr up
    obtain ⟨s, hs⟩ := hemp i
    have hn := finite_no_chain irr tr up
    exact ⟨s, fun y => ⟨fun h => (hs y h).elim, fun h => (hn y h.1).elim⟩⟩

end Transfer492

open Construction492 in
theorem OMA.solution : type_of% @OMA.S_mo_492009.main :=
  Transfer492.construction M mem extensional empty sep_level
