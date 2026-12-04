import Mathlib
import OMAStatements.S_mo_474637



/-!
# Are equi-expressivity relations always congruences on Post's lattice?

Source: https://mathoverflow.net/questions/474637 (Noah Schweber, 7 July 2024).

Given a Boolean clone `C` over `{⊤, ⊥}` (`Bool`), let `FOL^C` be first-order logic with
`∀`, `∃`, `=`, the symbols of a first-order language `L`, and connectives given by the operations
in `C` replacing the usual Boolean connectives. For an `L`-structure `M` and clones `C, D`,
equi-expressivity `C ~_M D` holds when `FOL^C` and `FOL^D` define the exact same relations on `M`
(allowing parameters from `M` throughout).

The question asks whether `~_M` is always a congruence on Post's lattice of Boolean clones
(preserving both the lattice meet `C ∩ D` and join `C ∨ D`). Excluded: the author's remarks on
the open-ended general problem of characterizing all equivalence relations of the form `~_M`.
-/
namespace OMA.S_mo_474637

open FirstOrder

private abbrev L₀ : FirstOrder.Language.{0, 0} := FirstOrder.Language.empty
local instance : L₀.Structure Bool := FirstOrder.Language.emptyStructure

private def A : BoolOpFam := fun n => {f | ∃ i : Fin n, ∀ x, x i ≤ f x}
private def B : BoolOpFam := fun n => {f | ∃ i : Fin n, ∀ x, f x ≤ x i}

private lemma aClone : IsClone A := by
  constructor
  · exact fun n i => ⟨i, fun _ => le_rfl⟩
  · rintro m n f ⟨i, hi⟩ g hg
    obtain ⟨j, hj⟩ := hg i
    exact ⟨j, fun x => (hj x).trans (hi fun k => g k x)⟩

private lemma bClone : IsClone B := by
  constructor
  · exact fun n i => ⟨i, fun _ => le_rfl⟩
  · rintro m n f ⟨i, hi⟩ g hg
    obtain ⟨j, hj⟩ := hg i
    exact ⟨j, fun x => (hi fun k => g k x).trans (hj x)⟩

private abbrev F (C : BoolOpFam) (k : Nat) := FOLCloneFormula L₀ Bool C k

private def tt {C : BoolOpFam} {k : ℕ} : F C k :=
  .eq (.var (.inl true)) (.var (.inl true))

private def ff {C : BoolOpFam} {k : ℕ} : F C k :=
  .eq (.var (.inl true)) (.var (.inl false))

private lemma eval_tt {C : BoolOpFam} {k : ℕ} (v : Fin k → Bool) :
    evalFOLClone (tt : F C k) v = true := by simp [tt, evalFOLClone]

private lemma eval_ff {C : BoolOpFam} {k : ℕ} (v : Fin k → Bool) :
    evalFOLClone (ff : F C k) v = false := by simp [ff, evalFOLClone]

private def imp {k : ℕ} (p q : F A k) : F A k :=
  .conn (fun x : Fin 2 → Bool => !x 0 || x 1)
    (⟨1, by intro x; cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp [h₀, h₁]⟩) ![p, q]

private def nonimp {k : ℕ} (p q : F B k) : F B k :=
  .conn (fun x : Fin 2 → Bool => x 0 && !x 1)
    (⟨0, by intro x; cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp [h₀, h₁]⟩) ![p, q]

private lemma eval_imp {k : ℕ} (p q : F A k) (v : Fin k → Bool) :
    evalFOLClone (imp p q) v = (!evalFOLClone p v || evalFOLClone q v) := by
  simp [imp, evalFOLClone]

private lemma eval_nonimp {k : ℕ} (p q : F B k) (v : Fin k → Bool) :
    evalFOLClone (nonimp p q) v = (evalFOLClone p v && !evalFOLClone q v) := by
  simp [nonimp, evalFOLClone]

private structure Gates (C : BoolOpFam) where
  neg : ∀ {k}, F C k → F C k
  conj : ∀ {k}, F C k → F C k → F C k
  evalNeg : ∀ {k} (p : F C k) (v : Fin k → Bool),
    evalFOLClone (neg p) v = !evalFOLClone p v
  evalConj : ∀ {k} (p q : F C k) (v : Fin k → Bool),
    evalFOLClone (conj p q) v = (evalFOLClone p v && evalFOLClone q v)

private def gatesA : Gates A where
  neg p := imp p ff
  conj p q := imp (imp p (imp q ff)) ff
  evalNeg p v := by simp [eval_imp, eval_ff]
  evalConj p q v := by simp [eval_imp, eval_ff]

private def gatesB : Gates B where
  neg p := nonimp tt p
  conj p q := nonimp p (nonimp tt q)
  evalNeg p v := by simp [eval_nonimp, eval_tt]
  evalConj p q v := by simp [eval_nonimp, eval_tt]

private def Gates.disj {C : BoolOpFam} (G : Gates C) {k : ℕ} (p q : F C k) : F C k :=
  G.neg (G.conj (G.neg p) (G.neg q))

private lemma eval_disj {C : BoolOpFam} (G : Gates C) {k : ℕ} (p q : F C k)
    (v : Fin k → Bool) :
    evalFOLClone (G.disj p q) v = (evalFOLClone p v || evalFOLClone q v) := by
  simp [Gates.disj, G.evalNeg, G.evalConj]

private def Gates.compile {C : BoolOpFam} (G : Gates C) {k : ℕ} :
    {n : ℕ} → ((Fin n → Bool) → Bool) → (Fin n → F C k) → F C k
  | 0, f, _ => if f Fin.elim0 then tt else ff
  | _n+1, f, ps =>
    G.disj (G.conj (ps 0) (G.compile (fun w => f (Fin.cons true w)) (Fin.tail ps)))
      (G.conj (G.neg (ps 0)) (G.compile (fun w => f (Fin.cons false w)) (Fin.tail ps)))

private lemma eval_compile {C : BoolOpFam} (G : Gates C) {k : ℕ} (v : Fin k → Bool) :
    ∀ {n : ℕ} (f : (Fin n → Bool) → Bool) (ps : Fin n → F C k),
      evalFOLClone (G.compile f ps) v = f (fun i => evalFOLClone (ps i) v) := by
  intro n
  induction n with
  | zero =>
    intro f ps
    have h : (fun i => evalFOLClone (ps i) v) = Fin.elim0 := by funext i; exact i.elim0
    rw [Gates.compile, h]
    cases f Fin.elim0 <;> simp [eval_ff, eval_tt]
  | succ n ih =>
    intro f ps
    let w := fun i => evalFOLClone (ps i) v
    rw [Gates.compile, eval_disj, G.evalConj, G.evalConj, G.evalNeg, ih, ih]
    change (w 0 && f (Fin.cons true (Fin.tail w)) ||
      !w 0 && f (Fin.cons false (Fin.tail w))) = f w
    generalize he : w 0 = a
    cases a <;> simp [← he, Fin.cons_self_tail] <;> simp [he]

private def translate {C D : BoolOpFam} (G : Gates D) : {k : ℕ} → F C k → F D k
  | _, .eq s t => .eq s t
  | _, .rel r _ => nomatch r
  | _, .conn f _ ps => G.compile f (fun i => translate G (ps i))
  | _, .all p => .all (translate G p)
  | _, .ex p => .ex (translate G p)

private lemma eval_translate {C D : BoolOpFam} (G : Gates D) :
    ∀ {k} (p : F C k) (v : Fin k → Bool),
      evalFOLClone (translate G p) v = evalFOLClone p v := by
  intro k p
  induction p with
  | eq s t => intro v; rfl
  | rel r ts => nomatch r
  | conn f hf ps ih => intro v; simp [translate, eval_compile, evalFOLClone, ih]
  | all p ih => intro v; simp [translate, evalFOLClone, ih]
  | ex p ih => intro v; simp [translate, evalFOLClone, ih]

private lemma equiAB : EquiExpressive L₀ Bool A B := by
  intro k S
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨translate gatesB p, fun v => by rw [eval_translate]; exact hp v⟩
  · rintro ⟨p, hp⟩
    exact ⟨translate gatesA p, fun v => by rw [eval_translate]; exact hp v⟩

private def readVar {k : ℕ} (v : Fin k → Bool) (a : Bool ⊕ Fin k) : Bool :=
  Sum.elim id v a

private lemma term_atom {k : ℕ} (t : L₀.Term (Bool ⊕ Fin k)) :
    ∃ a : Bool ⊕ Fin k, ∀ v, t.realize (Sum.elim id v) = readVar v a := by
  cases t with
  | var a => exact ⟨a, fun _ => rfl⟩
  | func f ts => nomatch f

private def unbind {k : ℕ} (a : Bool ⊕ Fin (k+1)) : Option (Bool ⊕ Fin k) :=
  match a with
  | .inl b => some (.inl b)
  | .inr i => Fin.lastCases none (fun j => some (.inr j)) i

private lemma readVar_snoc {k : ℕ} (v : Fin k → Bool) (x : Bool) (a : Bool ⊕ Fin (k+1)) :
    readVar (Fin.snoc v x) a = ((unbind a).map (readVar v)).getD x := by
  cases a with
  | inl b => rfl
  | inr i => induction i using Fin.lastCases <;> simp [readVar, unbind]

private def quantEq {k : ℕ} (all : Bool) (a b : Option (Bool ⊕ Fin k)) :
    (Bool ⊕ Fin k) × (Bool ⊕ Fin k) :=
  match a, b with
  | some a, some b => (a, b)
  | none, none => (.inl true, .inl true)
  | _, _ => (.inl true, .inl (!all))

private lemma quantEq_all {k : ℕ} (v : Fin k → Bool) (a b : Option (Bool ⊕ Fin k)) :
    (∀ x : Bool, (a.map (readVar v)).getD x = (b.map (readVar v)).getD x) ↔
    readVar v (quantEq true a b).1 = readVar v (quantEq true a b).2 := by
  cases a <;> cases b <;> simp [quantEq, readVar]

private lemma quantEq_ex {k : ℕ} (v : Fin k → Bool) (a b : Option (Bool ⊕ Fin k)) :
    (∃ x : Bool, (a.map (readVar v)).getD x = (b.map (readVar v)).getD x) ↔
    readVar v (quantEq false a b).1 = readVar v (quantEq false a b).2 := by
  cases a <;> cases b <;> simp [quantEq, readVar]

private lemma meet_proj {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ cloneMeet A B n) :
    ∃ i : Fin n, ∀ x, f x = x i := by
  change (∃ i : Fin n, ∀ x, x i ≤ f x) ∧ (∃ i : Fin n, ∀ x, f x ≤ x i) at hf
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hf
  have he : i = j := by
    by_contra h
    let x : Fin n → Bool := fun a => decide (a = i)
    have hx := (hi x).trans (hj x)
    simp [x, Ne.symm h] at hx
    exact (by decide : ¬true ≤ false) hx
  subst j
  exact ⟨i, fun x => le_antisymm (hj x) (hi x)⟩

private lemma formula_atom {k : ℕ} (p : F (cloneMeet A B) k) :
    ∃ a b : Bool ⊕ Fin k, ∀ v,
      evalFOLClone p v = true ↔ readVar v a = readVar v b := by
  induction p with
  | eq s t =>
    obtain ⟨a, ha⟩ := term_atom s
    obtain ⟨b, hb⟩ := term_atom t
    exact ⟨a, b, fun v => by simp [evalFOLClone, ha, hb]⟩
  | rel r ts => nomatch r
  | conn f hf ps ih =>
    obtain ⟨i, hi⟩ := meet_proj hf
    obtain ⟨a, b, hab⟩ := ih i
    exact ⟨a, b, fun v => by simpa [evalFOLClone, hi] using hab v⟩
  | all p ih =>
    obtain ⟨a, b, hab⟩ := ih
    let q := quantEq true (unbind a) (unbind b)
    refine ⟨q.1, q.2, fun v => ?_⟩
    simp only [evalFOLClone, decide_eq_true_eq, hab, readVar_snoc]
    exact quantEq_all v _ _
  | ex p ih =>
    obtain ⟨a, b, hab⟩ := ih
    let q := quantEq false (unbind a) (unbind b)
    refine ⟨q.1, q.2, fun v => ?_⟩
    simp only [evalFOLClone, decide_eq_true_eq, hab, readVar_snoc]
    exact quantEq_ex v _ _

private def target : Set (Fin 2 → Bool) := {v | v 0 = false ∧ v 1 = false}

private lemma target_B : IsFOLCloneDefinable L₀ Bool (cloneMeet B B) target := by
  have he : cloneMeet B B = B := inf_idem B
  rw [he]
  let atom : Fin 2 → F B 2 := fun i => .eq (.var (.inr i)) (.var (.inl false))
  refine ⟨gatesB.conj (atom 0) (atom 1), fun v => ?_⟩
  rw [gatesB.evalConj]
  simp [target, atom, evalFOLClone]
  exact ⟨fun h => ⟨@decide_eq_true _ (Classical.propDecidable _) h.1, @decide_eq_true _ (Classical.propDecidable _) h.2⟩,
    fun h => ⟨@of_decide_eq_true _ (Classical.propDecidable _) h.1, @of_decide_eq_true _ (Classical.propDecidable _) h.2⟩⟩

private lemma target_not_AmeetB : ¬ IsFOLCloneDefinable L₀ Bool (cloneMeet A B) target := by
  rintro ⟨p, hp⟩
  obtain ⟨a, b, hab⟩ := formula_atom p
  have h (v : Fin 2 → Bool) := (hp v).trans (hab v)
  have ht (v : Fin 2 → Bool) :
      (v 0 = false ∧ v 1 = false) ↔ readVar v a = readVar v b := h v
  clear hp hab h p
  have h₀₀ := ht ![false, false]
  have h₀₁ := ht ![false, true]
  have h₁₀ := ht ![true, false]
  have h₁₁ := ht ![true, true]
  clear ht
  rcases a with a | a <;> rcases b with b | b
  · cases a <;> cases b <;> simp_all [readVar]
  · cases a <;> fin_cases b <;> simp_all [readVar]
  · fin_cases a <;> cases b <;> simp_all [readVar]
  · fin_cases a <;> fin_cases b <;> simp_all [readVar]


theorem solution_proof : ¬ (
    ∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [Nonempty M] [L.Structure M]
      (C₁ C₂ D₁ D₂ : BoolOpFam),
      IsClone C₁ → IsClone C₂ → IsClone D₁ → IsClone D₂ →
      EquiExpressive L M C₁ C₂ → EquiExpressive L M D₁ D₂ →
      EquiExpressive L M (cloneMeet C₁ D₁) (cloneMeet C₂ D₂) ∧
      EquiExpressive L M (cloneJoin C₁ D₁) (cloneJoin C₂ D₂)) := by
  intro h
  have H := h L₀ Bool A B B B aClone bClone bClone bClone equiAB
    (by intro k S; rfl)
  exact target_not_AmeetB ((H.1 2 target).mpr target_B)

end OMA.S_mo_474637

open OMA.S_mo_474637 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474637.main) := by
  exact solution_proof
