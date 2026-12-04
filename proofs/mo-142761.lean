import OMAStatements.S_mo_142761

open FirstOrder FirstOrder.Language

namespace Opus10PA

open OMA.S_mo_142761

variable {M : Type} [L_PA.Structure M]

def tAdd {α : Type} (a b : L_PA.Term α) : L_PA.Term α := Term.func (L := L_PA) PAFunc.add ![a, b]
def tSucc {α : Type} (a : L_PA.Term α) : L_PA.Term α := Term.func (L := L_PA) PAFunc.succ ![a]
def tZero {α : Type} : L_PA.Term α := Term.func (L := L_PA) PAFunc.zero ![]

@[simp] lemma realize_tAdd {α : Type} (v : α → M) (a b : L_PA.Term α) :
    (tAdd a b).realize v = paAdd (a.realize v) (b.realize v) := by
  unfold tAdd paAdd
  change Structure.funMap (L := L_PA) PAFunc.add (fun i => (![a, b] i).realize v) = _
  congr 1
  funext i
  fin_cases i <;> rfl

@[simp] lemma realize_tSucc {α : Type} (v : α → M) (a : L_PA.Term α) :
    (tSucc a).realize v = paSucc (a.realize v) := by
  unfold tSucc paSucc
  change Structure.funMap (L := L_PA) PAFunc.succ (fun i => (![a] i).realize v) = _
  congr 1
  funext i
  fin_cases i <;> rfl

@[simp] lemma realize_tZero {α : Type} (v : α → M) :
    (tZero : L_PA.Term α).realize v = paZero M := by
  unfold tZero paZero
  change Structure.funMap (L := L_PA) PAFunc.zero (fun i => ((![] : Fin 0 → L_PA.Term α) i).realize v) = _
  congr 1
  funext i
  exact i.elim0

lemma zero_add' (h : IsPAModel M) (x : M) : paAdd (paZero M) x = x := by
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    Term.bdEqual (tAdd tZero (Term.var (Sum.inl (Sum.inr ())))) (Term.var (Sum.inl (Sum.inr ())))
  have key := h.ind_schema 0 φ Fin.elim0
  simp only [φ, Formula.Realize, BoundedFormula.realize_bdEqual, realize_tAdd, realize_tZero,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr] at key
  apply key
  · exact h.add_zero _
  · intro y hy
    rw [h.add_succ, hy]

lemma succ_add' (h : IsPAModel M) (a x : M) : paAdd (paSucc a) x = paSucc (paAdd a x) := by
  let φ : L_PA.Formula (Fin 1 ⊕ Unit) :=
    Term.bdEqual (tAdd (tSucc (Term.var (Sum.inl (Sum.inl 0)))) (Term.var (Sum.inl (Sum.inr ()))))
      (tSucc (tAdd (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr ())))))
  have key := h.ind_schema 1 φ ![a]
  simp only [φ, Formula.Realize, BoundedFormula.realize_bdEqual, realize_tAdd, realize_tSucc,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero] at key
  apply key
  · rw [h.add_zero, h.add_zero]
  · intro y hy
    rw [h.add_succ, hy, h.add_succ]

lemma parity (h : IsPAModel M) (x : M) :
    ∃ y : M, paAdd y y = x ∨ paAdd (paAdd y y) (paSucc (paZero M)) = x := by
  let X : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr ()))
  let Y : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    BoundedFormula.ex ((Term.bdEqual (tAdd Y Y) X) ⊔ (Term.bdEqual (tAdd (tAdd Y Y) (tSucc tZero)) X))
  have key := h.ind_schema 0 φ Fin.elim0
  simp only [φ, X, Y, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_tAdd, realize_tSucc, realize_tZero,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc, Fin.val_zero, lt_self_iff_false, dite_false, cast_eq] at key
  refine key ⟨paZero M, Or.inl (h.add_zero _)⟩ ?_ x
  rintro x ⟨y, hy | hy⟩
  · exact ⟨y, Or.inr (by rw [h.add_succ, h.add_zero, hy])⟩
  · refine ⟨paSucc y, Or.inl ?_⟩
    rw [h.add_succ, succ_add' h, ← hy, h.add_succ (paAdd y y), h.add_zero]

end Opus10PA

open Opus10PA OMA.S_mo_142761 in
theorem OMA.solution : type_of% @OMA.S_mo_142761.main := by
  intro M _ h
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨y, hy | hy⟩ := parity h x
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩
  · rintro ⟨m, e, h0, hm, hadd⟩
    obtain ⟨q, hq | hq⟩ := parity h m
    · have hqm : ∃ z, paAdd q z = m := ⟨q, hq⟩
      have hmm : ∃ z, paAdd m z = m := ⟨paZero M, h.add_zero m⟩
      have h1 := hadd ⟨q, hqm⟩ ⟨q, hqm⟩ ⟨m, hmm⟩ (Or.inl hq)
      rw [hm hmm] at h1
      have h2 := congrArg (PadicInt.toZMod (p := 2)) h1
      rw [map_add, map_neg, map_one] at h2
      generalize PadicInt.toZMod (e ⟨q, hqm⟩) = t at h2
      revert t h2
      decide
    · have hm' : paAdd (paSucc q) q = m := by
        rw [succ_add' h, ← hq, h.add_succ, h.add_zero]
      have hq'm : ∃ z, paAdd (paSucc q) z = m := ⟨q, hm'⟩
      have h0m : ∃ z, paAdd (paZero M) z = m := ⟨m, zero_add' h m⟩
      have hsum : paAdd (paSucc q) (paSucc q) = paAdd (paSucc m) (paZero M) := by
        rw [h.add_zero, h.add_succ, hm']
      have h1 := hadd ⟨paSucc q, hq'm⟩ ⟨paSucc q, hq'm⟩ ⟨paZero M, h0m⟩ (Or.inr hsum)
      rw [h0 h0m] at h1
      have h3 : e ⟨paSucc q, hq'm⟩ = 0 := by
        have h4 : (2 : ℤ_[2]) * e ⟨paSucc q, hq'm⟩ = 0 := by
          rw [two_mul]
          exact h1
        rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 two_ne_zero
        · exact h5
      have h5 : e ⟨paSucc q, hq'm⟩ = e ⟨paZero M, h0m⟩ := by
        rw [h3, h0 h0m]
      have h6 := congrArg Subtype.val (e.injective h5)
      exact h.succ_ne_zero q h6
