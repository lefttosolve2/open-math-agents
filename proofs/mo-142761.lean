import OMAStatements.S_mo_142761
import Mathlib

namespace OMA.W202

open FirstOrder FirstOrder.Language OMA.S_mo_142761

def fZ : L_PA.Functions 0 := PAFunc.zero
def fS : L_PA.Functions 1 := PAFunc.succ
def fA : L_PA.Functions 2 := PAFunc.add

def tZ {β : Type} : L_PA.Term β := Term.func fZ ![]
def tS {β : Type} (t : L_PA.Term β) : L_PA.Term β := Term.func fS ![t]
def tA {β : Type} (t s : L_PA.Term β) : L_PA.Term β := Term.func fA ![t, s]

section
variable {M : Type} [L_PA.Structure M] {β : Type} (v : β → M)

@[simp] lemma rZ : (tZ : L_PA.Term β).realize v = paZero M := by
  show Structure.funMap (L := L_PA) PAFunc.zero (fun i => (![] i : L_PA.Term β).realize v) = _
  unfold paZero; congr 1; funext i; exact i.elim0
@[simp] lemma rS (t : L_PA.Term β) : (tS t).realize v = paSucc (t.realize v) := by
  show Structure.funMap (L := L_PA) PAFunc.succ (fun i => (![t] i).realize v) = _
  unfold paSucc; congr 1; funext i; fin_cases i; rfl
@[simp] lemma rA (t s : L_PA.Term β) : (tA t s).realize v = paAdd (t.realize v) (s.realize v) := by
  show Structure.funMap (L := L_PA) PAFunc.add (fun i => (![t, s] i).realize v) = _
  unfold paAdd; congr 1; funext i; fin_cases i <;> rfl
end

variable {M : Type} [L_PA.Structure M]

-- 0 + x = x
lemma zero_add' (hM : IsPAModel M) (x : M) : paAdd (paZero M) x = x := by
  let xv : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) := Term.bdEqual (tA tZ xv) xv
  have := hM.ind_schema 0 φ Fin.elim0
  simp only [φ, xv, Formula.Realize, BoundedFormula.realize_bdEqual, rA, rZ,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr] at this
  refine this (hM.add_zero _) ?_ x
  intro x hx
  rw [hM.add_succ, hx]

lemma succ_add' (hM : IsPAModel M) (a x : M) : paAdd (paSucc a) x = paSucc (paAdd a x) := by
  let xv : L_PA.Term ((Fin 1 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let av : L_PA.Term ((Fin 1 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inl 0))
  let φ : L_PA.Formula (Fin 1 ⊕ Unit) := Term.bdEqual (tA (tS av) xv) (tS (tA av xv))
  have := hM.ind_schema 1 φ (fun _ => a)
  simp only [φ, xv, av, Formula.Realize, BoundedFormula.realize_bdEqual, rA, rS,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr] at this
  refine this (by rw [hM.add_zero, hM.add_zero]) ?_ x
  intro x hx
  rw [hM.add_succ, hx, hM.add_succ]

lemma parity (hM : IsPAModel M) (x : M) :
    (∃ y : M, paAdd y y = x) ∨ (∃ y : M, paAdd (paAdd y y) (paSucc (paZero M)) = x) := by
  let xv : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr ()))
  let yv : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    (Term.bdEqual (tA yv yv) xv).ex ⊔ (Term.bdEqual (tA (tA yv yv) (tS tZ)) xv).ex
  have := hM.ind_schema 0 φ Fin.elim0
  have hsn : ∀ a : M, (Fin.snoc (α := fun _ => M) (default : Fin 0 → M) a 0 : M) = a := fun a => rfl
  simp only [φ, xv, yv, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, rA, rS, rZ,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, hsn] at this
  refine this (Or.inl ⟨paZero M, hM.add_zero _⟩) ?_ x
  intro x hx
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · right; exact ⟨y, by rw [hM.add_succ, hM.add_zero, hy]⟩
  · left
    refine ⟨paSucc y, ?_⟩
    rw [hM.add_succ, succ_add' hM, ← hy, hM.add_succ, hM.add_zero]

end OMA.W202

open OMA.S_mo_142761 in
theorem OMA.solution : type_of% @OMA.S_mo_142761.main := by
  intro M _ hM
  refine ⟨OMA.W202.parity hM, ?_⟩
  rintro ⟨m, e, h0, hm, hadd⟩
  rcases OMA.W202.parity hM m with ⟨y, hy⟩ | ⟨y, hy⟩
  · have hyS : ∃ z : M, paAdd y z = m := ⟨y, hy⟩
    have := hadd ⟨y, hyS⟩ ⟨y, hyS⟩ ⟨m, ⟨paZero M, hM.add_zero m⟩⟩ (Or.inl hy)
    rw [hm] at this
    have hu : IsUnit (2 : @PadicInt 2 ⟨Nat.prime_two⟩) :=
      IsUnit.of_mul_eq_one (-(e ⟨y, hyS⟩)) (by rw [mul_neg, two_mul, this, neg_neg])
    have := @PadicInt.p_nonunit 2 ⟨Nat.prime_two⟩
    exact this (by exact_mod_cast hu)
  · have htS : ∃ z : M, paAdd (paSucc y) z = m :=
      ⟨y, by rw [OMA.W202.succ_add' hM, ← hy, hM.add_succ, hM.add_zero]⟩
    have h0S : ∃ z : M, paAdd (paZero M) z = m := ⟨m, OMA.W202.zero_add' hM m⟩
    have := hadd ⟨paSucc y, htS⟩ ⟨paSucc y, htS⟩ ⟨paZero M, h0S⟩
      (Or.inr (by show paAdd (paSucc y) (paSucc y) = paAdd (paSucc m) (paZero M); rw [hM.add_zero, ← hy, hM.add_succ,
        OMA.W202.succ_add' hM, hM.add_succ, hM.add_zero]))
    rw [h0, add_self_eq_zero, ← h0 h0S] at this
    have := congrArg Subtype.val (e.injective this)
    exact hM.succ_ne_zero y this
