import OMAStatements.S_mo_77617
import Mathlib
open OMA.S_mo_77617 FirstOrder
private def edge : L.BoundedFormula Empty 2 :=
  .rel Rel.mem ![.var (.inr 0), .var (.inr 1)]
private def phi : L.Sentence := (⊤ : L.BoundedFormula Empty 1).ex ⊓ edge.ex.all
private theorem spec (a : Ordinal) (R : Set Ordinal) : Holds phi a R ↔ (Nonempty (Set.Iio a) ∧ ∀ x : Set.Iio a, ∃ y : Set.Iio a, x < y) := by
  classical
  letI := structureOn a R
  change phi.Realize (Set.Iio a) ↔ _
  simp only [phi, edge, Language.Sentence.Realize, Language.Formula.Realize, Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_top, Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_rel]
  change ((∃ _ : Set.Iio a, True) ∧ ∀ x : Set.Iio a, ∃ y : Set.Iio a, x < y) ↔ _
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77617.main) := by
  intro h
  have hw := (h Cardinal.aleph0).2 Cardinal.isRegular_aleph0
  obtain ⟨a, ha, hr⟩ := hw phi ∅ (by simp) (by
    apply (spec _ _).2
    rw [Cardinal.ord_aleph0]
    exact ⟨⟨⟨0, Ordinal.omega0_pos⟩⟩, fun x => ⟨⟨Order.succ x.val, by exact Ordinal.isSuccLimit_omega0.succ_lt x.property⟩, by
      show x.val < Order.succ x.val
      exact Order.lt_succ _⟩⟩)
  rw [Cardinal.ord_aleph0] at ha
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
  obtain ⟨hne, hn⟩ := (spec _ _).1 hr
  cases n with
  | zero => obtain ⟨x,hx⟩ := hne.some; simpa using hx
  | succ n =>
    let x : Set.Iio ((n+1 : ℕ) : Ordinal) := ⟨n, by simp⟩
    obtain ⟨y, hy⟩ := hn x
    have h1 : (n : Ordinal) < y.val := hy
    have h2 : y.val < (↑(n+1 : ℕ) : Ordinal) := y.property
    have heq : (↑(n+1 : ℕ) : Ordinal) = Order.succ (n : Ordinal) := by
      rw [Nat.cast_succ]
      exact (Order.succ_eq_add_one _).symm
    exact (not_le_of_gt h1) (Order.lt_succ_iff.mp (lt_of_lt_of_le h2 heq.le))
