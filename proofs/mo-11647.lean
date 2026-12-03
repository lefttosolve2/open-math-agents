import OMAStatements.S_mo_11647
import Mathlib

open OMA.S_mo_11647

def OMA.eqF {V : Type} (v : V) (a : ℕ) : Formula V :=
  Formula.conj (Formula.ltNum v (a+1)) (Formula.neg (Formula.ltNum v a))

theorem OMA.eqF_holds {V : Type} (f : V → ℕ) (v : V) (a : ℕ) :
    (OMA.eqF v a).Holds f ↔ f v = a := by
  simp only [OMA.eqF, Formula.Holds]
  omega

theorem OMA.part1 (A : Finset ℕ) : ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Formula.falsum, fun x => by simp [Formula.Holds]⟩
  | insert a s _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Formula.disj (OMA.eqF () a) p, fun x => ?_⟩
    simp only [Formula.Holds, OMA.eqF_holds, hp, Finset.mem_insert, one]

theorem OMA.part2 (E : Finset (ℕ × ℕ)) :
    ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x,y) ∈ E := by
  induction E using Finset.induction_on with
  | empty => exact ⟨Formula.falsum, fun x y => by simp [Formula.Holds]⟩
  | insert a s _ ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨Formula.disj (Formula.conj (OMA.eqF false a.1) (OMA.eqF true a.2)) q, fun x y => ?_⟩
    simp only [Formula.Holds, OMA.eqF_holds, hq, Finset.mem_insert, two]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · left; subst h1; subst h2; rfl
      · right; exact h
    · rintro (h | h)
      · left; subst h; exact ⟨rfl, rfl⟩
      · right; exact h

theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  classical
  refine ⟨OMA.part1, OMA.part2, fun n R => ?_⟩
  obtain ⟨q, hq⟩ := OMA.part2 ((Finset.univ.filter (fun ij : Fin n × Fin n => R ij.1 ij.2)).image
    (fun ij => (ij.1.val, ij.2.val)))
  refine ⟨Formula.ltNum () n, q, fun x => by simp [Formula.Holds, one], fun i j => ?_⟩
  rw [hq]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, h, h1, h2⟩
    have ha : a = i := Fin.ext h1
    have hb : b = j := Fin.ext h2
    subst ha; subst hb; exact h
  · intro h; exact ⟨⟨i, j⟩, h, rfl, rfl⟩
