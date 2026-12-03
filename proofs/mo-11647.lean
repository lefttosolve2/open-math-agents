import OMAStatements.S_mo_11647
import Mathlib

namespace OMA.W234

open OMA.S_mo_11647

def eqF {V : Type} (v : V) (a : ℕ) : Formula V :=
  .conj (.ltNum v (a + 1)) (.neg (.ltNum v a))

lemma eqF_holds {V : Type} (as : V → ℕ) (v : V) (a : ℕ) :
    (eqF v a).Holds as ↔ as v = a := by
  simp only [eqF, Formula.Holds]
  omega

def bigOr {V : Type} : List (Formula V) → Formula V
  | [] => .falsum
  | p :: l => .disj p (bigOr l)

lemma bigOr_holds {V : Type} (as : V → ℕ) :
    ∀ l : List (Formula V), (bigOr l).Holds as ↔ ∃ p ∈ l, p.Holds as
  | [] => by simp [bigOr, Formula.Holds]
  | p :: l => by simp [bigOr, Formula.Holds, bigOr_holds as l]

lemma part1 (A : Finset ℕ) : ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A := by
  refine ⟨bigOr (A.toList.map (eqF ())), fun x => ?_⟩
  rw [bigOr_holds]
  simp [eqF_holds, one]

lemma part2 (E : Finset (ℕ × ℕ)) :
    ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x, y) ∈ E := by
  refine ⟨bigOr (E.toList.map (fun e => .conj (eqF false e.1) (eqF true e.2))), fun x y => ?_⟩
  rw [bigOr_holds]
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨p, ⟨e, he, rfl⟩, hp⟩
    simp only [Formula.Holds, eqF_holds, two] at hp
    obtain ⟨h1, h2⟩ := hp
    subst h1 h2
    exact he
  · intro h
    exact ⟨_, ⟨(x, y), h, rfl⟩, by simp [Formula.Holds, eqF_holds, two]⟩

theorem aux :
    (∀ A : Finset ℕ, ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A) ∧
    (∀ E : Finset (ℕ × ℕ), ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x,y) ∈ E) ∧
    (∀ (n : ℕ) (R : Fin n → Fin n → Prop), ∃ (p : Formula Unit) (q : Formula Bool),
      (∀ x, p.Holds (one x) ↔ x < n) ∧
      ∀ i j : Fin n, q.Holds (two i.val j.val) ↔ R i j) := by
  classical
  refine ⟨part1, part2, fun n R => ?_⟩
  obtain ⟨q, hq⟩ := part2 ((Finset.univ.filter (fun ij : Fin n × Fin n => R ij.1 ij.2)).image
    (fun ij => (ij.1.val, ij.2.val)))
  refine ⟨.ltNum () n, q, fun x => by simp [Formula.Holds, one], fun i j => ?_⟩
  rw [hq]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, h, ha, hb⟩
    have : a = i := Fin.ext ha
    have : b = j := Fin.ext hb
    subst a b
    exact h
  · intro h
    exact ⟨(i, j), h, rfl, rfl⟩

end OMA.W234

theorem OMA.solution : type_of% @OMA.S_mo_11647.main := OMA.W234.aux
