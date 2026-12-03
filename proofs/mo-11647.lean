import OMAStatements.S_mo_11647
import Mathlib

namespace OMA.P_mo_11647
open OMA.S_mo_11647

def eqF {V : Type} (v : V) (a : ℕ) : Formula V :=
  Formula.conj (Formula.ltNum v (a + 1)) (Formula.neg (Formula.ltNum v a))

theorem eqF_holds {V : Type} (s : V → ℕ) (v : V) (a : ℕ) :
    (eqF v a).Holds s ↔ s v = a := by
  simp only [eqF, Formula.Holds]; omega

def listOr {V : Type} : List (Formula V) → Formula V
  | [] => Formula.falsum
  | p :: l => Formula.disj p (listOr l)

theorem listOr_holds {V : Type} (s : V → ℕ) (l : List (Formula V)) :
    (listOr l).Holds s ↔ ∃ p ∈ l, p.Holds s := by
  induction l with
  | nil => simp [listOr, Formula.Holds]
  | cons p l ih => simp [listOr, Formula.Holds, ih]

theorem part2 (E : Finset (ℕ × ℕ)) :
    ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x, y) ∈ E := by
  refine ⟨listOr (E.toList.map (fun e => Formula.conj (eqF false e.1) (eqF true e.2))), ?_⟩
  intro x y
  rw [listOr_holds]
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨p, ⟨e, he, rfl⟩, hp⟩
    simp only [Formula.Holds, eqF_holds, two] at hp
    obtain ⟨h1, h2⟩ := hp
    subst h1; subst h2; exact he
  · intro h
    refine ⟨_, ⟨(x, y), h, rfl⟩, ?_⟩
    simp only [Formula.Holds, eqF_holds, two]; exact ⟨trivial, trivial⟩

end OMA.P_mo_11647

open OMA.S_mo_11647 OMA.P_mo_11647 in
theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  refine ⟨?_, part2, ?_⟩
  · intro A
    refine ⟨listOr (A.toList.map (fun a => eqF () a)), ?_⟩
    intro x
    rw [listOr_holds]
    simp only [List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨p, ⟨a, ha, rfl⟩, hp⟩
      rw [eqF_holds] at hp
      simp only [one] at hp
      rw [hp]; exact ha
    · intro h
      exact ⟨_, ⟨x, h, rfl⟩, by rw [eqF_holds]; rfl⟩
  · intro n R
    classical
    obtain ⟨q, hq⟩ := part2 ((Finset.univ.filter (fun ij : Fin n × Fin n => R ij.1 ij.2)).image
      (fun ij => (ij.1.val, ij.2.val)))
    refine ⟨Formula.ltNum () n, q, fun x => Iff.rfl, ?_⟩
    intro i j
    rw [hq]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i', j'⟩, h, he⟩
      simp only [Prod.mk.injEq] at he
      have hi : i' = i := Fin.ext he.1
      have hj : j' = j := Fin.ext he.2
      subst hi; subst hj; exact h
    · intro h
      exact ⟨(i, j), h, rfl⟩
