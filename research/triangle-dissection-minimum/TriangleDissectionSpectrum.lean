import TwoTileExtension
import ParityBaseBoards
import RealDissections

open OMA.S_oeis_a290653
namespace TriLower

/-- The two parity seeds reach every tile count from fifteen onward. -/
theorem perfect_dissection_of_ge_fifteen {n : ℕ} (hn : 15 ≤ n) : HasPerfectDissection n := by
  have extend (a k : ℕ) (ha : TwoTile.Admissible a) : TwoTile.Admissible (a + 2*k) := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have eq : a + 2*k + 2 = a + 2*(k+1) := by omega
      exact eq ▸ ih.add_two
  by_cases odd : n % 2 = 1
  · have eq : 15 + 2*((n-15)/2) = n := by omega
    exact eq ▸ (extend 15 ((n-15)/2) TwoTile.fifteen_admissible).perfect
  · have eq : 16 + 2*((n-16)/2) = n := by omega
    exact eq ▸ (extend 16 ((n-16)/2) TwoTile.sixteen_admissible).perfect

/-- A nontrivial perfect equilateral triangle dissection exists exactly from order fifteen. -/
theorem perfect_dissection_spectrum {n : ℕ} (hn : 2 ≤ n) :
    HasPerfectDissection n ↔ 15 ≤ n :=
  ⟨fun h => least_perfect_dissection.2 ⟨hn,h⟩, perfect_dissection_of_ge_fifteen⟩

theorem real_perfect_dissection_spectrum {n : ℕ} (hn : 2 ≤ n) :
    HasRealPerfectDissection n ↔ 15 ≤ n :=
  (real_iff_integer_dissection n).trans (perfect_dissection_spectrum hn)

/-- Including the one-piece dissection gives the full set of natural orders. -/
theorem all_perfect_dissection_orders (n : ℕ) :
    HasPerfectDissection n ↔ n = 1 ∨ 15 ≤ n := by
  have one : HasPerfectDissection 1 := by
    obtain ⟨_,_,side,T,_,shape,_⟩ := Fig8.fifteen
    let i : Fin 15 := 0
    refine ⟨(side i : ℝ),T i,fun _ => side i,fun _ => T i,shape i,fun _ => shape i,
      Set.Subset.antisymm (Set.iUnion_subset (fun _ => fun _ h => h))
        (Set.subset_iUnion (fun _ : Fin 1 => T i) 0),?_,?_⟩ <;> intro j k h <;> exact (h (Subsingleton.elim _ _)).elim
  have zero : ¬ HasPerfectDissection 0 := by
    rintro ⟨L,S,_,T,outer,_,cover,_⟩
    obtain ⟨x,hx⟩ := equilateral_interior_nonempty outer
    have mem : x ∈ S := interior_subset hx
    rw [← cover] at mem
    simp at mem
  constructor
  · intro h
    by_cases hi : 2 ≤ n
    · exact Or.inr ((perfect_dissection_spectrum hi).mp h)
    · have cases : n = 0 ∨ n = 1 := by omega
      rcases cases with rfl | rfl
      · exact (zero h).elim
      · exact Or.inl rfl
  · rintro (rfl | hi)
    · exact one
    · exact perfect_dissection_of_ge_fifteen hi

theorem all_real_perfect_dissection_orders (n : ℕ) :
    HasRealPerfectDissection n ↔ n = 1 ∨ 15 ≤ n :=
  (real_iff_integer_dissection n).trans (all_perfect_dissection_orders n)

end TriLower
#print axioms TriLower.perfect_dissection_spectrum
#print axioms TriLower.real_perfect_dissection_spectrum
#print axioms TriLower.all_perfect_dissection_orders
#print axioms TriLower.all_real_perfect_dissection_orders
