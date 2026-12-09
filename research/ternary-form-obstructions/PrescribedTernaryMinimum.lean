import UniqueTernaryCoordinate

namespace TernaryObstructions.Prescribed

/-- Every odd positive integer is the least third coordinate of arbitrarily
large represented integers congruent to seven modulo eight. -/
theorem arbitrary_odd_minimum (T : ℕ) (odd : Odd T) (bound : ℕ) :
    ∃ n>bound, n%8=7 ∧ (∃ x y : ℕ, n=x^2+y^2+125*T^2) ∧
      ∀ u v z : ℕ, n=u^2+v^2+125*z^2 → T≤z := by
  obtain ⟨n,large,mod8,atT,unique⟩ := arbitrary_unique_coordinate T T bound odd
  refine ⟨n,large,mod8,atT,?_⟩
  intro x y z rep
  by_contra! small
  exact small.ne ((unique z small.le).1 ⟨x,y,rep⟩)

end TernaryObstructions.Prescribed
