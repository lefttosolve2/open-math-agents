import OMAStatements.S_mo_457964

namespace OMA.P_mo_457964

open OMA.S_mo_457964 MonoidAlgebra
open scoped BigOperators

private lemma fourierCoordinate_eq_mul {k G : Type} [Field k] [Group G]
    (f e : MonoidAlgebra k G) :
    fourierCoordinate f e = f * e := by
  unfold fourierCoordinate
  rw [Finsupp.sum, ← Finset.sum_mul]
  congr 1
  exact MonoidAlgebra.sum_coeff_single f

theorem solution : type_of% @OMA.S_mo_457964.main := by
  intro k G ι _ _ _ _ p _ _ _ e hcent hidem _ horth hsum
  refine ⟨{
    toFun := fun f i => (⟨f * e i, by rw [mul_assoc, hidem i]⟩ : block (e i))
    invFun := fun v => ∑ i, (v i).val
    left_inv := fun f => by
      dsimp only
      rw [← Finset.mul_sum, hsum, mul_one]
    right_inv := fun v => by
      funext i
      apply Subtype.ext
      change (∑ j, (v j).val) * e i = (v i).val
      rw [Finset.sum_mul]
      rw [Finset.sum_eq_single i]
      · exact (v i).property
      · intro j _ hji
        rw [← (v j).property, mul_assoc, horth j i hji, mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
  }, ?_, ?_, ?_⟩
  · intro f i
    exact (fourierCoordinate_eq_mul f (e i)).symm
  · intro v
    rfl
  · intro f g i
    change f * g * e i = (f * e i) * (g * e i)
    calc
      f * g * e i = f * g * (e i * e i) := by rw [hidem i]
      _ = f * (g * e i) * e i := by rw [← mul_assoc, ← mul_assoc]
      _ = f * (e i * g) * e i := by rw [hcent i g]
      _ = f * e i * (g * e i) := by rw [← mul_assoc f (e i) g, mul_assoc (f * e i) g (e i)]

end OMA.P_mo_457964

theorem OMA.solution : type_of% @OMA.S_mo_457964.main :=
  OMA.P_mo_457964.solution
