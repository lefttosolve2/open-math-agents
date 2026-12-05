import OMAStatements.S_mo_457964
import Mathlib

theorem OMA.aux_fourierCoordinate {k G : Type} [Field k] [Group G] (f e : MonoidAlgebra k G) :
    OMA.S_mo_457964.fourierCoordinate f e = f * e := by
  unfold OMA.S_mo_457964.fourierCoordinate
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]

theorem OMA.solution : type_of% @OMA.S_mo_457964.main := by
  intro k G ι _ _ _ _ p _ _ _ e hc hidem _ horth hsum
  refine ⟨⟨fun f i => (⟨f * e i, by rw [mul_assoc, hidem i]⟩ :
      {x : MonoidAlgebra k G // x * e i = x}), fun v => ∑ i, (v i).val, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro f
    show ∑ i, f * e i = f
    rw [← Finset.mul_sum, hsum, mul_one]
  · intro v
    funext i
    apply Subtype.ext
    show (∑ j, (v j).val) * e i = (v i).val
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact (v i).2
    · intro j _ hji
      have h := (v j).2
      rw [← h, mul_assoc, horth j i hji, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro f i
    exact (OMA.aux_fourierCoordinate f (e i)).symm
  · intro v
    rfl
  · intro f g i
    show f * g * e i = f * e i * (g * e i)
    rw [mul_assoc f (e i), ← mul_assoc (e i) g (e i), hc i g, mul_assoc g, hidem i, mul_assoc]
