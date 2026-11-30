import A24Shape

namespace Erdos1052.Fifth73
open Finset

/-- If an unassigned base lies outside a finite list, it contributes at most
`t`. Inside the list only the excess over that baseline is charged. The
lemma remains valid when some of the potential small bases are absent. -/
theorem optional_product_bound (U S : Finset ℕ) (f upper : ℕ → ℚ) (t : ℚ)
    (tpos : 0 < t) (pos : ∀ p ∈ U, 0 ≤ f p)
    (inside : ∀ p ∈ U, p ∈ S → f p ≤ upper p)
    (outside : ∀ p ∈ U, p ∉ S → f p ≤ t) :
    U.prod f ≤ t^U.card * S.prod (fun p => max 1 (upper p / t)) := by
  let g := fun p => if p ∈ S then max 1 (upper p / t) else 1
  have fg (p) (hp : p ∈ U) : f p ≤ t*g p := by
    by_cases hs : p ∈ S
    · have h : upper p / t ≤ g p := by simp [g,hs]
      have u := (div_le_iff₀ tpos).mp h
      simpa [mul_comm] using (inside p hp hs).trans u
    · simpa [g,hs] using outside p hp hs
  have gg : U.prod g ≤ S.prod (fun p => max 1 (upper p/t)) := by
    change (∏ p ∈ U, if p ∈ S then max 1 (upper p/t) else 1) ≤ _
    rw [← Finset.prod_filter]
    exact Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p _ => zero_le_one.trans (le_max_left _ _)) (fun p _ _ => le_max_left _ _)
  calc
    U.prod f ≤ ∏ p ∈ U, t*g p := Finset.prod_le_prod pos fg
    _ = t^U.card * U.prod g := by rw [Finset.prod_mul_distrib,Finset.prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left gg (pow_nonneg tpos.le _)

/-- Combine compulsory bases, distinct large bases, and the other unfilled slots. -/
theorem three_part_product_bound (M H U S : Finset ℕ) (f upper : ℕ → ℚ)
    (large pivot : ℚ) (hpivot : 0 < pivot) (pos : ∀ p, 0 ≤ f p)
    (hm : ∀ p ∈ M, f p ≤ upper p) (hh : ∀ p ∈ H, f p ≤ large)
    (inside : ∀ p ∈ U, p ∈ S → f p ≤ upper p)
    (outside : ∀ p ∈ U, p ∉ S → f p ≤ pivot) :
    M.prod f * H.prod f * U.prod f ≤ M.prod upper * large^H.card *
      (pivot^U.card * S.prod (fun p => max 1 (upper p/pivot))) := by
  have pm := Finset.prod_le_prod (fun p (_ : p ∈ M) => pos p) hm
  have ph := Finset.prod_le_prod (fun p (_ : p ∈ H) => pos p) hh
  rw [Finset.prod_const] at ph
  have pu := optional_product_bound U S f upper pivot hpivot (fun p _ => pos p) inside outside
  exact mul_le_mul (mul_le_mul pm ph (Finset.prod_nonneg (fun p _ => pos p))
    ((Finset.prod_nonneg (fun p _ => pos p)).trans pm)) pu
    (Finset.prod_nonneg (fun p _ => pos p))
    (mul_nonneg ((Finset.prod_nonneg (fun p _ => pos p)).trans pm)
      ((Finset.prod_nonneg (fun p _ => pos p)).trans ph))

end Erdos1052.Fifth73
