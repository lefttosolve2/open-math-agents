import A24Visit
import A24InitialInventory
import A24CaseFilters

/-! Reduction of the original statement to closed numerical profiles. -/
namespace Erdos1052.Fifth73
open Search

theorem witness_keeps_branch {n : ℕ} (c : Case n) : checkProfile (actualProfile n)=false :=
  visit_preserves c (profileData (actualProfile n)) 26 (initial (actualProfile n))
    primes101 (firstRemaining n) (first_remainder c) (first_inventory c)

/-- Only the finite computational premise remains in this reduction. -/
theorem exclusion_of_checked (checked : ∀ t : Profile,
    violatesFive t=false → exceedsSlots t=false → checkProfile t=true) : ExclusionAt24 := by
  rintro ⟨n,h,ha,h73,five⟩
  have c : Case n := ⟨h,ha,h73,five⟩
  obtain ⟨v,s⟩ := case_filters c
  have closed := checked (actualProfile n) v s
  exact Bool.false_ne_true ((witness_keeps_branch c).symm.trans closed)

end Erdos1052.Fifth73
