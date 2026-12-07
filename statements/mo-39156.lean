import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

/-!
Source: https://mathoverflow.net/questions/39156

For variable block size k and intersection bound l on an m*k point ground
set, the packing number is exactly m whenever choose(m+1,2)*(l-1)<k.
In particular this supplies an exact regime for growing parameters, by
comparing the first two inclusion-exclusion terms with the ground set.
-/
namespace OMA.S_mo_39156
def Pack (m k l r : ℕ) : Prop :=
  ∃ A : Fin r → Finset (Fin m × Fin k), (∀ i, (A i).card = k) ∧
    ∀ i j, i ≠ j → ((A i) ∩ (A j)).card < l

theorem main : ∀ m k l : ℕ, 0 < l → l ≤ k → (m+1).choose 2 * (l-1) < k →
    Pack m k l m ∧ ¬ Pack m k l (m+1) := by
  sorry
end OMA.S_mo_39156
