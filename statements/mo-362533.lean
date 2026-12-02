import Mathlib
/-! Character table of the symmetric group according to James
https://mathoverflow.net/questions/362533

Corrected identity: the summation is over conjugacy classes. -/
namespace OMA.S_mo_362533
abbrev G (n : ℕ) := Equiv.Perm (Fin n)
noncomputable def young {n : ℕ} (p : Nat.Partition n) : Subgroup (G n) where
  carrier := {g | ∀ k (i : Fin n), ((g i).val < ((p.parts.sort.take k).sum)) ↔ (i.val < ((p.parts.sort.take k).sum))}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb k i; exact (ha k (b i)).trans (hb k i)
  inv_mem' := by intro a ha k i; simpa using (ha k (a⁻¹ i)).symm
noncomputable def hits {n} (H : Subgroup (G n)) (g : G n) : ℚ := by
  classical
  exact ∑ x : G n, if x*g*x⁻¹ ∈ H then 1 else 0
noncomputable def indOne {n} (H : Subgroup (G n)) (g : G n) := hits H g / Nat.card H
noncomputable def cls {n} (c : ConjClasses (G n)) : Finset (G n) := by classical exact Finset.univ.filter (fun g => ConjClasses.mk g = c)
noncomputable def meet {n} (H : Subgroup (G n)) (c : ConjClasses (G n)) : ℚ := by classical exact ↑((cls c).filter (· ∈ H)).card
theorem main : ∀ n, 0 < n → ∀ l ν : Nat.Partition n,
  (Nat.card (young l) : ℚ) * Nat.card (young ν) * ((∑ g, indOne (young l) g * indOne (young ν) g) / n.factorial) =
  ∑ c : ConjClasses (G n), (n.factorial : ℚ) / (cls c).card * meet (young l) c * meet (young ν) c := by sorry
end OMA.S_mo_362533
