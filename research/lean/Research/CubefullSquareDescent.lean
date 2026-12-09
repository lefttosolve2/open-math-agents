import Research.CubefullNeighbors

/-!
# Smaller cubefull pairs below a square

If the larger member is a square with cubefull square root, factor its
predecessor as `(m-1)(m+1)`. All odd prime powers in either factor survive
intact there since the factors differ by two. A factor that is odd or is
already divisible by eight is therefore cubefull itself.
-/

namespace CubeCheck

private theorem of_two_apart {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (gap : v = u + 2 ∨ u = v + 2) (whole : Cubefull (u*v))
    (parity : ¬2 ∣ u ∨ 8 ∣ u) : Cubefull u := by
  intro p hp
  obtain ⟨prime,divides,-⟩ := Nat.mem_primeFactors.mp hp
  by_cases two : p = 2
  · subst p
    rcases parity with odd | eight
    · exact (odd divides).elim
    · exact eight
  have other : ¬p ∣ v := by
    intro h
    have ht : p ∣ 2 := by
      rcases gap with rfl | rfl
      · simpa using Nat.dvd_sub h divides
      · simpa using Nat.dvd_sub divides h
    exact two ((Nat.dvd_prime Nat.prime_two).mp ht |>.resolve_left prime.ne_one)
  have inprod : p ∈ (u*v).primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime,dvd_mul_of_dvd_left divides _,by positivity⟩
  exact ((prime.coprime_iff_not_dvd.mpr other).pow_left 3).dvd_of_dvd_mul_right (whole p inprod)

/-- In this residue range a pair ending at a square produces a smaller pair
at its cubefull square root. For an even root both neighbors work. -/
theorem descend_square_neighbor {m : ℕ} (hm : 1 < m) (root : Cubefull m)
    (pred : Cubefull (m^2 - 1)) (residue : m % 2 = 0 ∨ m % 8 = 1 ∨ m % 8 = 7) :
    ∃ n, 0 < n ∧ n ≤ m ∧ Cubefull n ∧ Cubefull (n+1) := by
  have lo : 0 < m-1 := by omega
  have factor : (m-1)*(m+1) = m^2-1 := by
    have t : m-1+1 = m := by omega
    have hs : 1 ≤ m^2 := by nlinarith [Nat.mul_self_le_mul_self hm.le]
    nlinarith [congrArg (fun u : ℕ => u*(m+1)) t, Nat.sub_add_cancel hs]
  have pair : Cubefull ((m-1)*(m+1)) := factor.symm ▸ pred
  rcases residue with even | one | seven
  · have a := of_two_apart lo (by omega : 0 < m + 1) (Or.inl (by omega)) pair (Or.inl (by omega))
    exact ⟨m-1,lo,by omega,a,by simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using root⟩
  · have a := of_two_apart lo (by omega : 0 < m + 1) (Or.inl (by omega)) pair (Or.inr (by omega))
    exact ⟨m-1,lo,by omega,a,by simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using root⟩
  · rw [Nat.mul_comm] at pair
    have a := of_two_apart (by omega : 0 < m + 1) lo (Or.inr (by omega)) pair (Or.inr (by omega))
    exact ⟨m,by omega,le_rfl,root,a⟩

/-- The only possible residues of the cubefull square root of the larger
member of a least positive pair are three and five modulo eight. -/
theorem least_square_root_residues {m : ℕ} (hm : 1 < m) (root : Cubefull m)
    (pred : Cubefull (m^2-1))
    (minimal : ∀ n, 0 < n → Cubefull n → Cubefull (n+1) → m^2-1 ≤ n) :
    m % 8 = 3 ∨ m % 8 = 5 := by
  by_contra! h
  obtain ⟨n,pos,le,first,second⟩ := descend_square_neighbor hm root pred (by omega)
  have lower := minimal n pos first second
  nlinarith [Nat.sub_add_cancel (show 1 ≤ m^2 by nlinarith [Nat.mul_self_le_mul_self hm.le]),Nat.mul_self_le_mul_self hm.le]

/-- The hundred-trillion bound for arbitrary pairs rules out such square endpoints
through 10^28 whenever their square root lies in the descent residues. -/
theorem no_square_neighbor_le_pow28 {m : ℕ} (hm : 1 < m) (bound : m^2 ≤ 10^28)
    (root : Cubefull m) (residue : m % 2 = 0 ∨ m % 8 = 1 ∨ m % 8 = 7) :
    ¬Cubefull (m^2-1) := by
  intro pred
  obtain ⟨n,pos,le,first,second⟩ := descend_square_neighbor hm root pred residue
  have small : m ≤ 100000000000000 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 100000000000001 ≤ m by omega) 2
    norm_num at this bound
    omega
  exact no_pair_le_hundred_trillion pos (le.trans small) first second

/-- The trillion bound for arbitrary pairs rules out such square endpoints
through 10^24 whenever their square root lies in the descent residues. -/
theorem no_square_neighbor_le_septillion {m : ℕ} (hm : 1 < m) (bound : m^2 ≤ 10^24)
    (root : Cubefull m) (residue : m % 2 = 0 ∨ m % 8 = 1 ∨ m % 8 = 7) :
    ¬Cubefull (m^2-1) :=
  no_square_neighbor_le_pow28 hm (bound.trans (by norm_num)) root residue

end CubeCheck

#print axioms CubeCheck.descend_square_neighbor
#print axioms CubeCheck.least_square_root_residues
#print axioms CubeCheck.no_square_neighbor_le_septillion

#print axioms CubeCheck.no_square_neighbor_le_pow28
