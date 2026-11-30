import OMAReductions.R_OeisA227923_conjecture_2_R1
import Mathlib

-- Reduction OeisA227923.conjecture_2.R1.H2.R2 of step OeisA227923.conjecture_2.R1.H2
-- Credit: @ordinarybob

namespace OMA.R_OeisA227923_conjecture_2_R1_H2_R2

def H1 : Prop := ∀ n : ℕ, 1004 < n →
  let bound := (12*n).sqrt / 2
  let sift := fun m : ℕ => m.minFac = m ∨ bound < m.minFac
  let pool := (Finset.Icc 2 (n-2)).filter (fun x => x ≠ n-x ∧ sift (6*x-1) ∧ sift (12*x-1) ∧ sift (6*(n-x)-1) ∧ sift (6*(n-x)+1))
  let hit := fun m : ℕ => ∃ left ∈ Finset.Icc (bound+1) (2*bound+1), ∃ right ∈ Finset.Icc left (4*bound+3),
    left.Prime ∧ right.Prime ∧ m = left * right
  2 * (pool.filter fun x => hit (6*x-1) ∨ hit (12*x-1)).card ≤ pool.card

def H2 : Prop := ∀ n : ℕ, 1004 < n →
  let bound := (12*n).sqrt / 2
  let sift := fun m : ℕ => m.minFac = m ∨ bound < m.minFac
  let pool := (Finset.Icc 2 (n-2)).filter (fun x => x ≠ n-x ∧ sift (6*x-1) ∧ sift (12*x-1) ∧ sift (6*(n-x)-1) ∧ sift (6*(n-x)+1))
  let hit := fun m : ℕ => ∃ left ∈ Finset.Icc (bound+1) (2*bound+1), ∃ right ∈ Finset.Icc left (4*bound+3),
    left.Prime ∧ right.Prime ∧ m = left * right
  2 * (pool.filter fun x => hit (6*(n-x)-1) ∨ hit (6*(n-x)+1)).card < pool.card

theorem balanced_factors {bound number : ℕ} (large : 3 ≤ bound) (nontrivial : 1 < number)
    (ceiling : number < 4*(bound+1)^2) (sifted : number.minFac = number ∨ bound < number.minFac) :
    ¬ number.Prime ↔ ∃ left ∈ Finset.Icc (bound+1) (2*bound+1), ∃ right ∈ Finset.Icc left (4*bound+3),
      left.Prime ∧ right.Prime ∧ number = left * right := by
  constructor
  · intro composite
    let left := number.minFac
    have primeLeft : left.Prime := Nat.minFac_prime (by omega)
    have small : left < number := (Nat.not_prime_iff_minFac_lt (by omega)).mp composite
    have rough : bound+1 ≤ left := by rcases sifted with equal | less <;> change number.minFac < number at small <;> change bound+1 ≤ number.minFac <;> omega
    obtain ⟨right, product⟩ := Nat.minFac_dvd number
    change number = left * right at product
    have rightLarge : 1 < right := by
      by_contra! h
      interval_cases right <;> simp_all
    have divides : right ∣ number := product ▸ dvd_mul_left right left
    have ordered : left ≤ right := Nat.minFac_le_of_dvd (by omega) divides
    have leftBound : left ≤ 2*bound+1 := by
      by_contra! h
      have square := Nat.minFac_sq_le_self (by omega : 0 < number) composite
      change left^2 ≤ number at square
      have more := Nat.pow_le_pow_left (by omega : 2*(bound+1) ≤ left) 2
      nlinarith only [ceiling, square, more]
    have rightBound : right ≤ 4*bound+3 := by
      by_contra! h
      have more := Nat.mul_le_mul rough (by omega : 4*(bound+1) ≤ right)
      nlinarith only [product, ceiling, more]
    have primeRight : right.Prime := by
      by_contra notPrime
      have subPrime := Nat.minFac_prime (by omega : right ≠ 1)
      have least : left ≤ right.minFac := Nat.minFac_le_of_dvd subPrime.two_le ((Nat.minFac_dvd right).trans divides)
      have more := Nat.pow_le_pow_left (rough.trans least) 2
      have square := Nat.minFac_sq_le_self (by omega : 0 < right) notPrime
      have four := Nat.mul_le_mul_right (bound+1) (by omega : 4 ≤ bound+1)
      nlinarith only [more, square, rightBound, four]
    exact ⟨left, Finset.mem_Icc.mpr ⟨rough,leftBound⟩, right, Finset.mem_Icc.mpr ⟨ordered,rightBound⟩,
      primeLeft, primeRight, product⟩
  · rintro ⟨left, _, right, _, primeLeft, primeRight, product⟩
    exact Nat.not_prime_of_mul_eq product.symm primeLeft.ne_one primeRight.ne_one

private theorem cutoff_range (n : ℕ) (large : 1004 < n) :
    3 ≤ (12*n).sqrt/2 ∧ 12*n < 4*((12*n).sqrt/2+1)^2 := by
  have root : 6 ≤ (12*n).sqrt := Nat.le_sqrt.mpr (by omega)
  refine ⟨by omega, ?_⟩
  calc 12*n < ((12*n).sqrt+1)^2 := Nat.lt_succ_sqrt' _
       _ ≤ (2*((12*n).sqrt/2+1))^2 := Nat.pow_le_pow_left (by omega) 2
       _ = _ := by ring

theorem local_sieve_count {prime : ℕ} [Fact prime.Prime] (large : 5 ≤ prime) (target : ZMod prime) :
    (Finset.univ.filter fun x : ZMod prime =>
      ¬ (6*x-1 = 0 ∨ 12*x-1 = 0 ∨ 6*(target-x)-1 = 0 ∨ 6*(target-x)+1 = 0)).card +
      ({1,2,12*target-2,12*target+2} : Finset (ZMod prime)).card = prime := by
  classical
  let fails := fun x : ZMod prime => 6*x-1 = 0 ∨ 12*x-1 = 0 ∨ 6*(target-x)-1 = 0 ∨ 6*(target-x)+1 = 0
  let failures := Finset.univ.filter fails
  let roots : Finset (ZMod prime) := {1, 2, 12*target-2, 12*target+2}
  have nonzero : (12 : ZMod prime) ≠ 0 := by
    intro h
    have divides := (ZMod.natCast_eq_zero_iff 12 prime).mp h
    have primal : prime.Prime := Fact.out
    have split : prime ∣ (3*2)*2 := divides
    rcases primal.dvd_mul.mp split with six | two
    · rcases primal.dvd_mul.mp six with three | two
      · have := Nat.le_of_dvd (by decide : 0 < 3) three; omega
      · have := Nat.le_of_dvd (by decide : 0 < 2) two; omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) two; omega
  have twoNonzero : (2 : ZMod prime) ≠ 0 := fun h => nonzero (by linear_combination 6*h)
  have injective : Function.Injective (fun x : ZMod prime => 12*x) := fun _ _ => mul_left_cancel₀ nonzero
  have contained : failures.image (fun x => 12*x) ⊆ roots := by
    intro point hpoint
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpoint
    have bad : fails x := (Finset.mem_filter.mp hx).2
    simp only [roots, Finset.mem_insert, Finset.mem_singleton]
    rcases bad with bad | bad | bad | bad
    · right; left; linear_combination 2*bad
    · left; linear_combination bad
    · right; right; left; linear_combination -2*bad
    · right; right; right; linear_combination -2*bad
  have complete : failures.image (fun x => 12*x) = roots := by
    apply Finset.Subset.antisymm contained
    intro point hpoint
    let x := point / 12
    have scale : 12*x = point := by dsimp [x]; field_simp
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, scale⟩
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hpoint
    change 6*x-1 = 0 ∨ 12*x-1 = 0 ∨ 6*(target-x)-1 = 0 ∨ 6*(target-x)+1 = 0
    rcases hpoint with equal | equal | equal | equal
    · right; left
      have one := scale.trans equal
      linear_combination one
    · left
      have two := scale.trans equal
      exact (mul_eq_zero.mp (show 2*(6*x-1)=0 by linear_combination two)).resolve_left twoNonzero
    · right; right; left
      have value := scale.trans equal
      exact (mul_eq_zero.mp (show 2*(6*(target-x)-1)=0 by linear_combination -value)).resolve_left twoNonzero
    · right; right; right
      have value := scale.trans equal
      exact (mul_eq_zero.mp (show 2*(6*(target-x)+1)=0 by linear_combination -value)).resolve_left twoNonzero
  have count : failures.card = roots.card := (Finset.card_image_of_injective _ injective).symm.trans (congrArg Finset.card complete)
  have all := Finset.card_filter_add_card_filter_not (s := Finset.univ) fails
  rw [Finset.card_univ, ZMod.card] at all
  change (Finset.univ.filter fails).card = roots.card at count
  change (Finset.univ.filter fun x => ¬fails x).card + roots.card = prime
  omega

theorem local_admissibility {prime : ℕ} [Fact prime.Prime] (large : 5 ≤ prime) (target : ZMod prime) :
    prime-4 ≤ (Finset.univ.filter fun x : ZMod prime =>
      ¬ (6*x-1 = 0 ∨ 12*x-1 = 0 ∨ 6*(target-x)-1 = 0 ∨ 6*(target-x)+1 = 0)).card := by
  have rootsBound : ({1,2,12*target-2,12*target+2} : Finset (ZMod prime)).card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    have h2 := Finset.card_insert_le (2 : ZMod prime) ({12*target-2,12*target+2} : Finset (ZMod prime))
    have h3 := Finset.card_insert_le (12*target-2) ({12*target+2} : Finset (ZMod prime))
    rw [Finset.card_singleton] at h3
    omega
  have all := local_sieve_count large target
  omega

theorem main : H1 → H2 → OMA.R_OeisA227923_conjecture_2_R1.H2 := by
  classical
  intro first second n _ _ large
  let bound := (12*n).sqrt / 2
  let sift := fun m : ℕ => m.minFac = m ∨ bound < m.minFac
  let pool := (Finset.Icc 2 (n-2)).filter (fun x => x ≠ n-x ∧ sift (6*x-1) ∧ sift (12*x-1) ∧ sift (6*(n-x)-1) ∧ sift (6*(n-x)+1))
  let hit := fun m : ℕ => ∃ left ∈ Finset.Icc (bound+1) (2*bound+1), ∃ right ∈ Finset.Icc left (4*bound+3),
    left.Prime ∧ right.Prime ∧ m = left * right
  let sg := pool.filter fun x => hit (6*x-1) ∨ hit (12*x-1)
  let twins := pool.filter fun x => hit (6*(n-x)-1) ∨ hit (6*(n-x)+1)
  have sgBound : 2*sg.card ≤ pool.card := first n large
  have twinBound : 2*twins.card < pool.card := second n large
  have fewer : (sg ∪ twins).card < pool.card := by have := Finset.card_union_le sg twins; omega
  obtain ⟨x, hx, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  obtain ⟨inside, different, leftA, leftB, rightA, rightB⟩ := Finset.mem_filter.mp hx
  obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp inside
  have noLeft : ¬(hit (6*x-1) ∨ hit (12*x-1)) := fun h => outside (Finset.mem_union_left twins (Finset.mem_filter.mpr ⟨hx,h⟩))
  have noRight : ¬(hit (6*(n-x)-1) ∨ hit (6*(n-x)+1)) := fun h => outside (Finset.mem_union_right sg (Finset.mem_filter.mpr ⟨hx,h⟩))
  obtain ⟨positive, ceiling⟩ := cutoff_range n large
  have keep {m : ℕ} (nontrivial : 1 < m) (upper : m ≤ 12*n) (sifted : sift m) (clear : ¬hit m) : m.Prime := by
    by_contra composite
    exact clear ((balanced_factors positive nontrivial (lt_of_le_of_lt upper ceiling) sifted).mp composite)
  exact ⟨x,n-x,by omega,by omega,different,by omega,keep (by omega) (by omega) leftA (fun h => noLeft (Or.inl h)),
    keep (by omega) (by omega) leftB (fun h => noLeft (Or.inr h)),keep (by omega) (by omega) rightA (fun h => noRight (Or.inl h)),
    keep (by omega) (by omega) rightB (fun h => noRight (Or.inr h))⟩

end OMA.R_OeisA227923_conjecture_2_R1_H2_R2
