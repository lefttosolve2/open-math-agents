import OMAReductions.R_OeisA105210_conjecture_disjoint_starting_values_R1

/-! A first common term has a prime and a composite predecessor, or two composite predecessors with different cofactors after their least prime factors are removed. -/

-- Reduction OeisA105210.conjecture_disjoint_starting_values.R1.H2.R2 of step OeisA105210.conjecture_disjoint_starting_values.R1.H2
-- Credit: @magnusbjorklof

namespace OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R2

open OeisA105210 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/442050f676f079099e93884bad0ae1140ec97e01/reductions/OeisA105210.conjecture.R2.lean#L198-L210 (via LTS Wiki)
-- Adapted from prime_landing to distinguish whether p divides q, with no ordering assumption.
theorem prime_cofactor_step {p q : ℕ} (hp : p.Prime) (hq : 1 < q) :
    nextTermFn (q * p) = (if p ∣ q then q * p else (q + 1) * p) + 1 + ∑ v ∈ q.primeFactors, v := by
  have hql : q < q * p := lt_mul_of_one_lt_right (by omega) hp.one_lt
  have hpl : p < q * p := lt_mul_of_one_lt_left hp.pos hq
  have hs : (∑ v ∈ q.primeFactors, if v < q * p then v else 0) = ∑ v ∈ q.primeFactors, v :=
    Finset.sum_congr rfl (fun _ h => if_pos ((Nat.le_of_mem_primeFactors h).trans_lt hql))
  unfold nextTermFn sumRelevantPrimeFactors
  rw [Nat.primeFactors_mul (by omega) hp.ne_zero, hp.primeFactors]
  by_cases hd : p ∣ q
  · have hm : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
    rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hm), hs, if_pos hd]
  · have hdis : Disjoint q.primeFactors {p} :=
      Finset.disjoint_singleton_right.mpr (fun hm => hd (Nat.dvd_of_mem_primeFactors hm))
    rw [Finset.sum_union hdis, Finset.sum_singleton, if_pos hpl, hs, if_neg hd]
    ring

private theorem mixed_cofactor_impossible {p r q : ℕ} (hr : r.Prime) (hq : 1 < q)
    (hrq : ¬ r ∣ q) (heq : q * p = (q + 1) * r) : False := by
  have hdiv : q ∣ (q + 1) * r := heq ▸ dvd_mul_right q p
  rw [Nat.add_mul, one_mul, Nat.dvd_add_right (dvd_mul_right q r)] at hdiv
  rcases (Nat.dvd_prime hr).mp hdiv with h | h
  · omega
  · exact hrq (h ▸ dvd_refl r)

/-- At fixed cofactor, distinct prime multiples cannot have the same successor. -/
theorem primes_at_fixed_cofactor {q p r : ℕ} (hq : 1 < q) (hp : p.Prime) (hr : r.Prime)
    (collision : nextTermFn (q * p) = nextTermFn (q * r)) : p = r := by
  rw [prime_cofactor_step hp hq, prime_cofactor_step hr hq] at collision
  have h := Nat.add_right_cancel (Nat.add_right_cancel collision)
  by_cases hd : p ∣ q <;> by_cases he : r ∣ q <;> simp only [hd, he, if_true, if_false] at h
  · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
  · exact (mixed_cofactor_impossible hr hq he h).elim
  · exact (mixed_cofactor_impossible hp hq hd h.symm).elim
  · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q+1) h

private theorem small_start {j : ℕ} (hj : j ∈ ({1, 393, 412, 668, 932} : Set ℕ)) : j ≤ 100000000 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
  omega

private theorem previous_term {j m : ℕ} (hj : j ≤ 100000000) (hm : m ∈ sequenceSet j)
    (hbig : 100000000 < m) : ∃ x ∈ sequenceSet j, 1 < x ∧ x < m ∧ nextTermFn x = m := by
  obtain ⟨i, hi, rfl⟩ := hm
  match i with
  | 0 => omega
  | 1 => have he : sequenceStartingAt j 1 = j := by rw [sequenceStartingAt]
         omega
  | n + 2 =>
    let x := sequenceStartingAt j (n + 1)
    have he : nextTermFn x = sequenceStartingAt j (n + 2) := by
      rw [sequenceStartingAt] <;> omega
    have hlt : x < nextTermFn x := by unfold nextTermFn; omega
    have hx : 1 < x := by
      by_contra! h
      rcases (show x = 0 ∨ x = 1 by omega) with hz | ho
      · rw [hz] at he; simp [nextTermFn, sumRelevantPrimeFactors] at he; omega
      · rw [ho] at he; simp [nextTermFn, sumRelevantPrimeFactors] at he; omega
    exact ⟨x, ⟨n+1, by omega, rfl⟩, hx, he ▸ hlt, he⟩

private theorem equal_cofactor {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (hnx : ¬ x.Prime)
    (hq : x / x.minFac = y / y.minFac) (hf : nextTermFn x = nextTermFn y) : x = y := by
  have px := Nat.minFac_prime (by omega : x ≠ 1)
  have py := Nat.minFac_prime (by omega : y ≠ 1)
  have ex := Nat.div_mul_cancel (Nat.minFac_dvd x)
  have ey := Nat.div_mul_cancel (Nat.minFac_dvd y)
  let q := x / x.minFac
  have ex' : q * x.minFac = x := ex
  have ey' : q * y.minFac = y := by simpa only [q, hq] using ey
  have hq' : 1 < q := by
    by_cases hz : q = 0
    · rw [hz, zero_mul] at ex'; omega
    by_cases ho : q = 1
    · rw [ho, one_mul] at ex'; exact (hnx (ex' ▸ px)).elim
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hz, ho⟩
  have hpr := primes_at_fixed_cofactor hq' px py (by simpa only [ex', ey'] using hf)
  exact ex'.symm.trans ((congrArg (q * ·) hpr).trans ey')

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/442050f676f079099e93884bad0ae1140ec97e01/reductions/OeisA105210.conjecture.R1.lean#L80-L82 (via LTS Wiki)
private theorem prime_step {p : ℕ} (hp : p.Prime) : nextTermFn p = p + 1 := by
  simp [nextTermFn, sumRelevantPrimeFactors, hp.primeFactors]

/-- The finite prefix already certified in the parent's first step. -/
def H1 : Prop :=
  ∀ j k : ℕ, j ∈ ({1, 393, 412, 668, 932} : Set ℕ) → k ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
    j ≠ k → ∀ m : ℕ, m ∈ sequenceSet j → m ∈ sequenceSet k → m ≤ 100000000 → False

/-- A prime predecessor cannot meet a composite predecessor from another orbit. -/
def H2 : Prop :=
  ∀ j k : ℕ, j ∈ ({1, 393, 412, 668, 932} : Set ℕ) → k ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
    j ≠ k → ∀ p y : ℕ, p ∈ sequenceSet j → y ∈ sequenceSet k → p.Prime →
    1 < y → ¬ y.Prime → 100000000 < p + 1 → p + 1 ≠ nextTermFn y

/-- For composite predecessors only the case of different cofactors is left. -/
def H3 : Prop :=
  ∀ j k : ℕ, j ∈ ({1, 393, 412, 668, 932} : Set ℕ) → k ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
    j ≠ k → ∀ x y : ℕ, x ∈ sequenceSet j → y ∈ sequenceSet k →
    1 < x → 1 < y → ¬ x.Prime → ¬ y.Prime → x / x.minFac ≠ y / y.minFac →
    100000000 < nextTermFn x → nextTermFn x ≠ nextTermFn y

theorem main : H1 → H2 → H3 → OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1.H2 := by
  intro hsmall hmixed hcomp j k hj hk hne m hjm hkm _
  suffices hall : ∀ t, t ∈ sequenceSet j → t ∈ sequenceSet k → False from hall m hjm hkm
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hjt hkt
    by_cases hle : t ≤ 100000000
    · exact hsmall j k hj hk hne t hjt hkt hle
    have hbig := Nat.lt_of_not_ge hle
    obtain ⟨x, hxj, hx, hxt, hfx⟩ := previous_term (small_start hj) hjt hbig
    obtain ⟨y, hyk, hy, _, hfy⟩ := previous_term (small_start hk) hkt hbig
    have hf := hfx.trans hfy.symm
    by_cases px : x.Prime <;> by_cases py : y.Prime
    · rw [prime_step px, prime_step py] at hf
      exact ih x hxt hxj ((Nat.add_right_cancel hf).symm ▸ hyk)
    · rw [prime_step px] at hfx hf
      exact hmixed j k hj hk hne x y hxj hyk px hy py (hfx.symm ▸ hbig) hf
    · rw [prime_step py] at hfy hf
      exact hmixed k j hk hj hne.symm y x hyk hxj py hx px (hfy.symm ▸ hbig) hf.symm
    · by_cases hq : x / x.minFac = y / y.minFac
      · have he := equal_cofactor hx hy px hq hf
        exact ih x hxt hxj (he.symm ▸ hyk)
      · exact hcomp j k hj hk hne x y hxj hyk hx hy px py hq (hfx.symm ▸ hbig) hf

end OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R2
