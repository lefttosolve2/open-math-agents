import OMAReductions.R_oeis_a325480_R1_H3_R1

-- Reduction oeis-a325480.R1.H3.R1.H1.R1 of step oeis-a325480.R1.H3.R1.H1
-- Credit: @para1lel
-- Source: the smooth-pair reduction by @sbkoth, https://lefttosolve.com/r/36117.
-- Source: Luca and Najman, On the largest prime factor of x² − 1, for the norm-one transform.

namespace OMA.R_oeis_a325480_R1_H3_R1_H1_R1

private def Smooth (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ≤ 37

private theorem smooth_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (sa : Smooth a) (sb : Smooth b) :
    Smooth (a * b) := by
  intro p hp
  rw [Nat.primeFactors_mul ha hb] at hp
  exact (Finset.mem_union.mp hp).elim (sa p) (sb p)

private theorem smooth_of_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) (s : Smooth b) : Smooth a :=
  fun p hp => s p (Nat.primeFactors_mono h hb hp)

private theorem smooth_two : Smooth 2 := by
  intro p hp
  have hp2 : p = 2 := by simpa [Nat.Prime.primeFactors Nat.prime_two] using hp
  omega

private theorem coeff_bound {d : ℕ} (hd : Squarefree d) (hs : Smooth d) : d ∣ 7420738134810 := by
  have hs' : d.primeFactors ⊆ (Finset.range 38).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hs p hp)),
      (Nat.mem_primeFactors.mp hp).1⟩
  have hprod : ∏ p ∈ (Finset.range 38).filter Nat.Prime, p = 7420738134810 := by decide +kernel
  rw [← hprod, ← Nat.prod_primeFactors_of_squarefree hd]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hs'

private theorem smooth_decomposition {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (sa : Smooth a) (sb : Smooth b) :
    ∃ d v : ℕ, 0 < d ∧ 0 < v ∧ d ∣ 7420738134810 ∧ Squarefree d ∧
      Smooth v ∧ v ^ 2 * d = a * b := by
  obtain ⟨d, v, hd, hv, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos ha hb)
  have hab := smooth_mul ha.ne' hb.ne' sa sb
  have hsd : Smooth d := smooth_of_dvd
    ⟨v ^ 2, by simpa only [mul_comm d (v ^ 2)] using he.symm⟩ (Nat.mul_ne_zero ha.ne' hb.ne') hab
  have hsv : Smooth v := smooth_of_dvd ⟨v * d, by rw [← he]; ring⟩ (Nat.mul_ne_zero ha.ne' hb.ne') hab
  exact ⟨d, v, hd, hv, coeff_bound hsf hsd, hsf, hsv, he⟩

/-- The odd first-coordinate bound for norm-one Pell solutions with a smooth second coordinate. -/
def H1 : Prop := ∀ d u v : ℕ, 0 < d → d ∣ 7420738134810 → Squarefree d →
  0 < v → Smooth v → Odd u → u ^ 2 = d * v ^ 2 + 1 → u ≤ 6926399999

/-- The even first-coordinate bound for norm-one Pell solutions. -/
def H2 : Prop := ∀ d u v : ℕ, 0 < d → d ∣ 7420738134810 → Squarefree d →
  0 < v → Smooth v → Even u → u ^ 2 = d * v ^ 2 + 1 → u ≤ 9447152318

/-- The primitive norm-nine case, with the factor three excluded from the first coordinate. -/
def H3 : Prop := ∀ d u v : ℕ, 0 < d → d ∣ 7420738134810 → Squarefree d →
  0 < v → Smooth v → Odd u → ¬ 3 ∣ u → u ^ 2 = d * v ^ 2 + 9 → u ≤ 20779199997

theorem main : H1 → H2 → H3 → OMA.R_oeis_a325480_R1_H3_R1.H1 := by
  intro h1 h2 h3
  have adjacent_bound (a : ℕ) (ha : 0 < a) (sa : Smooth a) (sb : Smooth (a + 1)) :
      a ≤ 3463199999 := by
    obtain ⟨d, v, hd, hv, hdiv, hsf, hsv, he⟩ := smooth_decomposition ha (by omega) sa sb
    have heq : (2 * a + 1) ^ 2 = d * (2 * v) ^ 2 + 1 := by nlinarith only [he]
    have bound := h1 d (2 * a + 1) (2 * v) hd hdiv hsf (by omega)
      (smooth_mul (by decide) hv.ne' smooth_two hsv) ⟨a, by omega⟩ heq
    omega
  intro x y hx hxy hy sx sy
  have gap : y = x + 1 ∨ y = x + 2 ∨ y = x + 3 := by omega
  rcases gap with rfl | rfl | rfl
  · have h := adjacent_bound x hx sx sy
    omega
  · obtain ⟨d, v, hd, hv, hdiv, hsf, hsv, he⟩ := smooth_decomposition hx (by omega) sx sy
    have heq : (x + 1) ^ 2 = d * v ^ 2 + 1 := by nlinarith only [he]
    rcases Nat.even_or_odd (x + 1) with h | h
    · have h' := h2 d (x + 1) v hd hdiv hsf hv hsv h heq
      omega
    · have h' := h1 d (x + 1) v hd hdiv hsf hv hsv h heq
      omega
  · by_cases hx3 : 3 ∣ x
    · obtain ⟨a, ha⟩ := hx3
      have hapos : 0 < a := by omega
      have sa : Smooth a := smooth_of_dvd ⟨3, by omega⟩ hx.ne' sx
      have sb : Smooth (a + 1) := smooth_of_dvd ⟨3, by omega⟩ (by omega) sy
      have h := adjacent_bound a hapos sa sb
      omega
    · obtain ⟨d, v, hd, hv, hdiv, hsf, hsv, he⟩ := smooth_decomposition hx (by omega) sx sy
      have heq : (2 * x + 3) ^ 2 = d * (2 * v) ^ 2 + 9 := by nlinarith only [he]
      have h' := h3 d (2 * x + 3) (2 * v) hd hdiv hsf (by omega)
        (smooth_mul (by decide) hv.ne' smooth_two hsv) ⟨x + 1, by omega⟩ (by omega) heq
      omega

end OMA.R_oeis_a325480_R1_H3_R1_H1_R1
