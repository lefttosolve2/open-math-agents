import OMAStatements.S_arxiv_2509_22390
import Mathlib

private theorem least_of_unit (a m d : ℤ) (ha : 0 < a) (hd : 2*a < d)
    (hu : (a*m ≡ 1 [ZMOD d]) ∨ (a*m ≡ -1 [ZMOD d])) :
    IsLeast {r : ℤ | 0 < r ∧ ((r*m ≡ 1 [ZMOD d]) ∨ (r*m ≡ -1 [ZMOD d]))} a := by
  refine ⟨⟨ha, hu⟩, ?_⟩
  intro r hr
  change 0 < r ∧ ((r*m ≡ 1 [ZMOD d]) ∨ (r*m ≡ -1 [ZMOD d])) at hr
  have combine (s t : ℤ) (hs : a*m ≡ s [ZMOD d]) (ht : r*m ≡ t [ZMOD d]) :
      s*r ≡ t*a [ZMOD d] := by
    have h1 := hs.mul (Int.ModEq.refl r)
    have h2 := ht.mul (Int.ModEq.refl a)
    rw [show (a*m)*r = (r*m)*a by ring] at h1
    exact h1.symm.trans h2
  have hm : (r ≡ a [ZMOD d]) ∨ (r ≡ -a [ZMOD d]) := by
    rcases hu with hs | hs <;> rcases hr.2 with ht | ht
    · left; simpa using combine 1 1 hs ht
    · right; simpa using combine 1 (-1) hs ht
    · right; simpa using (combine (-1) 1 hs ht).neg
    · left; simpa using (combine (-1) (-1) hs ht).neg
  by_contra! hlt
  rcases hm with hm | hm
  · have := Int.le_of_dvd (show 0 < a-r by omega) (Int.modEq_iff_dvd.mp hm)
    omega
  · have := Int.le_of_dvd (show 0 < -(-a-r) by have := hr.1; omega)
        (dvd_neg.mpr (Int.modEq_iff_dvd.mp hm))
    omega

 theorem OMA.solution : type_of% @OMA.S_arxiv_2509_22390.main := by
  intro N hN
  have hNz : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  by_cases he : Even N
  · have hpar : N % 2 = 0 := Nat.even_iff.mp he
    have hnat : N = 2*(N/2) := by omega
    have hz : (N : ℤ) = 2*((N/2 : ℕ) : ℤ) := by exact_mod_cast hnat
    have ha : 2 * ((N/2 : ℕ) : ℤ) - 1 = (N : ℤ) - 1 := by omega
    rw [ha, OMA.S_arxiv_2509_22390.m, if_pos he]
    apply least_of_unit <;> try omega
    right
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((N/2 : ℕ) : ℤ), ?_⟩
    linear_combination -(N : ℤ) * hz
  · have hpar : N % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
    have hnat : N = 2*(N/2)+1 := by omega
    have hz : (N : ℤ) = 2*((N/2 : ℕ) : ℤ)+1 := by exact_mod_cast hnat
    have ha : 2 * ((N/2 : ℕ) : ℤ) - 1 = (N : ℤ) - 2 := by omega
    have hN3 : (3 : ℤ) ≤ (N : ℤ) := by omega
    rw [ha, OMA.S_arxiv_2509_22390.m, if_neg he]
    apply least_of_unit <;> try omega
    let k := N/4
    by_cases h : N % 4 = 1
    · have hn : N = 4*k+1 := by dsimp [k]; omega
      have hk : (N : ℤ) = 4*(k : ℤ)+1 := by exact_mod_cast hn
      have hex : (N+1)/2 = 2*k+1 := by omega
      have hp : (-1 : ℤ) ^ ((N+1)/2) = -1 := by
        rw [hex]
        exact (show Odd (2*k+1) from ⟨k, rfl⟩).neg_one_pow
      have hv : (3*(N : ℤ) + (-1 : ℤ)^((N+1)/2))/2 = 6*(k : ℤ)+1 := by rw [hp]; omega
      rw [hv, hk]
      left
      apply Int.modEq_iff_dvd.mpr
      refine ⟨1-3*(k : ℤ), ?_⟩
      ring
    · have hn : N = 4*k+3 := by dsimp [k]; omega
      have hk : (N : ℤ) = 4*(k : ℤ)+3 := by exact_mod_cast hn
      have hex : (N+1)/2 = 2*(k+1) := by omega
      have hp : (-1 : ℤ) ^ ((N+1)/2) = 1 := by
        rw [hex]
        exact (show Even (2*(k+1)) from ⟨k+1, by omega⟩).neg_one_pow
      have hv : (3*(N : ℤ) + (-1 : ℤ)^((N+1)/2))/2 = 6*(k : ℤ)+5 := by rw [hp]; omega
      rw [hv, hk]
      right
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-3*(k : ℤ)-1, ?_⟩
      ring