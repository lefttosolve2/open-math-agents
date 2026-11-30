import OMAStatements.S_oeis_a281008

open OMA.S_oeis_a281008

private theorem row_bound (k i : ℕ) :
    i ≤ srsRowLen k ↔ i * (i + 1) ≤ 2 * k := by
  have hs : 1 ≤ Nat.sqrt (8*k+1) := Nat.le_sqrt.mpr (by omega)
  have h₁ : i ≤ srsRowLen k ↔ 2*i+1 ≤ Nat.sqrt (8*k+1) := by
    unfold srsRowLen
    omega
  rw [h₁, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

private def rows (k : ℕ) := (Finset.Icc 1 (srsRowLen k)).filter
  fun i => i % 2 = 0 ∧ a237048 k i = 1

private def divs (k : ℕ) := k.divisors.filter fun d => d % 2 = 1 ∧ 2*k < d^2

private theorem row_factors {k i : ℕ} (hi : i ∈ rows k) :
    ∃ t d : ℕ, 0 < t ∧ i = 2*t ∧ k = t*d ∧ d % 2 = 1 ∧ 2*t < d := by
  simp only [rows, Finset.mem_filter, Finset.mem_Icc] at hi
  obtain ⟨⟨hpos,hbound⟩,hpar,hmark⟩ := hi
  obtain ⟨t, ht⟩ : ∃ t : ℕ, i = 2*t := ⟨i/2, by omega⟩
  subst i
  have htpos : 0 < t := by omega
  have hr := (row_bound k (2*t)).mp hbound
  have htk : t ≤ k := by nlinarith [Nat.zero_le (t*t)]
  have hdiv : 2*t ∣ k-t := by
    simpa [a237048, hpar] using hmark
  obtain ⟨b,hb⟩ := hdiv
  have hk : k = t*(2*b+1) := by
    have hsub := Nat.sub_add_cancel htk
    rw [hb] at hsub
    nlinarith
  refine ⟨t,2*b+1,htpos,rfl,hk,by omega,?_⟩
  rw [hk] at hr
  by_contra! h
  have hmul := Nat.mul_le_mul_left (2*t) h
  nlinarith

private theorem divisor_factors {k d : ℕ} (hd : d ∈ divs k) :
    ∃ t : ℕ, 0 < t ∧ k = t*d ∧ d % 2 = 1 ∧ 2*t < d := by
  simp only [divs, Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨⟨t, ht⟩, hk⟩, hpar, hgt⟩ := hd
  refine ⟨t, ?_, by simpa [Nat.mul_comm] using ht, hpar, ?_⟩
  · by_contra! h
    simp [show t = 0 by omega, ht] at hk
  · by_contra! h
    have hmul := Nat.mul_le_mul_left d h
    nlinarith

private theorem factor_rows {t d : ℕ} (ht : 0 < t) (hodd : d % 2 = 1)
    (hbig : 2*t < d) : 2*t ∈ rows (t*d) := by
  obtain ⟨b,hb⟩ : ∃ b : ℕ, d = 2*b+1 := ⟨d/2, by omega⟩
  subst d
  have hdiv : 2*t ∣ t*(2*b+1)-t := by
    refine ⟨b, ?_⟩
    have h : t*(2*b+1) = 2*t*b+t := by ring
    omega
  simp only [rows, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega,(row_bound _ _).mpr ?_⟩, by omega, ?_⟩
  · have hmul := Nat.mul_le_mul_left (2*t) (show 2*t+1 ≤ 2*b+1 by omega)
    nlinarith
  · simp [a237048, hdiv]

private theorem factor_divs {t d : ℕ} (ht : 0 < t) (hodd : d % 2 = 1)
    (hbig : 2*t < d) : d ∈ divs (t*d) := by
  have hd : 0 < d := by omega
  simp only [divs, Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨dvd_mul_left d t, Nat.mul_ne_zero ht.ne' hd.ne'⟩,hodd,?_⟩
  have hmul := Nat.mul_lt_mul_of_pos_right hbig hd
  nlinarith

private theorem equal_counts (k : ℕ) :
    numOddDivisorsGtSqrt2 k = srsNumEquidistantSubpartPairs k := by
  change (divs k).card = (rows k).card
  apply Finset.card_bij' (fun d _ => 2*(k/d)) (fun i _ => k/(i/2))
  · intro d hd
    obtain ⟨t,ht,rfl,hodd,hbig⟩ := divisor_factors hd
    have hpos : 0 < d := by omega
    simpa [Nat.mul_div_cancel _ hpos] using factor_rows ht hodd hbig
  · intro i hi
    obtain ⟨t,d,ht,rfl,rfl,hodd,hbig⟩ := row_factors hi
    simpa [Nat.mul_div_cancel_left _ ht] using factor_divs ht hodd hbig
  · intro d hd
    obtain ⟨t,ht,rfl,hodd,hbig⟩ := divisor_factors hd
    have hpos : 0 < d := by omega
    simp [Nat.mul_div_cancel _ hpos, Nat.mul_div_cancel_left _ ht]
  · intro i hi
    obtain ⟨t,d,ht,rfl,rfl,hodd,hbig⟩ := row_factors hi
    have hpos : 0 < d := by omega
    simp [Nat.mul_div_cancel_left _ ht, Nat.mul_div_cancel _ hpos]

theorem OMA.solution : type_of% @OMA.S_oeis_a281008.main := by
  intro n
  simp only [a, a_srs, equal_counts]
