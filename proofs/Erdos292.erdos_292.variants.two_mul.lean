import FormalConjectures.ErdosProblems.«292»

open Erdos292

/-- van Doorn's observation: if `n > 1` is the largest denominator of an Egyptian fraction
representation of `1`, then so is `2n`, via `1/2 + 1/2 = 1`. -/
theorem OMA.solution : type_of% @Erdos292.erdos_292.variants.two_mul := by
  intro n hn hn1
  obtain ⟨S, hSsub, hnS, hsum⟩ := hn
  -- `1 ∉ S`, otherwise the sum would exceed `1` because `n ∈ S` and `n ≠ 1`
  have h1S : 1 ∉ S := by
    intro h1S
    have hn1' : n ≠ 1 := by omega
    have hnSe : n ∈ S.erase 1 := Finset.mem_erase.mpr ⟨hn1', hnS⟩
    have hle : (1 : ℚ) / n ≤ ∑ m ∈ S.erase 1, (1 : ℚ) / m :=
      Finset.single_le_sum (f := fun m : ℕ => (1 : ℚ) / m) (fun m _ => by positivity) hnSe
    have hpos : 0 < ∑ m ∈ S.erase 1, (1 : ℚ) / m := lt_of_lt_of_le (by positivity) hle
    have hsplit : (∑ m ∈ S.erase 1, (1 : ℚ) / m) + (1 : ℚ) / 1 = 1 := by
      have h := Finset.sum_erase_add S (fun m : ℕ => (1 : ℚ) / m) h1S
      rw [hsum] at h
      simpa using h
    rw [div_one] at hsplit
    linarith
  refine ⟨insert 2 (S.image (fun m => 2 * m)), ?_, ?_, ?_⟩
  · -- the new set lies in `Icc 1 (2 * n)`
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp only [Finset.mem_Icc]
      omega
    · obtain ⟨m, hmS, rfl⟩ := Finset.mem_image.mp hx
      have := hSsub hmS
      simp only [Finset.mem_Icc] at this ⊢
      omega
  · -- `2 * n` is the new largest denominator
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨n, hnS, rfl⟩))
  · -- the reciprocals still sum to `1`
    have h2img : 2 ∉ S.image (fun m => 2 * m) := by
      intro h2
      obtain ⟨m, hmS, hm⟩ := Finset.mem_image.mp h2
      have : m = 1 := by omega
      exact h1S (this ▸ hmS)
    rw [Finset.sum_insert h2img]
    have hinj : ∀ x ∈ S, ∀ y ∈ S, 2 * x = 2 * y → x = y := by
      intro x _ y _ hxy; omega
    rw [Finset.sum_image hinj]
    push_cast
    have hdouble : ∑ m ∈ S, (1 : ℚ) / (2 * m) = (1 : ℚ) / 2 := by
      have : ∑ m ∈ S, (1 : ℚ) / (2 * m) = (1 / 2) * ∑ m ∈ S, (1 : ℚ) / m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        field_simp
      rw [this, hsum, mul_one]
    rw [hdouble]
    norm_num
