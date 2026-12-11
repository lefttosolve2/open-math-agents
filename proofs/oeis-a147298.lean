import OMAStatements.S_oeis_a147298

open OMA.S_oeis_a147298

namespace OMA.P_oeis_a147298

theorem rad_mul {a b : ℕ} (h : a.Coprime b) : rad (a * b) = rad a * rad b := by
  unfold rad
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

theorem rad_one : rad 1 = 1 := by
  simp [rad]

theorem scan_spec (n : ℕ) : ∀ k : ℕ,
    (∀ m, 1 ≤ m → m ≤ k → m.Coprime n → scan n k ≤ rad m * rad (n - m)) ∧
    (∃ m, 1 ≤ m ∧ (m = 1 ∨ m ≤ k) ∧ m.Coprime n ∧ scan n k = rad m * rad (n - m)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun m h1 h2 _ => by omega, 1, le_refl 1, Or.inl rfl, Nat.coprime_one_left n, ?_⟩
    simp [scan, rad_one]
  | succ k ih =>
    obtain ⟨hlo, m0, hm1, hm2, hm3, hm4⟩ := ih
    by_cases hc : (k+1).Coprime n
    · have hs : scan n (k+1) = min (scan n k) (rad (k+1) * rad (n - (k+1))) := by
        simp [scan, hc]
      refine ⟨fun m h1 h2 h3 => ?_, ?_⟩
      · rw [hs]
        rcases Nat.lt_or_ge m (k+1) with h | h
        · exact le_trans (min_le_left _ _) (hlo m h1 (by omega) h3)
        · have : m = k+1 := by omega
          subst this
          exact min_le_right _ _
      · rw [hs]
        rcases le_total (scan n k) (rad (k+1) * rad (n - (k+1))) with h | h
        · rw [min_eq_left h]
          exact ⟨m0, hm1, by omega, hm3, hm4⟩
        · rw [min_eq_right h]
          exact ⟨k+1, by omega, Or.inr le_rfl, hc, rfl⟩
    · have hs : scan n (k+1) = scan n k := by
        simp [scan, hc]
      refine ⟨fun m h1 h2 h3 => ?_, ?_⟩
      · rw [hs]
        rcases Nat.lt_or_ge m (k+1) with h | h
        · exact hlo m h1 (by omega) h3
        · have : m = k+1 := by omega
          subst this
          exact absurd h3 hc
      · rw [hs]
        exact ⟨m0, hm1, by omega, hm3, hm4⟩

theorem rad_split (n m : ℕ) (hm : m ≤ n) (hc : m.Coprime n) :
    rad (m * (n - m) * n) = rad m * rad (n - m) * rad n := by
  have h1 : m.Coprime (n - m) := (Nat.coprime_sub_self_right hm).mpr hc
  have h2 : (n - m).Coprime n := (Nat.coprime_self_sub_left hm).mpr hc
  rw [rad_mul (Nat.Coprime.mul_left hc h2), rad_mul h1]

end OMA.P_oeis_a147298

open OMA.P_oeis_a147298 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147298.main := by
  intro n hn
  obtain ⟨hlo, m0, hm1, hm2, hm3, hm4⟩ := scan_spec n (n / 2)
  unfold a147298
  apply le_antisymm
  · have hmem : m0 ∈ splits n := by
      unfold splits
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hm3⟩
    have := Finset.min'_le ((splits n).image (fun m => rad (m * (n-m) * n))) _
      (Finset.mem_image_of_mem _ hmem)
    refine le_trans this (le_of_eq ?_)
    rw [rad_split n m0 (by omega) hm3, hm4]
    ring
  · apply Finset.le_min'
    intro y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    unfold splits at hm
    obtain ⟨hr, hpos, hc⟩ := Finset.mem_filter.mp hm
    have hr' := Finset.mem_range.mp hr
    rw [rad_split n m (by omega) hc]
    rcases le_or_gt m (n / 2) with h | h
    · have := hlo m hpos h hc
      calc rad n * scan n (n / 2) ≤ rad n * (rad m * rad (n - m)) := Nat.mul_le_mul_left _ this
        _ = rad m * rad (n - m) * rad n := by ring
    · have hc' : (n - m).Coprime n := (Nat.coprime_self_sub_left (by omega)).mpr hc
      have := hlo (n - m) (by omega) (by omega) hc'
      have he : n - (n - m) = m := by omega
      rw [he] at this
      calc rad n * scan n (n / 2) ≤ rad n * (rad (n - m) * rad m) := Nat.mul_le_mul_left _ this
        _ = rad m * rad (n - m) * rad n := by ring
