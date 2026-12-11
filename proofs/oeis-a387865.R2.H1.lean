import OMAReductions.R_oeis_a387865_R2

namespace OeisA387865R2H1

open OMA.S_oeis_a387865

private lemma pow_two_repr (a : ℕ) :
    ∀ k : ℕ, k < 2 ^ (a + 1) →
      ∃ s ⊆ (Finset.range (a + 1)).image (2 ^ ·), ∑ i ∈ s, i = k := by
  induction a with
  | zero =>
    intro k hk
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · refine ⟨{1}, ?_, by simp⟩
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  | succ a ih =>
    intro k hk
    by_cases hlt : k < 2 ^ (a + 1)
    · obtain ⟨s, hs, hsum⟩ := ih k hlt
      refine ⟨s, hs.trans ?_, hsum⟩
      exact Finset.image_subset_image (Finset.range_mono (by omega))
    · have hk' : k - 2 ^ (a + 1) < 2 ^ (a + 1) := by
        rw [pow_succ] at hk
        omega
      obtain ⟨s, hs, hsum⟩ := ih (k - 2 ^ (a + 1)) hk'
      have hnotmem : 2 ^ (a + 1) ∉ s := by
        intro hmem
        obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp (hs hmem)
        have hjlt : j < a + 1 := Finset.mem_range.mp hj
        have hlt2 : 2 ^ j < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by omega) hjlt
        omega
      refine ⟨insert (2 ^ (a + 1)) s, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_image.mpr ⟨a + 1, Finset.mem_range.mpr (by omega), rfl⟩
        · exact Finset.image_subset_image (Finset.range_mono (by omega)) (hs hx')
      · rw [Finset.sum_insert hnotmem, hsum]
        omega

private lemma pow_two_subset_divisors (a m : ℕ) (hm : 0 < m) :
    (Finset.range (a + 1)).image (2 ^ ·) ⊆ (2 ^ a * m).divisors := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine Nat.mem_divisors.mpr ⟨?_, Nat.mul_ne_zero (by positivity) hm.ne'⟩
  exact (Nat.pow_dvd_pow 2 hjle).trans (dvd_mul_right (2 ^ a) m)

private lemma pow_two_mul_subset_divisors (a m : ℕ) (hm : 0 < m) :
    ((Finset.range (a + 1)).image (2 ^ ·)).image (· * m) ⊆ (2 ^ a * m).divisors := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine Nat.mem_divisors.mpr ⟨?_, Nat.mul_ne_zero (by positivity) hm.ne'⟩
  exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hjle) m

end OeisA387865R2H1

theorem OMA.solution : OMA.R_oeis_a387865_R2.H1 := by
  intro a m hm hle
  have hm_pos : 0 < m := by
    obtain ⟨t, rfl⟩ := hm
    omega
  refine ⟨Nat.mul_pos (by positivity) hm_pos, ?_⟩
  intro k hk
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [mul_one] at hk ⊢
    have hklt : k < 2 ^ (a + 1) := by
      rw [pow_succ]
      omega
    obtain ⟨s, hs, hsum⟩ := OeisA387865R2H1.pow_two_repr a k hklt
    refine ⟨s, ?_, hsum⟩
    have hsub := OeisA387865R2H1.pow_two_subset_divisors a 1 (by omega)
    rw [mul_one] at hsub
    exact hs.trans hsub
  · have hq_le : k / m ≤ 2 ^ a := by
      have := Nat.div_le_div_right (c := m) hk
      rwa [Nat.mul_div_cancel _ hm_pos] at this
    have hq_lt : k / m < 2 ^ (a + 1) := by
      rw [pow_succ]
      omega
    have hr_lt : k % m < 2 ^ (a + 1) := lt_of_lt_of_le (Nat.mod_lt k hm_pos) hle
    obtain ⟨s1, hs1, hsum1⟩ := OeisA387865R2H1.pow_two_repr a (k / m) hq_lt
    obtain ⟨s2, hs2, hsum2⟩ := OeisA387865R2H1.pow_two_repr a (k % m) hr_lt
    let S1 := s1.image (· * m)
    have hdisj : Disjoint S1 s2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp (hs2 hx2)
      have hmdvd : m ∣ 2 ^ j := ⟨y, by linarith⟩
      have hcop : Nat.Coprime m (2 ^ j) := by
        refine (Nat.Coprime.pow_right j ?_)
        rw [Nat.coprime_two_right]
        exact hm
      have hm_eq : m = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hmdvd))
      exact hm1 hm_eq
    refine ⟨S1 ∪ s2, ?_, ?_⟩
    · refine Finset.union_subset ?_ ?_
      · exact (Finset.image_subset_image hs1).trans
          (OeisA387865R2H1.pow_two_mul_subset_divisors a m hm_pos)
      · exact hs2.trans (OeisA387865R2H1.pow_two_subset_divisors a m hm_pos)
    · rw [Finset.sum_union hdisj, hsum2]
      have hsumS1 : ∑ i ∈ S1, i = (k / m) * m := by
        dsimp only [S1]
        rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hm_pos hxy),
          ← Finset.sum_mul, hsum1]
      rw [hsumS1]
      have hdm := Nat.div_add_mod k m
      linarith
