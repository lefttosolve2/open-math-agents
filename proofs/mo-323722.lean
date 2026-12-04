import OMAStatements.S_mo_323722
import Mathlib

-- Each interval has length at least 1, so m <= n, and m = 0 would give sum 0. Conversely take
-- m - 1 intervals [0,0] and one interval [0, n - m].

theorem OMA.solution : type_of% @OMA.S_mo_323722.main := by
  intro n hn m
  constructor
  · rintro ⟨s, hcard, hle, hsum⟩
    have h1 : Multiset.card (s.map (fun d : ℤ × ℤ => d.2 - d.1 + 1)) • (1 : ℤ)
        ≤ (s.map (fun d : ℤ × ℤ => d.2 - d.1 + 1)).sum := by
      apply Multiset.card_nsmul_le_sum
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hx
      have := hle d hd
      omega
    rw [Multiset.card_map, hcard, hsum] at h1
    have h2 : (m : ℤ) ≤ n := by simpa using h1
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [Multiset.card_eq_zero] at hcard
      rw [hcard] at hsum
      simp at hsum
      omega
    omega
  · rintro ⟨hm1, hmn⟩
    refine ⟨(0, ((n : ℤ) - m)) ::ₘ Multiset.replicate (m - 1) ((0 : ℤ), (0 : ℤ)), ?_, ?_, ?_⟩
    · rw [Multiset.card_cons, Multiset.card_replicate]; omega
    · intro d hd
      rcases Multiset.mem_cons.mp hd with h | h
      · rw [h]; simp; omega
      · rw [Multiset.eq_of_mem_replicate h]
    · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate]
      simp only [sub_zero, zero_add, smul_eq_mul, mul_one, nsmul_eq_mul]
      have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [this]; ring
