import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R1

-- Step Erdos141.erdos_141.variants.infinite_three.R1.H1
-- Credit: @faddat

namespace E141Step

open Nat

theorem count_shift (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hgap : ∀ m : ℕ, p < m → m < p + k → ¬ Nat.Prime m) :
    Nat.count Nat.Prime (p + k) = Nat.count Nat.Prime p + 1 := by
  rw [Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range k).filter (fun j => Nat.Prime (p + j)) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hpj⟩
      by_contra h0
      exact hgap (p + j) (by omega) (by omega) hpj
    · rintro rfl
      exact ⟨hk, by simpa using hp⟩
  rw [this]
  rfl

theorem mem_prog (p k : ℕ) (hk : 0 < k) (hp : p.Prime) (hq : (p + 6 * k).Prime)
    (hr : (p + 12 * k).Prime)
    (h1 : ∀ m : ℕ, p < m → m < p + 6 * k → ¬ Nat.Prime m)
    (h2 : ∀ m : ℕ, p + 6 * k < m → m < p + 12 * k → ¬ Nat.Prime m) :
    ({p, p + 6 * k, p + 12 * k} : Set ℕ) ∈ Erdos141.consecutivePrimeArithmeticProgressions 3 := by
  have hcard : ENat.card ({p, p + 6 * k, p + 12 * k} : Set ℕ) = 3 := by
    rw [ENat.card_coe_set_eq, Set.encard_insert_of_notMem, Set.encard_pair]
    · rfl
    · omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  set c := Nat.count Nat.Prime p with hc
  have e0 : Nat.nth Nat.Prime c = p := Nat.nth_count hp
  have c1 : Nat.count Nat.Prime (p + 6 * k) = c + 1 := count_shift p (6 * k) hp (by omega) h1
  have c2 : Nat.count Nat.Prime (p + 12 * k) = c + 2 := by
    have := count_shift (p + 6 * k) (6 * k) hq (by omega) (fun m hm1 hm2 => h2 m hm1 (by omega))
    rw [show p + 6 * k + 6 * k = p + 12 * k by ring] at this
    rw [this, c1]
  have e1 : Nat.nth Nat.Prime (c + 1) = p + 6 * k := by rw [← c1]; exact Nat.nth_count hq
  have e2 : Nat.nth Nat.Prime (c + 2) = p + 12 * k := by rw [← c2]; exact Nat.nth_count hr
  refine ⟨⟨p, 6 * k, hcard, ?_⟩, ⟨c, hcard, ?_⟩⟩
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq, smul_eq_mul]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by ring⟩
      · exact ⟨1, by norm_num, by ring⟩
      · exact ⟨2, by norm_num, by ring⟩
    · rintro ⟨n, hn, rfl⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 := by
        have : (n : ℕ∞) < 3 := hn
        have : n < 3 := by exact_mod_cast this
        omega
      rcases this with rfl | rfl | rfl
      · left; ring
      · right; left; ring
      · right; right; ring
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by simpa using e0⟩
      · exact ⟨1, by norm_num, e1⟩
      · exact ⟨2, by norm_num, e2⟩
    · rintro ⟨n, hn, rfl⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 := by
        have : (n : ℕ∞) < 3 := hn
        have : n < 3 := by exact_mod_cast this
        omega
      rcases this with rfl | rfl | rfl
      · left; simpa using e0
      · right; left; exact e1
      · right; right; exact e2

theorem leaf (H : ∀ N : ℕ, ∃ p k : ℕ, N ≤ p ∧ 3 < p ∧ 0 < k ∧
    Nat.Prime p ∧ Nat.Prime (p + 6 * k) ∧ Nat.Prime (p + 12 * k) ∧
    (∀ m : ℕ, p < m → m < p + 6 * k → ¬ Nat.Prime m) ∧
    (∀ m : ℕ, p + 6 * k < m → m < p + 12 * k → ¬ Nat.Prime m)) :
    (Erdos141.consecutivePrimeArithmeticProgressions 3).Infinite := by
  intro hfin
  have hmemfin : ∀ s ∈ Erdos141.consecutivePrimeArithmeticProgressions 3, s.Finite := by
    intro s hs
    obtain ⟨⟨a, d, hc, -⟩, -⟩ := hs
    rw [ENat.card_coe_set_eq] at hc
    exact Set.finite_of_encard_eq_coe hc
  obtain ⟨M, hM⟩ := (hfin.sUnion hmemfin).bddAbove
  obtain ⟨p, k, hNp, -, hk, hp, hq, hr, h1, h2⟩ := H (M + 1)
  have hmem := mem_prog p k hk hp hq hr h1 h2
  have : p ≤ M := hM ⟨_, hmem, by simp⟩
  omega

end E141Step

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_three_R1.H1 := by
  unfold OMA.R_Erdos141_erdos_141_variants_infinite_three_R1.H1
  exact E141Step.leaf
