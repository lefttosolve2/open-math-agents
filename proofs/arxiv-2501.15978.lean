import OMAStatements.S_arxiv_2501_15978
import Mathlib

open OMA.S_arxiv_2501_15978

namespace OMA.P_arxiv_2501_15978

lemma numFixed_add_card_support {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numFixed σ + σ.support.card = n := by
  unfold numFixed
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => σ j = j)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hs : σ.support = Finset.univ.filter fun j => ¬ σ j = j := by
    ext x; simp
  rw [hs]; exact h

lemma invol_cycleType {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ * σ = 1) :
    ∀ m ∈ σ.cycleType, m = 2 := by
  intro m hm
  have h1 := Equiv.Perm.dvd_of_mem_cycleType hm
  have h2 : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h)
  have h3 := Equiv.Perm.two_le_of_mem_cycleType hm
  have h4 := Nat.le_of_dvd (by norm_num) (h1.trans h2)
  omega

lemma invol_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ * σ = 1) :
    σ.cycleType.sum = 2 * Multiset.card σ.cycleType := by
  have := Multiset.eq_replicate.mpr ⟨rfl, invol_cycleType σ h⟩
  rw [this, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, mul_comm]

lemma invol_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ * σ = 1) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Multiset.card σ.cycleType) := by
  rw [Equiv.Perm.sign_of_cycleType, invol_sum σ h]
  rw [show 2 * Multiset.card σ.cycleType + Multiset.card σ.cycleType
      = 2 * Multiset.card σ.cycleType + Multiset.card σ.cycleType from rfl, pow_add, pow_mul]
  simp

lemma invol_fixed {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ * σ = 1) :
    numFixed σ + 2 * Multiset.card σ.cycleType = n := by
  rw [← invol_sum σ h, Equiv.Perm.sum_cycleType]; exact numFixed_add_card_support σ

lemma prod_map_even (s : Multiset ℕ) :
    (s.map fun m => -(-1 : ℤˣ) ^ m).prod = (-1 : ℤˣ) ^ (Multiset.card (s.filter Even)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.filter_cons]
    rcases Nat.even_or_odd a with ha | ha
    · rw [if_pos ha, Multiset.singleton_add, Multiset.card_cons, ha.neg_one_pow, pow_succ]
      simp [mul_comm]
    · rw [if_neg (Nat.not_even_iff_odd.mpr ha), zero_add, ha.neg_one_pow]
      simp

lemma sign_even {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ (Multiset.card (ρ.cycleType.filter Even)) := by
  rw [Equiv.Perm.sign_of_cycleType', prod_map_even]

lemma sum_count_eq (s : Multiset ℕ) (N : ℕ) (hs : ∀ a ∈ s, 1 ≤ a ∧ a ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, s.count (2 * i) = Multiset.card (s.filter Even) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have ha := hs a (Multiset.mem_cons_self a s)
    simp only [Multiset.count_cons, Finset.sum_add_distrib, ih', Multiset.filter_cons]
    rcases Nat.even_or_odd a with he | ho
    · obtain ⟨r, hr⟩ := he
      rw [if_pos ⟨r, hr⟩, Multiset.singleton_add, Multiset.card_cons]
      have : ∑ i ∈ Finset.Icc 1 N, (if 2 * i = a then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single r]
        · simp; omega
        · intro b _ hb; rw [if_neg]; omega
        · intro hr'; exfalso; apply hr'; simp; omega
      rw [this]
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho), zero_add]
      have : ∑ i ∈ Finset.Icc 1 N, (if 2 * i = a then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        rw [if_neg]
        obtain ⟨r, hr⟩ := ho
        omega
      rw [this, add_zero]

lemma units_pow_mod {a b : ℕ} (h : (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b) : a % 2 = b % 2 := by
  rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (-1) b] at h
  have ha := Nat.mod_lt a (show 2 > 0 by norm_num)
  have hb := Nat.mod_lt b (show 2 > 0 by norm_num)
  interval_cases hx : a % 2 <;> interval_cases hy : b % 2 <;> simp_all

end OMA.P_arxiv_2501_15978

open OMA.P_arxiv_2501_15978

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15978.main := by
  intro n τR τG τB hR hG hB _
  set ρ := τR * τG * τB with hρ
  have hsum : ∑ i ∈ Finset.Icc 1 n, mu τR τG τB (2 * i)
      = Multiset.card (ρ.cycleType.filter Even) := by
    unfold mu
    rw [sum_count_eq _ n]
    · rw [Equiv.Perm.parts_partition, Multiset.filter_add, Multiset.card_add]
      have : (Multiset.replicate (Fintype.card (Fin n) - ρ.support.card) 1).filter Even = 0 := by
        rw [Multiset.filter_eq_nil]
        intro a ha
        rw [Multiset.eq_of_mem_replicate ha]
        decide
      rw [this, hρ]; simp
    · intro a ha
      constructor
      · exact (ρ.partition.parts_pos ha)
      · have := Multiset.le_sum_of_mem ha
        rw [ρ.partition.parts_sum, Fintype.card_fin] at this
        exact this
  have hsign : Equiv.Perm.sign ρ = Equiv.Perm.sign τR * Equiv.Perm.sign τG * Equiv.Perm.sign τB := by
    rw [hρ, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul]
  rw [sign_even, invol_sign τR hR, invol_sign τG hG, invol_sign τB hB, ← pow_add, ← pow_add] at hsign
  have hmod := units_pow_mod hsign
  have fR := invol_fixed τR hR
  have fG := invol_fixed τG hG
  have fB := invol_fixed τB hB
  have hsumZ : (∑ i ∈ Finset.Icc 1 n, (mu τR τG τB (2 * i) : ℤ))
      = (Multiset.card (ρ.cycleType.filter Even) : ℤ) := by
    rw [← hsum]; push_cast; rfl
  rw [hsumZ]
  unfold k
  rw [Int.ModEq]
  omega
