import OMAReductions.R_mo_315828_R1
import Mathlib

-- Step mo-315828.R1.H2: hypothesis H2 of reduction mo-315828.R1
-- Credit: @ehsanmok

namespace OMA.P_mo_315828_R1_H2

/-- `gen m n`: multisets of parts in `[1, m]` summing to `n` (computable enumeration). -/
def gen : ℕ → ℕ → List (Multiset ℕ)
  | 0, n => if n = 0 then [0] else []
  | m + 1, n => (List.range (n / (m + 1) + 1)).flatMap
      (fun k => (gen m (n - k * (m + 1))).map (fun s => s + Multiset.replicate k (m + 1)))

theorem mem_gen (m : ℕ) : ∀ (n : ℕ) (s : Multiset ℕ),
    s ∈ gen m n ↔ (∀ i ∈ s, 0 < i ∧ i ≤ m) ∧ s.sum = n := by
  induction m with
  | zero =>
    intro n s
    simp only [gen]
    constructor
    · intro h
      split_ifs at h with hn
      · simp at h; subst h; simp [hn]
      · simp at h
    · rintro ⟨h1, h2⟩
      have hs : s = 0 := Multiset.eq_zero_of_forall_notMem (fun i hi => by have := h1 i hi; omega)
      subst hs
      simp at h2
      simp [← h2]
  | succ m ih =>
    intro n s
    simp only [gen, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨k, hk, t, ht, rfl⟩
      rw [ih] at ht
      obtain ⟨ht1, ht2⟩ := ht
      have hkn : k * (m + 1) ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 (by omega)
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases Multiset.mem_add.1 hi with hi | hi
        · have := ht1 i hi; omega
        · rw [Multiset.eq_of_mem_replicate hi]; omega
      · rw [Multiset.sum_add, ht2, Multiset.sum_replicate, smul_eq_mul]; omega
    · rintro ⟨h1, h2⟩
      refine ⟨Multiset.count (m + 1) s, ?_, s.filter (fun x => ¬ x = m + 1), ?_, ?_⟩
      · have hsplit := Multiset.filter_add_not (fun x => x = m + 1) s
        rw [Multiset.filter_eq' s (m + 1)] at hsplit
        have hs := congrArg Multiset.sum hsplit
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, h2] at hs
        have : Multiset.count (m + 1) s * (m + 1) ≤ n := by rw [← hs]; omega
        have := (Nat.le_div_iff_mul_le (by omega)).2 this
        omega
      · rw [ih]
        have hsplit := Multiset.filter_add_not (fun x => x = m + 1) s
        rw [Multiset.filter_eq' s (m + 1)] at hsplit
        have hs := congrArg Multiset.sum hsplit
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, h2] at hs
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [Multiset.mem_filter] at hi
          have := h1 i hi.1
          have := hi.2
          omega
        · omega
      · have hsplit := Multiset.filter_add_not (fun x => x = m + 1) s
        rw [Multiset.filter_eq' s (m + 1)] at hsplit
        rw [add_comm]; exact hsplit

def T (n : ℕ) : Finset (Multiset ℕ) := (gen n n).toFinset

theorem mem_T (n : ℕ) (s : Multiset ℕ) :
    s ∈ T n ↔ (∀ i ∈ s, 0 < i ∧ i ≤ n) ∧ s.sum = n := by
  rw [T, List.mem_toFinset, mem_gen]

def equivT (n : ℕ) : Nat.Partition n ≃ {s // s ∈ T n} where
  toFun p := ⟨p.parts, (mem_T n _).2
    ⟨fun _ hi => ⟨p.parts_pos hi, Nat.Partition.le_of_mem_parts hi⟩, p.parts_sum⟩⟩
  invFun s := ⟨s.1, fun hi => (((mem_T n _).1 s.2).1 _ hi).1, ((mem_T n _).1 s.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_eq (n : ℕ) : Fintype.card (Nat.Partition n) = (T n).card := by
  rw [Fintype.card_congr (equivT n), Fintype.card_coe]

theorem not_pow (v b e : ℕ) (hv : v ≤ 15) (h4 : v ≠ 4) (h8 : v ≠ 8) (h9 : v ≠ 9)
    (hb : 2 ≤ b) (he : 2 ≤ e) : v ≠ b ^ e := by
  intro h
  have hb3 : b ≤ 3 := by
    by_contra hc
    have : 4 ^ 2 ≤ b ^ e :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) he)
    omega
  have he3 : e ≤ 3 := by
    by_contra hc
    have : 2 ^ 4 ≤ b ^ e :=
      le_trans (Nat.pow_le_pow_left hb 4) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  interval_cases b <;> interval_cases e <;> omega

end OMA.P_mo_315828_R1_H2

open OMA.P_mo_315828_R1_H2 in
theorem OMA.solution : OMA.R_mo_315828_R1.H2 := by
  intro n b e hn hb he
  rw [card_eq n]
  have hv : (T n).card ≤ 15 ∧ (T n).card ≠ 4 ∧ (T n).card ≠ 8 ∧ (T n).card ≠ 9 := by
    interval_cases n <;> decide +kernel
  exact not_pow _ b e hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 hb he
