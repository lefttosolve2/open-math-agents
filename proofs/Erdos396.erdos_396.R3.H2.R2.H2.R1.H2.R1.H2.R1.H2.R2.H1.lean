import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2

/-! Bound the interval count by choosing a term of maximal prime exponent. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro n k p hkn hp
  obtain ⟨i, hi, hmax⟩ := (Iic k).exists_max_image
    (fun t : ℕ => (n - t).factorization p) ⟨k, mem_Iic.mpr le_rfl⟩
  have hik := mem_Iic.mp hi
  refine ⟨i, hik, ?_⟩
  let v := (n - i).factorization p
  let S := Icc 1 (Nat.log p n)
  have term (j : ℕ) :
      n / p ^ j - (n - (k + 1)) / p ^ j ≤ k / p ^ j + (if j ≤ v then 1 else 0) := by
    let q := p ^ j
    have hq : 0 < q := pow_pos hp.pos _
    let a := n - (k + 1)
    have ha : a + k + 1 = n := by dsimp [a]; omega
    change n / q - a / q ≤ k / q + _
    have hn := Nat.div_add_mod n q
    have hA := Nat.div_add_mod a q
    have hK := Nat.div_add_mod k q
    have hr := Nat.mod_lt a hq
    by_cases h : n % q ≤ k
    · have hd : q ∣ n - n % q := ⟨n / q, by omega⟩
      have hv := (hp.pow_dvd_iff_le_factorization (show n - n % q ≠ 0 by omega)).mp hd
      have hle : j ≤ v := hv.trans (hmax _ (mem_Iic.mpr h))
      rw [if_pos hle]
      have hrk := Nat.mod_lt k hq
      have bound : n / q < a / q + k / q + 2 := by
        by_contra! bad
        have hm := Nat.mul_le_mul_left q bad
        simp only [Nat.mul_add, Nat.mul_two] at hm
        omega
      exact Nat.sub_le_of_le_add (by omega : n / q ≤ k / q + 1 + a / q)
    · have bound : n / q ≤ a / q := by
        by_contra! bad
        have hm := Nat.mul_le_mul_left q (show a / q + 1 ≤ n / q by omega)
        simp only [Nat.mul_add, Nat.mul_one] at hm
        omega
      rw [Nat.sub_eq_zero_of_le bound]
      exact Nat.zero_le _
  have hc : (S.filter (fun j => j ≤ v)).card ≤ v := by
    have hs : S.filter (fun j => j ≤ v) ⊆ Icc 1 v := by
      intro j hj
      obtain ⟨hs, hv⟩ := mem_filter.mp hj
      exact mem_Icc.mpr ⟨(mem_Icc.mp hs).1, hv⟩
    simpa using card_le_card hs
  have hf := Nat.factorization_factorial hp (n := k)
    (Nat.lt_succ_of_le (Nat.log_mono_right (b := p) hkn.le))
  rw [Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc] at hf
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (show n - i ≠ 0 by omega)]
  change _ ≤ k.factorial.factorization p + v
  calc
    _ ≤ ∑ j ∈ S, (k / p ^ j + (if j ≤ v then 1 else 0)) := sum_le_sum fun j _ => term j
    _ ≤ _ := by rw [sum_add_distrib, sum_boole, hf]; exact Nat.add_le_add_left hc _
