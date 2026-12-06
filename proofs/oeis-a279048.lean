import OMAStatements.S_oeis_a279048
import Mathlib

theorem OMA.core (K m : ℕ) (hm : Odd m) (hmK : m ≤ 2 ^ K) (t : ℕ) (ht : t ≤ 2 ^ K * m) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2 ^ K * m) ∧ s.sum (fun d => d) = t := by
  have hm0 : 0 < m := hm.pos
  set q := t / m with hq
  set r := t % m with hr
  have htqr : t = m * q + r := (Nat.div_add_mod t m).symm
  have hrm : r < m := Nat.mod_lt _ hm0
  have hqK : q ≤ 2 ^ K := by
    rw [hq]; exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact ht)
  let eA : ℕ ↪ ℕ := ⟨fun i => 2 ^ i, Nat.pow_right_injective le_rfl⟩
  let eB : ℕ ↪ ℕ := ⟨fun j => m * 2 ^ j, fun a b h => Nat.pow_right_injective le_rfl
      (Nat.eq_of_mul_eq_mul_left hm0 h)⟩
  let A := r.bitIndices.toFinset.map eA
  let B := q.bitIndices.toFinset.map eB
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro d hdA hdB
    simp only [A, B, Finset.mem_map, List.mem_toFinset] at hdA hdB
    obtain ⟨i, hi, rfl⟩ := hdA
    obtain ⟨j, hj, hji⟩ := hdB
    simp only [eA, eB, Function.Embedding.coeFn_mk] at hji
    have hdvd : m ∣ 2 ^ i := ⟨2 ^ j, hji.symm⟩
    have hcop : m.Coprime (2 ^ i) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hm)
    have h1 : m = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := Nat.two_pow_le_of_mem_bitIndices hi
    have : 1 ≤ r := le_trans Nat.one_le_two_pow this
    omega
  refine ⟨A ∪ B, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdA | hdB
    · simp only [A, Finset.mem_map, List.mem_toFinset] at hdA
      obtain ⟨i, hi, rfl⟩ := hdA
      have h1 := Nat.two_pow_le_of_mem_bitIndices hi
      have hiK : i ≤ K := by
        by_contra hc
        have : 2 ^ K < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 hiK) m
    · simp only [B, Finset.mem_map, List.mem_toFinset] at hdB
      obtain ⟨j, hj, rfl⟩ := hdB
      have h1 := Nat.two_pow_le_of_mem_bitIndices hj
      have hjK : j ≤ K := by
        by_contra hc
        have : 2 ^ K < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      simp only [eB, Function.Embedding.coeFn_mk]
      rw [mul_comm (2 ^ K) m]
      exact mul_dvd_mul_left m (pow_dvd_pow 2 hjK)
  · have hA : A.sum (fun d => d) = r := by
      have he : ∀ i, eA i = 2 ^ i := fun i => rfl
      simp only [A]
      rw [Finset.sum_map]
      simp only [he]
      rw [List.sum_toFinset _ (List.SortedLT.nodup Nat.bitIndices_sorted),
        Nat.sum_map_two_pow_bitIndices]
    have hB : B.sum (fun d => d) = m * q := by
      have he : ∀ j, eB j = m * 2 ^ j := fun j => rfl
      simp only [B]
      rw [Finset.sum_map]
      simp only [he]
      rw [← Finset.mul_sum, List.sum_toFinset _ (List.SortedLT.nodup Nat.bitIndices_sorted),
        Nat.sum_map_two_pow_bitIndices]
    rw [Finset.sum_union hdisj, hA, hB]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a279048.main := by
  intro n hn
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp hn)
  refine ⟨m, ?_⟩
  intro t _ ht
  have hN : 2 ^ m * (2 ^ a * m) = 2 ^ (m + a) * m := by rw [pow_add]; ring
  rw [hN] at ht ⊢
  apply OMA.core (m + a) m hm _ t ht
  calc m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ (m + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
