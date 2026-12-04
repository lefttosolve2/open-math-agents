import OMAReductions.R_mo_17058_R1

-- Step mo-17058.R1.H1: hypothesis H1 of reduction mo-17058.R1
-- C(n,k) is at most 2^100 < 35!, so m < 35; then a kernel table check over n at most 100 using the factorial formula.

namespace OMAHelp_mo17058

lemma table : ∀ n ∈ Finset.range 101, ∀ k ∈ Finset.range (n + 1), 2 ≤ k → k + 2 ≤ n →
    n.factorial / (k.factorial * (n - k).factorial) ∈ (List.range 35).map Nat.factorial →
    (n, k) ∈ [(4, 2), (10, 3), (10, 7), (16, 2), (16, 14)] := by
  decide +kernel

lemma small_m (n k m : ℕ) (hn : n ≤ 100) (h : n.choose k = m.factorial) : m < 35 := by
  by_contra hm
  rw [not_lt] at hm
  have h1 : (35).factorial ≤ m.factorial := Nat.factorial_le hm
  have h2 : n.choose k ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have h3 : 2 ^ n ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) hn
  have h4 : 2 ^ 100 < (35).factorial := by decide +kernel
  omega

end OMAHelp_mo17058

open OMAHelp_mo17058 in
theorem OMA.solution : OMA.R_mo_17058_R1.H1 := by
  intro n k m hk hkn hn hc
  have hm := small_m n k m hn hc
  have hmem : n.factorial / (k.factorial * (n - k).factorial) ∈ (List.range 35).map Nat.factorial := by
    rw [← Nat.choose_eq_factorial_div_factorial (by omega), hc]
    exact List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
  have := table n (Finset.mem_range.mpr (by omega)) k (Finset.mem_range.mpr (by omega)) hk hkn hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  exact this
