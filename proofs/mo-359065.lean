import OMAStatements.S_mo_359065

namespace OMA.X_mo_359065

open OMA.S_mo_359065 Filter Finset
open scoped Topology

private theorem not_half (n : ℕ) (hn : n % 2 = 1) :
    mean n n (1/2) 0 ≠ (n : ℝ)/2 := by
  intro h
  have hn₀ : n ≠ 0 := by omega
  let B (k : ℕ) := n.choose k * n.descFactorial k * n^(n-k) * 2^k
  let D := ∑ k ∈ range (n+1), B k
  let N := ∑ k ∈ range (n+1), k * B k
  have hB0 : B 0 = n^n := by simp [B]
  have hw (k : ℕ) (hk : k ∈ range (n+1)) :
      (2 : ℝ)^n * weight n n k (1/2) 0 = (B k : ℝ) := by
    have hkn : k ≤ n := by simpa using hk
    have hpow : (2:ℝ)^n = 2^k * 2^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [weight, if_pos hkn]
    norm_num
    have he : ((n : ℝ) * (1/2)) ^ (n-k) = (n : ℝ)^(n-k)/2^(n-k) := by
      rw [mul_one_div, div_pow]
    rw [he, hpow]
    dsimp [B]
    push_cast
    field_simp
  have hD : (D : ℝ) = (2 : ℝ)^n * ∑ k ∈ range (n+1), weight n n k (1/2) 0 := by
    simp only [D, Nat.cast_sum, mul_sum]
    exact sum_congr rfl (fun k hk ↦ (hw k hk).symm)
  have hN : (N : ℝ) = (2 : ℝ)^n * ∑ k ∈ range (n+1), (k : ℝ) * weight n n k (1/2) 0 := by
    simp only [N, Nat.cast_sum, Nat.cast_mul, mul_sum]
    exact sum_congr rfl (fun k hk ↦ by rw [← hw k hk]; ring)
  have hDpos : 0 < D := by
    have hm : 0 ∈ range (n+1) := by simp
    have hl : B 0 ≤ D := single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
    rw [hB0] at hl
    exact (Nat.pow_pos (Nat.pos_of_ne_zero hn₀)).trans_le hl
  have hwpos : 0 < ∑ k ∈ range (n+1), weight n n k (1/2) 0 := by
    have he : (0 : ℝ) < D := by exact_mod_cast hDpos
    rw [hD] at he
    exact pos_of_mul_pos_right he (by positivity)
  have hh := (div_eq_iff hwpos.ne').1 h
  have he : (2 : ℝ) * N = n * D := by
    rw [hN, hD, hh]
    ring
  have hi : 2*N = n*D := by exact_mod_cast he
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hn2 : (n : ZMod 2) = 1 := by
    obtain ⟨m,hm⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
    rw [hm]
    push_cast
    simp [htwo]
  have hD2 : (D : ZMod 2) = 1 := by
    have hB (k : ℕ) : (B k : ZMod 2) = if k=0 then 1 else 0 := by
      cases k with
      | zero => simp [hB0, hn2]
      | succ k =>
        dsimp [B]
        push_cast
        simp [pow_succ, htwo]
    simp [D, Nat.cast_sum, hB]
  have hf := congrArg (fun k : ℕ ↦ (k : ZMod 2)) hi
  simp [Nat.cast_mul, hn2, hD2, htwo] at hf

theorem result : ¬ (type_of% @OMA.S_mo_359065.main) := by
  intro h
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    symm
    exact div_self (by exact_mod_cast (show n ≠ 0 by omega))
  obtain ⟨C, _, hC⟩ := h (1/2) (by norm_num) (by norm_num) (fun _ ↦ 0) id
    (fun _ ↦ by norm_num) tendsto_const_nhds ht
  obtain ⟨M,hM⟩ := eventually_atTop.1 hC
  let n := 2*M+1
  have hn : M ≤ n := by dsimp [n]; omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by dsimp [n]; omega)
  have hb := hM n hn
  simp at hb
  have he : mean n n (1/2) 0 / (n : ℝ) = 1/2 := by linarith
  have he' := (div_eq_iff hn0).1 he
  exact not_half n (by dsimp [n]; omega) (by linarith)

end OMA.X_mo_359065

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := OMA.X_mo_359065.result
