import OMAStatements.S_mo_48357

-- Problem: Summation of a series of floor functions
-- Upstream: formal-conjectures statements/mo-48357.lean:0 (declaration OMA.S_mo_48357.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

/-!
With `M = x N` and `L = ⌊N^2 / M⌋` the identity reads, in natural numbers,
`∑_{k=N}^{M} ⌊N^2/k⌋ + N^2 = ∑_{k=L+1}^{N} ⌊N^2/k⌋ + N + M L`.
We prove it by induction on `M ≥ N`. Passing from `M` to `M + 1` adds `L' = ⌊N^2/(M+1)⌋`
on the left. On the right, every `k` with `L' < k ≤ L` has `⌊N^2/k⌋ = M`.
-/

namespace OMA.P_mo_48357

theorem term_eq (N M k : ℕ) (hk1 : N ^ 2 / (M + 1) < k) (hk2 : k ≤ N ^ 2 / M) (hM : 0 < M) :
    N ^ 2 / k = M := by
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hk1
  have h1 : k * M ≤ N ^ 2 := (Nat.le_div_iff_mul_le hM).1 hk2
  have h2 : N ^ 2 < k * (M + 1) := (Nat.div_lt_iff_lt_mul (by omega)).1 hk1
  apply le_antisymm
  · have : N ^ 2 / k < M + 1 := (Nat.div_lt_iff_lt_mul hk0).2 (by linarith)
    omega
  · exact (Nat.le_div_iff_mul_le hk0).2 (by linarith)

theorem key (N : ℕ) (hN : 0 < N) : ∀ d : ℕ,
    (∑ k ∈ Finset.Ico N (N + d + 1), N ^ 2 / k) + N ^ 2 =
      (∑ k ∈ Finset.Ico (N ^ 2 / (N + d) + 1) (N + 1), N ^ 2 / k) + N +
        (N + d) * (N ^ 2 / (N + d)) := by
  intro d
  induction d with
  | zero =>
    have hNN : N ^ 2 / N = N := by
      rw [pow_two, Nat.mul_div_cancel _ hN]
    simp only [Nat.add_zero, hNN, Finset.Ico_self, Finset.sum_empty, Nat.zero_add]
    rw [Finset.sum_Ico_succ_top (le_refl N), Finset.Ico_self, Finset.sum_empty, hNN]
    ring
  | succ d ih =>
    set M := N + d with hMdef
    have hM : 0 < M := by omega
    set L := N ^ 2 / M with hLdef
    set L' := N ^ 2 / (M + 1) with hL'def
    have hL'L : L' ≤ L := Nat.div_le_div_left (by omega) hM
    have hLN : L ≤ N := by
      have h := Nat.div_le_div_left (a := N ^ 2) (by omega : N ≤ M) hN
      rw [show N ^ 2 / N = N by rw [pow_two, Nat.mul_div_cancel _ hN]] at h
      exact h
    have e1 : N + (d + 1) + 1 = (M + 1) + 1 := by omega
    have e2 : N + (d + 1) = M + 1 := by omega
    rw [e1, e2, Finset.sum_Ico_succ_top (by omega : N ≤ M + 1), ← hL'def]
    rw [← Finset.sum_Ico_consecutive _ (by omega : L' + 1 ≤ L + 1) (by omega : L + 1 ≤ N + 1)]
    have hmid : ∑ k ∈ Finset.Ico (L' + 1) (L + 1), N ^ 2 / k = (L - L') * M := by
      rw [Finset.sum_congr rfl (g := fun _ => M)]
      · rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        congr 1
        omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact term_eq N M k (by omega) (by omega) hM
    rw [hmid]
    have ih' : (∑ k ∈ Finset.Ico N (M + 1), N ^ 2 / k) + N ^ 2 =
        (∑ k ∈ Finset.Ico (L + 1) (N + 1), N ^ 2 / k) + N + M * L := ih
    zify [hL'L] at ih' ⊢
    linear_combination ih'

end OMA.P_mo_48357

open OMA.P_mo_48357 in
theorem OMA.solution : type_of% @OMA.S_mo_48357.main := by
  intro N hN x hx M hxM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMN : N ≤ M := by
    have : (N : ℝ) ≤ M := by rw [← hxM]; nlinarith
    exact_mod_cast this
  have hM : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hx' : x = (M : ℝ) / N := by field_simp; linarith
  have hdiv : (N : ℝ) / x = ((N ^ 2 : ℕ) : ℝ) / (M : ℝ) := by
    rw [hx']; push_cast; field_simp
  have hfloor : ⌊(N : ℝ) / x⌋₊ = N ^ 2 / M := by
    rw [hdiv, Nat.floor_div_eq_div]
  have hfract : x * N * Int.fract ((N : ℝ) / x) = ((N ^ 2 % M : ℕ) : ℝ) := by
    rw [hdiv, Int.fract_div_natCast_eq_div_natCast_mod, hxM]
    field_simp
  rw [hfloor, hfract]
  obtain ⟨d, rfl⟩ : ∃ d, M = N + d := ⟨M - N, by omega⟩
  have hk := key N hN d
  have hmod := Nat.mod_add_div (N ^ 2) (N + d)
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc]
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  have : (∑ k ∈ Finset.Ico N (N + d + 1), N ^ 2 / k) + N ^ 2 % (N + d) =
      (∑ k ∈ Finset.Ico (N ^ 2 / (N + d) + 1) (N + 1), N ^ 2 / k) + N := by omega
  have h2 := congrArg (fun t : ℕ => (t : ℝ)) this
  simp only [Nat.cast_add] at h2
  linarith
