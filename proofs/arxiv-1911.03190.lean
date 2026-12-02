import OMAStatements.S_arxiv_1911_03190

open Finset Real
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03190.main := by
  intro N hN
  let I := Icc 1 (N - 1)
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm (k : ℕ) (hk : k ∈ I) : N - k ∈ I := by
    change k ∈ Icc 1 (N - 1) at hk
    change N - k ∈ Icc 1 (N - 1)
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hlt (k : ℕ) (hk : k ∈ I) : k < N := by
    have h := mem_Icc.mp hk
    omega
  have hangle (k : ℕ) (hk : k ≤ N) :
      ((N - k : ℕ) : ℝ) * π / N = π - k * π / N := by
    rw [Nat.cast_sub hk]
    field_simp
  constructor
  · apply sum_bij (fun p _ => p.1)
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq he
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      exact Prod.ext he (by omega)
    · intro k hk
      refine ⟨(k, N - k), ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hk, hm k hk⟩, by have := hlt k hk; omega⟩
    · intro p hp
      have hp' : p.1 + p.2 = N := (mem_filter.mp hp).2
      have hp'' : p.1 ≤ N := by omega
      have hs : p.2 = N - p.1 := by omega
      rw [hs, hangle p.1 hp'', Nat.cast_sub hp'']
  · let F : ℕ → ℝ := fun k => sin (k * π / N) ^ 2
    have hF (k : ℕ) (hk : k ∈ I) : F (N - k) = F k := by
      dsimp [F]
      rw [hangle k (hlt k hk).le, sin_pi_sub]
    have hswap : (∑ k ∈ I, 1 / ((N : ℝ) - k) * F k) = ∑ k ∈ I, 1 / (k : ℝ) * F k := by
      apply sum_bij (fun k _ => N - k)
      · exact hm
      · intro k hk l hl he
        have hk' := hlt k hk
        have hl' := hlt l hl
        omega
      · intro k hk
        exact ⟨N - k, hm k hk, by have := hlt k hk; omega⟩
      · intro k hk
        rw [hF k hk, Nat.cast_sub (hlt k hk).le]
    have hextra : Icc 1 N = insert N I := by
      ext k
      simp only [I, mem_Icc, mem_insert]
      omega
    have hnot : N ∉ I := by intro hk; exact (lt_irrefl _ (hlt N hk))
    rw [hextra, sum_insert hnot]
    have hz : 1 / (N : ℝ) * sin ((N : ℝ) * π / N) ^ 2 = 0 := by
      rw [show (N : ℝ) * π / N = π by field_simp, sin_pi]
      simp
    rw [hz, zero_add]
    change (∑ k ∈ I, 1 / ((k : ℝ) * ((N : ℝ) - k)) * sin (k * π / N) * sin (π - k * π / N)) =
      2 / (N : ℝ) * ∑ k ∈ I, 1 / (k : ℝ) * F k
    calc
      _ = ∑ k ∈ I, (1 / (N : ℝ)) * (1 / (k : ℝ) * F k + 1 / ((N : ℝ) - k) * F k) := by
        apply sum_congr rfl
        intro k hk
        rw [sin_pi_sub]
        dsimp only [F]
        have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega)
        have hk₁ : (k : ℝ) < N := by exact_mod_cast hlt k hk
        have hd : 0 < (N : ℝ) - k := sub_pos.mpr hk₁
        field_simp [hn.ne', hk₀.ne', hd.ne']
        ring
      _ = _ := by
        rw [← mul_sum, sum_add_distrib, hswap]
        ring
