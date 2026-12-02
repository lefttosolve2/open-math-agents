import OMAStatements.S_mo_48357

open Finset

namespace OMA.X_mo_48357

private lemma count (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    let q := N ^ 2 / M
    (∑ k ∈ Icc N M, ((N ^ 2 / k : ℕ) : ℝ)) =
      (∑ j ∈ Icc (q + 1) N, ((N ^ 2 / j : ℕ) : ℝ)) +
        (q : ℝ) * M + N - (N : ℝ)^2 := by
  classical
  let A := N ^ 2
  let q := A / M
  change (∑ k ∈ Icc N M, ((A / k : ℕ) : ℝ)) =
    (∑ j ∈ Icc (q + 1) N, ((A / j : ℕ) : ℝ)) + (q : ℝ) * M + N - (N : ℝ)^2
  have hdivN : A / N = N := by
    dsimp [A]
    rw [pow_two, Nat.mul_div_cancel _ hN]
  have hqN : q ≤ N := by
    change A / M ≤ N
    rw [← hdivN]
    exact Nat.div_le_div_left hNM hN
  have hsum :
      (∑ k ∈ Icc N M, ((A / k : ℕ) : ℝ)) =
        ∑ j ∈ Icc 1 N, (((min M (A / j) : ℕ) : ℝ) + 1 - N) := by
    calc
      _ = ∑ k ∈ Icc N M, ∑ j ∈ Icc 1 N, (if j * k ≤ A then (1 : ℝ) else 0) := by
        apply sum_congr rfl
        intro k hk
        have hNk := (mem_Icc.mp hk).1
        have hk0 := hN.trans_le hNk
        have hkN : A / k ≤ N := hdivN ▸ Nat.div_le_div_left hNk hN
        have hfilter : (Icc 1 N).filter (fun j => j * k ≤ A) = Icc 1 (A / k) := by
          ext j
          simp only [mem_filter, mem_Icc, ← Nat.le_div_iff_mul_le hk0]
          omega
        rw [← sum_filter, hfilter, sum_const, Nat.card_Icc]
        simp
      _ = ∑ j ∈ Icc 1 N, ∑ k ∈ Icc N M, (if j * k ≤ A then (1 : ℝ) else 0) :=
        sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        have hj0 : 0 < j := (mem_Icc.mp hj).1
        have hjN := (mem_Icc.mp hj).2
        have hmin : N ≤ min M (A / j) := le_min hNM
          (hdivN ▸ Nat.div_le_div_left hjN hj0)
        have hfilter : (Icc N M).filter (fun k => j * k ≤ A) = Icc N (min M (A / j)) := by
          ext k
          simp only [mem_filter, mem_Icc, le_min_iff]
          rw [Nat.mul_comm j k, ← Nat.le_div_iff_mul_le hj0]
          tauto
        rw [← sum_filter, hfilter, sum_const, Nat.card_Icc,
          nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : N ≤ min M (A / j) + 1), Nat.cast_add, Nat.cast_one]
  have hsplit : Icc 1 N = Icc 1 q ∪ Icc (q + 1) N := by
    ext j
    simp only [mem_union, mem_Icc]
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases hj : j ≤ q
      · exact Or.inl ⟨h₁, hj⟩
      · exact Or.inr ⟨Nat.succ_le_of_lt (lt_of_not_ge hj), h₂⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨h₁, h₂.trans hqN⟩
      · exact ⟨(Nat.succ_le_succ (Nat.zero_le q)).trans h₁, h₂⟩
  have hd : Disjoint (Icc 1 q) (Icc (q + 1) N) := by
    refine disjoint_left.mpr fun j h₁ h₂ => ?_
    rw [mem_Icc] at h₁ h₂
    omega
  have hlow : (∑ j ∈ Icc 1 q, ((min M (A / j) : ℕ) : ℝ)) = (q : ℝ) * M := by
    calc
      _ = ∑ _ ∈ Icc 1 q, (M : ℝ) := by
        apply sum_congr rfl
        intro j hj
        have hj0 : 0 < j := (mem_Icc.mp hj).1
        have hl := (Nat.le_div_iff_mul_le (hN.trans_le hNM)).mp (mem_Icc.mp hj).2
        rw [min_eq_left ((Nat.le_div_iff_mul_le hj0).mpr (by simpa [Nat.mul_comm] using hl))]
      _ = _ := by simp [sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hhigh : (∑ j ∈ Icc (q + 1) N, ((min M (A / j) : ℕ) : ℝ)) =
      ∑ j ∈ Icc (q + 1) N, ((A / j : ℕ) : ℝ) := by
    apply sum_congr rfl
    intro j hj
    have hh : q < j := (mem_Icc.mp hj).1
    have hj0 : 0 < j := (Nat.zero_le q).trans_lt hh
    have hh' := (Nat.div_lt_iff_lt_mul (hN.trans_le hNM)).mp hh
    rw [min_eq_right ((Nat.div_lt_iff_lt_mul hj0).mpr (by simpa [Nat.mul_comm] using hh')).le]
  rw [hsum, sum_sub_distrib, sum_add_distrib, hsplit, sum_union hd, hlow, hhigh]
  rw [← hsplit]
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  ring

end OMA.X_mo_48357

open OMA.X_mo_48357

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_48357.main := by
  intro N hN x hx M hM
  have hx0 : 0 < x := by linarith
  have hNM : N ≤ M := by
    exact_mod_cast (show (N : ℝ) ≤ M by nlinarith [hM, mul_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg N : 0 ≤ (N : ℝ))])
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (hN.trans_le hNM).ne'
  have hdiv : (N : ℝ) / x = (N : ℝ)^2 / M := by
    apply (div_eq_div_iff hx0.ne' hM0).2
    rw [← hM]
    ring
  have hfloor : ⌊(N : ℝ) / x⌋₊ = N ^ 2 / M := by
    rw [hdiv, ← Nat.cast_pow, Nat.floor_div_eq_div]
  have hfract : Int.fract ((N : ℝ) / x) = (N : ℝ) / x - (N ^ 2 / M : ℕ) := by
    rw [Int.fract, ← natCast_floor_eq_intCast_floor (by positivity), hfloor]
  rw [hfloor, hfract, hM, hdiv, count N M hN hNM]
  field_simp
  ring
