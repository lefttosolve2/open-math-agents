import OMAReductions.R_Erdos18_erdos_18b_R1

-- Credit: @Oceanswave
/-! `practicalH` (`Finset.sup`/`sInf`/`subsetSums`) elimination and `rpow` integer-root bridge
(`Erdos18.erdos_18b.R1.H1`). -/

open Filter

theorem OMA.solution : OMA.R_Erdos18_erdos_18b_R1.H1 := by
  intro h2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h2 (k + 1) (by omega)
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hIcc_ne : (Finset.Icc 1 n.factorial).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.factorial_pos n⟩⟩
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 n.factorial) hIcc_ne
    (fun m => sInf {r | ∃ D : Finset ℕ, D ⊆ n.factorial.divisors ∧ D.card = r ∧ m ∈ subsetSums D})
  rw [Finset.mem_Icc] at hm_mem
  obtain ⟨B, hBdvd, hBsum, hBcard⟩ := hN n hnN m hm_mem.1 hm_mem.2
  have hB_div : B ⊆ n.factorial.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨hBdvd d hd, Nat.factorial_ne_zero n⟩
  have hB_sub : m ∈ subsetSums B := ⟨B, Set.Subset.rfl, hBsum.symm⟩
  have hle_B : Erdos18.practicalH n.factorial ≤ B.card := by
    change Finset.sup (Finset.Icc 1 n.factorial) _ ≤ B.card
    rw [hm_eq]
    exact Nat.sInf_le ⟨B, hB_div, rfl, hB_sub⟩
  have hpow_lt : (Erdos18.practicalH n.factorial) ^ (k + 1) < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hle_B (k + 1)) hBcard
  have hpow_lt_r : ((Erdos18.practicalH n.factorial : ℝ) ^ (k + 1)) < (n : ℝ) := by
    exact_mod_cast hpow_lt
  by_contra hge
  push Not at hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : (n : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by simpa [Nat.cast_add, Nat.cast_one] using hk.le)
  have h2' : (n : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ (Erdos18.practicalH n.factorial : ℝ) :=
    h1.trans hge
  have h3 : ((n : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) ≤
      (Erdos18.practicalH n.factorial : ℝ) ^ (k + 1) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) h2' (k + 1)
  have hlhs : ((n : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hk_pos.ne',
      Real.rpow_one]
  rw [hlhs] at h3
  linarith
