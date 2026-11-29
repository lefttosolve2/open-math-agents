import OMAReductions.R_Erdos829_erdos_829_R1
-- Bridge: a polylogarithmic bound on the number of a <= n with a^3 + b^3 = n for some b
-- gives the same bound on the number of ordered representations of n as a sum of two cubes,
-- because a representation (x, y) is determined by the cube root a of x.

open AdditiveCombinatorics Asymptotics Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos829_erdos_829_R1.H1 := by
  rintro ⟨C, K, N, h⟩
  refine ⟨C, ?_⟩
  have key : ∀ n : ℕ, sumRep Erdos829.cubes n ≤
      ((Finset.range (n + 1)).filter fun a => ∃ b : ℕ, a ^ 3 + b ^ 3 = n).card := by
    intro n
    rw [sumRep_def]
    refine le_trans (Finset.card_le_card ?_)
      (Finset.card_image_le (f := fun a : ℕ => (a ^ 3, n - a ^ 3)))
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hsum, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hp
    have ha' : a ^ 3 = x := ha
    have hb' : b ^ 3 = y := hb
    subst ha' hb'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    have hle : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
    have hsum' : a ^ 3 + b ^ 3 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hsum
    refine ⟨a, ⟨by omega, b, hsum'⟩, ?_⟩
    apply Prod.ext
    · rfl
    · show n - a ^ 3 = b ^ 3
      omega
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine IsBigO.of_bound (K / (Real.log 2) ^ C) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hlog C)]
  have h2 : (sumRep Erdos829.cubes n : ℝ) ≤ K * (Nat.log 2 n : ℝ) ^ C := by
    exact_mod_cast (key n).trans (h n hn)
  have h3 : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have := Real.natLog_le_logb n 2
    simpa [Real.logb] using this
  calc (sumRep Erdos829.cubes n : ℝ) ≤ K * (Nat.log 2 n : ℝ) ^ C := h2
    _ ≤ K * (Real.log n / Real.log 2) ^ C := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 C
    _ = K / (Real.log 2) ^ C * (Real.log n) ^ C := by
        rw [div_pow]
        field_simp
