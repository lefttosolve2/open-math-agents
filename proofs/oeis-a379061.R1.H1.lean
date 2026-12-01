import OMAReductions.R_oeis_a379061_R1

/-!
# Proof of `oeis-a379061.R1.H1`

Bridge from integer `1 / (m + 1)`-scale eventually/frequently bounds to real `ε`-form `limsup`/`liminf` bounds.
-/

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    let m : ℕ := ⌈1 / ε⌉₊
    have hmε : 1 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε))
    have hm1ε : 1 ≤ ((m : ℝ) + 1) * ε := by linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1 m)
    refine Filter.eventually_atTop.mpr ⟨max 1 N, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_le : (n : ℝ) ≤ ((m : ℝ) + 1) * ε * (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hm1ε hn_pos.le
    have hR : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 2) * (n : ℝ) := by
      exact_mod_cast hN n ((le_max_right 1 N).trans hn)
    rw [div_le_iff₀ hn_pos]
    refine le_of_mul_le_mul_left ?_ hm1_pos
    calc
      ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ)
        ≤ ((m : ℝ) + 2) * (n : ℝ) := hR
      _ = ((m : ℝ) + 1) * (n : ℝ) + (n : ℝ) := by ring
      _ ≤ ((m : ℝ) + 1) * (n : ℝ) + ((m : ℝ) + 1) * ε * (n : ℝ) := by linarith [hn_le]
      _ = ((m : ℝ) + 1) * ((1 + ε) * (n : ℝ)) := by ring
  · intro ε hε
    let m : ℕ := ⌈1 / ε⌉₊
    have hmε : 1 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε))
    have hm1ε : 1 ≤ ((m : ℝ) + 1) * ε := by linarith
    refine Filter.frequently_atTop.mpr fun N => ?_
    obtain ⟨n, hn, hZ⟩ := Filter.frequently_atTop.mp (h2 m) (max 1 N)
    refine ⟨n, (le_max_right 1 N).trans hn, ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_le : (n : ℝ) ≤ ((m : ℝ) + 1) * ε * (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hm1ε hn_pos.le
    have hR : (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hZ
    rw [le_div_iff₀ hn_pos]
    refine le_of_mul_le_mul_left ?_ hm1_pos
    calc
      ((m : ℝ) + 1) * ((1 - ε) * (n : ℝ))
        = (m : ℝ) * (n : ℝ) + (n : ℝ) - ((m : ℝ) + 1) * ε * (n : ℝ) := by ring
      _ ≤ (m : ℝ) * (n : ℝ) := by linarith [hn_le]
      _ ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := hR
  · intro ε hε
    let m : ℕ := ⌈1 / ε⌉₊
    have hmε : 1 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε))
    have hm1ε : 1 ≤ ((m : ℝ) + 1) * ε := by linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h3 m)
    refine Filter.eventually_atTop.mpr ⟨max 1 N, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_le : (n : ℝ) ≤ ((m : ℝ) + 1) * ε * (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hm1ε hn_pos.le
    have hR : -(((m : ℝ) + 2) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hN n ((le_max_right 1 N).trans hn)
    rw [le_div_iff₀ hn_pos]
    refine le_of_mul_le_mul_left ?_ hm1_pos
    calc
      ((m : ℝ) + 1) * ((-1 - ε) * (n : ℝ))
        = -(((m : ℝ) + 2) * (n : ℝ)) + (n : ℝ) - ((m : ℝ) + 1) * ε * (n : ℝ) := by ring
      _ ≤ -(((m : ℝ) + 2) * (n : ℝ)) := by linarith [hn_le]
      _ ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := hR
  · intro ε hε
    let m : ℕ := ⌈1 / ε⌉₊
    have hmε : 1 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε))
    have hm1ε : 1 ≤ ((m : ℝ) + 1) * ε := by linarith
    refine Filter.frequently_atTop.mpr fun N => ?_
    obtain ⟨n, hn, hZ⟩ := Filter.frequently_atTop.mp (h4 m) (max 1 N)
    refine ⟨n, (le_max_right 1 N).trans hn, ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_le : (n : ℝ) ≤ ((m : ℝ) + 1) * ε * (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hm1ε hn_pos.le
    have hR : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m : ℝ) * (n : ℝ)) := by
      exact_mod_cast hZ
    rw [div_le_iff₀ hn_pos]
    refine le_of_mul_le_mul_left ?_ hm1_pos
    calc
      ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ)
        ≤ -((m : ℝ) * (n : ℝ)) := hR
      _ ≤ -((m : ℝ) * (n : ℝ)) - (n : ℝ) + ((m : ℝ) + 1) * ε * (n : ℝ) := by linarith [hn_le]
      _ = ((m : ℝ) + 1) * ((-1 + ε) * (n : ℝ)) := by ring
