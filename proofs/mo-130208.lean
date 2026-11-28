import OMAStatements.S_mo_130208

open OMA.S_mo_130208

private lemma hammingDist_prefix_zero_one {N : ℕ} (hN : 0 < N) :
    hammingDist (prefixWord N ⟨0, Nat.zero_lt_succ N⟩)
      (prefixWord N ⟨1, Nat.succ_lt_succ hN⟩) = 1 := by
  rw [hammingDist]
  have hfilt :
      (Finset.univ.filter fun k : Fin N =>
        prefixWord N ⟨0, Nat.zero_lt_succ N⟩ k ≠
          prefixWord N ⟨1, Nat.succ_lt_succ hN⟩ k) =
      ({⟨0, hN⟩} : Finset (Fin N)) := by
    ext k
    simp [prefixWord, Fin.ext_iff]
  rw [hfilt, Finset.card_singleton]

private lemma hammingDist_prefix_zero_last (N : ℕ) :
    hammingDist (prefixWord N ⟨0, Nat.zero_lt_succ N⟩)
      (prefixWord N ⟨N, Nat.lt_succ_self N⟩) = N := by
  rw [hammingDist]
  have hfilt :
      (Finset.univ.filter fun k : Fin N =>
        prefixWord N ⟨0, Nat.zero_lt_succ N⟩ k ≠
          prefixWord N ⟨N, Nat.lt_succ_self N⟩ k) =
      (Finset.univ : Finset (Fin N)) := by
    ext k
    simp [prefixWord]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

private lemma linear_lower_bound (N n : ℕ) (hN : 0 < N) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ)
    (hpres : PreservesChain N n ε f c) :
    (1 - ε) * (N : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  rcases hpres with ⟨hc, hdist⟩
  have h01 := hdist ⟨0, Nat.zero_lt_succ N⟩ ⟨1, Nat.succ_lt_succ hN⟩
  rw [hammingDist_prefix_zero_one hN, Nat.cast_one, mul_one, mul_one] at h01
  have hd01_pos : 0 < hammingDist (f (prefixWord N ⟨0, Nat.zero_lt_succ N⟩))
      (f (prefixWord N ⟨1, Nat.succ_lt_succ hN⟩)) := by
    by_contra hzero
    have heq : hammingDist (f (prefixWord N ⟨0, Nat.zero_lt_succ N⟩))
        (f (prefixWord N ⟨1, Nat.succ_lt_succ hN⟩)) = 0 := Nat.eq_zero_of_not_pos hzero
    rw [heq, Nat.cast_zero, mul_zero] at h01
    linarith
  have hd01_ge_one : (1 : ℝ) ≤ (hammingDist (f (prefixWord N ⟨0, Nat.zero_lt_succ N⟩))
      (f (prefixWord N ⟨1, Nat.succ_lt_succ hN⟩)) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hd01_pos
  have hc_le : c ≤ 1 + ε := by
    nlinarith [h01.2]
  have h0N := hdist ⟨0, Nat.zero_lt_succ N⟩ ⟨N, Nat.lt_succ_self N⟩
  rw [hammingDist_prefix_zero_last N] at h0N
  have hd0N_le_n : (hammingDist (f (prefixWord N ⟨0, Nat.zero_lt_succ N⟩))
      (f (prefixWord N ⟨N, Nat.lt_succ_self N⟩)) : ℝ) ≤ (n : ℝ) := by
    have hnat : hammingDist (f (prefixWord N ⟨0, Nat.zero_lt_succ N⟩))
        (f (prefixWord N ⟨N, Nat.lt_succ_self N⟩)) ≤ n := by
      simpa [Fintype.card_fin] using
        (hammingDist_le_card_fintype (x := f (prefixWord N ⟨0, Nat.zero_lt_succ N⟩))
          (y := f (prefixWord N ⟨N, Nat.lt_succ_self N⟩)))
    exact_mod_cast hnat
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [h0N.1]

theorem OMA.solution : type_of% @OMA.S_mo_130208.main := by
  refine ⟨?_, ?_⟩
  · intro N n hN ε hε0 hε1 f c hpres
    exact linear_lower_bound N n hN ε hε0 hε1 f c hpres
  · intro C hC
    let k : ℕ := Nat.ceil (6 * C) + 1
    have hk_pos : 0 < k := Nat.succ_pos _
    have h6C_lt_k : 6 * C < (k : ℝ) := by
      have hceil : 6 * C ≤ (Nat.ceil (6 * C) : ℝ) := Nat.le_ceil (6 * C)
      have hk_cast : (k : ℝ) = (Nat.ceil (6 * C) : ℝ) + 1 := by
        simp [k]
      linarith
    refine ⟨k * k, Nat.mul_pos hk_pos hk_pos, ?_⟩
    intro n hn ⟨f, c, hpres⟩
    have hlin := linear_lower_bound (k * k) n (Nat.mul_pos hk_pos hk_pos)
      (1 / 2) (by norm_num) (by norm_num) f c hpres
    have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hN_cast : ((k * k : ℕ) : ℝ) = (k : ℝ) * (k : ℝ) := by
      push_cast
      rfl
    have hlog_le : Real.log (((k * k : ℕ) : ℝ) + 1) ≤ 2 * (k : ℝ) := by
      have h1 : ((k * k : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
        rw [hN_cast]
        nlinarith
      have h2 : Real.log (((k * k : ℕ) : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) ^ 2) :=
        Real.log_le_log (by positivity) h1
      have h3 : Real.log (((k : ℝ) + 1) ^ 2) = 2 * Real.log ((k : ℝ) + 1) := by
        rw [Real.log_pow]
        norm_num
      have h4 : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)
        linarith
      linarith
    have h3n : ((k * k : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
      linarith
    have h3C : 3 * (n : ℝ) ≤ 3 * (C * Real.log (((k * k : ℕ) : ℝ) + 1)) := by
      linarith
    have h6Ck : 3 * (C * Real.log (((k * k : ℕ) : ℝ) + 1)) ≤ 6 * C * (k : ℝ) := by
      nlinarith
    have hstrict : 6 * C * (k : ℝ) < (k : ℝ) * (k : ℝ) := by
      nlinarith
    rw [hN_cast] at h3n
    linarith
