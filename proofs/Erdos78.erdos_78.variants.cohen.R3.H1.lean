import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R3

/-!
# Proof of `Erdos78.erdos_78.variants.cohen.R3.H1`: iterated base-3 log bridge

Since `Real.exp 1 < 3`, we have `1 < Real.log 3`, so for every positive `m`,
`3 ^ Nat.log 3 m ≤ m` yields `(Nat.log 3 m : ℝ) ≤ Real.log m`. Applying this twice
for `n ≥ 27` gives `Nat.log 3 (Nat.log 3 n) ≤ Real.log (Real.log n)`, hence
`2 ^ (Nat.log 3 (Nat.log 3 n) ^ C) ≤ ⌈2 ^ (Real.log (Real.log n)) ^ C⌉₊`.
Since `Erdos78.NoHomogeneousSet` is monotone in the threshold size, the real bound follows.
-/

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R3.H1 := by
  rintro ⟨C, hCpos, adj, hpoly, hev⟩
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h
  have hlog3_le : ∀ m : ℕ, 0 < m → (Nat.log 3 m : ℝ) ≤ Real.log (m : ℝ) := by
    intro m hm
    have hpow : (3 : ℝ) ^ Nat.log 3 m ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 3 (by omega)
    have h1 : Real.log ((3 : ℝ) ^ Nat.log 3 m) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    have hnn : (0 : ℝ) ≤ (Nat.log 3 m : ℝ) := Nat.cast_nonneg _
    nlinarith
  have cliqueFree_mono : ∀ {V : Type} (G : SimpleGraph V) {a b : ℕ},
      a ≤ b → G.CliqueFree a → G.CliqueFree b := by
    intro V G a b hab hcf s hs
    obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (hs.2.symm ▸ hab)
    exact hcf t ⟨fun x hx y hy hxy => hs.1 (ht hx) (ht hy) hxy, hcard⟩
  refine ⟨(C : ℝ), by exact_mod_cast hCpos, adj, hpoly, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 27] with n hn hn27
  set m : ℕ := Nat.log 3 n
  have hm3 : 3 ≤ m := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hmpos : 0 < m := by omega
  have hm_le : (m : ℝ) ≤ Real.log (n : ℝ) := hlog3_le n (by omega)
  have hll_le : (Nat.log 3 m : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 : (Nat.log 3 m : ℝ) ≤ Real.log (m : ℝ) := hlog3_le m hmpos
    have h2 : Real.log (m : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hmpos) hm_le
    exact le_trans h1 h2
  have hexp_le : ((Nat.log 3 m ^ C : ℕ) : ℝ) ≤ (Real.log (Real.log (n : ℝ))) ^ (C : ℝ) := by
    rw [Real.rpow_natCast, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hll_le C
  have h2_le : ((2 ^ (Nat.log 3 m ^ C) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (Real.log (Real.log (n : ℝ))) ^ (C : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (Nat.log 3 m ^ C)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hnat_le : 2 ^ (Nat.log 3 m ^ C) ≤ ⌈(2 : ℝ) ^ (Real.log (Real.log (n : ℝ))) ^ (C : ℝ)⌉₊ := by
    have hceil := le_trans h2_le (Nat.le_ceil _)
    exact_mod_cast hceil
  exact ⟨cliqueFree_mono (Erdos78.explicitGraph adj n) hnat_le hn.1,
    cliqueFree_mono (Erdos78.explicitGraph adj n)ᶜ hnat_le hn.2⟩
