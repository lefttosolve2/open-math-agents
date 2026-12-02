import OMAReductions.R_Erdos208_erdos_208_parts_i_R1

open Filter Real Erdos208.erdos208 in
theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1.H1 := by
  have hs : StrictMono s :=
    Nat.nth_strictMono <| Nat.infinite_setOfPred_prime.mono fun _ h => h.prime.squarefree
  intro h ε hε
  set k := ⌈ε⁻¹⌉₊ + 1
  obtain ⟨N, hN⟩ := h k (by omega)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hsn : n ≤ s n := hs.id_le n
  obtain ⟨y, hxy, hy, hp⟩ := hN (s n) (by omega)
  have hny : s (n + 1) ≤ y :=
    Nat.nth_count hy ▸ hs.monotone (hs.lt_iff_lt.mp (by simpa [s, Nat.nth_count hy] using hxy))
  set d : ℝ := s (n + 1) - s n
  have h0 : 0 ≤ d := sub_nonneg.mpr (by exact_mod_cast hs.monotone n.le_succ)
  have hgk : d ^ k ≤ s n :=
    (pow_le_pow_left₀ h0 (b := ((y - s n : ℕ) : ℝ)) (by dsimp [d]; rw [Nat.cast_sub hxy.le]; gcongr) k).trans
      (by exact_mod_cast hp)
  rw [one_mul, norm_of_nonneg h0, norm_of_nonneg (by positivity)]
  calc
    d = (d ^ k) ^ (k : ℝ)⁻¹ := (pow_rpow_inv_natCast h0 (by positivity)).symm
    _ ≤ (s n : ℝ) ^ (k : ℝ)⁻¹ := rpow_le_rpow (by positivity) hgk (by positivity)
    _ ≤ (s n : ℝ) ^ ε :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ s n))
        (inv_le_of_inv_le₀ hε (by push_cast [k]; linarith [Nat.le_ceil ε⁻¹]))
