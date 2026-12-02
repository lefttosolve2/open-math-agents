import OMAStatements.S_mo_22697

namespace OMA.S_mo_22697

open scoped NNReal

private lemma w_main : ∀ (d : ℕ), 0 < d → ∀ (g : ℝ≥0 → ℝ) (K : ℝ),
    (∀ t, 0 < g t) → 0 < K →
    Summable (fun z : Fin d → ℤ => g (latticeNorm z)) →
    (∀ x y : Fin d → ℤ, Summable (fun z => g (latticeNorm (x - z)) * g (latticeNorm (z - y)))) →
    (∀ x y : Fin d → ℤ, (∑' z, g (latticeNorm (x - z)) * g (latticeNorm (z - y))) ≤
      K * g (latticeNorm (x - y))) →
    2 * g 0 < K ∧
    (∀ n : ℕ, g 1 / K ≤ g (n + 1 : ℕ) / g n) ∧
    (∀ n : ℕ, (catalan n : ℝ) * g 1 ^ (n + 1) / (K - 2 * g 0) ^ n ≤ g (n + 1 : ℕ)) := by
  intro d hd g K hg hK _ hsumm hconv
  let i0 : Fin d := ⟨0, hd⟩
  let e : ℤ → (Fin d → ℤ) := fun k => Pi.single i0 k
  have he_inj : Function.Injective e := fun k m h => by
    have := congrFun h i0
    simpa [e] using this
  have he_sub : ∀ k m : ℤ, e k - e m = e (k - m) := fun k m => by
    ext i
    by_cases hi : i = i0
    · subst hi; simp [e]
    · simp [e, Pi.single_eq_of_ne hi]
  have he_norm : ∀ k : ℤ, latticeNorm (e k) = k.natAbs := fun k => by
    unfold latticeNorm
    rw [Finset.sum_eq_single i0]
    · simp [e]
    · intro i _ hi
      simp [e, Pi.single_eq_of_ne hi]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  have hsum_le : ∀ (x y : Fin d → ℤ) (s : Finset (Fin d → ℤ)),
      ∑ z ∈ s, g (latticeNorm (x - z)) * g (latticeNorm (z - y)) ≤
        K * g (latticeNorm (x - y)) := fun x y s =>
    le_trans (Summable.sum_le_tsum s (fun z _ => le_of_lt (mul_pos (hg _) (hg _))) (hsumm x y))
      (hconv x y)
  have hK2 : 2 * g 0 < K := by
    have h1 := hsum_le (e 1) (e 0) {e 0, e 1, e (-1)}
    have h01 : e 0 ≠ e 1 := fun h => by have := he_inj h; omega
    have h0m : e 0 ≠ e (-1) := fun h => by have := he_inj h; omega
    have h1m : e 1 ≠ e (-1) := fun h => by have := he_inj h; omega
    rw [Finset.sum_insert (by simp [h01, h0m]), Finset.sum_insert (by simp [h1m]),
      Finset.sum_singleton] at h1
    simp only [he_sub, he_norm] at h1
    have hg1 : 0 < g 1 := hg 1
    have hg2 : 0 < g 2 := hg 2
    have hval : g ((1 : ℕ) : ℝ≥0) * g ((0 : ℕ) : ℝ≥0) +
        g ((0 : ℕ) : ℝ≥0) * g ((1 : ℕ) : ℝ≥0) +
        g ((2 : ℕ) : ℝ≥0) * g ((1 : ℕ) : ℝ≥0) ≤ K * g ((1 : ℕ) : ℝ≥0) := by
      simpa [add_assoc] using h1
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hval
    nlinarith
  have hratio : ∀ n : ℕ, g 1 / K ≤ g (n + 1 : ℕ) / g n := by
    intro n
    have h1 := hsum_le (e (n + 1 : ℤ)) (e 0) {e (n : ℤ)}
    rw [Finset.sum_singleton] at h1
    simp only [he_sub, he_norm, sub_zero] at h1
    have hsub1 : ((n + 1 : ℤ) - (n : ℤ)).natAbs = 1 := by omega
    have hsub2 : (n : ℤ).natAbs = n := Int.natAbs_natCast n
    have hsub3 : (n + 1 : ℤ).natAbs = n + 1 := by exact_mod_cast Int.natAbs_natCast (n + 1)
    rw [hsub1, hsub2, hsub3] at h1
    have hgn : 0 < g n := hg n
    rw [div_le_div_iff₀ hK hgn]
    simpa [mul_comm] using h1
  refine ⟨hK2, hratio, ?_⟩
  have hK2_pos : 0 < K - 2 * g 0 := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [catalan_zero]
    | succ m =>
      let f : ℕ → (Fin d → ℤ) := fun k => e (k : ℤ)
      have hf_inj : Function.Injective f := fun a b h => by
        have := he_inj h
        exact Int.ofNat.inj this
      have h1 := hsum_le (e (m + 2 : ℤ)) (e 0) ((Finset.range (m + 3)).image f)
      rw [Finset.sum_image (fun a _ b _ h => hf_inj h)] at h1
      have hterm : ∀ k ∈ Finset.range (m + 3),
          g (latticeNorm (e (m + 2 : ℤ) - f k)) * g (latticeNorm (f k - e 0)) =
            g (m + 2 - k : ℕ) * g (k : ℕ) := fun k hk => by
        have hkle : k ≤ m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [f]
        simp only [he_sub, he_norm, sub_zero, Int.natAbs_natCast]
        have habs : ((m + 2 : ℤ) - (k : ℤ)).natAbs = m + 2 - k := by omega
        rw [habs]
      rw [Finset.sum_congr rfl hterm] at h1
      have hrhs : latticeNorm (e (m + 2 : ℤ) - e 0) = m + 2 := by
        rw [he_sub, sub_zero, he_norm]
        exact_mod_cast Int.natAbs_natCast (m + 2)
      rw [hrhs] at h1
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h1
      simp only [Nat.sub_self, Nat.sub_zero, Nat.cast_zero] at h1
      have hsplit : ∑ j ∈ Finset.range (m + 1), g (m + 2 - (j + 1) : ℕ) * g (j + 1 : ℕ) ≤
          (K - 2 * g 0) * g (m + 2 : ℕ) := by
        have : g 0 * g (m + 2 : ℕ) + g (m + 2 : ℕ) * g 0 = 2 * g 0 * g (m + 2 : ℕ) := by ring
        linarith
      have hlower : ∑ j ∈ Finset.range (m + 1),
          ((catalan (m - j) : ℝ) * (catalan j : ℝ)) *
            (g 1 ^ (m + 2) / (K - 2 * g 0) ^ m) ≤
          ∑ j ∈ Finset.range (m + 1), g (m + 2 - (j + 1) : ℕ) * g (j + 1 : ℕ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt : j < m + 1 := Finset.mem_range.mp hj
        have hmjlt : m - j < m + 1 := by omega
        have hih1 := ih (m - j) hmjlt
        have hih2 := ih j hjlt
        have hidx : m + 2 - (j + 1) = (m - j) + 1 := by omega
        rw [hidx]
        have hnn1 : 0 ≤ (catalan (m - j) : ℝ) * g 1 ^ (m - j + 1) / (K - 2 * g 0) ^ (m - j) := by
          have := hg 1; positivity
        have hnn2 : 0 ≤ (catalan j : ℝ) * g 1 ^ (j + 1) / (K - 2 * g 0) ^ j := by
          have := hg 1; positivity
        have hmul := mul_le_mul hih1 hih2 hnn2 (le_of_lt (hg _))
        have hrew : ((catalan (m - j) : ℝ) * g 1 ^ (m - j + 1) / (K - 2 * g 0) ^ (m - j)) *
            ((catalan j : ℝ) * g 1 ^ (j + 1) / (K - 2 * g 0) ^ j) =
            ((catalan (m - j) : ℝ) * (catalan j : ℝ)) *
              (g 1 ^ (m + 2) / (K - 2 * g 0) ^ m) := by
          rw [div_mul_div_comm, ← pow_add (K - 2 * g 0), show m - j + j = m by omega]
          have hpow : g 1 ^ (m - j + 1) * g 1 ^ (j + 1) = g 1 ^ (m + 2) := by
            rw [← pow_add]; congr 1; omega
          calc (catalan (m - j) : ℝ) * g 1 ^ (m - j + 1) * ((catalan j : ℝ) * g 1 ^ (j + 1)) /
                (K - 2 * g 0) ^ m
              = ((catalan (m - j) : ℝ) * (catalan j : ℝ)) *
                  (g 1 ^ (m - j + 1) * g 1 ^ (j + 1)) / (K - 2 * g 0) ^ m := by ring
            _ = ((catalan (m - j) : ℝ) * (catalan j : ℝ)) *
                  (g 1 ^ (m + 2) / (K - 2 * g 0) ^ m) := by rw [hpow, mul_div_assoc]
        rwa [hrew] at hmul
      have hcat : ∑ j ∈ Finset.range (m + 1), (catalan (m - j) : ℝ) * (catalan j : ℝ) =
          (catalan (m + 1) : ℝ) := by
        have hnat : ∑ j ∈ Finset.range (m + 1), catalan j * catalan (m - j) = catalan (m + 1) := by
          rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => catalan a * catalan b) m]
        have hcomm : ∑ j ∈ Finset.range (m + 1), catalan (m - j) * catalan j = catalan (m + 1) := by
          rw [← hnat]
          refine Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
        exact_mod_cast hcomm
      rw [← Finset.sum_mul, hcat] at hlower
      have hcomb : (catalan (m + 1) : ℝ) * (g 1 ^ (m + 2) / (K - 2 * g 0) ^ m) ≤
          (K - 2 * g 0) * g (m + 2 : ℕ) := le_trans hlower hsplit
      have hpow_ne : (K - 2 * g 0) ^ (m + 1) > 0 := pow_pos hK2_pos (m + 1)
      rw [div_le_iff₀ hpow_ne]
      have hstep : (catalan (m + 1) : ℝ) * g 1 ^ (m + 2) ≤
          (K - 2 * g 0) ^ m * ((K - 2 * g 0) * g (m + 2 : ℕ)) := by
        have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (pow_pos hK2_pos m))
        have hsimp : (K - 2 * g 0) ^ m *
            ((catalan (m + 1) : ℝ) * (g 1 ^ (m + 2) / (K - 2 * g 0) ^ m)) =
            (catalan (m + 1) : ℝ) * g 1 ^ (m + 2) := by
          field_simp [ne_of_gt hK2_pos]
        rwa [hsimp] at hmul
      have hrhs_eq : (K - 2 * g 0) ^ m * ((K - 2 * g 0) * g (m + 2 : ℕ)) =
          g (((m + 1 : ℕ) + 1 : ℕ) : ℝ≥0) * (K - 2 * g 0) ^ (m + 1) := by
        rw [pow_succ]; ring
      rw [hrhs_eq] at hstep
      simpa only [Nat.cast_add, Nat.cast_one] using hstep

end OMA.S_mo_22697

theorem OMA.solution : type_of% @OMA.S_mo_22697.main := OMA.S_mo_22697.w_main
