import OMAReductions.R_Erdos873_erdos_873_R1

/-! From the dyadic bound to every `X`: enlarge `k` to at least `2 ^ m₀` (small `X` then give an
empty count, as the lcm of `k` consecutive terms is at least `k`), and for `2 ^ (m-1) < X ≤ 2 ^ m`
compare with the dyadic count at scale `2 ^ m < 2X`, using `2/d ≤ ε`. -/

namespace OMA.E873H1

open Filter
open scoped ENNReal

lemma ereal_bound (F : ℕ∞) (c : ℕ) (r : ℝ) (h1 : F ≤ c) (h2 : (c : ℝ) < r) :
    ((F : ℝ≥0∞) : EReal) < r.toEReal := by
  have h3 : (F : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by
    have := ENat.toENNReal_le.mpr h1
    simpa using this
  calc ((F : ℝ≥0∞) : EReal) ≤ ((c : ℝ≥0∞) : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h3
    _ = ((c : ℝ) : EReal) := by norm_cast
    _ < r.toEReal := EReal.coe_lt_coe_iff.mpr h2

lemma lcm_pos (a : ℕ → ℕ) (ha : ∀ n, 0 < a n) (i k : ℕ) :
    0 < (Finset.range k).lcm (fun j => a (i + j)) := by
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨j, _, hj⟩
  exact (ha (i + j)).ne' hj

lemma le_lcm (a : ℕ → ℕ) (ha : ∀ n, 0 < a n) (i k j : ℕ) (hj : j < k) :
    a (i + j) ≤ (Finset.range k).lcm (fun j => a (i + j)) :=
  Nat.le_of_dvd (lcm_pos a ha i k) (Finset.dvd_lcm (Finset.mem_range.mpr hj))

lemma lcm_mono (a : ℕ → ℕ) (ha : ∀ n, 0 < a n) (i k k' : ℕ) (h : k ≤ k') :
    (Finset.range k).lcm (fun j => a (i + j)) ≤ (Finset.range k').lcm (fun j => a (i + j)) :=
  Nat.le_of_dvd (lcm_pos a ha i k') (Finset.lcm_mono (Finset.range_subset_range.mpr h))

theorem solution : OMA.R_Erdos873_erdos_873_R1.H1 := by
  intro hyp a ε hε ha0 hmono
  have ha : ∀ n, 0 < a n := fun n => lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le n))
  have hge : ∀ n, n + 1 ≤ a n := by
    intro n
    induction n with
    | zero => exact ha0
    | succ n ih => exact lt_of_le_of_lt ih (hmono (Nat.lt_succ_self n))
  set d : ℕ := ⌈2 / ε⌉₊ + 1 with hd
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdε : 2 / (d : ℝ) ≤ ε := by
    have : 2 / ε < d := by
      calc 2 / ε ≤ ⌈2 / ε⌉₊ := Nat.le_ceil _
        _ < d := by rw [hd]; push_cast; linarith
    rw [div_le_iff₀ hdpos]
    rw [div_lt_iff₀ hε] at this
    linarith
  obtain ⟨k0, hk0⟩ := hyp a d ha0 hmono hd1
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp hk0
  set M := max m0 1
  refine ⟨max k0 (2 ^ M), fun X hX => ?_⟩
  set k := max k0 (2 ^ M)
  have hk2 : 2 ^ M ≤ k := le_max_right _ _
  have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow hk2
  -- every index counted satisfies `i + k ≤ lcm`
  have hlow : ∀ i, i + k ≤ (Finset.range k).lcm (fun j => a (i + j)) := by
    intro i
    have := le_lcm a ha i k (k - 1) (by omega)
    have := hge (i + (k - 1))
    omega
  have hXpos : 0 < X ^ ε := Real.rpow_pos_of_pos hX ε
  by_cases hsmall : X ≤ 2 ^ M
  · apply ereal_bound _ 0 _ _ (by simpa using hXpos)
    simp only [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero]
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have h1 := hlow i
    have h2 : ((2 ^ M : ℕ) : ℝ) ≤ ((Finset.range k).lcm (fun j => a (i + j)) : ℕ) := by
      exact_mod_cast le_trans hk2 (le_trans (Nat.le_add_left k i) h1)
    push_cast at h2
    linarith
  · push Not at hsmall
    have hex : ∃ m : ℕ, X ≤ 2 ^ m := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
      exact ⟨m, hm.le⟩
    classical
    set m := Nat.find hex with hmdef
    have hXm : X ≤ 2 ^ m := Nat.find_spec hex
    have hmM : M < m := by
      by_contra hcon
      push Not at hcon
      have : (2 : ℝ) ^ m ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hcon
      linarith
    have hm2X : (2 : ℝ) ^ m < 2 * X := by
      have hlt : ¬ X ≤ 2 ^ (m - 1) := Nat.find_min hex (by omega)
      push Not at hlt
      have : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      linarith
    have hcnt := hm0 m (by omega)
    set S := (Finset.range (2 ^ m)).filter
      (fun i => (Finset.range k0).lcm (fun j => a (i + j)) < 2 ^ m)
    apply ereal_bound _ S.card
    · calc Erdos873.F a X k ≤ (S : Set ℕ).encard := by
            apply Set.encard_le_encard
            intro i hi
            simp only [Set.mem_ofPred_eq] at hi
            have hl : _ := lt_of_lt_of_le hi hXm
            have hl' : (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m := by exact_mod_cast hl
            simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
            exact ⟨by have := hlow i; omega,
              lt_of_le_of_lt (lcm_mono a ha i k0 k (le_max_left _ _)) hl'⟩
        _ = S.card := Set.encard_coe_eq_coe_finsetCard S
    · have hX2 : 2 ≤ X := by
        have : (2 : ℝ) ≤ 2 ^ M := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
        linarith
      have hd0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
      calc (S.card : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := hcnt
        _ ≤ (2 * X) ^ ((1 : ℝ) / (d : ℝ)) := by
            apply Real.rpow_le_rpow (by positivity) _ hd0
            push_cast; exact hm2X.le
        _ = 2 ^ ((1 : ℝ) / (d : ℝ)) * X ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.mul_rpow (by norm_num) hX.le
        _ ≤ X ^ ((1 : ℝ) / (d : ℝ)) * X ^ ((1 : ℝ) / (d : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Real.rpow_le_rpow (by norm_num) hX2 hd0
        _ = X ^ (2 / (d : ℝ)) := by
            rw [← Real.rpow_add hX]; congr 1; ring
        _ ≤ X ^ ε := Real.rpow_le_rpow_of_exponent_le (by linarith) hdε

end OMA.E873H1

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R1.H1 := OMA.E873H1.solution
