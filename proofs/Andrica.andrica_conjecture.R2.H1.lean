import OMAReductions.R_Andrica_andrica_conjecture_R2
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proof of `Andrica.andrica_conjecture.R2.H1`

Verifies Andrica's inequality `√(p_{n+1}) - √(p_n) < 1` for all `n < 50` using
the exact list of the first 51 primes and the integer inequality
`b ≤ a + 1 ∨ (b - a - 1) ^ 2 < 4 * a`.
-/

section

private def primes51 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

private def isPrimeLt256 (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 16).all (fun d => decide (d < 2) || decide (n ≤ d) || decide (n % d ≠ 0))

private lemma isPrimeLt256_iff (n : ℕ) (hn : n < 256) :
    isPrimeLt256 n = true ↔ n.Prime := by
  simp only [isPrimeLt256, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hn1 : n ≠ 1 := by omega
    set d := n.minFac
    have hd_pos : 0 < d := Nat.minFac_pos n
    have hd_ge2 : 2 ≤ d := (Nat.minFac_prime hn1).two_le
    have hd_dvd : d ∣ n := Nat.minFac_dvd n
    have hd_sq : d * d ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hd_lt16 : d < 16 := by nlinarith
    have hd_lt_n : d < n := by
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
      rcases eq_or_lt_of_le hd_le with heq | hlt
      · exact absurd (heq ▸ Nat.minFac_prime hn1) hnp
      · exact hlt
    have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
    rcases hall d hd_lt16 with (h | h) | h
    · omega
    · omega
    · exact h hmod
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases h1 : d < 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : n ≤ d
      · exact Or.inl (Or.inr h2)
      · refine Or.inr (fun hmod => ?_)
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma primes51_strictMono :
    ∀ i j : Fin 51, i < j → primes51[i.val]! < primes51[j.val]! := by decide

private lemma primes51_lt_234 : ∀ i : Fin 51, primes51[i.val]! < 234 := by decide

private lemma primes51_isPrimeBool :
    ∀ i : Fin 51, isPrimeLt256 (primes51[i.val]!) = true := by decide

private lemma primes51_prime (i : Fin 51) : (primes51[i.val]!).Prime :=
  (isPrimeLt256_iff _ (lt_trans (primes51_lt_234 i) (by omega))).mp (primes51_isPrimeBool i)

set_option maxRecDepth 4096 in
private lemma primes51_complete_bool :
    (List.range 234).all (fun m => !isPrimeLt256 m || primes51.contains m) = true := by decide

private lemma primes51_mem_index {m : ℕ} (hm : m ∈ primes51) :
    ∃ i : Fin 51, primes51[i.val]! = m := by
  rw [List.mem_iff_getElem] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  have hlen : primes51.length = 51 := by decide
  refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
  simp [hi]

private lemma primes51_complete (m : ℕ) (hm : m < 234) (hp : m.Prime) :
    ∃ i : Fin 51, primes51[i.val]! = m := by
  have hall := List.all_eq_true.mp primes51_complete_bool m (List.mem_range.mpr hm)
  have hb : isPrimeLt256 m = true := (isPrimeLt256_iff m (by omega)).mpr hp
  simp only [hb, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hall
  exact primes51_mem_index hall

private lemma primes51_andrica :
    ∀ i : Fin 50,
      let a := primes51[i.val]!
      let b := primes51[i.val + 1]!
      b ≤ a + 1 ∨ (b - a - 1) ^ 2 < 4 * a := by decide

private lemma nth_prime_eq_primes51 (i : ℕ) (hi : i < 51) :
    Nat.nth Nat.Prime i = primes51[i]! := by
  set p : ℕ := primes51[i]!
  have hp : p.Prime := primes51_prime ⟨i, hi⟩
  have hcount : Nat.count Nat.Prime p = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range p).filter Nat.Prime =
        (Finset.range i).image (fun j ↦ primes51[j]!) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hmp, hmprime⟩
        have hm234 : m < 234 := hmp.trans (primes51_lt_234 ⟨i, hi⟩)
        obtain ⟨j, hj⟩ := primes51_complete m hm234 hmprime
        refine ⟨j.val, ?_, hj⟩
        by_contra hge
        have hij : i ≤ j.val := Nat.le_of_not_lt hge
        rcases eq_or_lt_of_le hij with heq | hlt
        · have : p = m := by rw [← hj, ← heq]
          omega
        · have hlt' : primes51[i]! < primes51[j.val]! := primes51_strictMono ⟨i, hi⟩ j hlt
          omega
      · rintro ⟨j, hji, rfl⟩
        have hj51 : j < 51 := hji.trans hi
        exact ⟨primes51_strictMono ⟨j, hj51⟩ ⟨i, hi⟩ hji, primes51_prime ⟨j, hj51⟩⟩
    rw [hset, Finset.card_image_of_injOn]
    · simp
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
      rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (primes51_strictMono ⟨j1, hj1.trans hi⟩ ⟨j2, hj2.trans hi⟩ hlt))
      · rfl
      · exact absurd heq (ne_of_gt (primes51_strictMono ⟨j2, hj2.trans hi⟩ ⟨j1, hj1.trans hi⟩ hgt))
  rw [← hcount, Nat.nth_count hp]

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2.H1 := by
  intro n hn
  rw [nth_prime_eq_primes51 (n + 1) (by omega), nth_prime_eq_primes51 n (by omega)]
  set a : ℕ := primes51[n]!
  set b : ℕ := primes51[n + 1]!
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have : 2 ≤ a := (primes51_prime ⟨n, by omega⟩).two_le
    exact_mod_cast (show 0 < a by omega)
  have hsq_a : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha_pos.le
  have hsq_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
  have hlt_sq : (b : ℝ) < (Real.sqrt (a : ℝ) + 1) ^ 2 := by
    have hrhs : (Real.sqrt (a : ℝ) + 1) ^ 2 = (a : ℝ) + 2 * Real.sqrt (a : ℝ) + 1 := by
      nlinarith [hsq_a]
    rw [hrhs]
    rcases primes51_andrica ⟨n, hn⟩ with hsmall | hineq
    · have : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast hsmall
      linarith
    · have hreal : ((b - a - 1 : ℕ) : ℝ) ^ 2 < 4 * (a : ℝ) := by exact_mod_cast hineq
      have hsub : (b : ℝ) - (a : ℝ) - 1 ≤ ((b - a - 1 : ℕ) : ℝ) := by
        by_cases hle : a + 1 ≤ b
        · have : ((b - a - 1 : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) - 1 := by
            have : b - a - 1 + a + 1 = b := by omega
            have hcast : ((b - a - 1 : ℕ) : ℝ) + (a : ℝ) + 1 = (b : ℝ) := by exact_mod_cast this
            linarith
          linarith
        · have : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (show b ≤ a + 1 by omega)
          have : (0 : ℝ) ≤ ((b - a - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
      have h2sqrt : ((b - a - 1 : ℕ) : ℝ) < 2 * Real.sqrt (a : ℝ) := by
        nlinarith [hsq_a, hsq_pos, Nat.cast_nonneg (α := ℝ) (b - a - 1)]
      linarith
  have hsqrt_lt : Real.sqrt (b : ℝ) < Real.sqrt (a : ℝ) + 1 := by
    have h1 := Real.sqrt_lt_sqrt (Nat.cast_nonneg b) hlt_sq
    rwa [Real.sqrt_sq (by linarith)] at h1
  linarith

end
