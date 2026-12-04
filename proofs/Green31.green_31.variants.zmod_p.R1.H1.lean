import OMAReductions.R_Green31_green_31_variants_zmod_p_R1
import Mathlib

/-!
Step `Green31.green_31.variants.zmod_p.R1.H1`: the integer core (for every `k` the squared size of the
Sidon set is within `p/k` of `p`, for all large primes) implies the `(1 + o(1)) sqrt p` form.

Argument (a diagonal construction with a two-sided estimate). Re-index the core by the multiplier:

* `Q k` is a cut-off for the multiplier `k+1`, so `Q k <= p` implies `(k+1) | c^2 - p | <= p`, where
  `c = |S p|`;
* `U k = max (Q k) (k+1)` and `K n = Nat.findGreatest (fun k => U k <= n) n`, `M n = max (K n) 2`.
  `M` is unbounded, and for `n >= max (U 0) (U 2)` the index `M n` is admissible (the case `K n < 2`
  is covered by the `U 2` cut-off), so the core gives `(M n + 1) |c^2 - n| <= n`;
* define `o n = c n / sqrt n - 1` at primes and `o n = 0` elsewhere.

The estimate. At a prime `n >= max (U 0) (U 2)` put `s = sqrt n`, so `s^2 = n`. From
`|c^2 - n| <= n/(M n + 1)` and `M n >= 2` we get `c^2 >= n - n/3 >= n/2`, hence `c >= s/2`, and therefore
`c + s >= 3s/2`. Since `c^2 - n = (c-s)(c+s)`,

    |c - s| = |c^2 - n| / (c + s) <= (n/(M n + 1)) / (3s/2) = 2s/(3 (M n + 1)) <= 2s/M n,

so `|o n| = |c - s| / s <= 2/M n`. The composite case has `o n = 0`. Since `M n -> infinity`, the squeeze
`0 <= |o n| <= 2/M n` gives `o -> 0`, i.e. `o =o[atTop] 1`. The identity `c = (1 + o n) sqrt n` at primes is
exact by construction, and it holds at every prime, including the finitely many small ones, because `o` is
defined unconditionally on primes (the estimate is only needed eventually, for the convergence).
-/

namespace OMA.Green31ZmodPDiagonal

open Filter
open scoped Topology

theorem bridge : OMA.R_Green31_green_31_variants_zmod_p_R1.H1 := by
  classical
  intro h
  obtain ⟨S, hSidon, hcore⟩ := h
  -- cut-off attached to the multiplier `k+1`
  set Q : ℕ → ℕ := fun k => Classical.choose (hcore (k + 1) (Nat.succ_pos k)) with hQdef
  have hQ : ∀ (k n : ℕ), n.Prime → Q k ≤ n →
      (((k + 1 : ℕ)) : ℤ) * |((S n).card : ℤ) ^ 2 - (n : ℤ)| ≤ (n : ℤ) :=
    fun k => Classical.choose_spec (hcore (k + 1) (Nat.succ_pos k))
  set U : ℕ → ℕ := fun k => max (Q k) (k + 1) with hUdef
  set K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => U k ≤ n) n with hKdef
  set M : ℕ → ℕ := fun n => max (K n) 2 with hMdef
  set o : ℕ → ℝ := fun n =>
    if n.Prime then ((S n).card : ℝ) / Real.sqrt (n : ℝ) - 1 else 0 with hOdef
  -- `K` and `M` are unbounded
  have hKtop : Tendsto K atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro k
    exact ⟨max (U k) k, fun n hn =>
      Nat.le_findGreatest (le_trans (le_max_right _ _) hn) (le_trans (le_max_left _ _) hn)⟩
  have hMtop : Tendsto M atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hKtop ⊢
    intro k
    obtain ⟨a, ha⟩ := hKtop k
    exact ⟨a, fun n hn => le_trans (ha n hn) (le_max_left (K n) 2)⟩
  -- the admissible index
  have hadm : ∀ n : ℕ, max (U 0) (U 2) ≤ n → U (M n) ≤ n := by
    intro n hn
    have hn0 : U 0 ≤ n := le_trans (le_max_left _ _) hn
    have hKle : U (K n) ≤ n :=
      Nat.findGreatest_spec (P := fun k => U k ≤ n) (Nat.zero_le n) hn0
    by_cases h2 : 2 ≤ K n
    · have hMeq : M n = K n := by simp only [hMdef, Nat.max_eq_left h2]
      rw [hMeq]
      exact hKle
    · have hK2 : K n ≤ 2 := by omega
      have hMeq : M n = 2 := by simp only [hMdef, Nat.max_eq_right hK2]
      rw [hMeq]
      exact le_trans (le_max_right _ _) hn
  -- the two-sided estimate at large primes
  have hle : ∀ n : ℕ, max (U 0) (U 2) ≤ n → |o n| ≤ 2 * ((M n : ℝ))⁻¹ := by
    intro n hn
    by_cases hnprime : n.Prime
    · have hnpos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := hnprime.pos
        exact_mod_cast this
      have hUle : U (M n) ≤ n := hadm n hn
      have hQle : Q (M n) ≤ n := le_trans (le_max_left _ _) hUle
      have hZ := hQ (M n) n hnprime hQle
      have hZR : ((M n : ℝ) + 1) * |((S n).card : ℝ) ^ 2 - (n : ℝ)| ≤ (n : ℝ) := by
        have hcast := Int.cast_le (R := ℝ).2 hZ
        push_cast at hcast
        exact hcast
      set c : ℝ := ((S n).card : ℝ) with hcdef
      set s : ℝ := Real.sqrt (n : ℝ) with hsdef
      have hc0 : (0 : ℝ) ≤ c := by positivity
      have hs0 : (0 : ℝ) < s := Real.sqrt_pos.2 hnpos
      have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
      have hM2 : (2 : ℝ) ≤ (M n : ℝ) := by
        have : 2 ≤ M n := le_max_right _ _
        exact_mod_cast this
      have hB : (0 : ℝ) < (M n : ℝ) + 1 := by linarith
      have hdiff : |c ^ 2 - (n : ℝ)| ≤ (n : ℝ) / ((M n : ℝ) + 1) := by
        refine (le_div_iff₀ hB).2 ?_
        linarith [hZR]
      have hc2 : (n : ℝ) / 2 ≤ c ^ 2 := by
        have h3 : (n : ℝ) / ((M n : ℝ) + 1) ≤ (n : ℝ) / 3 := by
          rw [div_le_iff₀ hB]
          nlinarith
        have hnc : (n : ℝ) - c ^ 2 ≤ |c ^ 2 - (n : ℝ)| := by
          have := neg_le_abs (c ^ 2 - (n : ℝ))
          linarith
        nlinarith [hdiff, h3, hnc]
      have hcge : s / 2 ≤ c := by
        have h1 : (s / 2) ^ 2 ≤ c ^ 2 := by
          have h2 : (s / 2) ^ 2 = (n : ℝ) / 4 := by
            rw [div_pow, hs2]
            norm_num
          rw [h2]
          nlinarith [hc2]
        exact (sq_le_sq₀ (by positivity) hc0).1 h1
      have hfac : |c - s| * (c + s) = |c ^ 2 - (n : ℝ)| := by
        have h1 : c ^ 2 - (n : ℝ) = (c - s) * (c + s) := by
          rw [← hs2]
          ring
        rw [h1, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ c + s)]
      have hcs : (3 / 2) * s ≤ c + s := by linarith
      have hstep : |c - s| * ((3 / 2) * s) ≤ (n : ℝ) / ((M n : ℝ) + 1) := by
        have h1 : |c - s| * ((3 / 2) * s) ≤ |c - s| * (c + s) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
        rw [hfac] at h1
        exact le_trans h1 hdiff
      have hMpos : (0 : ℝ) < (M n : ℝ) := by linarith
      have hbound : |c - s| * (M n : ℝ) ≤ 2 * s := by
        have h1 : |c - s| * ((3 / 2) * s) * ((M n : ℝ) + 1) ≤ (n : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right hstep (le_of_lt hB)
          have h3 : (n : ℝ) / ((M n : ℝ) + 1) * ((M n : ℝ) + 1) = (n : ℝ) := by
            field_simp
          linarith [h2, h3]
        have h4 : |c - s| * (M n : ℝ) * s ≤ (n : ℝ) := by
          have h5 : |c - s| * (M n : ℝ) * s ≤ |c - s| * ((3 / 2) * s) * ((M n : ℝ) + 1) := by
            have h6 : (0 : ℝ) ≤ |c - s| * s := by positivity
            nlinarith [h6, hM2, hB, abs_nonneg (c - s)]
          linarith [h5, h1]
        nlinarith [h4, hs0]
      have hgoal : |c / s - 1| ≤ 2 / (M n : ℝ) := by
        have hdiv : c / s - 1 = (c - s) / s := by
          field_simp
        rw [hdiv, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
        have h2 : (2 : ℝ) / (M n : ℝ) * s = 2 * s / (M n : ℝ) := by ring
        rw [h2, le_div_iff₀ hMpos]
        linarith [hbound]
      simpa only [hOdef, if_pos hnprime, hcdef, hsdef, div_eq_mul_inv] using hgoal
    · simp only [hOdef, if_neg hnprime, abs_zero]
      have : (0 : ℝ) ≤ 2 * ((M n : ℝ))⁻¹ := by positivity
      exact this
  -- `o` tends to zero
  have hsmall : Tendsto (fun n : ℕ => |o n|) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((M n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hMtop)
    have hg : Tendsto (fun n : ℕ => 2 * ((M n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
    · filter_upwards with n using abs_nonneg (o n)
    · filter_upwards [Filter.eventually_ge_atTop (max (U 0) (U 2))] with n hn
      exact hle n hn
  refine ⟨S, o, ?_, hSidon, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff]
    rw [Metric.tendsto_atTop]
    intro e he
    have hev : ∀ᶠ n : ℕ in atTop, |o n| < e :=
      hsmall.eventually (Iio_mem_nhds he)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  · intro n hnprime
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := hnprime.pos
      exact_mod_cast this
    have hsne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnpos)
    simp only [hOdef, if_pos hnprime]
    have hone : (1 + (((S n).card : ℝ) / Real.sqrt (n : ℝ) - 1))
        = ((S n).card : ℝ) / Real.sqrt (n : ℝ) := by ring
    rw [hone, div_mul_cancel₀ _ hsne]

end OMA.Green31ZmodPDiagonal

theorem OMA.solution : OMA.R_Green31_green_31_variants_zmod_p_R1.H1 :=
  OMA.Green31ZmodPDiagonal.bridge
