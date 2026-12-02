import OMAReductions.R_Erdos208_erdos_208_parts_ii_R2
import Mathlib

/-!
Step `R2.H1` of reduction `Erdos208.erdos_208.parts.ii.R2` (Erdős Problem 208, part ii): the diagonal
step from a fixed-error family to one `o(1)` error.  Write
`A n = (π²/6) * log (s n) / log (log (s n))` with `s = Nat.nth Squarefree`.  The hypothesis gives,
for every `j`, a threshold `M j` past which the gap is `≤ (1 + 1/(j+1)) * A n`.

Construction: let `S j = max_{i ≤ j} M i` (the running maximum of the thresholds) and
`U j = S j + j + 1`, and let `K n` be the largest `j ≤ n` with `U j ≤ n`.  Then
`c n = 1 / (K n + 1)` is the error at index `j = K n` of the hypothesis:

* for `n ≥ U 0` the index `K n` is admissible, i.e. `U (K n) ≤ n`, hence `M (K n) ≤ n` and the
  hypothesis at `j = K n` gives `s (n+1) - s n ≤ (1 + c n) * A n` — note `c n` *is* the error
  `1/(j+1)` at that index, so nothing is assumed about the sign of `A n`;
* `K n → ∞` (for `n ≥ U j` and `n ≥ j` we get `K n ≥ j`), so `c n = 1/(K n + 1) → 0`, i.e. `c =o 1`.

No monotonicity of `U` is required: only `M j ≤ U j`, which holds by construction.
-/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R2.H1 := by
  classical
  intro h
  choose M hM using h
  set S : ℕ → ℕ := fun j => (Finset.range (j + 1)).sup M with hS
  set U : ℕ → ℕ := fun j => S j + j + 1 with hU
  set K : ℕ → ℕ := fun n => Nat.findGreatest (fun j => U j ≤ n) n with hK
  -- the thresholds sit below the envelope
  have hMU : ∀ j, M j ≤ U j := by
    intro j
    have h1 : M j ≤ S j := Finset.le_sup (f := M) (Finset.self_mem_range_succ j)
    simp only [hU]
    omega
  -- the diagonal index is admissible past `U 0`, and it is large when `n` is
  have hUk : ∀ n, U 0 ≤ n → U (K n) ≤ n :=
    fun n hn => Nat.findGreatest_spec (P := fun j => U j ≤ n) (Nat.zero_le n) hn
  have hk_ge : ∀ j n, U j ≤ n → j ≤ n → j ≤ K n :=
    fun j n hUj hjn => Nat.le_findGreatest hjn hUj
  refine ⟨fun n => 1 / ((K n : ℝ) + 1), ?_, ?_⟩
  · -- `c =o 1`: the error is `1/(K n + 1)` and `K n → ∞`
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨j, hj⟩ : ∃ j : ℕ, 1 / ((j : ℝ) + 1) ≤ ε := by
      obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
      refine ⟨j, ?_⟩
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
      rw [div_lt_iff₀ hε] at hj
      nlinarith
    filter_upwards [eventually_ge_atTop (max (U 0) (max (U j) j))] with n hn
    have hUj : U j ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hjn : j ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hKj : j ≤ K n := hk_ge j n hUj hjn
    have hle : 1 / ((K n : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.succ_le_succ hKj
    rw [Real.norm_of_nonneg (by positivity)]
    have hone : ‖(1 : ℕ → ℝ) n‖ = 1 := by simp
    rw [hone, mul_one]
    linarith
  · -- past `U 0` the hypothesis at `j = K n` is exactly the claim with `c n`
    filter_upwards [eventually_ge_atTop (U 0)] with n hn
    exact hM (K n) n (le_trans (hMU _) (hUk n hn))
