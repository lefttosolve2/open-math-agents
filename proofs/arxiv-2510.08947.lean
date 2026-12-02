import OMAStatements.S_arxiv_2510_08947
import Mathlib

/-!
Proof of arxiv-2510.08947. The increments `τ(j+1) - τ j` satisfy `δ(j+1) = q δ(j)` and
`δ(0) = d - α - q (d - 2) > 0`, so `τ` is strictly increasing. If `q ≥ 1` the increments are at
least `δ(0)`, so `τ` is unbounded; if `q < 1` then `τ j = L - (L - τ 0) q^j` with
`L = (2 - α)/(1 - q) > t`. In both cases some `τ j ≥ t`, and the least such `j` is the `j₀`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08947.main := by
  intro d α q τ hd hα hq hqd h0 hrec
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hδ0 : 0 < τ 1 - τ 0 := by
    rw [hrec 0, h0]
    have := (lt_div_iff₀ hd2).1 hqd
    nlinarith
  have hδ : ∀ j, τ (j + 1) - τ j = q ^ j * (τ 1 - τ 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hrec j
      rw [hrec (j + 1), pow_succ]
      linear_combination q * ih - this
  have hmono : StrictMono τ := by
    apply strictMono_nat_of_lt_succ
    intro j
    have := hδ j
    have : 0 < q ^ j * (τ 1 - τ 0) := mul_pos (pow_pos hq j) hδ0
    linarith
  refine ⟨hmono, ?_⟩
  intro t ht htL
  have hex : ∃ j, t ≤ τ j := by
    rcases le_or_gt 1 q with hq1 | hq1
    · have hlin : ∀ j : ℕ, τ 0 + j * (τ 1 - τ 0) ≤ τ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := hδ j
          have h2 : 1 ≤ q ^ j := one_le_pow₀ hq1
          push_cast
          nlinarith
      obtain ⟨j, hj⟩ := exists_nat_gt ((t - τ 0) / (τ 1 - τ 0))
      refine ⟨j, le_trans ?_ (hlin j)⟩
      rw [div_lt_iff₀ hδ0] at hj
      linarith
    · have hL := htL hq1
      have h1q : 0 < 1 - q := by linarith
      set L := (2 - α) / (1 - q) with hLdef
      have hLeq : L * (1 - q) = 2 - α := by rw [hLdef]; field_simp
      have hclosed : ∀ j : ℕ, τ j = L - (L - τ 0) * q ^ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [hrec j, ih, pow_succ]
          linear_combination -hLeq
      have hpos : 0 < L - τ 0 := by linarith
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < L - t) hpos) hq1
      refine ⟨j, ?_⟩
      rw [hclosed j]
      rw [lt_div_iff₀ hpos] at hj
      nlinarith
  classical
  let j₀ := Nat.find hex
  have hj₀ : t ≤ τ j₀ := Nat.find_spec hex
  have hj₀pos : 1 ≤ j₀ := by
    by_contra h
    have : j₀ = 0 := by omega
    rw [this] at hj₀
    linarith
  refine ⟨j₀, hj₀pos, hj₀, ?_⟩
  have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
  exact lt_of_not_ge this
