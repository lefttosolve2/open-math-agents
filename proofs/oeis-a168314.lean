import OMAStatements.S_oeis_a168314
import Mathlib

-- Problem: OEIS A168314, the ratio a(n)/a(n-1) tends to 1 + sqrt 2.
-- Upstream: formal-conjectures statements/oeis-a168314.lean:0 (declaration OMA.S_oeis_a168314.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write `S(n) = ∑_{n/2 ≤ i < n} L i`, so `L (n+1) = L n + 2 S(n)`. Comparing `S(n+1)` with `S(n)`
gives the perturbed Pell recurrence `L (n+2) = 2 L (n+1) + L n - 2 E n` with
`0 ≤ E n ≤ L (n/2)` (`E n = L (n/2)` for odd `n`, else `0`). Also `L (n+2) ≥ 3 L n`, so
`L (n+1) ≥ 3^(n/4) L (n/2)` and `δ n = 2 E n / L (n+1) ≤ 2 (1/3)^(n/4) → 0`.
For `ρ n = L (n+1) / L n ≥ 1` and `r = 1 + √2` (`r = 2 + 1/r`, `r ≥ 2`):
`ρ (n+1) - r = (r - ρ n)/(ρ n r) - δ n`, hence `|ρ (n+1) - r| ≤ |ρ n - r| / 2 + δ n`, which
forces `|ρ n - r| → 0`. -/

namespace A168314Aux

open OMA.S_oeis_a168314 Filter Topology

theorem L_succ (n : ℕ) : L (n + 1) = L n + 2 * ∑ i ∈ Finset.Ico (n / 2) n, L i := by
  rw [L, Finset.sum_attach]

theorem L_pos (n : ℕ) : 1 ≤ L n := by
  induction n with
  | zero => simp [L]
  | succ n ih => rw [L_succ]; omega

theorem L_le_succ (n : ℕ) : L n ≤ L (n + 1) := by
  rw [L_succ]; omega

theorem L_mono {a b : ℕ} (h : a ≤ b) : L a ≤ L b :=
  monotone_nat_of_le_succ L_le_succ h

theorem L_three (n : ℕ) : 3 * L n ≤ L (n + 2) := by
  show 3 * L n ≤ L (n + 1 + 1)
  rw [L_succ (n + 1)]
  have h1 : L n ≤ ∑ i ∈ Finset.Ico ((n + 1) / 2) (n + 1), L i :=
    Finset.single_le_sum (f := L) (fun i _ => Nat.zero_le _)
      (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  have h2 := L_le_succ n
  omega

theorem L_pow (m j : ℕ) : 3 ^ j * L m ≤ L (m + 2 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := L_three (m + 2 * j)
    rw [show m + 2 * (j + 1) = m + 2 * j + 2 by ring, pow_succ]
    nlinarith [ih, h]

def E (n : ℕ) : ℕ := if n % 2 = 1 then L (n / 2) else 0

theorem E_le (n : ℕ) : E n ≤ L (n / 2) := by
  unfold E; split_ifs <;> omega

theorem rec (n : ℕ) : L (n + 2) + 2 * E n = 2 * L (n + 1) + L n := by
  have h1 := L_succ (n + 1)
  have h2 := L_succ n
  have h3 : ∑ i ∈ Finset.Ico ((n + 1) / 2) (n + 1), L i + E n =
      ∑ i ∈ Finset.Ico (n / 2) n, L i + L n := by
    unfold E
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have e1 : (2 * m + 1) / 2 = m := by omega
      have e2 : 2 * m / 2 = m := by omega
      have e3 : ¬ (2 * m % 2 = 1) := by omega
      rw [e1, e2, if_neg e3, Finset.sum_Ico_succ_top (by omega : m ≤ 2 * m)]
      simp
    · have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have e2 : (2 * m + 1) / 2 = m := by omega
      have e3 : (2 * m + 1) % 2 = 1 := by omega
      rw [e1, e2, if_pos e3]
      have A := Finset.sum_eq_sum_Ico_succ_bot (show m < 2 * m + 1 + 1 by omega) L
      have B := Finset.sum_Ico_succ_top (show m ≤ 2 * m + 1 by omega) L
      omega
  show L (n + 1 + 1) + 2 * E n = 2 * L (n + 1) + L n
  omega

noncomputable def r : ℝ := 1 + Real.sqrt 2
noncomputable def ρ (n : ℕ) : ℝ := (L (n + 1) : ℝ) / L n
noncomputable def δ (n : ℕ) : ℝ := 2 * (E n : ℝ) / L (n + 1)

theorem Lpos_real (n : ℕ) : (0 : ℝ) < L n := Nat.cast_pos.2 (L_pos n)

theorem r_fix : r * r = 2 * r + 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold r
  linear_combination hs

theorem r_ge : 2 ≤ r := by
  have : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  unfold r
  linarith

theorem rho_succ (n : ℕ) : ρ (n + 1) = 2 + 1 / ρ n - δ n := by
  have hr := rec n
  have hr' : (L (n + 2) : ℝ) = 2 * L (n + 1) + L n - 2 * E n := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hr
    push_cast at this
    linarith
  have h1 : (L (n + 1) : ℝ) ≠ 0 := ne_of_gt (Lpos_real (n + 1))
  have h0 : (L n : ℝ) ≠ 0 := ne_of_gt (Lpos_real n)
  unfold ρ δ
  rw [show n + 1 + 1 = n + 2 from rfl, hr', one_div_div]
  calc (2 * (L (n + 1) : ℝ) + L n - 2 * E n) / L (n + 1)
      = 2 * ((L (n + 1) : ℝ) / L (n + 1)) + L n / L (n + 1) - 2 * E n / L (n + 1) := by ring
    _ = 2 + L n / L (n + 1) - 2 * E n / L (n + 1) := by rw [div_self h1]; ring

theorem rho_ge (n : ℕ) : 1 ≤ ρ n := by
  unfold ρ
  rw [le_div_iff₀ (Lpos_real n), one_mul]
  exact_mod_cast L_le_succ n

theorem delta_nonneg (n : ℕ) : 0 ≤ δ n := by
  unfold δ
  have := Lpos_real (n + 1)
  positivity

theorem contr (n : ℕ) : |ρ (n + 1) - r| ≤ |ρ n - r| / 2 + δ n := by
  have hx := rho_ge n
  have hr2 := r_ge
  have hx0 : ρ n ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  have hr0 : r ≠ 0 := by intro h; rw [h] at hr2; norm_num at hr2
  have hinv : 1 / r = r - 2 := by
    rw [div_eq_iff hr0]
    linear_combination (-1 : ℝ) * r_fix
  have e2 : (r - ρ n) / (ρ n * r) = 1 / ρ n - 1 / r := by
    rw [div_sub_div _ _ hx0 hr0]
    ring
  have e : ρ (n + 1) - r = (r - ρ n) / (ρ n * r) - δ n := by
    rw [rho_succ, e2, hinv]
    ring
  have hxr : 2 ≤ ρ n * r := by nlinarith
  have h3 : |(r - ρ n) / (ρ n * r)| ≤ |ρ n - r| / 2 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < ρ n * r), abs_sub_comm,
      div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [mul_nonneg (abs_nonneg (ρ n - r)) (sub_nonneg.2 hxr)]
  have hd := delta_nonneg n
  have hA := neg_abs_le ((r - ρ n) / (ρ n * r))
  have hA' := le_abs_self ((r - ρ n) / (ρ n * r))
  rw [e, abs_le]
  constructor <;> linarith

theorem delta_le (n : ℕ) : δ n ≤ 2 * (1 / 3 : ℝ) ^ (n / 4) := by
  have h1 : 3 ^ (n / 4) * L (n / 2) ≤ L (n + 1) :=
    (L_pow (n / 2) (n / 4)).trans (L_mono (by omega))
  have hE := E_le n
  have hpos := Lpos_real (n + 1)
  unfold δ
  rw [div_le_iff₀ hpos]
  have h1' : (3 : ℝ) ^ (n / 4) * L (n / 2) ≤ L (n + 1) := by exact_mod_cast h1
  have hE' : (E n : ℝ) ≤ L (n / 2) := by exact_mod_cast hE
  have h3 : (1 / 3 : ℝ) ^ (n / 4) * 3 ^ (n / 4) = 1 := by
    rw [← mul_pow]; norm_num
  have h4 : 0 ≤ (1 / 3 : ℝ) ^ (n / 4) := by positivity
  have h5 : (L (n / 2) : ℝ) ≤ (1 / 3) ^ (n / 4) * L (n + 1) := by
    calc (L (n / 2) : ℝ) = (1 / 3) ^ (n / 4) * (3 ^ (n / 4) * L (n / 2)) := by
          rw [← mul_assoc, h3, one_mul]
      _ ≤ (1 / 3) ^ (n / 4) * L (n + 1) := mul_le_mul_of_nonneg_left h1' h4
  linarith

theorem delta_tendsto : Tendsto δ atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => n / 4) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 (fun b => ⟨4 * b, fun a ha => by omega⟩)
  have h2 : Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ (n / 4)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h1
  have h3 : Tendsto (fun n : ℕ => 2 * (1 / 3 : ℝ) ^ (n / 4)) atTop (𝓝 0) := by
    have := h2.const_mul 2
    rwa [mul_zero] at this
  exact squeeze_zero delta_nonneg delta_le h3

theorem contract (v d : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n, v (n + 1) ≤ v n / 2 + d n) : Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hd (ε / 4) (by linarith)
  have key : ∀ k : ℕ, v (N + k) - ε / 2 ≤ v N * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, pow_zero, mul_one]
      linarith
    | succ k ih =>
      have h2 := hN (N + k) (by omega)
      rw [Real.dist_eq, sub_zero, abs_lt] at h2
      have e : v N * (1 / 2) ^ (k + 1) = v N * (1 / 2) ^ k / 2 := by rw [pow_succ]; ring
      rw [show N + (k + 1) = N + k + 1 by omega, e]
      linarith [h (N + k), h2.2, ih]
  have hvN := hv N
  have hpos : 0 < v N + 1 := by linarith
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < ε / 2) hpos)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  have h4 := key k
  have h5 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h5' := mul_le_mul_of_nonneg_left h5 hvN
  have h6 : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  have h7 : (v N + 1) * (1 / 2 : ℝ) ^ K < ε / 2 := by
    have hne : v N + 1 ≠ 0 := ne_of_gt hpos
    calc (v N + 1) * (1 / 2 : ℝ) ^ K < (v N + 1) * (ε / 2 / (v N + 1)) :=
          mul_lt_mul_of_pos_left hK hpos
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv _)]
  nlinarith

theorem rho_tendsto : Tendsto ρ atTop (𝓝 r) := by
  have hv := contract (fun n => |ρ n - r|) δ (fun n => abs_nonneg _) delta_tendsto contr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hv

theorem solve :
    Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) atTop (𝓝 (1 + Real.sqrt 2)) := by
  apply (Filter.tendsto_add_atTop_iff_nat 2).1
  exact rho_tendsto

end A168314Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a168314.main := A168314Aux.solve
