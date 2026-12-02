import OMAStatements.S_arxiv_2411_01888
import Mathlib

/-!
Lemmas 3.1 and 3.2 of arXiv:2411.01888. From `Γ(x + 1) = x Γ(x)` and `Γ(1/2) = √π`,
`Γ(n + 1/2) = √π ∏_{i<n} (i + 1/2)`, which is the stated product after reflecting the index.
For the bounds: `Γ(n) = (n - 1)!`, and for `n = m + 1`,
`m!/2 ≤ ∏_{i<n} (i + 1/2) ≤ n!` together with `1 ≤ √π ≤ 2`.
-/

open OMA.S_arxiv_2411_01888

namespace OMA.P_arxiv_2411_01888

theorem gamma_half (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) = Real.sqrt Real.pi * ∏ i ∈ Finset.range n, ((i : ℝ) + 1 / 2) := by
  induction n with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_add, Finset.range_zero, Finset.prod_empty, mul_one]
    exact Real.Gamma_one_half_eq
  | succ m ih =>
    have h : ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 := by push_cast; ring
    rw [h, Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

theorem prod_reflect (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, ((n : ℝ) + 1 / 2 - (i : ℝ)) =
      ∏ i ∈ Finset.range n, ((i : ℝ) + 1 / 2) := by
  have h1 : ∏ i ∈ Finset.Icc 1 n, ((n : ℝ) + 1 / 2 - (i : ℝ)) =
      ∏ j ∈ Finset.range n, ((n : ℝ) + 1 / 2 - ((j + 1 : ℕ) : ℝ)) := by
    symm
    rw [Finset.range_eq_Ico, Finset.prod_Ico_add' (f := fun i : ℕ => (n : ℝ) + 1 / 2 - (i : ℝ))
      (c := 1), ← Finset.Ico_add_one_right_eq_Icc, zero_add]
  rw [h1, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  push_cast
  rw [this]
  ring

theorem prod_lower (m : ℕ) :
    (m.factorial : ℝ) / 2 ≤ ∏ i ∈ Finset.range (m + 1), ((i : ℝ) + 1 / 2) := by
  rw [Finset.prod_range_succ']
  have h : (m.factorial : ℝ) = ∏ i ∈ Finset.range m, ((i : ℝ) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have hle : ∏ i ∈ Finset.range m, ((i : ℝ) + 1) ≤
      ∏ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) + 1 / 2) := by
    apply Finset.prod_le_prod
    · intro i _; positivity
    · intro i _; push_cast; linarith
  rw [h]
  simp only [CharP.cast_eq_zero, zero_add]
  linarith

theorem prod_upper (n : ℕ) :
    ∏ i ∈ Finset.range n, ((i : ℝ) + 1 / 2) ≤ (n.factorial : ℝ) := by
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  apply Finset.prod_le_prod
  · intro i _; positivity
  · intro i _; linarith

theorem final :
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℝ, k = (n : ℝ) + 1 / 2 →
      Real.Gamma k = Real.sqrt Real.pi * ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (k - (i : ℝ))) ∧
    (∀ k : ℝ, ((∃ n : ℕ, 1 ≤ n ∧ k = (n : ℝ)) ∨ (∃ n : ℕ, 1 ≤ n ∧ k = (n : ℝ) + 1 / 2)) →
      (1 / 4 : ℝ) * ((⌊k⌋₊ - 1).factorial : ℝ) ≤ Real.Gamma k ∧
        Real.Gamma k ≤ 2 * ((⌈k⌉₊ - 1).factorial : ℝ)) := by
  have hfloor : ∀ n : ℕ, ⌊(n : ℝ) + 1 / 2⌋₊ = n := by
    intro n
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have hceil : ∀ n : ℕ, ⌈(n : ℝ) + 1 / 2⌉₊ = n + 1 := by
    intro n
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith
  have hpi1 : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
  have hpi2 : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  refine ⟨fun n _ k hk => ?_, fun k hk => ?_⟩
  · rw [hk, hfloor, gamma_half, prod_reflect]
  · rcases hk with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.floor_natCast, Nat.ceil_natCast, Nat.add_sub_cancel]
      push_cast
      rw [Real.Gamma_nat_eq_factorial]
      have : (0 : ℝ) ≤ m.factorial := by positivity
      constructor <;> linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hfloor, hceil, gamma_half, Nat.add_sub_cancel, Nat.add_sub_cancel]
      have hl := prod_lower m
      have hu := prod_upper (m + 1)
      have hf : (0 : ℝ) ≤ m.factorial := by positivity
      have hp : 0 ≤ ∏ i ∈ Finset.range (m + 1), ((i : ℝ) + 1 / 2) :=
        Finset.prod_nonneg (fun i _ => by positivity)
      constructor
      · nlinarith
      · nlinarith

end OMA.P_arxiv_2411_01888

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_01888.main :=
  OMA.P_arxiv_2411_01888.final
