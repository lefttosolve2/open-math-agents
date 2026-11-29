import OMAStatements.S_mo_444265
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
Positivity of a difference kernel with nonnegative weights (`mo-444265`).

We prove that a real-valued function `f : ℝ → ℝ` satisfies
`∑ i, ∑ j, c i * c j * f (x i - x j) ≥ 0` for all finite tuples `x` and nonnegative
weights `c` if and only if `∑ i, ∑ j, f (x i - x j) ≥ 0` for all finite tuples `x`
(allowing repeated entries).

The forward implication specializes `c := fun _ => 1`.
For the converse:
1. For natural-number weights `m : Fin n → ℕ`, we repeat each `x i` exactly `m i` times
   via the equivalence `(Σ i : Fin n, Fin (m i)) ≃ Fin N` to obtain
   `0 ≤ ∑ i, ∑ j, (m i : ℝ) * (m j : ℝ) * f (x i - x j)`.
2. For general nonnegative real weights `c : Fin n → ℝ`, we approximate `c` by the
   sequence `c_k i = ⌊(k + 1) * c i⌋₊ / (k + 1)`. Each `c_k` gives a nonnegative sum
   by clearing the common denominator `(k + 1)^2` and applying (1). Since the quadratic
   form in the weights is continuous (with no continuity assumption on `f`), taking
   `k → ∞` yields the desired inequality.
-/

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_444265.main := by
  intro f
  constructor
  · intro h n x
    have h1 := h n x (fun _ => 1) (fun _ => zero_le_one)
    simpa using h1
  · intro h
    have hnat : ∀ (n : ℕ) (x : Fin n → ℝ) (m : Fin n → ℕ),
        0 ≤ ∑ i, ∑ j, (m i : ℝ) * (m j : ℝ) * f (x i - x j) := by
      intro n x m
      let e : (Σ i : Fin n, Fin (m i)) ≃ Fin (Fintype.card (Σ i : Fin n, Fin (m i))) :=
        Fintype.equivFin _
      let y : Fin (Fintype.card (Σ i : Fin n, Fin (m i))) → ℝ := fun k => x (e.symm k).1
      have hy : 0 ≤ ∑ a, ∑ b, f (y a - y b) := h _ y
      have hsum : ∑ a, ∑ b, f (y a - y b) =
          ∑ i, ∑ j, (m i : ℝ) * (m j : ℝ) * f (x i - x j) := by
        have h1 : ∑ a, ∑ b, f (y a - y b) =
            ∑ a : (Σ i : Fin n, Fin (m i)), ∑ b : (Σ j : Fin n, Fin (m j)),
              f (x a.1 - x b.1) := by
          rw [Fintype.sum_equiv e.symm _ (fun a => ∑ b, f (x a.1 - y b)) (fun _ => rfl)]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact Fintype.sum_equiv e.symm _ (fun b => f (x a.1 - x b.1)) (fun _ => rfl)
        rw [h1, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : ∀ _ : Fin (m i),
            ∑ b : (Σ j : Fin n, Fin (m j)), f (x i - x b.1) =
            ∑ j : Fin n, (m j : ℝ) * f (x i - x j) := by
          intro _
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Finset.sum_const, nsmul_eq_mul]
        calc
          ∑ a : Fin (m i), ∑ b : (Σ j : Fin n, Fin (m j)), f (x i - x b.1)
              = ∑ _ : Fin (m i), ∑ j : Fin n, (m j : ℝ) * f (x i - x j) :=
                Finset.sum_congr rfl fun a _ => hinner a
          _ = (m i : ℝ) * ∑ j : Fin n, (m j : ℝ) * f (x i - x j) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ j : Fin n, (m i : ℝ) * (m j : ℝ) * f (x i - x j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
      linarith
    intro n x c hc
    let g : (Fin n → ℝ) → ℝ := fun w => ∑ i, ∑ j, w i * w j * f (x i - x j)
    let cseq : ℕ → Fin n → ℝ := fun k i => (⌊((k : ℝ) + 1) * c i⌋₊ : ℝ) / ((k : ℝ) + 1)
    have hnonneg : ∀ k : ℕ, 0 ≤ g (cseq k) := by
      intro k
      let m : Fin n → ℕ := fun i => ⌊((k : ℝ) + 1) * c i⌋₊
      have hdiv : g (cseq k) =
          (∑ i, ∑ j, (m i : ℝ) * (m j : ℝ) * f (x i - x j)) * (((k : ℝ) + 1)⁻¹) ^ 2 := by
        simp only [g, cseq, m, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hdiv]
      exact mul_nonneg (hnat n x m) (sq_nonneg _)
    have hcseq : Tendsto cseq atTop (𝓝 c) := by
      rw [tendsto_pi_nhds]
      intro i
      have hlow_lim : Tendsto (fun k : ℕ => c i - 1 / ((k : ℝ) + 1)) atTop (𝓝 (c i)) := by
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds ?_ ?_
      · intro k
        dsimp only [cseq]
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hfl : ((k : ℝ) + 1) * c i - 1 ≤ (⌊((k : ℝ) + 1) * c i⌋₊ : ℝ) :=
          le_of_lt (Nat.sub_one_lt_floor _)
        rw [show c i - 1 / ((k : ℝ) + 1) = (((k : ℝ) + 1) * c i - 1) / ((k : ℝ) + 1) by
          field_simp]
        exact div_le_div_of_nonneg_right hfl (le_of_lt hpos)
      · intro k
        dsimp only [cseq]
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hprod : 0 ≤ ((k : ℝ) + 1) * c i := mul_nonneg (le_of_lt hpos) (hc i)
        have hfl : (⌊((k : ℝ) + 1) * c i⌋₊ : ℝ) ≤ ((k : ℝ) + 1) * c i :=
          Nat.floor_le hprod
        calc
          (⌊((k : ℝ) + 1) * c i⌋₊ : ℝ) / ((k : ℝ) + 1)
              ≤ (((k : ℝ) + 1) * c i) / ((k : ℝ) + 1) :=
                div_le_div_of_nonneg_right hfl (le_of_lt hpos)
          _ = c i := by field_simp
    have hg_cont : Continuous g := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
    have hg_tendsto : Tendsto (fun k => g (cseq k)) atTop (𝓝 (g c)) :=
      (hg_cont.tendsto c).comp hcseq
    exact ge_of_tendsto' hg_tendsto hnonneg
