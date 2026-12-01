import OMAStatements.S_mo_316855
import Mathlib

/-!
Maximum principle with the quadratic barrier `φ(t) = t (pN + 1 - t)`. Take the grid point where
`‖v‖ / φ` is largest, with value `m > 0`. Then `‖v‖ ≤ m φ` on the whole grid (the two exterior
values are zero). Linear interpolation of the concave `φ` between `bN` and `bN + N + 1` at
`bN + i + 1` falls short of `φ` there by exactly `(i + 1) (N - i)`, and the hypothesis bounds the
Green term by less than that, so `‖z‖ m φ < m φ` at the maximizing point.
-/

open OMA.S_mo_316855

theorem OMA.solution : type_of% @OMA.S_mo_316855.main := by
  intro d p N hd hp hN h hh J w hw0 hw1 hJ z v hv hne heig
  have hcle : ∀ (b : Fin p) (i : Fin N), coord b i ≤ p * N := by
    intro b i
    have h1 := Nat.mul_le_mul_right N (show b.val + 1 ≤ p from b.isLt)
    have := i.isLt
    simp only [coord]
    nlinarith
  have hbpos : ∀ (b : Fin p) (i : Fin N), 0 < barrier p N (coord b i) := by
    intro b i
    have h1 : ((coord b i : ℕ) : ℝ) ≤ ((p * N : ℕ) : ℝ) := by exact_mod_cast hcle b i
    have h2 : (1 : ℝ) ≤ ((coord b i : ℕ) : ℝ) := by
      have : 1 ≤ coord b i := by simp [coord]
      exact_mod_cast this
    unfold barrier
    push_cast at h1 ⊢
    apply mul_pos <;> linarith
  let g : Fin d × Fin p × Fin N → ℝ := fun q =>
    ‖v q.1 (coord q.2.1 q.2.2)‖ / barrier p N (coord q.2.1 q.2.2)
  obtain ⟨a1, b1, i1, hv1⟩ := hne
  haveI : Nonempty (Fin d × Fin p × Fin N) := ⟨(a1, b1, i1)⟩
  obtain ⟨⟨a, b, i⟩, hq0⟩ := Finite.exists_max g
  set m := g (a, b, i) with hm
  have hmpos : 0 < m := by
    have : 0 < g (a1, b1, i1) := div_pos (norm_pos_iff.2 hv1) (hbpos b1 i1)
    exact this.trans_le (hq0 _)
  have bound : ∀ k x, x ≤ p * N + 1 → ‖v k x‖ ≤ m * barrier p N x := by
    intro k x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp [(hv k).1, barrier]
    rcases eq_or_lt_of_le hx with rfl | hx1
    · simp [(hv k).2, barrier]
    have hlt : (x - 1) / N < p := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    let bb : Fin p := ⟨(x - 1) / N, hlt⟩
    let ii : Fin N := ⟨(x - 1) % N, Nat.mod_lt _ hN⟩
    have hc : coord bb ii = x := by
      have := Nat.div_add_mod' (x - 1) N
      simp only [coord, bb, ii]
      omega
    have h1 := hq0 (k, bb, ii)
    have hp := hbpos bb ii
    simp only [g, hc] at h1 hp
    rwa [div_le_iff₀ hp] at h1
  have hvm : ‖v a (coord b i)‖ = m * barrier p N (coord b i) := by
    rw [hm]
    simp only [g]
    field_simp [(hbpos b i).ne']
  have hblt : b.val * N + N ≤ p * N := by
    have := Nat.mul_le_mul_right N (show b.val + 1 ≤ p from b.isLt)
    rwa [Nat.add_mul, one_mul] at this
  have hc1 : (0 : ℝ) ≤ ((N : ℝ) - i.val) / ((N : ℝ) + 1) := by
    have : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    apply div_nonneg <;> linarith
  have hc2 : (0 : ℝ) ≤ ((i.val : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
  have hC : ‖∑ k, (J a k : ℂ) * ∑ j, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ ≤
      m * ((∑ k, |J a k|) * (∑ j, |green h i j| * w j * barrier p N (coord b j))) := by
    calc _ ≤ ∑ k, ‖(J a k : ℂ) * ∑ j, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k, |J a k| * ∑ j, |green h i j| * w j * (m * barrier p N (coord b j)) := by
          gcongr with k _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          refine (norm_sum_le _ _).trans ?_
          gcongr with j _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 j)]
          exact mul_le_mul_of_nonneg_left (bound k _ (Nat.le_succ_of_le (hcle b j)))
            (mul_nonneg (abs_nonneg _) (hw0 j))
      _ = _ := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hA := heig a b i
  have hnorm : ‖z‖ * (m * barrier p N (coord b i)) ≤
      ((N : ℝ) - i.val) / ((N : ℝ) + 1) * (m * barrier p N (b.val * N)) +
      ((i.val : ℝ) + 1) / ((N : ℝ) + 1) * (m * barrier p N (b.val * N + N + 1)) +
      m * ((∑ k, |J a k|) * (∑ j, |green h i j| * w j * barrier p N (coord b j))) := by
    rw [← hvm, ← norm_mul, hA]
    unfold action
    refine (norm_add₃_le).trans ?_
    gcongr
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc1]
      gcongr
      exact bound a _ (by linarith)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc2]
      gcongr
      exact bound a _ (by linarith)
  have hid : ((N : ℝ) - i.val) / ((N : ℝ) + 1) * barrier p N (b.val * N) +
      ((i.val : ℝ) + 1) / ((N : ℝ) + 1) * barrier p N (b.val * N + N + 1) =
      barrier p N (coord b i) - ((i.val : ℝ) + 1) * ((N : ℝ) - i.val) := by
    unfold barrier coord
    push_cast
    field_simp
    ring
  have hJ' := hJ a b i
  have hφ := hbpos b i
  have key : ‖z‖ * (m * barrier p N (coord b i)) < 1 * (m * barrier p N (coord b i)) := by
    have : ‖z‖ * (m * barrier p N (coord b i)) ≤
        m * (barrier p N (coord b i) - ((i.val : ℝ) + 1) * ((N : ℝ) - i.val)) +
        m * ((∑ k, |J a k|) * (∑ j, |green h i j| * w j * barrier p N (coord b j))) := by
      rw [← hid]; linarith
    nlinarith
  exact lt_of_mul_lt_mul_right key (by positivity)
