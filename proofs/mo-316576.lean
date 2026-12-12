import OMAStatements.S_mo_316576
import Mathlib

/-!
Take a small angle t = min 1 (ε / (2M)) with M = 1 + ∑ |p i|^2. Both matrices are rotations
(sin^2 + cos^2 = 1), their fixed vectors are the stated axes (since sin t > 0), they differ
entrywise by at most max(sin t, 1 - cos t) < t < ε, and they move every point by a squared
distance (2 - 2 cos t) |p|^2 ≤ t^2 M < ε^2. The last clause holds since the estimate is a unit
vector, so two of its squared coordinates cannot both exceed 1/2.
-/

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_316576.main := by
  intro n p ε hε estimate hest
  set M : ℝ := 1 + ∑ i, ∑ j, (p i j)^2 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i, ∑ j, (p i j)^2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (p i j)))
    linarith
  have hpM : ∀ i, (p i 0)^2 + (p i 1)^2 + (p i 2)^2 < M := by
    intro i
    have h1 : ∑ j, (p i j)^2 ≤ ∑ i, ∑ j, (p i j)^2 :=
      Finset.single_le_sum (f := fun i => ∑ j, (p i j)^2)
        (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (p i j))) (Finset.mem_univ i)
    rw [Fin.sum_univ_three] at h1
    linarith
  have hM0 : 0 < M := by linarith
  set t : ℝ := min 1 (ε / (2 * M)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ ε / (2 * M) := min_le_right _ _
  have ht3 : t * (2 * M) ≤ ε := (le_div_iff₀ (by positivity)).mp ht2
  have htε : t ≤ ε / 2 := by nlinarith
  have htM : t^2 * M < ε^2 := by
    have h1 : t * M ≤ ε / 2 := by linarith
    have h2 : t * (t * M) ≤ (ε / 2) * (ε / 2) :=
      mul_le_mul htε h1 (by positivity) (by linarith)
    nlinarith [mul_pos hε hε]
  have htπ : t < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sin t := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos t := ⟨_, rfl⟩
  have hsc : s^2 + c^2 = 1 := by rw [hs, hc]; exact Real.sin_sq_add_cos_sq t
  have hs0 : 0 < s := by rw [hs]; exact Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hst : s < t := by rw [hs]; exact Real.sin_lt ht0
  have hcl : 1 - t^2 / 2 ≤ c := by rw [hc]; exact Real.one_sub_sq_div_two_le_cos
  have hc1 : c ≤ 1 := by rw [hc]; exact Real.cos_le_one t
  have hRx : OMA.S_mo_316576.Rx t = !![1, 0, 0; 0, c, -s; 0, s, c] := by
    rw [hs, hc]; rfl
  have hRy : OMA.S_mo_316576.Ry t = !![c, 0, s; 0, 1, 0; -s, 0, c] := by
    rw [hs, hc]; rfl
  refine ⟨t, ht0, htπ, ?_⟩
  rw [hRx, hRy]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsc]
  · rw [Matrix.det_fin_three]
    simp
    nlinarith [hsc]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsc]
  · rw [Matrix.det_fin_three]
    simp
    nlinarith [hsc]
  · intro v
    constructor
    · intro h
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e1 e2
      have k1 : ((c - 1)^2 + s^2) * v 1 = 0 := by linear_combination (c - 1) * e1 + s * e2
      have k2 : ((c - 1)^2 + s^2) * v 2 = 0 := by linear_combination (c - 1) * e2 - s * e1
      have hpos : 0 < (c - 1)^2 + s^2 := by positivity
      exact ⟨(mul_eq_zero.mp k1).resolve_left hpos.ne', (mul_eq_zero.mp k2).resolve_left hpos.ne'⟩
    · rintro ⟨h1, h2⟩
      funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2]
  · intro v
    constructor
    · intro h
      have e0 := congrFun h 0
      have e2 := congrFun h 2
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e2
      have k0 : ((c - 1)^2 + s^2) * v 0 = 0 := by linear_combination (c - 1) * e0 - s * e2
      have k2 : ((c - 1)^2 + s^2) * v 2 = 0 := by linear_combination (c - 1) * e2 + s * e0
      have hpos : 0 < (c - 1)^2 + s^2 := by positivity
      exact ⟨(mul_eq_zero.mp k0).resolve_left hpos.ne', (mul_eq_zero.mp k2).resolve_left hpos.ne'⟩
    · rintro ⟨h0, h2⟩
      funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h2]
  · have key : ∀ x : ℝ, -ε < x → x < ε → |x| < ε := fun x h1 h2 => abs_lt.mpr ⟨h1, h2⟩
    have h1c : 1 - c < ε := by nlinarith
    have hsε : s < ε := by linarith
    intro i j
    fin_cases i <;> fin_cases j <;> apply key <;> simp <;> linarith
  · intro i
    have hW := hpM i
    have hc2 : 2 - 2 * c ≤ t^2 := by linarith
    constructor
    · have key : (2 - 2 * c) * ((p i 1)^2 + (p i 2)^2) ≤ t^2 * M :=
        mul_le_mul hc2 (by nlinarith [sq_nonneg (p i 0)]) (by positivity) (by positivity)
      have hh := congrArg (fun x => x * ((p i 1)^2 + (p i 2)^2)) hsc
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      nlinarith
    · have key : (2 - 2 * c) * ((p i 0)^2 + (p i 2)^2) ≤ t^2 * M :=
        mul_le_mul hc2 (by nlinarith [sq_nonneg (p i 1)]) (by positivity) (by positivity)
      have hh := congrArg (fun x => x * ((p i 0)^2 + (p i 2)^2)) hsc
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      nlinarith
  · intro u
    have h : (u 0)^2 + (u 1)^2 + (u 2)^2 = 1 := by
      have := hest (fun i => (p i, p i)) t
      rwa [Fin.sum_univ_three] at this
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    nlinarith [sq_nonneg (u 2)]
