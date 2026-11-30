import OMAStatements.S_arxiv_2611_31818
import Mathlib

/-!
arxiv-2611.31818 (Lu, Shen, Zhao, Theorem 4.1 (iv)): the spherical maximal
operator on the path `P_3` has `ℓ^p → ℓ^p` norm `3^(1/p)`.

Upper bound: every sphere average is at most `‖f‖_p`, so each of the three
values of `M f` is at most `‖f‖_p`. Attained at the indicator of the middle
vertex, where `M f = 1` at all three vertices.

AI-assisted (Claude). Credit @timlantin.
-/
namespace OMA.P2611_31818

open OMA.S_arxiv_2611_31818

theorem pathM_le {n : ℕ} (f : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ w, |f w| ≤ M)
    (v : Fin n) : pathM n f v ≤ M := by
  unfold pathM
  refine Real.iSup_le (fun r => ?_) hM
  rcases Nat.eq_zero_or_pos (pathSphere n v r).card with h0 | h0
  · rw [h0]; simpa using hM
  · have hc : (0 : ℝ) < ((pathSphere n v r).card : ℝ) := by exact_mod_cast h0
    rw [div_le_iff₀ hc]
    calc ∑ w ∈ pathSphere n v r, |f w| ≤ ∑ _w ∈ pathSphere n v r, M :=
          Finset.sum_le_sum (fun w _ => h w)
      _ = M * ((pathSphere n v r).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem pathM_nonneg {n : ℕ} (f : Fin n → ℝ) (v : Fin n) : 0 ≤ pathM n f v := by
  unfold pathM
  exact Real.iSup_nonneg (fun r => div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (Nat.cast_nonneg _))

theorem le_pathM {n : ℕ} (f : Fin n → ℝ) (v r : Fin n) :
    (∑ w ∈ pathSphere n v r, |f w|) / ((pathSphere n v r).card : ℝ) ≤ pathM n f v := by
  unfold pathM
  exact le_ciSup (f := fun r : Fin n =>
    (∑ w ∈ pathSphere n v r, |f w|) / ((pathSphere n v r).card : ℝ))
    (Set.finite_range _).bddAbove r

theorem upper (p : ℝ) (hp : 0 < p) (f : Fin 3 → ℝ) (hf : lpNorm p f ≠ 0) :
    lpNorm p (pathM 3 f) / lpNorm p f ≤ (3 : ℝ) ^ (1 / p) := by
  have hA : 0 ≤ ∑ v, |f v| ^ p :=
    Finset.sum_nonneg (fun v _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hM0 : 0 ≤ lpNorm p f := Real.rpow_nonneg hA _
  have hMpos : 0 < lpNorm p f := lt_of_le_of_ne hM0 (Ne.symm hf)
  have hMp : lpNorm p f ^ p = ∑ v, |f v| ^ p := by
    unfold lpNorm
    rw [← Real.rpow_mul hA, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hfw : ∀ w, |f w| ≤ lpNorm p f := by
    intro w
    have h1 : |f w| ^ p ≤ lpNorm p f ^ p := by
      rw [hMp]
      exact Finset.single_le_sum (f := fun v => |f v| ^ p)
        (fun v _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ w)
    exact (Real.rpow_le_rpow_iff (abs_nonneg _) hM0 hp).1 h1
  have hB : ∑ v, |pathM 3 f v| ^ p ≤ 3 * ∑ v, |f v| ^ p := by
    have hv : ∀ v, |pathM 3 f v| ^ p ≤ ∑ v, |f v| ^ p := by
      intro v
      rw [← hMp, abs_of_nonneg (pathM_nonneg f v)]
      exact Real.rpow_le_rpow (pathM_nonneg f v) (pathM_le f _ hM0 hfw v) hp.le
    calc ∑ v, |pathM 3 f v| ^ p ≤ ∑ _v : Fin 3, ∑ v, |f v| ^ p :=
          Finset.sum_le_sum (fun v _ => hv v)
      _ = 3 * ∑ v, |f v| ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp
  rw [div_le_iff₀ hMpos]
  have hB0 : 0 ≤ ∑ v, |pathM 3 f v| ^ p :=
    Finset.sum_nonneg (fun v _ => Real.rpow_nonneg (abs_nonneg _) _)
  calc lpNorm p (pathM 3 f) = (∑ v, |pathM 3 f v| ^ p) ^ (1 / p) := rfl
    _ ≤ (3 * ∑ v, |f v| ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hB0 hB (by positivity)
    _ = (3 : ℝ) ^ (1 / p) * lpNorm p f := by
        unfold lpNorm
        rw [Real.mul_rpow (by norm_num) hA]

/-- Indicator of the middle vertex. -/
def mid : Fin 3 → ℝ := fun i => if i = 1 then 1 else 0

theorem pathM_mid (v : Fin 3) : pathM 3 mid v = 1 := by
  have hle : pathM 3 mid v ≤ 1 := by
    refine pathM_le mid 1 zero_le_one (fun w => ?_) v
    unfold mid
    split_ifs <;> simp
  have h0 : (1 : ℝ) ≤ pathM 3 mid 0 := by
    have h := le_pathM mid 0 1
    have hs : pathSphere 3 0 ((1 : Fin 3) : ℕ) = {1} := by decide
    rw [hs] at h
    simpa [mid] using h
  have h1 : (1 : ℝ) ≤ pathM 3 mid 1 := by
    have h := le_pathM mid 1 0
    have hs : pathSphere 3 1 ((0 : Fin 3) : ℕ) = {1} := by decide
    rw [hs] at h
    simpa [mid] using h
  have h2 : (1 : ℝ) ≤ pathM 3 mid 2 := by
    have h := le_pathM mid 2 1
    have hs : pathSphere 3 2 ((1 : Fin 3) : ℕ) = {1} := by decide
    rw [hs] at h
    simpa [mid] using h
  refine le_antisymm hle ?_
  fin_cases v
  · exact h0
  · exact h1
  · exact h2

theorem attained (p : ℝ) (hp : 0 < p) :
    lpNorm p mid = 1 ∧ lpNorm p (pathM 3 mid) = (3 : ℝ) ^ (1 / p) := by
  constructor
  · unfold lpNorm
    rw [Fin.sum_univ_three]
    simp [mid, Real.zero_rpow hp.ne']
  · have h : pathM 3 mid = fun _ => 1 := funext pathM_mid
    rw [h]
    unfold lpNorm
    simp

theorem result : ∀ p : ℝ, 0 < p →
    IsGreatest {t : ℝ | ∃ f : Fin 3 → ℝ, lpNorm p f ≠ 0 ∧ t = lpNorm p (pathM 3 f) / lpNorm p f}
      ((3 : ℝ) ^ (1 / p)) := by
  intro p hp
  obtain ⟨h1, h2⟩ := attained p hp
  constructor
  · exact ⟨mid, by rw [h1]; exact one_ne_zero, by rw [h1, h2, div_one]⟩
  · rintro t ⟨f, hf, rfl⟩
    exact upper p hp f hf

end OMA.P2611_31818

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31818.main := OMA.P2611_31818.result
