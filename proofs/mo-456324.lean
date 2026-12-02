import OMAStatements.S_mo_456324
import Mathlib

open OMA.S_mo_456324

noncomputable def vv456 : Fin 3 → P := ![((0:ℝ), (5/3:ℝ)), ((-2:ℝ), (-1:ℝ)), ((2:ℝ), (-1:ℝ))]
noncomputable def NN456 : Fin 3 → P := ![((0:ℝ), (1:ℝ)), ((-4/5:ℝ), (-3/5:ℝ)), ((4/5:ℝ), (-3/5:ℝ))]
noncomputable def hh456 : Fin 3 → ℝ := fun _ => 1

theorem tri456 : triangle vv456 NN456 hh456 := by
  unfold triangle
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff]
  simp [vv456, NN456, hh456, dot]
  norm_num

theorem key_lemma_456 (x y s : ℝ) (h0 : s ≤ y + 1)
    (h1 : s ≤ -4/5 * x + -3/5 * y + 1) (h2 : s ≤ 4/5 * x + -3/5 * y + 1)
    (hd : (1 + s) ^ 2 ≤ x ^ 2 + y ^ 2) : s ≤ (3 - Real.sqrt 5) / 2 := by
  have hs1 : s ≤ 1 := by linarith
  have hq : x ^ 2 + y ^ 2 ≤ 5 * (1 - s) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h5' : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  nlinarith [Real.sqrt_nonneg 5]

noncomputable def pp456 : Fin 3 → P :=
  ![((0:ℝ), (0:ℝ)), (-(Real.sqrt 5 - 1), -((Real.sqrt 5 - 1) / 2)),
    (Real.sqrt 5 - 1, -((Real.sqrt 5 - 1) / 2))]
noncomputable def rr456 : Fin 3 → ℝ := ![1, (3 - Real.sqrt 5) / 2, (3 - Real.sqrt 5) / 2]
noncomputable def qq456 : Fin 3 → P := ![((-2/3:ℝ), (-1/3:ℝ)), ((2/3:ℝ), (-1/3:ℝ)), ((0:ℝ), (7/10:ℝ))]
noncomputable def tt456 : Fin 3 → ℝ := ![2/3, 2/3, 1/2]

theorem packq456 : packing NN456 hh456 qq456 tt456 := by
  unfold packing fits
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff]
  simp [NN456, hh456, qq456, tt456, dot, dsq, Fin.lt_def]
  norm_num

theorem packp456 : packing NN456 hh456 pp456 rr456 := by
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h5a : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h5b : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  unfold packing fits
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff]
  simp [NN456, hh456, pp456, rr456, dot, dsq, Fin.lt_def]
  refine ⟨⟨h5b, ⟨?_, ?_, ?_⟩, ?_⟩, h5b, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem greedy456 : ∀ i z s, fits NN456 hh456 pp456 rr456 i z s → s ≤ rr456 i := by
  intro i z s hf
  obtain ⟨hs, hd, hp⟩ := hf
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  simp [NN456, hh456, dot] at d0 d1 d2
  fin_cases i
  · simp [rr456]
    linarith
  · have := hp 0 (by decide)
    simp [pp456, rr456, dsq] at this ⊢
    exact key_lemma_456 z.1 z.2 s d0 (by linarith) (by linarith) (by nlinarith)
  · have := hp 0 (by decide)
    simp [pp456, rr456, dsq] at this ⊢
    exact key_lemma_456 z.1 z.2 s d0 (by linarith) (by linarith) (by nlinarith)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := by
  intro H
  have := H vv456 NN456 hh456 tri456 3 pp456 rr456 packp456 greedy456 qq456 tt456 packq456
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h5a : 13 / 6 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  simp [Fin.sum_univ_succ, tt456, rr456] at this
  nlinarith [Real.pi_pos]
