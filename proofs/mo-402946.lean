import OMAStatements.S_mo_402946
import Mathlib

/-!
Part 1: four linearly independent vectors in `Fin n → ℝ` force `4 ≤ n`.
Part 2: take the frame of the first four basis vectors, the linear map sending e0 to e1 and e2 to e3
(Pfaffian 1 on that frame), and the open set of linear maps whose Pfaffian on that frame is nonzero.
-/

open OMA.S_mo_402946 in
theorem OMA.solution : type_of% @OMA.S_mo_402946.main := by
  refine ⟨?_, ?_⟩
  · rintro n hn F ⟨x, v, hv, -⟩
    have h := hv.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  · intro n hn
    let idx : Fin 4 → Fin n := Fin.castLE hn
    have hidx : Function.Injective idx := Fin.castLE_injective hn
    let v₀ : Fin 4 → E n := fun i => Pi.single (idx i) 1
    have hv₀ : LinearIndependent ℝ v₀ := by
      have := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp idx hidx
      convert this using 1
      funext i
      simp [v₀]
    have hvort : ∀ (A : J n) (i j : Fin 4),
        vort A v₀ i j = A (v₀ i) (idx j) - A (v₀ j) (idx i) := by
      intro A i j
      simp [vort, v₀, Finset.sum_sub_distrib, Pi.single_apply]
    let A₀ : J n :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (idx 0)).smulRight
          (Pi.single (idx 1) (1 : ℝ) : E n) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (idx 2)).smulRight
          (Pi.single (idx 3) (1 : ℝ) : E n)
    have hpf : pf A₀ v₀ = 1 := by
      simp only [pf, hvort]
      simp [A₀, v₀, hidx.eq_iff]
    have hc : ∀ i j : Fin 4, Continuous fun A : J n => vort A v₀ i j := by
      intro i j
      simp only [hvort]
      exact ((continuous_apply (A := fun _ : Fin n => ℝ) (idx j)).comp
          (continuous_eval_const (F := J n) (v₀ i))).sub
        ((continuous_apply (A := fun _ : Fin n => ℝ) (idx i)).comp
          (continuous_eval_const (F := J n) (v₀ j)))
    have hcont : Continuous fun A : J n => pf A v₀ := by
      simp only [pf]
      exact (((hc 0 1).mul (hc 2 3)).sub ((hc 0 2).mul (hc 1 3))).add ((hc 0 3).mul (hc 1 2))
    refine ⟨A₀, {A | pf A v₀ ≠ 0}, A₀.contDiff, isOpen_ne_fun hcont continuous_const, ?_, ?_⟩
    · show pf (fderiv ℝ A₀ 0) v₀ ≠ 0
      rw [A₀.fderiv, hpf]
      exact one_ne_zero
    · intro G _ hG
      exact ⟨0, v₀, hv₀, hG⟩
