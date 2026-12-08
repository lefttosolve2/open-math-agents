import OMAStatements.S_mo_387185
import Mathlib
open OMA.S_mo_387185 in
theorem OMA.solution : type_of% @OMA.S_mo_387185.main := by
  intro m
  have hrow : ∀ (v : Fin (m+1) → ℤ) (i : Fin m),
      (A m).mulVec v i = v (Fin.succ i) - 2 * v (Fin.castSucc i) := by
    intro v i
    have hne : Fin.castSucc i ≠ Fin.succ i := Fin.castSucc_lt_succ.ne
    have : ∀ j, A m i j * v j =
        (if j = Fin.castSucc i then -2 * v j else 0) + (if j = Fin.succ i then v j else 0) := by
      intro j
      by_cases h1 : j = Fin.castSucc i
      · subst h1; simp [A, hne]
      · by_cases h2 : j = Fin.succ i <;> simp [A, h1, h2, hne.symm]
    simp only [Matrix.mulVec, dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp; ring
  have hker : ∀ v : Fin (m+1) → ℤ, (A m).mulVec v = 0 → v = v 0 • g m := by
    intro v hv
    have : ∀ i : Fin (m+1), v i = v 0 * 2 ^ i.val := by
      refine Fin.induction (by simp) fun i ih => ?_
      have := congrFun hv i
      rw [hrow] at this
      simp at this ih ⊢
      rw [pow_succ]
      linarith
    funext i
    simpa [g] using this i
  refine ⟨fun i => ?_, fun j => ?_, fun v hv => ⟨v 0, hker v hv⟩, fun v hv hne => ?_, ?_⟩
  · refine (Finset.card_le_card fun j hj => ?_).trans
      (Finset.card_le_two (a := Fin.castSucc i) (b := Fin.succ i))
    grind [A]
  · refine (Finset.card_le_card_of_injOn (fun i : Fin m => j.val - i.val)
      (t := Finset.range 2) (fun i hi => ?_) fun a ha b hb h => ?_).trans (by simp)
    · simp [A, Fin.ext_iff] at hi ⊢
      omega
    · simp [A, Fin.ext_iff] at ha hb h
      omega
  · have h0 : v 0 ≠ 0 := fun h => hne (by rw [hker v hv, h, zero_smul])
    calc (∑ i, v i ^ 2) ≥ v (Fin.last m) ^ 2 :=
          Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
      _ = v 0 ^ 2 * 4 ^ m := by
          rw [hker v hv]
          simp only [Pi.smul_apply, smul_eq_mul, g, Fin.val_last, mul_pow]
          rw [pow_right_comm]; norm_num
      _ ≥ 4 ^ m := by nlinarith [sq_pos_of_ne_zero h0, (by positivity : (0:ℤ) ≤ 4 ^ m)]
  · funext i
    simp [hrow, g, pow_succ]
    ring
