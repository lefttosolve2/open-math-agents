import OMAStatements.S_mo_208732

open Polynomial OMA.S_mo_208732

/-- Split the sixth-power factor or the tenth-power factor of the same polynomial.
Both descriptions have three factors, and every weight is nonzero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208732.main) := by
  rintro ⟨extract, correctness⟩
  let e : Fin 3 → ℕ := ![3, 3, 10]
  let f : Fin 3 → ℕ := ![5, 5, 6]
  let w : Fin 3 → ℝ := ![1, -1, 1]
  have en : ∀ i, 2 ≤ e i := by decide
  have fn : ∀ i, 2 ≤ f i := by decide
  have em : Monotone e := by
    change ∀ (i j : Fin 3), i ≤ j → e i ≤ e j
    decide
  have fm : Monotone f := by
    change ∀ (i j : Fin 3), i ≤ j → f i ≤ f j
    decide
  have product : factorProduct 3 e w = factorProduct 3 f w := by
    norm_num [factorProduct, e, f, w, Fin.prod_univ_succ]
    ring
  have first := correctness 3 e w en em
  have second := correctness 3 f w fn fm
  rw [product, second] at first
  have h := congrFun first (0 : Fin 3)
  norm_num [e, f] at h
