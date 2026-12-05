import OMAStatements.S_mo_370686

open OMA.S_mo_370686

/-- The original input is constant, the two preprocessing channels both output
a fair bit, and the final channel copies its input. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370686.main) := by
  classical
  let p : Fin 2 → ℝ := fun x => if x = 0 then 1 else 0
  let U : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
  let K : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 1 else 0
  have hp : IsLaw p := by
    constructor
    · intro x
      fin_cases x <;> norm_num [p]
    · norm_num [p, tsum_fintype, Fin.sum_univ_two]
  have hU (x : Fin 2) : IsLaw (U x) := by
    constructor
    · intro y
      norm_num [U]
    · norm_num [U, tsum_fintype, Fin.sum_univ_two]
  have hK (x : Fin 2) : IsLaw (K x) := by
    constructor
    · intro y
      dsimp [K]
      split <;> norm_num
    · fin_cases x <;> norm_num [K, tsum_fintype, Fin.sum_univ_two]
  intro h
  obtain ⟨l, _, hl⟩ := h _ _ p U U K hp hU hU hK
  have hq : (fun z => l * push p U z + (1 - l) * push p U z) =
      (fun _ => 1 / 2) := by
    funext z
    simp [p, U, push, tsum_fintype]
    ring
  dsimp only at hl
  rw [hq] at hl
  have hz := congrFun hq (0 : Fin 2)
  change l * push p U 0 + (1 - l) * push p U 0 = (1 : ℝ) / 2 at hz
  have hi := hl 0 0 (by norm_num [p]) (by rw [hz]; norm_num)
  have hpK (z : Fin 2) : push p K z = K 0 z := by
    simp [p, push, tsum_fintype]
  have hqK (z : Fin 2) :
      push (fun _ => 1 / 2) K z = 1 / 2 := by
    simp only [push, tsum_fintype, Fin.sum_univ_two]
    fin_cases z <;> norm_num [K]
  rw [show push p K = K 0 from funext hpK,
    show push (fun _ => 1 / 2) K =
      fun _ => 1 / 2 from funext hqK] at hi
  simp [divergence, K, tsum_fintype, Fin.sum_univ_two] at hi
