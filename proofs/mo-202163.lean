import OMAStatements.S_mo_202163

open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_202163.main := by
  intro p hp k A _ _ _ _ _ q
  let d : Module.End k A := mulLeft k q - mulRight k q
  haveI : CharP (Module.End k A) p := charP_of_injective_algebraMap
    (algebraMap k (Module.End k A)).injective p
  have criterion (j : ℕ) : d ^ (p ^ j) = 0 ↔
      ∀ h : A, q ^ (p ^ j) * h = h * q ^ (p ^ j) := by
    dsimp [d]
    rw [sub_pow_char_pow_of_commute p j (commute_mulLeft_right q q),
      pow_mulLeft, pow_mulRight, sub_eq_zero]
    constructor
    · intro he h
      exact LinearMap.congr_fun he h
    · intro he
      ext h
      exact he h
  constructor
  · rintro ⟨n, hn⟩
    have hn' : n ≤ p ^ n := Nat.le_of_lt (Nat.lt_pow_self hp.out.one_lt)
    exact ⟨n, (criterion n).mp (pow_eq_zero_of_le hn' hn)⟩
  · rintro ⟨j, hj⟩
    exact ⟨p ^ j, (criterion j).mpr hj⟩
