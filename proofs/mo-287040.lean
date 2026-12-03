import OMAStatements.S_mo_287040

open OMA.S_mo_287040

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287040.main) := by
  intro h
  have hp : Nat.Prime 3 := by decide
  have hχ : ZMod.χ₈' (3 : ZMod 8) = 1 := by decide
  have h3 : claimedCount 3 = 3 := by
    norm_num [claimedCount, hp.primeFactors, hp.factorization, hχ]
  have hc : Nat.card (Representations 3) = 3 := by exact_mod_cast (h 3 (by decide)).trans h3
  letI : Finite (Representations 3) := Nat.finite_of_card_ne_zero (by simp [hc])
  let f : Fin 4 → ℤ × ℤ × ℤ := ![(3, 0, 0), (-3, 0, 0), (0, 3, 0), (0, -3, 0)]
  have hf : Function.Injective f := by decide
  let g : Fin 4 → Representations 3 := fun i => ⟨f i, by
    fin_cases i <;> norm_num [f, Representations]⟩
  have hle := Nat.card_le_card_of_injective g (fun _ _ e => hf (congrArg Subtype.val e))
  simp [hc] at hle
