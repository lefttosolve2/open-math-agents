import OMAStatements.S_mo_34949
import Mathlib

lemma OMA.hw_succ {n : ℕ} {x y : Fin n → Bool} (h : OMA.S_mo_34949.HypercubeEdge x y) :
    OMA.S_mo_34949.hweight y = OMA.S_mo_34949.hweight x + 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  unfold OMA.S_mo_34949.hweight
  have : Finset.univ.filter (fun j => Function.update x i true j = true)
      = insert i (Finset.univ.filter (fun j => x j = true)) := by
    ext j; by_cases hj : j = i <;> simp [hj, Function.update_apply]
  rw [this, Finset.card_insert_of_notMem (by simp [hi])]

theorem OMA.solution : type_of% @OMA.S_mo_34949.main := by
  rintro ⟨n, f, h1, h2, h3⟩
  have := OMA.hw_succ h1
  have := OMA.hw_succ h2
  have := OMA.hw_succ h3
  omega
