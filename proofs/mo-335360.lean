import OMAStatements.S_mo_335360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n hn
  have h := IsCyclic.card_powMonoidHom_ker G n
  rw [Nat.gcd_eq_right hn] at h
  have e : Nat.card {g : G // g ^ n = 1} = Nat.card (powMonoidHom n : G →* G).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun g => by simp [MonoidHom.mem_ker]))
  exact e.trans h
