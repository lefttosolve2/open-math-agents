import OMAStatements.S_mse_738500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_738500.main := by
  intro G _ _ hodd
  have hcop : (Nat.card G).Coprime 2 := Nat.coprime_two_right.2 hodd
  exact ⟨MulEquiv.ofBijective (powMonoidHom 2) (powCoprime hcop).bijective, fun x => rfl⟩
