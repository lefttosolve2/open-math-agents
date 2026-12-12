import OMAStatements.S_mo_188699
import Mathlib

/-!
# Proof of MO 188699: A nonabelian group is not a quotient of an abelian group

Any surjective homomorphism from an abelian group `G` onto `Equiv.Perm (Fin 3)` would
force preimages of `Equiv.swap 0 1` and `Equiv.swap 1 2` to commute, contradicting
`(swap 0 1 * swap 1 2) 0 = 1 ≠ 2 = (swap 1 2 * swap 0 1) 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  obtain ⟨a, ha⟩ := hf σ
  obtain ⟨b, hb⟩ := hf τ
  have hcomm : σ * τ = τ * σ := by
    calc
      σ * τ = f a * f b := by rw [ha, hb]
      _ = f (a * b) := (f.map_mul a b).symm
      _ = f (b * a) := by rw [mul_comm]
      _ = f b * f a := f.map_mul b a
      _ = τ * σ := by rw [ha, hb]
  have h0 := congrArg (fun π : Equiv.Perm (Fin 3) => π 0) hcomm
  have hne : (σ * τ) 0 ≠ (τ * σ) 0 := by decide
  exact hne h0
