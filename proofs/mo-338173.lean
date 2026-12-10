import OMAStatements.S_mo_338173
import Mathlib

theorem mo338173_aux (x y z : ℤ) : ∀ k : ℕ,
    OMA.S_mo_338173.P (x + y + z) (x * y + x * z + y * z) (x * y * z) k =
      x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1)
  | 0 => by simp [OMA.S_mo_338173.P]
  | 1 => by simp [OMA.S_mo_338173.P]; ring
  | 2 => by simp [OMA.S_mo_338173.P]; ring
  | k + 3 => by
    rw [OMA.S_mo_338173.P, mo338173_aux x y z (k + 2), mo338173_aux x y z (k + 1),
      mo338173_aux x y z k]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z n hn
  have := mo338173_aux x y z (n - 1)
  rwa [Nat.sub_add_cancel hn] at this
