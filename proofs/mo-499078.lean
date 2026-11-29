import OMAStatements.S_mo_499078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499078.main := by
  intro 𝕜 X Y J _ _ _ _ _ _ _ _ _ _ _ f ι _ _ p _ hsep k hk0 hk1 hlip x y hxy
  by_contra hne
  obtain ⟨j, hj⟩ := hsep x y hne
  have hsub : ι x - ι y = -(f x - f y) := by
    have h1 : f x + ι x = f y + ι y := hxy
    calc
      ι x - ι y = (f x + ι x) - f x - ι y := by abel
      _ = (f y + ι y) - f x - ι y := by rw [h1]
      _ = -(f x - f y) := by abel
  have hpeq : p j (ι x - ι y) = p j (f x - f y) := by
    rw [hsub, map_neg_eq_map]
  have hle : p j (ι x - ι y) ≤ k * p j (ι x - ι y) :=
    hpeq ▸ hlip j x y
  nlinarith
