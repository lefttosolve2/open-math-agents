import Mathlib

/-! A parity-check matrix whose first d rows give a nonsingular minor on
every d chosen columns, for every allowed d, has at most q columns over a
field of q elements as soon as one and two rows are allowed. Vandermonde
matrices attain q and satisfy the property for every allowed d.

Source: https://mathoverflow.net/questions/203357
-/

namespace OMA.S_mo_203357

open Matrix

def PrefixNonsingular {k ι : Type} [Field k] {r : ℕ}
    (H : Matrix (Fin r) ι k) : Prop :=
  ∀ (d : ℕ) (hd : d ≤ r) (c : Fin d ↪ ι),
    (H.submatrix (Fin.castLE hd) c).det ≠ 0

theorem main :
    (∀ (k ι : Type) [Field k] [Fintype k] [Fintype ι] (r : ℕ), 2 ≤ r →
      ∀ H : Matrix (Fin r) ι k, PrefixNonsingular H → Fintype.card ι ≤ Fintype.card k) ∧
    (∀ (k : Type) [Field k] [Fintype k] (r : ℕ),
      PrefixNonsingular (Matrix.of (fun (i : Fin r) (x : k) => x ^ (i : ℕ)))) :=
  by sorry

end OMA.S_mo_203357
