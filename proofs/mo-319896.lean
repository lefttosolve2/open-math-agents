import OMAStatements.S_mo_319896

-- Problem: Does the Hurwitz action of the braid group on rank-into-rank embeddings tend to
-- increase the critical points? (MathOverflow 319896)
-- Credit: @yhay81
-- Coordinatewise: on (x, y, z) both sides of the braid relation give
-- ((x*y)*(x*z), x*y, x) = (x*(y*z), x*y, x); far moves touch disjoint coordinates.

namespace OMA.P319896

open OMA.S_mo_319896

variable {X : Type} (op : X → X → X)

theorem s_eq_i {n i : ℕ} (h : i + 1 < n) (x : Fin n → X) (k : Fin n) (hk : k.val = i) :
    s op i h x k = op (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩) := by
  simp [s, hk]

theorem s_eq_i1 {n i : ℕ} (h : i + 1 < n) (x : Fin n → X) (k : Fin n) (hk : k.val = i + 1) :
    s op i h x k = x ⟨i, by omega⟩ := by
  simp [s, hk]

theorem s_eq_other {n i : ℕ} (h : i + 1 < n) (x : Fin n → X) (k : Fin n) (h1 : k.val ≠ i)
    (h2 : k.val ≠ i + 1) : s op i h x k = x k := by
  simp [s, h1, h2]

theorem sol :
    ∀ (X : Type) (op : X → X → X), (∀ x y z, op x (op y z) = op (op x y) (op x z)) →
      ∀ n : ℕ,
        (∀ (i : ℕ) (h : i + 2 < n) (x : Fin n → X),
          s op i (by omega) (s op (i + 1) h (s op i (by omega) x)) =
            s op (i + 1) h (s op i (by omega) (s op (i + 1) h x))) ∧
        (∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (x : Fin n → X), i + 2 ≤ j →
          s op i hi (s op j hj x) = s op j hj (s op i hi x)) := by
  intro X op hLD n
  constructor
  · intro i h x
    funext k
    simp only [s, Fin.val_mk]
    split_ifs <;> first | omega | rfl | exact (hLD _ _ _).symm |
      (congr 1; ext; simp only [Fin.val_mk]; omega)
  · intro i j hi hj x hij
    funext k
    simp only [s, Fin.val_mk]
    split_ifs <;> first | omega | rfl | (congr 1; ext; simp only [Fin.val_mk]; omega)

end OMA.P319896

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := OMA.P319896.sol
