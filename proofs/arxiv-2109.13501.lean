import OMAStatements.S_arxiv_2109_13501
import Mathlib

-- Conjugating x_2 by the double commutator w = [[x_0, x_1], [x_0, x_1^-1]] is a nontrivial
-- automorphism of the free group, but on coordinates each letter acts by an affine map
-- z -> t^(+-1) z + (1 - t^(+-1)) x_j, and these generate a metabelian group: commutators are
-- translations, which commute, so the sixteen moves act trivially on coordinates.

namespace OMA.Proof_arxiv_2109_13501

open OMA.S_arxiv_2109_13501

/-- The sixteen conjugation moves on coordinate `c` by the double commutator in `p` and `q`. -/
def word {n : ℕ} (p q c : Fin n) : List (Move n) :=
  [.conj c p true, .conj c q true, .conj c p false, .conj c q false,
   .conj c p true, .conj c q false, .conj c p false, .conj c q true,
   .conj c q true, .conj c p true, .conj c q false, .conj c p false,
   .conj c q false, .conj c p true, .conj c q true, .conj c p false]

theorem coords {n : ℕ} (p q c : Fin n) (hp : p ≠ c) (hq : q ≠ c) (x : Fin n → R) :
    (word p q c).foldr onCoordinates x = x := by
  have hab : (LaurentPolynomial.T 1 : R) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  set a : R := LaurentPolynomial.T 1
  set b : R := LaurentPolynomial.T (-1)
  funext k
  by_cases hk : k = c
  · rw [hk]
    simp only [word, List.foldr, onCoordinates, if_pos, hp, hq, if_false,
      Bool.false_eq_true]
    grind
  · simp [word, List.foldr, onCoordinates, hk]

theorem notFaithful {n : ℕ} (p q c : Fin n) (hp : p ≠ c) (hq : q ≠ c)
    (hw : (word p q c).foldr onBasis FreeGroup.of c ≠ FreeGroup.of c) : ¬ faithful n := by
  intro h
  have e := h (word p q c) [] (fun x i j => by simp only [coords p q c hp hq x, List.foldr_nil])
  exact hw (congrFun e c)

theorem main_proof : ¬ faithful 3 ∧ ¬ faithful 4 :=
  ⟨notFaithful 0 1 2 (by decide) (by decide) (by decide),
    notFaithful 0 1 2 (by decide) (by decide) (by decide)⟩

end OMA.Proof_arxiv_2109_13501

open OMA.Proof_arxiv_2109_13501 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13501.main := main_proof
