import OMAStatements.S_mo_477754
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
An explicit counterexample to the main group-determination question in MO477754.
The groups are C4 × C2 and C2 × C2 × C2, enumerated respectively by
[0,2,1,3,4,6,7,5] (code a+4b) and [0,1,2,3,4,5,7,6] (binary code).
Their normalized Kendall Gram matrices agree entry by entry. They are not
isomorphic: the second group has exponent2, while the first has an element
with a nonidentity square. No column permutation is needed.

Jiao and Vert's "The Kendall and Mallows Kernels for Permutations"
(https://proceedings.mlr.press/v37/jiao15.html) supplies the standard feature-map
background. Alex Ravsky's source answer and linked MSE4964434 answer establish
related invariance and inversion-number facts; they do not settle this main
question. Related Lean work in facebookresearch/atlas-lean, commit
7de8dc1c080ba3dca71267890b86568e76542162, files
MathlibExt/GameTheory/SocialChoice/KendallTauPermutation.lean and VotingRules.lean,
formalizes Kendall distances and voting scores, a different target. No code or
proof from that project is imported here, and no first-ever formalization or
new-research-theorem claim is made.

Both group tables and all raw integer Gram identities are checked by ordinary
kernel reduction. A general scalar identity retains the source's literal real
square-root normalization. The only finite computation used as proof is Lean's
ordinary decide, with no native_decide or external computation axiom.
-/

namespace OMA.S_mo_477754

private def leftMul (a b : Fin 8) : Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 1, 0, 7, 6, 4, 5],
    ![3, 2, 0, 1, 6, 7, 5, 4],
    ![4, 5, 7, 6, 0, 1, 3, 2],
    ![5, 4, 6, 7, 1, 0, 2, 3],
    ![6, 7, 4, 5, 3, 2, 1, 0],
    ![7, 6, 5, 4, 2, 3, 0, 1]] a b

private abbrev leftGroup : Group (Fin 8) where
  mul := leftMul
  one := 0
  inv := ![0, 1, 3, 2, 4, 5, 7, 6]
  div := fun a b => leftMul a (![0, 1, 3, 2, 4, 5, 7, 6] b)
  npow := fun k a => Nat.rec 0 (fun _ b => leftMul b a) k
  npow_zero := by intro a; rfl
  npow_succ := by intro k a; rfl
  div_eq_mul_inv := by intro a b; rfl
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

private def rightMul (a b : Fin 8) : Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 7, 6, 5, 4],
    ![3, 2, 1, 0, 6, 7, 4, 5],
    ![4, 5, 7, 6, 0, 1, 3, 2],
    ![5, 4, 6, 7, 1, 0, 2, 3],
    ![6, 7, 5, 4, 3, 2, 0, 1],
    ![7, 6, 4, 5, 2, 3, 1, 0]] a b

private abbrev rightGroup : Group (Fin 8) where
  mul := rightMul
  one := 0
  inv := ![0, 1, 2, 3, 4, 5, 6, 7]
  div := fun a b => rightMul a (![0, 1, 2, 3, 4, 5, 6, 7] b)
  npow := fun k a => Nat.rec 0 (fun _ b => rightMul b a) k
  npow_zero := by intro a; rfl
  npow_succ := by intro k a; rfl
  div_eq_mul_inv := by intro a b; rfl
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide



private def rawGram {n : ℕ} (G : Group (Fin n)) (a b : Fin n) : ℤ :=
  ∑ i, ∑ j, comparison G a i j * comparison G b i j

private lemma gram_eq_raw {n : ℕ} (G : Group (Fin n)) (a b : Fin n) :
    gram G a b = (rawGram G a b : ℝ) /
      (Real.sqrt ((n : ℝ) * (n - 1)) * Real.sqrt ((n : ℝ) * (n - 1))) := by
  simp only [gram, feature, rawGram, Int.cast_sum, Int.cast_mul,
    div_mul_div_comm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma rawGrams_equal : ∀ a b : Fin 8,
    rawGram leftGroup a b = rawGram rightGroup a b := by
  decide

private lemma grams_equal (a b : Fin 8) : gram leftGroup a b = gram rightGroup a b := by
  rw [gram_eq_raw, gram_eq_raw, rawGrams_equal]

private lemma right_square : ∀ a : Fin 8, rightGroup.mul a a = 0 := by decide

private lemma not_isomorphic : ¬ Isomorphic leftGroup rightGroup := by
  rintro ⟨e, he⟩
  have h0 : e 0 = 0 := (he 0 0).trans (right_square (e 0))
  have h1 : e 1 = 0 := (he 2 2).trans (right_square (e 2))
  have hbad : (1 : Fin 8) = 0 := e.injective (h1.trans h0.symm)
  norm_num at hbad

private lemma not_target : ¬ (∀ (n : ℕ) (G H : Group (Fin n)), 2 ≤ n →
    (∃ p : Equiv.Perm (Fin n), ∀ a b, gram G a b = gram H a (p b)) →
    Isomorphic G H) := by
  intro h
  exact not_isomorphic (h 8 leftGroup rightGroup (by decide)
    ⟨Equiv.refl _, fun a b => grams_equal a b⟩)

end OMA.S_mo_477754

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477754.main) :=
  OMA.S_mo_477754.not_target
