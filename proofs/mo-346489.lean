import OMAStatements.S_mo_346489
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases

open OMA.S_mo_346489 Equiv SimpleGraph
namespace Mates
section
open scoped Classical
variable {n : ℕ}

theorem criterion (G H : Graph n) :
    key H = key G ↔ (L H).charpoly = (L G).charpoly := by
  simp only [funext_iff, key, ← Matrix.eval_charpoly]
  refine ⟨fun h => Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun i : Fin (n+1) => (i.val : ℚ)) ?_ h ?_, fun h i => by rw [h]⟩
  · intro i j he
    exact Fin.ext (Nat.cast_injective he)
  · simp

theorem deg (G H : Graph n) (e : G ≃g H) (v : Fin n) :
    G.degree v = H.degree (e v) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.mapNeighborSet v)

theorem spectral (G H : Graph n) (e : G ≃g H) :
    (L G).charpoly = (L H).charpoly := by
  have h : L G = Matrix.reindex e.symm.toEquiv e.symm.toEquiv (L H) := by
    ext i j
    change L G i j = L H (e i) (e j)
    simp only [L, lapMatrix, degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
      adjMatrix_apply, deg G H e, e.injective.eq_iff, e.map_rel_iff]
  rw [h, Matrix.charpoly_reindex]

def move (G : Graph n) (s : Perm (Fin n)) (H : Family G) : Family G :=
  ⟨H.val.comap s.symm, (spectral _ _ (Iso.comap s.symm H.val)).trans H.property⟩

instance action (G : Graph n) : MulAction (Perm (Fin n)) (Family G) where
  smul := move G
  one_smul _ := Subtype.ext (SimpleGraph.ext rfl)
  mul_smul _ _ _ := Subtype.ext (SimpleGraph.ext rfl)

theorem orbits (G : Graph n) : same G = MulAction.orbitRel (Perm (Fin n)) (Family G) := by
  apply Setoid.ext
  intro X Y
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  change Nonempty (X.val ≃g Y.val) ↔ ∃ s : Perm (Fin n), move G s Y = X
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm.toEquiv, Subtype.ext ?_⟩
    exact SimpleGraph.ext (funext fun _ => funext fun _ => propext e.map_rel_iff)
  · rintro ⟨s, rfl⟩
    exact ⟨Iso.comap s.symm Y.val⟩

theorem count (G : Graph n) (s : Perm (Fin n)) :
    fixedCount G s = Nat.card (MulAction.fixedBy (Family G) s) := by
  unfold fixedCount
  apply Nat.card_congr
  exact {
    toFun := fun H => ⟨⟨H.val, (criterion _ _).mp H.property.2⟩, Subtype.ext H.property.1⟩
    invFun := fun H => ⟨H.val.val, congrArg Subtype.val
      (show move G s H.val = H.val from H.property), (criterion _ _).mpr H.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

theorem identityCount (G : Graph n) : Nat.card (Family G) = fixedCount G 1 := by
  rw [count]
  exact Nat.card_congr {
    toFun := fun H => ⟨H, one_smul (Perm (Fin n)) H⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

theorem burn (G : Graph n) :
    Nat.card (Quotient (same G)) * n.factorial = ∑ s : Perm (Fin n), fixedCount G s := by
  rw [orbits]
  let := Fintype.ofFinite (Family G)
  let := Fintype.ofFinite (Quotient (MulAction.orbitRel (Perm (Fin n)) (Family G)))
  simp_rw [count, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_perm, Fintype.card_fin] using
    (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm (Fin n)) (Family G)).symm

end

def Q : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1,1,1,0,0,-1; 0,0,0,0,2,0; 0,0,0,2,0,0;
    1,1,-1,0,0,1; 1,-1,1,0,0,1; -1,1,1,0,0,1]

theorem matrixOf (e : List (Fin 6 × Fin 6)) : L (graph6 e) =
    (SimpleGraph.fromRel (fun i j => (i,j) ∈ e)).lapMatrix ℚ := by
  unfold L graph6
  congr 1

set_option maxHeartbeats 1200000 in
theorem Aeq : L A =
    !![1,0,0,0,0,-1; 0,2,0,-1,-1,0; 0,0,2,-1,-1,0;
      0,-1,-1,3,0,-1; 0,-1,-1,0,3,-1; -1,0,0,-1,-1,3] := by
  rw [A, matrixOf, ← Matrix.ext_iff]
  simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply,
    degree_eq_sum_if_adj, adjMatrix_apply, SimpleGraph.fromRel_adj, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 1200000 in
theorem Beq : L B =
    !![4,-1,-1,-1,-1,0; -1,2,-1,0,0,0; -1,-1,2,0,0,0;
      -1,0,0,2,0,-1; -1,0,0,0,2,-1; 0,0,0,-1,-1,2] := by
  rw [B, matrixOf, ← Matrix.ext_iff]
  simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply,
    degree_eq_sum_if_adj, adjMatrix_apply, SimpleGraph.fromRel_adj, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem twins : (L A).charpoly = (L B).charpoly := by
  let R := (1/4 : ℚ) • Q.transpose
  have h1 : Q * R = 1 := by
    unfold R
    rw [← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    decide +kernel
  have h2 : R * Q = 1 := by
    unfold R
    rw [← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    decide +kernel
  have hab : L A * Q = Q * L B := by
    rw [Aeq, Beq, ← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    decide +kernel
  calc
    _ = (L A * Q * R).charpoly := by rw [mul_assoc, h1, mul_one]
    _ = (R * (L A * Q)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = _ := by rw [hab, ← mul_assoc, h2, one_mul]

open scoped Classical in
theorem apart : ¬ Nonempty (A ≃g B) := by
  rintro ⟨e⟩
  have hh : L A 0 0 = L B (e 0) (e 0) := by
    simp only [L, lapMatrix, degMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      adjMatrix_apply, SimpleGraph.irrefl, if_false, deg A B e]
  have h1 : L A 0 0 = 1 := by rw [Aeq]; decide
  have h2 : ∀ i, L B i i ≠ 1 := by rw [Beq]; decide
  exact h2 _ (hh.symm.trans h1)

end Mates

theorem OMA.solution : type_of% @OMA.S_mo_346489.main := by
  exact ⟨fun _ G => ⟨Mates.criterion G, Mates.identityCount G, Mates.burn G⟩,
    Mates.twins, Mates.apart⟩







