import OMAStatements.S_mo_204294

/-!
After a row order is fixed, each column is an edge from its prefix to its
suffix of length one less than the matrix side. Hankel column orders are
exactly Euler trails of this directed multigraph. Its active vertex set has at
most twice as many elements as there are columns, even when columns repeat.
Thus a hardness construction can specify its yes and no cases using only the
row permutation and the degree and weak-connectivity tests.

The column overlap construction follows the Euler-trail approach recorded in
desk audit #2322141. For the connected balanced digraph criterion, see
Graph Theory, Theorem 1.7, http://staff.ustc.edu.cn/~xujm/Graph05.pdf.
Adding an edge from the endpoint to the start reduces the open trail case to
the circuit case. Subdividing each edge by a different vertex handles parallel
edges and loops while preserving the degree conditions.
-/

namespace OMA.R_mo_204294_R1

open OMA.S_mo_204294

private def active {E V : Type} [Fintype E] [DecidableEq V] (s t : E → V) : Finset V :=
  Finset.univ.image s ∪ Finset.univ.image t

private theorem active_card_le {E V : Type} [Fintype E] [DecidableEq V] (s t : E → V) :
    (active s t).card ≤ 2 * Fintype.card E := by
  calc
    (active s t).card ≤ (Finset.univ.image s).card + (Finset.univ.image t).card :=
      Finset.card_union_le _ _
    _ ≤ Fintype.card E + Fintype.card E := by
      simpa using Nat.add_le_add (Finset.card_image_le (s := Finset.univ) (f := s))
        (Finset.card_image_le (s := Finset.univ) (f := t))
    _ = 2 * Fintype.card E := (two_mul _).symm

private def DegreeAndConnectivity {E V : Type} [Fintype E] [DecidableEq V]
    (s t : E → V) : Prop :=
  ∃ a ∈ active s t, ∃ b ∈ active s t, ∀ v ∈ active s t,
    Relation.EqvGen (fun x y => ∃ e, s e = x ∧ t e = y) a v ∧
      (Finset.univ.filter (fun e => s e = v)).card + (if v = b then 1 else 0) =
      (Finset.univ.filter (fun e => t e = v)).card + (if v = a then 1 else 0)

private def EulerOrder {V : Type} {m : ℕ} (s t : Fin (m + 1) → V) : Prop :=
  ∃ order : Equiv.Perm (Fin (m + 1)), ∀ j : Fin m,
    t (order j.castSucc) = s (order j.succ)

private def source {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) Bool)
    (row : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) (i : Fin m) : Bool :=
  A (row i.castSucc) j

private def destination {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) Bool)
    (row : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) (i : Fin m) : Bool :=
  A (row i.succ) j

private theorem antidiagonals_iff {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) Bool) :
    (∀ i j k l : Fin (m + 1), i.val + j.val = k.val + l.val → B i j = B k l) ↔
      ∀ i j : Fin m, B i.succ j.castSucc = B i.castSucc j.succ := by
  constructor
  · intro h i j
    exact h _ _ _ _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  · intro h
    have along (d : ℕ) : ∀ i j k l : Fin (m + 1), k.val = i.val + d →
        i.val + j.val = k.val + l.val → B i j = B k l := by
      induction d with
      | zero =>
        intro i j k l hk hs
        have hi : k = i := Fin.ext (by omega)
        have hj : l = j := Fin.ext (by omega)
        rw [hi, hj]
      | succ d ih =>
        intro i j k l hk hs
        have hki := k.isLt
        have hji := j.isLt
        let u : Fin m := ⟨i.val, by omega⟩
        let v : Fin m := ⟨j.val - 1, by omega⟩
        have hu : u.castSucc = i := Fin.ext rfl
        have hv : v.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
        have hstep : u.succ.val = i.val + 1 := rfl
        have hprev : v.castSucc.val = j.val - 1 := rfl
        calc
          B i j = B u.succ v.castSucc := by simpa only [hu, hv] using (h u v).symm
          _ = B k l := ih _ _ _ _ (by omega) (by omega)
    intro i j k l he
    by_cases hle : i.val ≤ k.val
    · exact along (k.val - i.val) i j k l (by omega) he
    · exact (along (i.val - k.val) k l i j (by omega) he.symm).symm

private theorem hankelable_iff_euler {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) Bool) :
    hankelable ⟨m + 1, A⟩ ↔ ∃ row, EulerOrder (source A row) (destination A row) := by
  constructor
  · rintro ⟨row, col, h⟩
    have hlocal := (antidiagonals_iff (fun i j => A (row i) (col j))).mp h
    exact ⟨row, col, fun j => funext (fun i => hlocal i j)⟩
  · rintro ⟨row, col, h⟩
    refine ⟨row, col, (antidiagonals_iff (fun i j => A (row i) (col j))).mpr ?_⟩
    exact fun i j => congrFun (h j) i

private def MatrixTest : (n : ℕ) → Matrix (Fin n) (Fin n) Bool → Prop
  | 0, _ => True
  | _ + 1, A => ∃ row, DegreeAndConnectivity (source A row) (destination A row)

private def EulerCriterion : Prop := ∀ (m : ℕ) (V : Type) [DecidableEq V] (s t : Fin (m + 1) → V),
  DegreeAndConnectivity s t ↔ EulerOrder s t

private theorem matrix_test_iff (hEuler : EulerCriterion) (A : Instance) :
    MatrixTest A.n A.matrix ↔ hankelable A := by
  obtain ⟨n, A⟩ := A
  cases n with
  | zero =>
    constructor
    · intro _
      exact ⟨1, 1, fun i _ _ _ _ => i.elim0⟩
    · intro _
      trivial
  | succ m =>
    refine (show (∃ row, DegreeAndConnectivity (source A row) (destination A row)) ↔
      ∃ row, EulerOrder (source A row) (destination A row) from ?_).trans
      (hankelable_iff_euler A).symm
    exact exists_congr (fun row => hEuler m _ (source A row) (destination A row))

/-- The Euler trail criterion for finite edge-indexed directed multigraphs,
including loops and parallel edges. Only incident vertices enter the tests. -/
def H1 : Prop := EulerCriterion

/-- A polynomial-time mapping from CNF instances whose acceptance is expressed
by the one-permutation degree and connectivity test. -/
def H2 : Prop := ∃ reduce : List Token → Instance,
  (∃ machine : Turing.TM2ComputableInPolyTime (fun word : List Token => word)
      encodeMatrix reduce, ∀ stack, Finite (machine.tm.Γ stack)) ∧
  ∀ word, satWord word ↔ MatrixTest (reduce word).n (reduce word).matrix

theorem main : H1 → H2 → type_of% @OMA.S_mo_204294.main := by
  intro hEuler ⟨reduce, machine, h⟩
  exact ⟨reduce, machine, fun word => (h word).trans (matrix_test_iff hEuler (reduce word))⟩

private theorem hardness_equivalence (hEuler : H1) : H2 ↔ type_of% @OMA.S_mo_204294.main := by
  refine ⟨main hEuler, ?_⟩
  rintro ⟨reduce, machine, h⟩
  exact ⟨reduce, machine, fun word => (h word).trans (matrix_test_iff hEuler (reduce word)).symm⟩

end OMA.R_mo_204294_R1
