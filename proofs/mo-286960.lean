import OMAStatements.S_mo_286960
import Mathlib

namespace OMA.P286960

open Matrix OMA.S_mo_286960

lemma zmod2_eq_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

/-- Over `ZMod 2` any product of transvections is a product of gates. -/
lemma gates_of_transvections {n : ℕ} (L : List (TransvectionStruct (Fin n) (ZMod 2))) :
    ∃ l : List (Gate n), (l.map gateMatrix).prod = (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons t L ih =>
    obtain ⟨l, hl⟩ := ih
    by_cases hc : t.c = 0
    · refine ⟨l, ?_⟩
      simp [TransvectionStruct.toMatrix, hc, hl]
    · have hc1 : t.c = 1 := zmod2_eq_one _ hc
      refine ⟨⟨(t.i, t.j), t.hij⟩ :: l, ?_⟩
      simp [TransvectionStruct.toMatrix, gateMatrix, hc1, hl]

lemma scalar_mul_inv {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (hr : r ≠ 0) :
    scalarMatrix b r * scalarMatrix b r⁻¹ = 1 := by
  unfold scalarMatrix
  rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_one b]
  congr 1
  ext x
  simp [hr]

lemma exists_gates {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (hr : r ≠ 0) :
    ∃ l : List (Gate n), (l.map gateMatrix).prod = scalarMatrix b r := by
  have hdet : (scalarMatrix b r).det ≠ 0 := by
    intro h
    have h1 := congrArg Matrix.det (scalar_mul_inv b r hr)
    rw [Matrix.det_mul, h] at h1
    simp at h1
  obtain ⟨L, L', D, hM⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (scalarMatrix b r)
  have hD : ∀ i, D i = 1 := by
    intro i
    apply zmod2_eq_one
    intro hi
    apply hdet
    rw [hM]
    simp only [Matrix.det_mul, TransvectionStruct.det_toMatrix_prod, Matrix.det_diagonal,
      one_mul, mul_one]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hD' : diagonal D = 1 := by
    have h1 : D = fun _ => 1 := funext hD
    rw [h1, Matrix.diagonal_one]
  obtain ⟨l1, h1⟩ := gates_of_transvections L
  obtain ⟨l2, h2⟩ := gates_of_transvections L'
  refine ⟨l1 ++ l2, ?_⟩
  rw [hM, hD', List.map_append, List.prod_append, h1, h2, mul_one]

/-- If two prefix products coincide, the list can be shortened. -/
lemma shorten {n : ℕ} (l : List (Gate n)) (i j : ℕ) (hij : i < j) (hj : j ≤ l.length)
    (h : ((l.take i).map gateMatrix).prod = ((l.take j).map gateMatrix).prod) :
    ∃ l' : List (Gate n), l'.length < l.length ∧
      (l'.map gateMatrix).prod = (l.map gateMatrix).prod := by
  refine ⟨l.take i ++ l.drop j, ?_, ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · rw [List.map_append, List.prod_append, h, ← List.prod_append, ← List.map_append,
      List.take_append_drop]

/-- If `j` is never the second index of a gate, the product fixes the `j`-th basis vector. -/
lemma col_fixed {n : ℕ} (l : List (Gate n)) (j : Fin n) (h : ∀ g ∈ l, g.val.2 ≠ j) :
    (l.map gateMatrix).prod *ᵥ (Pi.single j 1 : Fin n → ZMod 2) = Pi.single j 1 := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, Matrix.one_mulVec]
  | cons g l ih =>
    have h1 : g.val.2 ≠ j := h g (by simp)
    have h2 := ih (fun g' hg' => h g' (by simp [hg']))
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, h2]
    unfold gateMatrix transvection
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
    simp [h1]

lemma r_eq_one_of_fixed {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (j : Fin n)
    (h : scalarMatrix b r *ᵥ (Pi.single j 1 : Fin n → ZMod 2) = Pi.single j 1) : r = 1 := by
  have h1 : (Pi.single j 1 : Fin n → ZMod 2) = b.repr (b j) := by
    rw [Module.Basis.repr_self]
    ext i
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  unfold scalarMatrix at h
  rw [h1, LinearMap.toMatrix_mulVec_repr] at h
  have h2 : b.repr (LinearMap.mulLeft (ZMod 2) r (b j)) = b.repr (b j) :=
    DFunLike.coe_injective h
  have h3 : r * b j = b j := b.repr.injective h2
  have h4 : b j ≠ 0 := b.ne_zero j
  exact mul_right_cancel₀ h4 (by rw [h3, one_mul])

lemma card_mat (n : ℕ) : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
  show Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n)
  simp [ZMod.card, pow_mul]

end OMA.P286960

open OMA.S_mo_286960 OMA.P286960 in
theorem OMA.solution : type_of% @OMA.S_mo_286960.main := by
  intro n F _ _ b r hr
  classical
  have hex : ∃ k, ∃ l : List (Gate n), l.length = k ∧
      (l.map gateMatrix).prod = scalarMatrix b r := by
    obtain ⟨l, hl⟩ := exists_gates b r hr
    exact ⟨l.length, l, rfl, hl⟩
  obtain ⟨l, hlen, hl⟩ := Nat.find_spec hex
  have hmin : ∀ m : List (Gate n), (m.map gateMatrix).prod = scalarMatrix b r →
      l.length ≤ m.length := by
    intro m hm
    rw [hlen]
    exact Nat.find_min' hex ⟨m, rfl, hm⟩
  refine ⟨l, hl, ?_, hmin, ?_⟩
  · by_contra hge
    have hge' : 2 ^ (n * n) ≤ l.length := not_lt.mp hge
    have hcard : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) <
        Fintype.card (Fin (l.length + 1)) := by
      rw [card_mat, Fintype.card_fin]
      omega
    obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (l.length + 1) => ((l.take i.val).map gateMatrix).prod) hcard
    have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    rcases lt_or_gt_of_ne hxy' with hlt | hlt
    · obtain ⟨l', hl'1, hl'2⟩ := shorten l x.val y.val hlt (by omega) hf
      have h3 := hmin l' (hl'2.trans hl)
      omega
    · obtain ⟨l', hl'1, hl'2⟩ := shorten l y.val x.val hlt (by omega) hf.symm
      have h3 := hmin l' (hl'2.trans hl)
      omega
  · intro hr1
    have hall : ∀ j : Fin n, ∃ g ∈ l, g.val.2 = j := by
      intro j
      by_contra hne
      exact hr1 (r_eq_one_of_fixed b r j
        (by rw [← hl]; exact col_fixed l j (fun g hg hgj => hne ⟨g, hg, hgj⟩)))
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ (l.map (fun g => g.val.2)).toFinset := by
      intro j _
      obtain ⟨g, hg, hgj⟩ := hall j
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨g, hg, hgj⟩
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (l.map (fun g => g.val.2)).toFinset.card := Finset.card_le_card hsub
      _ ≤ (l.map (fun g => g.val.2)).length := List.toFinset_card_le _
      _ = l.length := by simp
