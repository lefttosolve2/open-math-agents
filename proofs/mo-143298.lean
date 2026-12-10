import OMAStatements.S_mo_143298

open Matrix
open scoped BigOperators ComplexOrder

namespace LocalRecordMarginals

open OMA.S_mo_143298

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

private def q2 {X Y : Type} [DecidableEq Y] (P : Matrix X X ℂ) :
    Matrix (X × Y) (X × Y) ℂ :=
  fun i j ↦ if i.2 = j.2 then P i.1 j.1 else 0

private def q0 {X Y : Type} [DecidableEq X] (Q : Matrix Y Y ℂ) :
    Matrix (X × Y) (X × Y) ℂ :=
  fun i j ↦ if i.1 = j.1 then Q i.2 j.2 else 0

omit [Fintype A] [Fintype B] [Fintype C] in
private lemma q3 : Function.Injective (flattenAB (A := A) (B := B) (C := C)) := by
  intro u v h
  funext a b c
  exact congrArg (fun M : Matrix (A × B) C ℂ ↦ M (a, b) c) h

omit [Fintype A] [Fintype B] [Fintype C] in
private lemma qb : Function.Injective (flattenAC (A := A) (B := B) (C := C)) := by
  intro u v h
  funext a b c
  exact congrArg (fun M : Matrix (A × C) B ℂ ↦ M (a, c) b) h

omit [Fintype C] in
private lemma q8 [DecidableEq B] (P : Matrix A A ℂ) (u : Tensor A B C) :
    flattenAB (actA P u) = q2 P * flattenAB u := by
  ext i c
  simp [Matrix.mul_apply, Fintype.sum_prod_type, flattenAB, actA, q2, ite_mul]

omit [Fintype C] in
private lemma qf [DecidableEq A] (Q : Matrix B B ℂ) (u : Tensor A B C) :
    flattenAB (actB Q u) = q0 Q * flattenAB u := by
  ext i c
  simp [Matrix.mul_apply, Fintype.sum_prod_type_right, flattenAB, actB, q0, ite_mul]

omit [Fintype B] in
private lemma qe [DecidableEq C] (P : Matrix A A ℂ) (u : Tensor A B C) :
    flattenAC (actA P u) = q2 P * flattenAC u := by
  ext i b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, flattenAC, actA, q2, ite_mul]

omit [Fintype B] in
private lemma qi [DecidableEq A] (R : Matrix C C ℂ) (u : Tensor A B C) :
    flattenAC (actC R u) = q0 R * flattenAC u := by
  ext i b
  simp [Matrix.mul_apply, Fintype.sum_prod_type_right, flattenAC, actC, q0, ite_mul]

private lemma q6 {X Y : Type} [Fintype X] [Fintype Y]
    (D : Matrix X X ℂ) (U : Matrix X Y ℂ) :
    (D * U) * (D * U)ᴴ = D * (U * Uᴴ) * Dᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma q5 {X Y : Type} [Fintype X] [Fintype Y]
    (D : Matrix X X ℂ) {U V : Matrix X Y ℂ} (h : U * Uᴴ = V * Vᴴ) :
    D * U = 0 ↔ D * V = 0 := by
  calc
    _ ↔ ((D * U) * (D * U)ᴴ).trace = 0 :=
      Matrix.trace_mul_conjTranspose_self_eq_zero_iff.symm
    _ ↔ ((D * V) * (D * V)ᴴ).trace = 0 := by rw [q6, q6, h]
    _ ↔ _ := Matrix.trace_mul_conjTranspose_self_eq_zero_iff

private lemma q1 {X Y : Type} [Fintype X] [Fintype Y]
    (P Q : Matrix X X ℂ) {U V : Matrix X Y ℂ} (h : U * Uᴴ = V * Vᴴ) :
    P * U = Q * U ↔ P * V = Q * V := by
  calc
    _ ↔ (P - Q) * U = 0 := by rw [Matrix.sub_mul, sub_eq_zero]
    _ ↔ (P - Q) * V = 0 := q5 (P - Q) h
    _ ↔ _ := by rw [Matrix.sub_mul, sub_eq_zero]

private lemma qj [DecidableEq A] [DecidableEq B] {u v : Tensor A B C}
    (h : reducedAB u = reducedAB v) (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    actA P u = actB Q u ↔ actA P v = actB Q v := by
  calc
    _ ↔ flattenAB (actA P u) = flattenAB (actB Q u) := q3.eq_iff.symm
    _ ↔ flattenAB (actA P v) = flattenAB (actB Q v) := by
      rw [q8, qf, q8, qf]
      exact q1 (q2 P) (q0 Q) h
    _ ↔ _ := q3.eq_iff

private lemma qh [DecidableEq A] [DecidableEq C] {u v : Tensor A B C}
    (h : reducedAC u = reducedAC v) (P : Matrix A A ℂ) (R : Matrix C C ℂ) :
    actA P u = actC R u ↔ actA P v = actC R v := by
  calc
    _ ↔ flattenAC (actA P u) = flattenAC (actC R u) := qb.eq_iff.symm
    _ ↔ flattenAC (actA P v) = flattenAC (actC R v) := by
      rw [qe, qi, qe, qi]
      exact q1 (q2 P) (q0 R) h
    _ ↔ _ := qb.eq_iff

private lemma q4 [DecidableEq A] [DecidableEq B] [DecidableEq C] {u v : Tensor A B C}
    (hab : reducedAB u = reducedAB v) (hac : reducedAC u = reducedAC v)
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (R : Matrix C C ℂ) :
    Agrees u P Q R ↔ Agrees v P Q R :=
  and_congr (qj hab P Q) (qh hac P R)

private lemma q7 [DecidableEq B] [DecidableEq C] {u v : Tensor A B C}
    (hab : reducedAB u = reducedAB v) (hac : reducedAC u = reducedAC v) (P : Matrix A A ℂ) :
    reducedAB (actA P u) = reducedAB (actA P v) ∧
    reducedAC (actA P u) = reducedAC (actA P v) ∧ branchWeight u P = branchWeight v P := by
  have h₁ : reducedAB (actA P u) = reducedAB (actA P v) := by
    unfold reducedAB at hab ⊢
    rw [q8, q8, q6, q6, hab]
  have h₂ : reducedAC (actA P u) = reducedAC (actA P v) := by
    unfold reducedAC at hac ⊢
    rw [qe, qe, q6, q6, hac]
  exact ⟨h₁, h₂, congrArg (fun M : Matrix (A × B) (A × B) ℂ ↦ M.trace.re) h₁⟩

omit [Fintype A] [Fintype B] [Fintype C] in
private lemma qk : flattenAB (0 : Tensor A B C) = 0 := rfl

private lemma qd [DecidableEq B] {u v : Tensor A B C}
    (hab : reducedAB u = reducedAB v) (P : Matrix A A ℂ) :
    actA P u ≠ 0 ↔ actA P v ≠ 0 := by
  apply not_congr
  calc
    _ ↔ flattenAB (actA P u) = flattenAB (0 : Tensor A B C) := q3.eq_iff.symm
    _ ↔ flattenAB (actA P v) = flattenAB (0 : Tensor A B C) := by
      rw [q8, q8, qk]
      exact q5 (q2 P) hab
    _ ↔ _ := q3.eq_iff

private lemma qc [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {u v : Tensor A B C} (hab : reducedAB u = reducedAB v) (hac : reducedAC u = reducedAC v)
    (K : Type) [Fintype K] (P : K → Matrix A A ℂ) (Q : K → Matrix B B ℂ) (R : K → Matrix C C ℂ) :
    LocalRecords u P Q R ↔ LocalRecords v P Q R := by
  simp only [LocalRecords, q4 hab hac, qd hab]

private lemma qa {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : Matrix X X ℂ) (M : Matrix X Y ℂ)
    (h : IsUnit (M * Mᴴ)) (hD : D * M = 0) : D = 0 := by
  have h0 : D * (M * Mᴴ) = 0 := by rw [← Matrix.mul_assoc, hD, Matrix.zero_mul]
  obtain ⟨W, hW⟩ := h
  rw [← hW] at h0
  have hzero := congrArg (fun a : Matrix X X ℂ ↦ a * (↑(W⁻¹) : Matrix X X ℂ)) h0
  simpa [Matrix.mul_assoc] using hzero

private lemma qg [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (h : q2 P = q0 Q) :
    ∃ a : ℂ, P = Matrix.scalar A a ∧ Q = Matrix.scalar B a := by
  let a₀ : A := Classical.choice inferInstance
  let b₀ : B := Classical.choice inferInstance
  let a : ℂ := Q b₀ b₀
  have hP : P = Matrix.scalar A a := by
    ext i j
    have he := congrArg (fun M : Matrix (A × B) (A × B) ℂ ↦ M (i, b₀) (j, b₀)) h
    simpa [q2, q0, Matrix.scalar_apply, Matrix.diagonal_apply, a] using he
  have hQ : Q = Matrix.scalar B a := by
    ext i j
    have he := congrArg (fun M : Matrix (A × B) (A × B) ℂ ↦ M (a₀, i) (a₀, j)) h
    simpa [q2, q0, hP, Matrix.scalar_apply, Matrix.diagonal_apply] using he.symm
  exact ⟨a, hP, hQ⟩

private lemma q9 [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (u : Tensor A B C) (hu : IsUnit (reducedAB u))
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (h : actA P u = actB Q u) (hP : P * P = P) :
    (P = 0 ∧ Q = 0) ∨ (P = 1 ∧ Q = 1) := by
  have he := congrArg flattenAB h
  rw [q8, qf] at he
  have hzero : (q2 P - q0 Q) * flattenAB u = 0 := by
    rw [Matrix.sub_mul, he, sub_self]
  have hl := qa (q2 P - q0 Q) (flattenAB u) hu hzero
  obtain ⟨a, hPa, hQa⟩ := qg P Q (sub_eq_zero.mp hl)
  have hs : Matrix.scalar A (a * a) = Matrix.scalar A a := by
    rw [map_mul, ← hPa]
    exact hP
  let a₀ : A := Classical.choice inferInstance
  have ha : a * a = a := by
    simpa [Matrix.scalar_apply] using congrArg (fun M : Matrix A A ℂ ↦ M a₀ a₀) hs
  have hprod : a * (a - 1) = 0 := by rw [mul_sub, ha, mul_one, sub_self]
  rcases mul_eq_zero.mp hprod with (ha0 | ha1)
  · left
    simp [hPa, hQa, ha0]
  · right
    simp [hPa, hQa, sub_eq_zero.mp ha1]

end LocalRecordMarginals

open LocalRecordMarginals in
theorem OMA.solution : type_of% @OMA.S_mo_143298.main := by
  constructor
  · intro A B C _ _ _ _ _ _ u v hab hac
    exact ⟨q4 hab hac, q7 hab hac, qc hab hac⟩
  · intro A B C _ _ _ _ _ _ _ u hu P Q h hP
    exact q9 u hu P Q h hP
