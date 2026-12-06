import OMAStatements.S_mo_286960

namespace OMA.X_mo_286960

open OMA.S_mo_286960 Matrix

lemma rank_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank (ZMod 2) (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank (ZMod 2) ((LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule (ZMod 2) (Fin n → ZMod 2))) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

lemma rank_gate_sub {n : ℕ} (g : Gate n) : (gateMatrix g - 1).rank ≤ 1 := by
  have : gateMatrix g - 1 = vecMulVec (Pi.single g.val.1 1) (Pi.single g.val.2 1) := by
    ext a c
    simp [gateMatrix, transvection, vecMulVec, Matrix.single_apply, Pi.single_apply]
    by_cases h1 : g.val.1 = a <;> by_cases h2 : g.val.2 = c <;> simp [h1, h2] <;> grind
  rw [this]
  exact rank_vecMulVec_le _ _

lemma rank_prod_sub {n : ℕ} (l : List (Gate n)) : ((l.map gateMatrix).prod - 1).rank ≤ l.length := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have : gateMatrix g * (l.map gateMatrix).prod - 1 =
        (gateMatrix g - 1) * (l.map gateMatrix).prod + ((l.map gateMatrix).prod - 1) := by
      noncomm_ring
    rw [this]
    have h1 := rank_add_le ((gateMatrix g - 1) * (l.map gateMatrix).prod) ((l.map gateMatrix).prod - 1)
    have h2 := rank_mul_le_left (gateMatrix g - 1) (l.map gateMatrix).prod
    have h3 := rank_gate_sub g
    omega

lemma scalar_sub_one {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) :
    scalarMatrix b r - 1 = scalarMatrix b (r - 1) := by
  unfold scalarMatrix
  rw [← LinearMap.toMatrix_id b, ← map_sub]
  congr 1
  ext x
  simp [sub_mul]

lemma det_scalar {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (hr : r ≠ 0) :
    (scalarMatrix b r).det ≠ 0 := by
  unfold scalarMatrix
  rw [LinearMap.det_toMatrix]
  intro h
  have : LinearMap.mulLeft (ZMod 2) r ∘ₗ LinearMap.mulLeft (ZMod 2) r⁻¹ = LinearMap.id := by
    ext x; simp [hr]
  have h2 := congrArg LinearMap.det this
  rw [LinearMap.det_comp, h, zero_mul, LinearMap.det_id] at h2
  exact zero_ne_one h2

lemma exists_gates {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ l : List (Gate n), (l.map gateMatrix).prod = M := by
  obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have conv : ∀ L : List (TransvectionStruct (Fin n) (ZMod 2)), ∃ l : List (Gate n),
      (l.map gateMatrix).prod = (L.map TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => exact ⟨[], by simp⟩
    | cons t L ih =>
      obtain ⟨l, hl⟩ := ih
      have hc : t.c = 0 ∨ t.c = 1 := by
        generalize t.c = c
        revert c; decide
      rcases hc with hc | hc
      · refine ⟨l, ?_⟩
        simp [TransvectionStruct.toMatrix, hc, hl]
      · refine ⟨⟨(t.i, t.j), t.hij⟩ :: l, ?_⟩
        simp [TransvectionStruct.toMatrix, hc, hl, gateMatrix]
  have hdet : ∀ L : List (TransvectionStruct (Fin n) (ZMod 2)),
      (L.map TransvectionStruct.toMatrix).prod.det = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih =>
      simp [det_mul, ih, TransvectionStruct.toMatrix, det_transvection_of_ne _ _ t.hij]
  have hD : diagonal D = 1 := by
    have : M.det = ∏ i, D i := by rw [h]; simp [det_mul, hdet]
    rw [this] at hM
    have hD' : ∀ i, D i = 1 := by
      intro i
      have : D i ≠ 0 := fun h0 => hM (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      generalize D i = c at this ⊢
      revert c; decide
    ext a c
    simp [diagonal, hD', Matrix.one_apply]
  obtain ⟨l1, h1⟩ := conv L
  obtain ⟨l2, h2⟩ := conv L'
  exact ⟨l1 ++ l2, by simp [List.prod_append, h1, h2, h, hD]⟩

lemma card_mat (n : ℕ) : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
  change Fintype.card (Fin n → Fin n → ZMod 2) = _
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]

lemma short {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (l : List (Gate n))
    (hl : (l.map gateMatrix).prod = M)
    (hmin : ∀ m : List (Gate n), (m.map gateMatrix).prod = M → l.length ≤ m.length) :
    l.length < 2 ^ (n * n) := by
  by_contra hcon
  push Not at hcon
  let P : Fin (l.length + 1) → Matrix (Fin n) (Fin n) (ZMod 2) :=
    fun k => ((l.take k).map gateMatrix).prod
  have hcard : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) < Fintype.card (Fin (l.length + 1)) := by
    rw [card_mat, Fintype.card_fin]; omega
  obtain ⟨x, y, hxy, hP⟩ := Fintype.exists_ne_map_eq_of_card_lt P hcard
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm hP.symm (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
  have hx := x.isLt
  have hy := y.isLt
  have key : ((l.take x ++ l.drop y).map gateMatrix).prod = M := by
    rw [List.map_append, List.prod_append]
    change P x * _ = M
    rw [hP]
    simp only [P, ← List.prod_append, ← List.map_append, List.take_append_drop, hl]
  have := hmin _ key
  simp only [List.length_append, List.length_take, List.length_drop] at this
  have : (x : ℕ) < y := hlt
  omega

end OMA.X_mo_286960

open OMA.S_mo_286960 OMA.X_mo_286960 in
theorem OMA.solution : type_of% @OMA.S_mo_286960.main := by
  intro n F _ _ b r hr
  classical
  obtain ⟨l0, hl0⟩ := exists_gates _ (det_scalar b r hr)
  have hex : ∃ k, ∃ m : List (Gate n), m.length = k ∧ (m.map gateMatrix).prod = scalarMatrix b r :=
    ⟨_, l0, rfl, hl0⟩
  obtain ⟨l, hlen, hl⟩ := Nat.find_spec hex
  have hmin : ∀ m : List (Gate n), (m.map gateMatrix).prod = scalarMatrix b r → l.length ≤ m.length := by
    intro m hm
    rw [hlen]
    exact Nat.find_min' hex ⟨m, rfl, hm⟩
  refine ⟨l, hl, short _ l hl hmin, hmin, ?_⟩
  intro h1
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hrank := rank_prod_sub l
  rw [hl, scalar_sub_one, Matrix.rank_of_det_ne_zero (det_scalar b _ hr1)] at hrank
  simpa using hrank
