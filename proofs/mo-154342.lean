import OMAStatements.S_mo_154342

namespace OMA.X_mo_154342

open OMA.S_mo_154342

abbrev xvar : Term := .var 0
abbrev yvar : Term := .var 1

def copyEq (i : ℕ) : Constraint :=
  .eqn (.app i xvar yvar) (.app 22 (.app 20 xvar xvar) (.app 21 yvar yvar))

def commEq : Constraint :=
  .eqn (.app 2 (.app 0 xvar yvar) xvar) (.app 3 (.app 1 yvar xvar) xvar)

def assocEq : Constraint :=
  .eqn (.app 4 (.app 5 xvar xvar) yvar) (.app 6 (.app 7 yvar xvar) xvar)

def diagEq : Constraint :=
  .eqn (.app 8 (.app 9 xvar xvar) (.app 10 xvar xvar)) (.app 11 xvar xvar)

def forbidden : Constraint := .noCompletion 0 1 2

def system : List Constraint :=
  (List.range 12).map copyEq ++ [commEq, assocEq, diagEq, forbidden]

private theorem system_valid (c : Constraint) (hc : c ∈ system) : c.Valid := by
  have h : (∃ i < 12, copyEq i = c) ∨
      c = commEq ∨ c = assocEq ∨ c = diagEq ∨ c = forbidden := by
    simpa only [system, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] using hc
  rcases h with ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl
  · interval_cases i <;> unfold copyEq Constraint.Valid <;> decide
  all_goals simp only [commEq, assocEq, diagEq, forbidden, Constraint.Valid]
  all_goals decide

def assign {S : Type} (x y : S) : ℕ → S := fun i => if i = 0 then x else y

private theorem copies {S : Type} (q : ℕ → Op S) (hm : Models system q) (i : ℕ) (hi : i < 12) :
    q i = q 0 := by
  have hi' : copyEq i ∈ system := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hz : copyEq 0 ∈ system := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩
  funext x y
  have he := hm.2.2 _ hi' (assign x y)
  have hf := hm.2.2 _ hz (assign x y)
  change q i x y = q 22 (q 20 x x) (q 21 y y) at he
  change q 0 x y = q 22 (q 20 x x) (q 21 y y) at hf
  exact he.trans hf.symm

private theorem group_completion {S : Type} (q : Op S) (hl : Latin q)
    (hcomm : ∀ x y, q x y = q y x)
    (hassoc : ∀ x y, q (q x x) y = q (q y x) x)
    (hdiag : ∀ x, q (q x x) (q x x) = q x x)
    (hg : GroupIsotope q) :
    ∀ x y z, q (q x y) (q y z) = q x z := by
  obtain ⟨g, a, b, c, hiso⟩ := hg
  let : Group S := g
  change ∀ x y, c (q x y) = a x * b y at hiso
  let x₀ := a.symm 1
  have hx₀ : a x₀ = 1 := a.apply_symm_apply _
  have hb (x : S) : b x = a x * b x₀ := by
    calc
      b x = a x₀ * b x := by rw [hx₀, one_mul]
      _ = c (q x₀ x) := (hiso _ _).symm
      _ = c (q x x₀) := congrArg c (hcomm _ _)
      _ = _ := hiso _ _
  have hmul (x y : S) : c (q x y) * (b x₀)⁻¹ = a x * a y := by
    rw [hiso, hb y, mul_assoc, mul_inv_cancel_right]
  have hcom (u v : S) : u * v = v * u := by
    obtain ⟨x, rfl⟩ := a.surjective u
    obtain ⟨y, rfl⟩ := a.surjective v
    rw [← hmul, hcomm, hmul]
  have ha (z : S) : a z = a (q x₀ x₀) * (c z * (b x₀)⁻¹) := by
    obtain ⟨y, rfl⟩ := (hl.2 x₀).2 z
    have h := congrArg (fun x => c x * (b x₀)⁻¹) (hassoc x₀ y)
    change c (q (q x₀ x₀) y) * (b x₀)⁻¹ =
      c (q (q y x₀) x₀) * (b x₀)⁻¹ at h
    rw [hmul, hmul, hx₀, mul_one] at h
    rw [hmul, hx₀, mul_one]
    exact h.symm
  let : CommGroup S := {g with mul_comm := hcom}
  let φ : S → S := fun x => a (q x₀ x₀) * a x
  have hφ (x y : S) : φ (q x y) = φ x * φ y := by
    change a (q x₀ x₀) * a (q x y) = (a (q x₀ x₀) * a x) * (a (q x₀ x₀) * a y)
    rw [ha (q x y), hmul]
    ac_rfl
  have hinj : Function.Injective φ := fun _ _ h => a.injective (mul_left_cancel h)
  have he (x : S) : φ (q x x) = 1 := by
    have h := congrArg φ (hdiag x)
    rw [hφ] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  have hsq (x : S) : φ x * φ x = 1 := (hφ x x).symm.trans (he x)
  intro x y z
  apply hinj
  simp only [hφ]
  calc
    (φ x * φ y) * (φ y * φ z) = φ x * ((φ y * φ y) * φ z) := by simp only [mul_assoc]
    _ = φ x * φ z := by rw [hsq, one_mul]

abbrev Points := Fin 16

def tradedTriples : List (ℕ × ℕ × ℕ) := [(1, 2, 4), (1, 3, 5), (6, 2, 3), (6, 4, 5)]

def tradeValue (a b : ℕ) (t : ℕ × ℕ × ℕ) : Option ℕ :=
  if (a = t.1 ∧ b = t.2.1) ∨ (b = t.1 ∧ a = t.2.1) then some t.2.2
  else if (a = t.1 ∧ b = t.2.2) ∨ (b = t.1 ∧ a = t.2.2) then some t.2.1
  else if (a = t.2.1 ∧ b = t.2.2) ∨ (b = t.2.1 ∧ a = t.2.2) then some t.1
  else none

def steiner (a b : Points) : Points :=
  Fin.ofNat 16 ((tradedTriples.findSome? (tradeValue a.val b.val)).getD (Nat.xor a.val b.val))

def rotate (a : ℕ) : ℕ :=
  Nat.xor ((a >>> 1) &&& 5) ((Nat.xor (a &&& 5) ((a >>> 1) &&& 5)) <<< 1)

def idempotentOp (a b : Points) : Points :=
  Fin.ofNat 16 (Nat.xor (rotate a.val) (rotate (rotate b.val)))

private theorem steiner_comm : ∀ a b, steiner a b = steiner b a := by decide
private theorem steiner_inv : ∀ a b, steiner a (steiner a b) = b := by decide
private theorem steiner_diag : ∀ a, steiner a a = 0 := by decide
private theorem steiner_left : ∀ a, steiner 0 a = a := by decide
private theorem steiner_right (a : Points) : steiner a 0 = a :=
  (steiner_comm _ _).trans (steiner_left _)

private theorem steiner_latin : Latin steiner := by
  have h (a : Points) : Function.Involutive (steiner a) := steiner_inv a
  refine ⟨fun a => (h a).bijective, fun b => ?_⟩
  have hf : (fun a => steiner a b) = steiner b := funext fun a => steiner_comm a b
  rw [hf]
  exact (h b).bijective

private theorem idempotent_latin : Latin idempotentOp := by
  have hl : ∀ a b c, idempotentOp a b = idempotentOp a c → b = c := by decide
  have hr : ∀ a b c, idempotentOp b a = idempotentOp c a → b = c := by decide
  exact ⟨fun a => ⟨hl a, Finite.surjective_of_injective (hl a)⟩,
    fun a => ⟨hr a, Finite.surjective_of_injective (hr a)⟩⟩

private theorem idempotent_diag : ∀ a, idempotentOp a a = a := by decide

def witness (i : ℕ) : Op Points :=
  if i = 20 ∨ i = 21 then idempotentOp else steiner

private theorem witness_models : Models system witness := by
  refine ⟨⟨0⟩, ?_, ?_⟩
  · intro i
    unfold witness
    split
    · exact idempotent_latin
    · exact steiner_latin
  · intro con hc
    have h : (∃ i < 12, copyEq i = con) ∨
        con = commEq ∨ con = assocEq ∨ con = diagEq ∨ con = forbidden := by
      simpa only [system, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] using hc
    rcases h with ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl
    · intro v
      have hn : ¬(i = 20 ∨ i = 21) := by omega
      change witness i (v 0) (v 1) = witness 22 (witness 20 (v 0) (v 0)) (witness 21 (v 1) (v 1))
      simp [witness, hn, idempotent_diag]
    · intro v
      change steiner (steiner (v 0) (v 1)) (v 0) = steiner (steiner (v 1) (v 0)) (v 0)
      rw [steiner_comm (v 0) (v 1)]
    · intro v
      change steiner (steiner (v 0) (v 0)) (v 1) = steiner (steiner (v 1) (v 0)) (v 0)
      rw [steiner_diag, steiner_left, steiner_comm _ (v 0), steiner_comm (v 1) (v 0), steiner_inv]
    · intro v
      change steiner (steiner (v 0) (v 0)) (steiner (v 0) (v 0)) = steiner (v 0) (v 0)
      rw [steiner_diag, steiner_diag]
    · rintro ⟨h, _, he⟩
      change ∀ x y z, h (steiner x y) (steiner y z) = steiner x z at he
      have hh (x z : Points) : h x z = steiner x z := by
        simpa only [steiner_left, steiner_right] using he x 0 z
      have bad := he 1 2 8
      rw [hh] at bad
      exact (by decide : steiner (steiner 1 2) (steiner 2 8) ≠ steiner 1 8) bad

private theorem system_non_group {S : Type} (q : ℕ → Op S) (hm : Models system q) :
    ¬ GroupIsotope (q 0) := by
  have hc (i : ℕ) (hi : i < 12) := copies q hm i hi
  have hcomm (x y : S) : q 0 x y = q 0 y x := by
    have h := hm.2.2 commEq (by simp [system]) (assign x y)
    change q 2 (q 0 x y) x = q 3 (q 1 y x) x at h
    rw [hc 2 (by decide), hc 3 (by decide), hc 1 (by decide)] at h
    exact ((hm.2.1 0).2 x).1 h
  have hassoc (x y : S) : q 0 (q 0 x x) y = q 0 (q 0 y x) x := by
    have h := hm.2.2 assocEq (by simp [system]) (assign x y)
    change q 4 (q 5 x x) y = q 6 (q 7 y x) x at h
    simpa only [hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide)] using h
  have hdiag (x : S) : q 0 (q 0 x x) (q 0 x x) = q 0 x x := by
    have h := hm.2.2 diagEq (by simp [system]) (assign x x)
    change q 8 (q 9 x x) (q 10 x x) = q 11 x x at h
    simpa only [hc 8 (by decide), hc 9 (by decide), hc 10 (by decide), hc 11 (by decide)] using h
  have hf := hm.2.2 forbidden (by simp [system])
  change ¬ ∃ h : Op S, Latin h ∧ ∀ x y z, h (q 0 x y) (q 1 y z) = q 2 x z at hf
  rw [hc 1 (by decide), hc 2 (by decide)] at hf
  intro hg
  exact hf ⟨q 0, hm.2.1 0, group_completion _ (hm.2.1 0) hcomm hassoc hdiag hg⟩

end OMA.X_mo_154342

open OMA.X_mo_154342

theorem OMA.solution : type_of% @OMA.S_mo_154342.main := by
  refine ⟨system, system_valid, ⟨Points, witness, witness_models⟩, ?_⟩
  intro S q hm
  exact ⟨forbidden, by simp [system], 0, by decide, system_non_group q hm⟩
