import OMAStatements.S_mo_296523

open OMA.S_mo_296523

private inductive Value
  | zero | one | high
  deriving DecidableEq

private def code : Value → ℕ
  | .zero => 0
  | .one => 1
  | .high => 2

private def product : Value → Value → Value
  | .zero, _ | _, .zero => .zero
  | .one, b => b
  | .high, _ => .high

private def resid : Value → Value → Value
  | .zero, _ => .high
  | .one, b => b
  | .high, .high => .high
  | .high, _ => .zero

private def join (a b : Value) : Value := if code a ≤ code b then b else a

private def close : Value → Value
  | .zero => .zero
  | _ => .high

private def evaluate : Formula → Value
  | .atom _ => .one
  | .bot => .zero
  | .impl a b => resid (evaluate a) (evaluate b)
  | .disj a b => join (evaluate a) (evaluate b)
  | .lax a => close (evaluate a)

private def context : List Formula → Value
  | [] => .one
  | a :: Γ => product (evaluate a) (context Γ)

private theorem assoc (a b c : Value) :
    product (product a b) c = product a (product b c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem left_unit (a : Value) : product .one a = a := by
  cases a <;> decide

private theorem commute (a b : Value) : product a b = product b a := by
  cases a <;> cases b <;> decide

private theorem context_append (Γ Δ : List Formula) :
    context (Γ ++ Δ) = product (context Γ) (context Δ) := by
  induction Γ with
  | nil => simp only [List.nil_append, context, left_unit]
  | cons a Γ ih => simp only [List.cons_append, context, ih, assoc]

private theorem valid_cut (a b c d : Value)
    (h₁ : code a ≤ code b) (h₂ : code (product b c) ≤ code d) :
    code (product a c) ≤ code d := by
  cases a <;> cases b <;> cases c <;> cases d <;> revert h₁ h₂ <;> decide

private theorem valid_impLeft (a b c d e : Value)
    (h₁ : code a ≤ code c) (h₂ : code (product d b) ≤ code e) :
    code (product (resid c d) (product a b)) ≤ code e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> revert h₁ h₂ <;> decide

private theorem valid_impRight (a b c : Value)
    (h : code (product b a) ≤ code c) : code a ≤ code (resid b c) := by
  cases a <;> cases b <;> cases c <;> revert h <;> decide

private theorem valid_laxRight (a b : Value)
    (h : code a ≤ code b) : code a ≤ code (close b) := by
  cases a <;> cases b <;> revert h <;> decide

private theorem valid_laxLeft (a b c : Value)
    (h : code (product a b) ≤ code (close c)) :
    code (product (close a) b) ≤ code (close c) := by
  cases a <;> cases b <;> cases c <;> revert h <;> decide

private theorem valid_disjLeft (a b c d : Value)
    (h₁ : code (product a c) ≤ code d) (h₂ : code (product b c) ≤ code d) :
    code (product (join a b) c) ≤ code d := by
  cases a <;> cases b <;> cases c <;> cases d <;> revert h₁ h₂ <;> decide

private theorem swap_inner (a b tail : Value) :
    product a (product b tail) = product b (product a tail) := by
  rw [← assoc, commute a b, assoc]

private theorem swap_after (initial a b tail : Value) :
    product initial (product a (product b tail)) =
      product initial (product b (product a tail)) := by
  rw [swap_inner a b tail]

private theorem right_unit (a : Value) : product a .one = a := by
  cases a <;> decide

private theorem le_join_left (a b : Value) : code a ≤ code (join a b) := by
  cases a <;> cases b <;> decide

private theorem le_join_right (a b : Value) : code b ≤ code (join a b) := by
  cases a <;> cases b <;> decide

private theorem sound {Γ : List Formula} {a : Formula} (d : Derives Γ a) : code (context Γ) ≤ code (evaluate a) := by
  induction d with
  | identity =>
      simp only [context, right_unit, le_refl]
  | cut _ _ h₁ h₂ =>
      rw [context_append]
      exact valid_cut _ _ _ _ h₁ h₂
  | exchange _ ih =>
      simp only [context_append, context] at ih ⊢
      rw [swap_after]
      exact ih
  | impLeft _ _ h₁ h₂ =>
      rw [context, context_append]
      exact valid_impLeft _ _ _ _ _ h₁ h₂
  | impRight _ ih => exact valid_impRight _ _ _ ih
  | laxRight _ ih => exact valid_laxRight _ _ ih
  | laxLeft _ ih => exact valid_laxLeft _ _ _ ih
  | botLeft => exact Nat.zero_le _
  | disjLeft _ _ h₁ h₂ => exact valid_disjLeft _ _ _ _ h₁ h₂
  | disjRight₁ _ ih =>
      exact le_trans ih (le_join_left _ _)
  | disjRight₂ _ ih =>
      exact le_trans ih (le_join_right _ _)
  | excludedMiddle =>
      rename_i a
      change 1 ≤ code (join (evaluate a) (resid (evaluate a) .zero))
      cases evaluate a <;> decide
  | consistentLax => decide

theorem OMA.solution : type_of% @OMA.S_mo_296523.main := by
  refine ⟨fun _ => .laxRight .identity, fun h => ?_⟩
  have invalid := sound h
  change 2 ≤ 1 at invalid
  omega
