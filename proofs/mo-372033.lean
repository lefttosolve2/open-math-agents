import OMAStatements.S_mo_372033

namespace OMA.W_mo_372033
open OMA.S_mo_372033

def M : Type := Fin 7

instance : DecidableEq M := inferInstanceAs (DecidableEq (Fin 7))
instance : Fintype M := inferInstanceAs (Fintype (Fin 7))

def le7 (a b : Fin 7) : Prop := a.val = 0 ∨ b.val = 6 ∨ a = b

instance (a b : Fin 7) : Decidable (le7 a b) :=
  inferInstanceAs (Decidable (a.val = 0 ∨ b.val = 6 ∨ a = b))

def sup7 (a b : Fin 7) : Fin 7 := if le7 a b then b else if le7 b a then a else 6
def inf7 (a b : Fin 7) : Fin 7 := if le7 a b then a else if le7 b a then b else 0

theorem le7_refl : ∀ a : Fin 7, le7 a a := by decide
theorem le7_trans : ∀ a b c : Fin 7, le7 a b → le7 b c → le7 a c := by decide
theorem le7_antisymm : ∀ a b : Fin 7, le7 a b → le7 b a → a = b := by decide
theorem le7_sup_left : ∀ a b : Fin 7, le7 a (sup7 a b) := by decide
theorem le7_sup_right : ∀ a b : Fin 7, le7 b (sup7 a b) := by decide
theorem sup7_le : ∀ a b c : Fin 7, le7 a c → le7 b c → le7 (sup7 a b) c := by decide
theorem inf7_le_left : ∀ a b : Fin 7, le7 (inf7 a b) a := by decide
theorem inf7_le_right : ∀ a b : Fin 7, le7 (inf7 a b) b := by decide
theorem le7_inf : ∀ a b c : Fin 7, le7 a b → le7 a c → le7 a (inf7 b c) := by decide
theorem le7_top : ∀ a : Fin 7, le7 a 6 := by decide
theorem le7_bot : ∀ a : Fin 7, le7 0 a := by decide

instance : Lattice M where
  le := le7
  le_refl := le7_refl
  le_trans := le7_trans
  le_antisymm := le7_antisymm
  sup := sup7
  le_sup_left := le7_sup_left
  le_sup_right := le7_sup_right
  sup_le := sup7_le
  inf := inf7
  inf_le_left := inf7_le_left
  inf_le_right := inf7_le_right
  le_inf := le7_inf

instance : BoundedOrder M where
  top := (6 : Fin 7)
  le_top := le7_top
  bot := (0 : Fin 7)
  bot_le := le7_bot

instance : DecidableLE M := fun (a b : Fin 7) => inferInstanceAs (Decidable (le7 a b))

def x : M := (5 : Fin 7)

def n7 (t : Fin 7) : ℕ := if t.val ≠ 0 ∧ t.val ≠ 5 ∧ t.val ≠ 6 then 1 else 0
def n : M → ℕ := n7

theorem n_le_one (t : M) : n t ≤ 1 := by
  unfold n n7; split <;> omega

theorem x_ne_bot : x ≠ ⊥ := by decide
theorem x_irred : ∀ a b : M, a ⊔ b = x → a = x ∨ b = x := by decide
theorem n_empty : ∀ v t : M, x ≤ v → v ≤ t → n t = 0 := by decide
theorem n_exists : ∀ v : M, ¬ x ≤ v → ∃ t, v ≤ t ∧ n t = 1 := by decide
theorem n_socle : ∀ v t : M, n v = 1 → v ≤ t → n t ≠ 0 → t = v := by decide
theorem dim_gt : ¬ (totalDim n ≤ totalDim (topMult : M → ℕ)) := by decide

section generic
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] [DecidableLE L] [DecidableEq L]

def topIdx (v : L) : Idx topMult v :=
  ⟨⟨⊤, le_top⟩, ⟨0, by simp [topMult]⟩⟩

omit [BoundedOrder L] [Fintype L] [DecidableLE L] [DecidableEq L] in
theorem idx_eq (m : L → ℕ) (v : L) (j j' : Idx m v) (h : j.1.1 = j'.1.1)
    (h1 : m j.1.1 ≤ 1) : j = j' := by
  obtain ⟨⟨t, ht⟩, i⟩ := j
  obtain ⟨⟨t', ht'⟩, i'⟩ := j'
  dsimp only at h h1
  subst h
  have : i = i' := by
    apply Fin.ext
    have h3 : i.val < m t := i.2
    have h4 : i'.val < m t := i'.2
    omega
  subst this
  rfl

omit [Fintype L] [DecidableLE L] in
theorem topIdx_unique (v : L) (j : Idx topMult v) : j = topIdx v := by
  have h2 := j.2.2
  have ht : j.1.1 = ⊤ := by
    by_contra h
    simp [topMult, h] at h2
  apply idx_eq
  · exact ht
  · rw [ht]; simp [topMult]

def diag (K : Type) [Field K] (m : L → ℕ) : Arrow K topMult m where
  atV v :=
    { toFun := fun a _ => a (topIdx v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  commutes := fun _ _ => rfl

end generic

theorem g_kernel (v : M) (a : Idx topMult v → ℚ) :
    (diag ℚ n).atV v a = 0 ↔ x ≤ v ∨ a = 0 := by
  constructor
  · intro h
    by_cases hx : x ≤ v
    · exact Or.inl hx
    · right
      obtain ⟨t, hvt, hnt⟩ := n_exists v hx
      have j : Idx n v := ⟨⟨t, hvt⟩, ⟨0, by show 0 < n t; omega⟩⟩
      have h0 : a (topIdx v) = 0 := congrFun h j
      funext k
      rw [topIdx_unique v k]
      exact h0
  · rintro (hx | ha)
    · funext j
      have := n_empty v j.1.1 hx j.1.2
      have h3 : j.2.val < n j.1.1 := j.2.2
      omega
    · subst ha
      rfl

theorem g_socle : hitsSocle (diag ℚ n) := by
  intro v z hz
  by_cases hv : n v = 1
  · let j0 : Idx n v := ⟨⟨v, le_rfl⟩, ⟨0, by show 0 < n v; omega⟩⟩
    refine ⟨fun _ => z j0, ?_⟩
    funext j
    show z j0 = z j
    congr 1
    apply idx_eq
    · have h2 : j.2.val < n j.1.1 := j.2.2
      exact (n_socle v j.1.1 hv j.1.2 (by omega)).symm
    · exact n_le_one _
  · refine ⟨0, ?_⟩
    funext j
    show (0 : ℚ) = z j
    symm
    apply hz
    intro h
    have h2 : 0 < n j.1.1 := Nat.zero_lt_of_lt j.2.2
    have := n_le_one v
    rw [h] at h2
    omega

end OMA.W_mo_372033

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372033.main) := by
  intro h
  exact OMA.W_mo_372033.dim_gt
    (h ℚ OMA.W_mo_372033.M OMA.W_mo_372033.x OMA.W_mo_372033.x_ne_bot
      OMA.W_mo_372033.x_irred (OMA.W_mo_372033.diag ℚ OMA.W_mo_372033.n)
      (OMA.S_mo_372033.Consecutive.start _ OMA.W_mo_372033.g_kernel OMA.W_mo_372033.g_socle))
