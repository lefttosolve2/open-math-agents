import OMAStatements.S_oeis_a049828

-- Credit: @max-otc (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a049828

theorem aux_zero (f a : ℕ) : euclAux f a 0 = 0 := by
  cases f <;> simp [euclAux]

theorem aux_succ (f a b : ℕ) (hb : b ≠ 0) :
    euclAux (f+1) a b = a % b + euclAux f b (a % b) := by
  simp [euclAux, hb]

theorem aux_fuel : ∀ (f g a b : ℕ), b ≤ f → b ≤ g → euclAux f a b = euclAux g a b := by
  intro f
  induction f with
  | zero =>
    intro g a b hf _
    have h0 : b = 0 := by omega
    subst h0
    exact (aux_zero 0 a).trans (aux_zero g a).symm
  | succ f ih =>
    intro g a b hf hg
    rcases Nat.eq_zero_or_pos b with h0 | hb
    · subst h0
      exact (aux_zero _ _).trans (aux_zero _ _).symm
    · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      have hb0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb
      have hr : a % b < b := Nat.mod_lt _ hb
      rw [aux_succ f a b hb0, aux_succ g' a b hb0,
        ih g' b (a % b) (Nat.le_of_lt_succ (lt_of_lt_of_le hr hf))
          (Nat.le_of_lt_succ (lt_of_lt_of_le hr hg))]

theorem eucl_zero (a : ℕ) : eucl a 0 = 0 := by
  unfold eucl
  exact aux_zero 0 a

theorem eucl_succ (a b : ℕ) :
    eucl a (b+1) = a % (b+1) + eucl (b+1) (a % (b+1)) := by
  have hr : a % (b+1) < b+1 := Nat.mod_lt _ (Nat.succ_pos b)
  unfold eucl
  rw [aux_succ b a (b+1) (Nat.succ_ne_zero b),
    aux_fuel b (a % (b+1)) (b+1) (a % (b+1)) (Nat.le_of_lt_succ hr) (le_refl _)]

end OMA.S_oeis_a049828

theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  intro n
  cases n with
  | zero => exact OMA.S_oeis_a049828.eucl_zero 0
  | succ m =>
    rw [OMA.S_oeis_a049828.eucl_succ, Nat.mod_self, OMA.S_oeis_a049828.eucl_zero] <;> simp
