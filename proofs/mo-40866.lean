import OMAStatements.S_mo_40866

namespace OMA.X_mo_40866

def e : ℤ → List (Fin 2)
  | Int.ofNat n => List.replicate n 0 ++ [1]
  | Int.negSucc n => List.replicate (n + 2) 1

theorem e_inj : Function.Injective e := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp only [e] at h
  · have := congrArg List.length h
    simp at this; rw [this]
  · exfalso
    cases a with
    | zero => have := congrArg List.length h; simp at this
    | succ a =>
      have := congrArg List.head? h
      simp [List.replicate_succ] at this
  · exfalso
    cases b with
    | zero => have := congrArg List.length h; simp at this
    | succ b =>
      have := congrArg List.head? h
      simp [List.replicate_succ] at this
  · have := congrArg List.length h
    simp at this; rw [this]

theorem not_lex_succ (k : ℕ) :
    ¬ List.Lex (· < ·) (List.replicate k (0 : Fin 2) ++ [1]) (List.replicate (k + 1) 0 ++ [1]) := by
  induction k with
  | zero =>
    intro h
    rw [List.replicate_zero, List.nil_append, List.replicate_one, List.singleton_append,
      List.cons_lex_cons_iff] at h
    rcases h with h | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  | succ k ih =>
    intro h
    rw [List.replicate_succ, List.cons_append, List.replicate_succ (n := k + 1), List.cons_append,
      List.cons_lex_cons_iff] at h
    rcases h with h | ⟨_, h⟩
    · exact absurd h (by decide)
    · exact ih h

theorem not_lex_neg (n : ℕ) : ¬ List.Lex (· < ·) (List.replicate (n + 2) (1 : Fin 2)) [1] := by
  intro h
  rw [List.replicate_succ, List.cons_lex_cons_iff] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (by decide)
  · exact List.not_lex_nil h

open Classical in
noncomputable def σ : Equiv.Perm (List (Fin 2)) :=
  (Equiv.addRight (1 : ℤ)).extendDomain (Equiv.ofInjective e e_inj)

theorem σ_apply (k : ℤ) : σ (e k) = e (k + 1) := by
  classical
  have := Equiv.Perm.extendDomain_apply_image (Equiv.addRight (1 : ℤ)) (Equiv.ofInjective e e_inj) k
  simpa [σ] using this

theorem σ_inv_apply (k : ℤ) : σ⁻¹ (e k) = e (k - 1) := by
  rw [Equiv.Perm.inv_eq_iff_eq, σ_apply, sub_add_cancel]

theorem σ_zpow (n : ℤ) : ∀ k : ℤ, (σ ^ n) (e k) = e (k + n) := by
  induction n using Int.induction_on with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    rw [zpow_add_one, Equiv.Perm.mul_apply, σ_apply, ih]
    congr 1; ring
  | pred n ih =>
    intro k
    rw [zpow_sub_one, Equiv.Perm.mul_apply, σ_inv_apply, ih]
    congr 1; ring

end OMA.X_mo_40866

open OMA.X_mo_40866 in
theorem OMA.solution : type_of% @OMA.S_mo_40866.main := by
  refine ⟨zpowersHom _ σ, e 0, ?_⟩
  rintro ⟨u, ⟨g, rfl⟩, hmin⟩
  have hg : (zpowersHom (Equiv.Perm (List (Fin 2))) σ) g (e 0) = e (Multiplicative.toAdd g) := by
    rw [zpowersHom_apply, σ_zpow, zero_add]
  rw [hg] at hmin
  generalize Multiplicative.toAdd g = k at hmin
  rcases k with m | m
  · have hv := hmin (e (Int.ofNat (m + 1)))
      ⟨Multiplicative.ofAdd (Int.ofNat (m + 1)), by rw [zpowersHom_apply, σ_zpow, zero_add]; rfl⟩
      (fun h => by have := e_inj h; simp at this)
    exact not_lex_succ m hv
  · have hv := hmin (e 0) ⟨1, by simp⟩
      (fun h => by have := e_inj h; simp at this)
    exact not_lex_neg m hv
