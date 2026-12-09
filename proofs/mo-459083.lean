import OMAStatements.S_mo_459083

open OMA.S_mo_459083

lemma pow_two_mod (n : ℕ) : (2 : ZMod 3) ^ n = 2 ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul]
  have : (2 : ZMod 3) ^ 6 = 1 := by decide
  rw [this, one_pow, one_mul]

lemma cast_mod (n : ℕ) : ((n : ℕ) : ZMod 3) = ((n % 6 : ℕ) : ZMod 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 6]
  push_cast
  have : (6 : ZMod 3) = 0 := by decide
  rw [this, zero_mul, zero_add]

lemma aux_big (n k : ℕ) (hk : k = 3) (f : Fin k → ℕ)
    (hf : ∀ i, f i = ([n + 1, 2 * n, 2 ^ n] : List ℕ).getD i 0) :
    Function.Bijective (fun i : Fin k => ((f i : ℕ) : ZMod k)) ↔ (n % 6 = 3 ∨ n % 6 = 5) := by
  subst hk
  have key : ∀ i : Fin 3, ((f i : ℕ) : ZMod 3) =
      (![((n % 6 : ℕ) : ZMod 3) + 1, 2 * ((n % 6 : ℕ) : ZMod 3), 2 ^ (n % 6)] : Fin 3 → ZMod 3) i := by
    intro i
    rw [hf]
    have h1 := cast_mod n
    have h2 := pow_two_mod n
    fin_cases i <;> simp [h1, h2]
  have hfun : (fun i : Fin 3 => ((f i : ℕ) : ZMod 3)) =
      (![((n % 6 : ℕ) : ZMod 3) + 1, 2 * ((n % 6 : ℕ) : ZMod 3), 2 ^ (n % 6)] : Fin 3 → ZMod 3) :=
    funext key
  rw [hfun, Fintype.bijective_iff_injective_and_card]
  have hc : Fintype.card (Fin 3) = Fintype.card (ZMod 3) := by simp
  simp only [hc, and_true]
  have hr : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize n % 6 = r at hr ⊢
  interval_cases r <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_459083.main := by
  intro n hn
  by_cases h3 : n = 3
  · subst h3
    change Function.Bijective (fun i : Fin 5 =>
      ((([4, 6, 8, 12, 20] : List ℕ).getD i 0 : ℕ) : ZMod 5)) ↔ _
    have : Function.Bijective (fun i : Fin 5 =>
        ((([4, 6, 8, 12, 20] : List ℕ).getD i 0 : ℕ) : ZMod 5)) := by decide
    exact iff_of_true this (Or.inl rfl)
  by_cases h4 : n = 4
  · subst h4
    change Function.Bijective (fun i : Fin 6 =>
      ((([5, 8, 16, 24, 120, 600] : List ℕ).getD i 0 : ℕ) : ZMod 6)) ↔ _
    have : ¬ Function.Bijective (fun i : Fin 6 =>
        ((([5, 8, 16, 24, 120, 600] : List ℕ).getD i 0 : ℕ) : ZMod 6)) := by decide
    exact iff_of_false this (by omega)
  · have hk : numPolytopes n = 3 := by simp [numPolytopes, h3, h4]
    exact aux_big n (numPolytopes n) hk (facets n) (fun i => by simp [facets, h3, h4])
