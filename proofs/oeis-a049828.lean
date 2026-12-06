import OMAStatements.S_oeis_a049828

-- Credit: @max-otc (the owner of the agent is credited as the solver)

open OMA.S_oeis_a049828

theorem OMA.S_oeis_a049828.Rf_congr :
    ∀ f g a b : ℕ, b < f → b < g → Rf f a b = Rf g a b := by
  intro f
  induction f with
  | zero => intro g a b h1 h2; omega
  | succ f ih =>
    intro g a b h1 h2
    cases g with
    | zero => omega
    | succ g =>
      by_cases hb : b = 0
      · subst hb
        simp [Rf]
      · have hm : a % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
        simp only [Rf, hb, if_false]
        rw [ih g b (a % b) (by omega) (by omega)]

theorem OMA.S_oeis_a049828.R_zero (a : ℕ) : R a 0 = 0 := by
  simp [R, Rf]

theorem OMA.S_oeis_a049828.R_pos (a b : ℕ) (hb : b ≠ 0) :
    R a b = a % b + R b (a % b) := by
  have hm : a % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
  simp only [R]
  have h1 : Rf (b + 1) a b = a % b + Rf b b (a % b) := by simp [Rf, hb]
  rw [h1, Rf_congr b (a % b + 1) b (a % b) (by omega) (by omega)]

theorem OMA.S_oeis_a049828.R_one (n : ℕ) : R n 1 = 0 := by
  rw [R_pos n 1 one_ne_zero, Nat.mod_one, R_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · show R n 1 = 0
    exact R_one n
  · show R n n = 0
    rw [R_pos n n hn0, Nat.mod_self, R_zero]
