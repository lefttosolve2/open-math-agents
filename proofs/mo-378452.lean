import OMAStatements.S_mo_378452
open OMA.S_mo_378452
namespace OMAAux_S_mo_378452
lemma num_add (Q : QModel) (a b : ℕ) : Q.add (num Q a) (num Q b) = num Q (a + b) := by
  induction b with
  | zero => exact Q.az _
  | succ b ih =>
    show Q.add (num Q a) (Q.succ (num Q b)) = Q.succ (num Q (a + b))
    rw [Q.asu, ih]

lemma num_mul (Q : QModel) (a b : ℕ) : Q.mul (num Q a) (num Q b) = num Q (a * b) := by
  induction b with
  | zero => exact Q.mz _
  | succ b ih =>
    show Q.mul (num Q a) (Q.succ (num Q b)) = num Q (a * b + a)
    rw [Q.msu, ih, num_add]

lemma num_inj (Q : QModel) : ∀ a b : ℕ, num Q a = num Q b → a = b := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => exact absurd h.symm (Q.nz _)
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact absurd h (Q.nz _)
    | succ b => rw [ih b (Q.inj h)]

lemma split_add (Q : QModel) : ∀ (n : ℕ) (u v : Q.M), Q.add u v = num Q n →
    ∃ a b : ℕ, u = num Q a ∧ v = num Q b ∧ a + b = n := by
  intro n
  induction n with
  | zero =>
    intro u v h
    rcases Q.pred v with rfl | ⟨w, rfl⟩
    · rw [Q.az] at h
      exact ⟨0, 0, h, rfl, rfl⟩
    · rw [Q.asu] at h
      exact absurd h (Q.nz _)
  | succ n ih =>
    intro u v h
    rcases Q.pred v with rfl | ⟨w, rfl⟩
    · rw [Q.az] at h
      exact ⟨n+1, 0, h, rfl, rfl⟩
    · rw [Q.asu] at h
      obtain ⟨a, b, h1, h2, h3⟩ := ih u w (Q.inj h)
      exact ⟨a, b+1, h1, by rw [h2]; rfl, by omega⟩

lemma sq_std (Q : QModel) (x : Q.M) (A : ℕ) (h : Q.mul x x = num Q A) : ∃ a, x = num Q a := by
  rcases Q.pred x with h0 | ⟨w, hw⟩
  · exact ⟨0, h0⟩
  · have h1 : Q.mul x x = Q.succ (Q.add (Q.mul x w) w) :=
      calc Q.mul x x = Q.mul x (Q.succ w) := congrArg (Q.mul x) hw
        _ = Q.add (Q.mul x w) x := Q.msu _ _
        _ = Q.add (Q.mul x w) (Q.succ w) := congrArg (Q.add (Q.mul x w)) hw
        _ = Q.succ (Q.add (Q.mul x w) w) := Q.asu _ _
    rw [h1] at h
    cases A with
    | zero => exact absurd h (Q.nz _)
    | succ A =>
      obtain ⟨a, b, _, h3, _⟩ := split_add Q A _ _ (Q.inj h)
      exact ⟨b+1, by rw [hw, h3]; rfl⟩
theorem main_aux : ∀ (Q : QModel) (n : ℕ),
    (∀ x y, represents Q n x y → ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a^2 + b^2 = n) ∧
    ((∃ x y, represents Q n x y) ↔ ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n))  := by
  intro Q n
  have first : ∀ x y, represents Q n x y → ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a^2 + b^2 = n := by
    intro x y h
    obtain ⟨A, B, hA, hB, _⟩ := split_add Q n _ _ h
    obtain ⟨a, ha⟩ := sq_std Q x A hA
    obtain ⟨b, hb⟩ := sq_std Q y B hB
    refine ⟨a, b, ha, hb, ?_⟩
    unfold represents at h
    rw [ha, hb, num_mul, num_mul, num_add] at h
    rw [pow_two, pow_two]
    exact num_inj Q _ _ h
  refine ⟨first, ?_⟩
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨a, b, _, _, h3⟩ := first x y h
    exact ⟨a, b, h3.symm⟩
  · rintro ⟨a, b, h⟩
    refine ⟨num Q a, num Q b, ?_⟩
    unfold represents
    rw [num_mul, num_mul, num_add, h, pow_two, pow_two]
end OMAAux_S_mo_378452

theorem OMA.solution : type_of% @OMA.S_mo_378452.main := by exact @OMAAux_S_mo_378452.main_aux
