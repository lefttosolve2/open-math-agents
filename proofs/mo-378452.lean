import OMAStatements.S_mo_378452
import Mathlib

open OMA.S_mo_378452

theorem mo378452_num_inj (Q : QModel) : ∀ a b : ℕ, num Q a = num Q b → a = b := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b =>
      have h' : Q.succ (num Q b) = Q.zero := h.symm
      exact absurd h' (Q.nz _)
  | succ a ih =>
    intro b h
    cases b with
    | zero =>
      have h' : Q.succ (num Q a) = Q.zero := h
      exact absurd h' (Q.nz _)
    | succ b =>
      have h' : Q.succ (num Q a) = Q.succ (num Q b) := h
      exact congrArg Nat.succ (ih b (Q.inj h'))

theorem mo378452_add (Q : QModel) (a : ℕ) :
    ∀ b : ℕ, Q.add (num Q a) (num Q b) = num Q (a + b) := by
  intro b
  induction b with
  | zero => exact Q.az _
  | succ b ih =>
    show Q.add (num Q a) (Q.succ (num Q b)) = Q.succ (num Q (a + b))
    rw [Q.asu, ih]

theorem mo378452_mul (Q : QModel) (a : ℕ) :
    ∀ b : ℕ, Q.mul (num Q a) (num Q b) = num Q (a * b) := by
  intro b
  induction b with
  | zero => exact Q.mz _
  | succ b ih =>
    show Q.mul (num Q a) (Q.succ (num Q b)) = num Q (a * (b + 1))
    rw [Q.msu, ih, mo378452_add, Nat.mul_succ]

theorem mo378452_add_std (Q : QModel) : ∀ (n : ℕ) (x y : Q.M), Q.add x y = num Q n →
    ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a + b = n := by
  intro n
  induction n with
  | zero =>
    intro x y h
    rcases Q.pred y with hy | ⟨y', hy⟩
    · subst hy
      rw [Q.az] at h
      exact ⟨0, 0, h, rfl, rfl⟩
    · subst hy
      rw [Q.asu] at h
      have h' : Q.succ (Q.add x y') = Q.zero := h
      exact absurd h' (Q.nz _)
  | succ m ih =>
    intro x y h
    rcases Q.pred y with hy | ⟨y', hy⟩
    · subst hy
      rw [Q.az] at h
      exact ⟨m + 1, 0, h, rfl, rfl⟩
    · subst hy
      rw [Q.asu] at h
      have h' : Q.succ (Q.add x y') = Q.succ (num Q m) := h
      obtain ⟨a, b, hx, hy, hab⟩ := ih x y' (Q.inj h')
      refine ⟨a, b + 1, hx, ?_, by omega⟩
      rw [hy]
      rfl

theorem mo378452_sq_std (Q : QModel) (n : ℕ) (x : Q.M) (h : Q.mul x x = num Q n) :
    ∃ a : ℕ, x = num Q a := by
  rcases Q.pred x with hx | ⟨x', hx⟩
  · exact ⟨0, hx⟩
  · have h2 : Q.add (Q.mul x x') x = num Q n := by
      rw [← Q.msu, ← hx]
      exact h
    obtain ⟨a, b, -, hb, -⟩ := mo378452_add_std Q n _ _ h2
    exact ⟨b, hb⟩

theorem OMA.solution : type_of% @OMA.S_mo_378452.main := by
  intro Q n
  have part1 : ∀ x y, represents Q n x y →
      ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a ^ 2 + b ^ 2 = n := by
    intro x y h
    unfold represents at h
    obtain ⟨a₀, b₀, hx2, hy2, hab⟩ := mo378452_add_std Q n _ _ h
    obtain ⟨a, ha⟩ := mo378452_sq_std Q a₀ x hx2
    obtain ⟨b, hb⟩ := mo378452_sq_std Q b₀ y hy2
    refine ⟨a, b, ha, hb, ?_⟩
    rw [ha, mo378452_mul] at hx2
    rw [hb, mo378452_mul] at hy2
    have h1 := mo378452_num_inj Q _ _ hx2
    have h2 := mo378452_num_inj Q _ _ hy2
    rw [sq, sq, h1, h2]
    exact hab
  refine ⟨part1, Iff.trans ?_ Nat.eq_sq_add_sq_iff⟩
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨a, b, -, -, hab⟩ := part1 x y h
    exact ⟨a, b, hab.symm⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨num Q a, num Q b, ?_⟩
    have hn : a * a + b * b = n := by rw [hab]; ring
    unfold represents
    rw [mo378452_mul, mo378452_mul, mo378452_add, hn]
