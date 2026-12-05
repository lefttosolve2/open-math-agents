import OMAStatements.S_mo_378452
import Mathlib

/-!
Using only the axioms of Q, any element added to something giving a numeral is a numeral, and so is
any element whose square is a numeral. Hence every representation of a numeral as a sum of two
squares in a model of Q comes from one in ℕ, and the second part is the two-squares theorem.
-/

open OMA.S_mo_378452 in
theorem OMA.solution : type_of% @OMA.S_mo_378452.main := by
  intro Q n
  have L0 : ∀ a b : ℕ, num Q a = num Q b → a = b := by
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
      | succ b => exact congrArg (· + 1) (ih b (Q.inj h))
  have L1 : ∀ (k : ℕ) (x b : Q.M), Q.add x b = num Q k → ∃ m, b = num Q m := by
    intro k
    induction k with
    | zero =>
      intro x b h
      rcases Q.pred b with hb | ⟨b', rfl⟩
      · exact ⟨0, hb⟩
      · rw [Q.asu] at h
        exact absurd h (Q.nz _)
    | succ k ih =>
      intro x b h
      rcases Q.pred b with hb | ⟨b', rfl⟩
      · exact ⟨0, hb⟩
      · rw [Q.asu] at h
        obtain ⟨m, hm⟩ := ih x b' (Q.inj h)
        exact ⟨m + 1, by rw [hm]; rfl⟩
  have L2 : ∀ (m k : ℕ) (x : Q.M), Q.add x (num Q m) = num Q k → ∃ j, x = num Q j ∧ j + m = k := by
    intro m
    induction m with
    | zero =>
      intro k x h
      rw [show num Q 0 = Q.zero from rfl, Q.az] at h
      exact ⟨k, h, rfl⟩
    | succ m ih =>
      intro k x h
      rw [show num Q (m + 1) = Q.succ (num Q m) from rfl, Q.asu] at h
      cases k with
      | zero => exact absurd h (Q.nz _)
      | succ k =>
        obtain ⟨j, hj, hjk⟩ := ih k x (Q.inj h)
        exact ⟨j, hj, by omega⟩
  have L3 : ∀ a b : ℕ, Q.add (num Q a) (num Q b) = num Q (a + b) := by
    intro a b
    induction b with
    | zero => exact Q.az _
    | succ b ih =>
      rw [show num Q (b + 1) = Q.succ (num Q b) from rfl, Q.asu, ih]
      rfl
  have L4 : ∀ a b : ℕ, Q.mul (num Q a) (num Q b) = num Q (a * b) := by
    intro a b
    induction b with
    | zero => exact Q.mz _
    | succ b ih =>
      rw [show num Q (b + 1) = Q.succ (num Q b) from rfl, Q.msu, ih, L3, Nat.mul_succ]
  have L5 : ∀ (j : ℕ) (x : Q.M), Q.mul x x = num Q j → ∃ a, x = num Q a := by
    intro j x h
    rcases Q.pred x with hx | ⟨x', rfl⟩
    · exact ⟨0, hx⟩
    · rw [Q.msu] at h
      exact L1 j _ _ h
  have P1 : ∀ x y, represents Q n x y → ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a ^ 2 + b ^ 2 = n := by
    intro x y h
    have h' : Q.add (Q.mul x x) (Q.mul y y) = num Q n := h
    obtain ⟨m, hm⟩ := L1 n _ _ h'
    rw [hm] at h'
    obtain ⟨j, hj, hjm⟩ := L2 m n _ h'
    obtain ⟨a, rfl⟩ := L5 j x hj
    obtain ⟨b, rfl⟩ := L5 m y hm
    rw [L4] at hj hm
    have ha := L0 _ _ hj
    have hb := L0 _ _ hm
    refine ⟨a, b, rfl, rfl, ?_⟩
    rw [sq, sq]
    omega
  refine ⟨P1, ⟨?_, ?_⟩⟩
  · rintro ⟨x, y, h⟩
    obtain ⟨a, b, -, -, hab⟩ := P1 x y h
    exact Nat.eq_sq_add_sq_iff.mp ⟨a, b, hab.symm⟩
  · intro hP
    obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_iff.mpr hP
    refine ⟨num Q a, num Q b, ?_⟩
    show Q.add (Q.mul (num Q a) (num Q a)) (Q.mul (num Q b) (num Q b)) = num Q n
    rw [L4, L4, L3, hab, sq, sq]
