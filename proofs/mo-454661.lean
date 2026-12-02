import OMAStatements.S_mo_454661

private abbrev a : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 1
private abbrev b : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private def act (w : List Bool) (x : Fin 4) : Fin 4 :=
  w.foldr (fun t y => if t then a y else b y) x

private def words : List (List Bool) := [[],
  [false],
  [true],
  [true, false],
  [false, true],
  [true, true],
  [false, true, false],
  [true, true, false],
  [true, false, true],
  [false, true, true],
  [true, true, false, true],
  [true, false, true, true]]

private theorem orbit : ∀ x y u v : Fin 4, (x = y ↔ u = v) →
    ∃ w ∈ words, act w x = u ∧ act w y = v := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_454661.main := by
  have allPerms (R : Fin 4 → Fin 4 → Prop)
      (ha : ∀ x y, R x y → R (a x) (a y))
      (hb : ∀ x y, R x y → R (b x) (b y))
      (f : Equiv.Perm (Fin 4)) (x y : Fin 4) (h : R x y) : R (f x) (f y) := by
    obtain ⟨w, _, hwx, hwy⟩ := orbit x y (f x) (f y) ⟨congrArg f, fun he => f.injective he⟩
    rw [← hwx, ← hwy]
    clear hwx hwy ‹w ∈ words›
    induction w with
    | nil => exact h
    | cons t w ih =>
      cases t
      · exact hb _ _ ih
      · exact ha _ _ ih
  refine ⟨allPerms, ?_⟩
  intro h
  let H : Subgroup (Equiv.Perm (Fin 4)) := Equiv.Perm.sign.ker
  obtain ⟨R, hR⟩ := h 4 H
  have ha : a ∈ H := by
    change Equiv.Perm.sign a = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1), neg_mul_neg, one_mul]
  have hb : b ∈ H := by
    change Equiv.Perm.sign b = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3), neg_mul_neg, one_mul]
  have hodd := (hR (Equiv.swap 0 1)).2 (allPerms R ((hR a).1 ha) ((hR b).1 hb) _)
  change Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = 1 at hodd
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)] at hodd
  exact (by decide : (-1 : ℤˣ) ≠ 1) hodd
