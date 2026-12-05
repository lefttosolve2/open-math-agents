import OMAStatements.S_mo_184381
import Mathlib

/-!
Count words by their first letter: `words (n+1)` is the four copies of `words n` prefixed by
`0, 1, 2, 3`. This gives `|words n| = 4^n`, the survival count equals `C n x` by induction, and
the hitting count at time `n+1` plus `C (n+1) x` equals `4 * C n x` (also by induction on `n`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_184381.main := by
  have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hw : ∀ n, OMA.S_mo_184381.words (n+1) =
      (OMA.S_mo_184381.words n).map (List.cons 0) ++ ((OMA.S_mo_184381.words n).map (List.cons 1) ++
      ((OMA.S_mo_184381.words n).map (List.cons 2) ++ (OMA.S_mo_184381.words n).map (List.cons 3))) := by
    intro n
    rw [show OMA.S_mo_184381.words (n+1) = (List.finRange 4).flatMap
      (fun s => (OMA.S_mo_184381.words n).map (List.cons s)) from rfl, h4]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hlen : ∀ n, (OMA.S_mo_184381.words n).length = 4 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hw]
      simp only [List.length_append, List.length_map, ih]
      ring
  have hcount : ∀ (p : List (Fin 4) → Bool) n, (OMA.S_mo_184381.words (n+1)).countP p =
      (OMA.S_mo_184381.words n).countP (fun w => p (0 :: w)) +
      (OMA.S_mo_184381.words n).countP (fun w => p (1 :: w)) +
      (OMA.S_mo_184381.words n).countP (fun w => p (2 :: w)) +
      (OMA.S_mo_184381.words n).countP (fun w => p (3 :: w)) := by
    intro p n
    rw [hw]
    simp only [List.countP_append, List.countP_map, Function.comp_def]
    omega
  have hCs : ∀ n x, OMA.S_mo_184381.C (n+1) x = if OMA.S_mo_184381.quadrant x then 0 else
      OMA.S_mo_184381.C n (OMA.S_mo_184381.step x 0) + OMA.S_mo_184381.C n (OMA.S_mo_184381.step x 1) +
      OMA.S_mo_184381.C n (OMA.S_mo_184381.step x 2) + OMA.S_mo_184381.C n (OMA.S_mo_184381.step x 3) :=
    fun _ _ => rfl
  have hC0' : ∀ x, OMA.S_mo_184381.C 0 x = if OMA.S_mo_184381.quadrant x then 0 else 1 :=
    fun _ => rfl
  have hS : ∀ n x, (OMA.S_mo_184381.words n).countP (OMA.S_mo_184381.safe x) =
      OMA.S_mo_184381.C n x := by
    intro n
    induction n with
    | zero =>
      intro x
      cases hq : OMA.S_mo_184381.quadrant x <;>
        simp [OMA.S_mo_184381.words, OMA.S_mo_184381.safe, hC0', hq]
    | succ n ih =>
      intro x
      rw [hcount, hCs]
      cases hq : OMA.S_mo_184381.quadrant x <;> simp [OMA.S_mo_184381.safe, hq, ih]
  have hH0 : ∀ x, (OMA.S_mo_184381.words 0).countP (OMA.S_mo_184381.hitAt x) =
      if OMA.S_mo_184381.quadrant x then 1 else 0 := by
    intro x
    cases hq : OMA.S_mo_184381.quadrant x <;>
      simp [OMA.S_mo_184381.words, OMA.S_mo_184381.hitAt, hq]
  have hHrec : ∀ n x, (OMA.S_mo_184381.words (n+1)).countP (OMA.S_mo_184381.hitAt x) =
      if OMA.S_mo_184381.quadrant x then 0 else
      (OMA.S_mo_184381.words n).countP (OMA.S_mo_184381.hitAt (OMA.S_mo_184381.step x 0)) +
      (OMA.S_mo_184381.words n).countP (OMA.S_mo_184381.hitAt (OMA.S_mo_184381.step x 1)) +
      (OMA.S_mo_184381.words n).countP (OMA.S_mo_184381.hitAt (OMA.S_mo_184381.step x 2)) +
      (OMA.S_mo_184381.words n).countP (OMA.S_mo_184381.hitAt (OMA.S_mo_184381.step x 3)) := by
    intro n x
    rw [hcount]
    cases hq : OMA.S_mo_184381.quadrant x <;> simp [OMA.S_mo_184381.hitAt, hq]
  have hC0 : ∀ y, (OMA.S_mo_184381.words 0).countP (OMA.S_mo_184381.hitAt y) +
      OMA.S_mo_184381.C 0 y = 1 := by
    intro y
    rw [hH0, hC0']
    split_ifs <;> rfl
  have hsum : ∀ n x, (OMA.S_mo_184381.words (n+1)).countP (OMA.S_mo_184381.hitAt x) +
      OMA.S_mo_184381.C (n+1) x = 4 * OMA.S_mo_184381.C n x := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [hHrec 0 x, hCs 0 x, hC0' x]
      have h0 := hC0 (OMA.S_mo_184381.step x 0)
      have h1 := hC0 (OMA.S_mo_184381.step x 1)
      have h2 := hC0 (OMA.S_mo_184381.step x 2)
      have h3 := hC0 (OMA.S_mo_184381.step x 3)
      split_ifs <;> omega
    | succ n ih =>
      intro x
      rw [hHrec (n+1) x, hCs (n+1) x, hCs n x]
      have h0 := ih (OMA.S_mo_184381.step x 0)
      have h1 := ih (OMA.S_mo_184381.step x 1)
      have h2 := ih (OMA.S_mo_184381.step x 2)
      have h3 := ih (OMA.S_mo_184381.step x 3)
      split_ifs <;> omega
  intro n x
  refine ⟨?_, ?_, ?_⟩
  · rw [OMA.S_mo_184381.survivalProbability, hS, hlen, Nat.cast_pow, Nat.cast_ofNat]
  · rw [OMA.S_mo_184381.hittingProbability, hH0, hlen]
    cases OMA.S_mo_184381.quadrant x <;> simp
  · rw [OMA.S_mo_184381.hittingProbability, hlen]
    have h' : ((OMA.S_mo_184381.words (n+1)).countP (OMA.S_mo_184381.hitAt x) : ℚ) +
        (OMA.S_mo_184381.C (n+1) x : ℚ) = 4 * (OMA.S_mo_184381.C n x : ℚ) := by
      exact_mod_cast hsum n x
    rw [eq_sub_of_add_eq h', Nat.cast_pow, Nat.cast_ofNat]
    ring
