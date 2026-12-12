import OMAStatements.S_mo_22448
import Mathlib

/-!
(1) The projection formula with `x = 1` gives `F_* F^* y = deg(F) y`, hence
`deg_X (F^* y) = deg(F) deg_Y y`; an induction on `k` (for every `Nat`-homogeneous functional)
gives `phi (F^* H^k) = d^k phi (H^k)`.  (2) are immediate consequences.  (3) The custom
binomial is `Nat.choose`, and the Segre powers satisfy Pascal's rule, by induction on `k`.
(4) A sum of squares is nonnegative, and positive when a term is nonzero; the Cremona
identities are ring identities.
-/

open OMA.S_mo_22448 in
theorem OMA.solution : type_of% @OMA.S_mo_22448.main := by
  have hpow : ∀ n k : Nat, natPow n k = n ^ k := by
    intro n k
    induction k with
    | zero => rfl
    | succ k ih =>
      show n * natPow n k = n ^ (k + 1)
      rw [ih, pow_succ, mul_comm]
  have hbin : ∀ n k : Nat, binom n k = n.choose k := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero => rfl
      | succ k => rfl
    | succ n ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        show binom n k + binom n (k + 1) = (n + 1).choose (k + 1)
        rw [ih, ih, Nat.choose_succ_succ']
  have key : ∀ (m : Nat) (X Y : ProjIntersectionRing m) (F : FiniteProjMorphism X Y),
      (F.mapDeg : Int) * projDeg Y = ((natPow F.polyDeg m : Nat) : Int) * projDeg X := by
    intro m X Y F
    have hpp : ∀ y : Y.A, F.push (F.pull y) = Y.natSmul F.mapDeg y := by
      intro y
      have h := F.proj_formula X.one y
      rw [X.one_mul, F.push_one, Y.natSmul_mul, Y.one_mul] at h
      exact h
    have hdeg : ∀ y : Y.A, X.degInt (F.pull y) = (F.mapDeg : Int) * Y.degInt y := by
      intro y
      rw [← F.degInt_push, hpp, Y.degInt_natSmul]
    have hind : ∀ (k : Nat) (φ : X.A → Int),
        (∀ (n : Nat) (x : X.A), φ (X.natSmul n x) = (n : Int) * φ x) →
        φ (F.pull (ringPow Y Y.H k)) =
          ((natPow F.polyDeg k : Nat) : Int) * φ (ringPow X X.H k) := by
      intro k
      induction k with
      | zero =>
        intro φ _
        show φ (F.pull Y.one) = ((1 : Nat) : Int) * φ X.one
        rw [F.pull_one, Nat.cast_one, one_mul]
      | succ k ih =>
        intro φ hφ
        have h2 : φ (X.mul X.H (F.pull (ringPow Y Y.H k))) =
            ((natPow F.polyDeg k : Nat) : Int) * φ (X.mul X.H (ringPow X X.H k)) :=
          ih (fun x => φ (X.mul X.H x)) (fun n x => by
            show φ (X.mul X.H (X.natSmul n x)) = (n : Int) * φ (X.mul X.H x)
            rw [X.mul_natSmul, hφ])
        show φ (F.pull (Y.mul Y.H (ringPow Y Y.H k))) =
          ((F.polyDeg * natPow F.polyDeg k : Nat) : Int) * φ (X.mul X.H (ringPow X X.H k))
        rw [F.pull_mul, F.pull_H, X.natSmul_mul, hφ, h2, Nat.cast_mul]
        ring
    unfold projDeg
    rw [← hdeg, hind m X.degInt X.degInt_natSmul]
  have seg : ∀ (a b k i j : Nat) (hi : i < a + 1) (hj : j < b + 1),
      segrePow a b k ⟨i, hi⟩ ⟨j, hj⟩ = if i + j = k then (k.choose i : Int) else 0 := by
    intro a b k
    induction k with
    | zero =>
      intro i j hi hj
      show (if i = 0 ∧ j = 0 then (1 : Int) else 0) =
        if i + j = 0 then ((Nat.choose 0 i : Nat) : Int) else 0
      by_cases h : i = 0 ∧ j = 0
      · have h1 : i + j = 0 := by omega
        rw [if_pos h, if_pos h1, h.1, Nat.choose_self, Nat.cast_one]
      · have h1 : ¬ (i + j = 0) := by omega
        rw [if_neg h, if_neg h1]
    | succ k ih =>
      intro i j hi hj
      show (if _h : i = 0 then (0 : Int) else segrePow a b k ⟨i - 1, by omega⟩ ⟨j, hj⟩) +
          (if _h : j = 0 then (0 : Int) else segrePow a b k ⟨i, hi⟩ ⟨j - 1, by omega⟩) =
          if i + j = k + 1 then ((k + 1).choose i : Int) else 0
      by_cases hi0 : i = 0
      · by_cases hj0 : j = 0
        · have h0 : ¬ (i + j = k + 1) := by omega
          rw [dif_pos hi0, dif_pos hj0, if_neg h0, add_zero]
        · rw [dif_pos hi0, dif_neg hj0, ih, zero_add]
          subst hi0
          by_cases h : 0 + j = k + 1
          · have h1 : 0 + (j - 1) = k := by omega
            rw [if_pos h, if_pos h1, Nat.choose_zero_right, Nat.choose_zero_right]
          · have h1 : ¬ (0 + (j - 1) = k) := by omega
            rw [if_neg h, if_neg h1]
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [dif_neg hi0, ih, Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.cast_add]
        by_cases hj0 : j = 0
        · rw [dif_pos hj0, add_zero]
          by_cases h : i' + 1 + j = k + 1
          · have h1 : i' + j = k := by omega
            have h2 : i' = k := by omega
            rw [if_pos h, if_pos h1, h2, Nat.choose_succ_self, Nat.cast_zero, add_zero]
          · have h1 : ¬ (i' + j = k) := by omega
            rw [if_neg h, if_neg h1]
        · rw [dif_neg hj0, ih]
          by_cases h : i' + 1 + j = k + 1
          · have h1 : i' + j = k := by omega
            have h2 : i' + 1 + (j - 1) = k := by omega
            rw [if_pos h, if_pos h1, if_pos h2]
          · have h1 : ¬ (i' + j = k) := by omega
            have h2 : ¬ (i' + 1 + (j - 1) = k) := by omega
            rw [if_neg h, if_neg h1, if_neg h2, add_zero]
  have hsum : ∀ (k : Nat) (f : Fin k → Int), (∀ i, 0 ≤ f i) →
      0 ≤ sumInt k f ∧ ((∃ i, 0 < f i) → 0 < sumInt k f) := by
    intro k
    induction k with
    | zero =>
      intro f _
      exact ⟨le_refl _, fun ⟨i, _⟩ => i.elim0⟩
    | succ k ih =>
      intro f hf
      have h := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => hf _)
      have e : sumInt (k + 1) f =
          f 0 + sumInt k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
      rw [e]
      refine ⟨add_nonneg (hf 0) h.1, ?_⟩
      rintro ⟨i, hi⟩
      rcases Fin.eq_zero_or_eq_succ i with h0 | ⟨j, hj⟩
      · rw [h0] at hi
        exact add_pos_of_pos_of_nonneg hi h.1
      · rw [hj] at hi
        exact add_pos_of_nonneg_of_pos (hf 0) (h.2 ⟨j, hi⟩)
  refine ⟨key, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m X Y F hX hY
    have h := key m X Y F
    rw [hX, hY, mul_one, mul_one] at h
    have h' : F.mapDeg = natPow F.polyDeg m := by exact_mod_cast h
    refine ⟨h', fun hm hd => ?_⟩
    rw [h', hpow]
    calc F.polyDeg = F.polyDeg ^ 1 := (pow_one _).symm
      _ < F.polyDeg ^ m := Nat.pow_lt_pow_right hd hm
  · intro m X Y F h1
    have h := key m X Y F
    rw [h1, Nat.cast_one, one_mul] at h
    exact h
  · intro a b k i j
    rw [hbin]
    exact seg a b k i.val j.val i.isLt j.isLt
  · intro a b
    have h := seg a b (a + b) a b (Nat.lt_succ_self a) (Nat.lt_succ_self b)
    rw [if_pos rfl] at h
    rw [hbin]
    exact h
  · have h1 := seg 1 1 2 1 1 (by omega) (by omega)
    have h2 := seg 2 2 4 2 2 (by omega) (by omega)
    rw [if_pos (show 1 + 1 = 2 from rfl)] at h1
    rw [if_pos (show 2 + 2 = 4 from rfl)] at h2
    exact ⟨h1.trans (by decide), h2.trans (by decide)⟩
  · intro k d m
    have h := hsum k (fun i => m i * m i) (fun i => mul_self_nonneg (m i))
    unfold blowupPair
    refine ⟨by linarith [h.1], ?_⟩
    rintro ⟨i, hi⟩
    have h3 := h.2 ⟨i, mul_self_pos.2 hi⟩
    linarith
  · refine ⟨?_, by decide⟩
    intro x y z
    dsimp only [cremonaMap]
    exact ⟨by ring, by ring, by ring⟩
