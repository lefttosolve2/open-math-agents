import OMAStatements.S_arxiv_2306_17816
import Mathlib

open OMA.S_arxiv_2306_17816

theorem qs_add_two (x : ℤ) : quarterSquare (x + 2) = quarterSquare x + x + 1 := by
  unfold quarterSquare
  rw [show (x + 2) ^ 2 = x ^ 2 + (x + 1) * 4 by ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  ring

theorem hs_add_two (x : ℤ) : halfSquare (x + 2) = halfSquare x + 2 * x + 2 := by
  unfold halfSquare
  rw [show (x + 2) ^ 2 = x ^ 2 + (x + 1) * 2 * 2 by ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  ring

theorem qs_hs (x : ℤ) : 2 * quarterSquare x ≤ halfSquare x := by
  unfold quarterSquare halfSquare
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816.main := by
  intro T S hTS
  obtain ⟨tOne, sOne, tTwoZero, tTwoOne, sTwoOne, tZero, sZero, tStep, sStep⟩ := hTS
  have q1 : quarterSquare 1 = 0 := by decide
  have h1 : halfSquare 1 = 0 := by decide
  have q2 : quarterSquare 2 = 1 := by decide
  have h2 : halfSquare 2 = 2 := by decide
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m, ih with
  | 0, _ => intro i hi; omega
  | 1, _ =>
    intro i hi h q
    have hi0 : i = 0 := by omega
    subst hi0
    constructor
    · intro hT
      obtain ⟨rfl, hq⟩ := tOne h q hT
      unfold tRegion
      try simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.cast_succ, zero_add, one_add_one_eq_two] at *
      try simp only [q1, h1] at *
      omega
    · intro hS
      obtain ⟨rfl, hq⟩ := sOne h q hS
      unfold sRegion
      try simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.cast_succ, zero_add, one_add_one_eq_two] at *
      try simp only [q1, h1] at *
      omega
  | 2, _ =>
    have hT21 : ∀ h q, T 2 1 h q → tRegion 2 1 h q := by
      intro h q hT
      have := tTwoOne h q hT
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      unfold tRegion
      try simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.cast_succ, zero_add, one_add_one_eq_two] at *
      try simp only [q2, h2] at *
      omega
    intro i hi h q
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · constructor
      · intro hT
        obtain ⟨rfl, hq⟩ := tTwoZero h q hT
        unfold tRegion
        try simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.cast_succ, zero_add, one_add_one_eq_two] at *
        try simp only [q2, h2] at *
        omega
      · intro hS
        have := hT21 h q (sZero 1 h q hS)
        unfold tRegion at this
        unfold sRegion
        try simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.cast_succ, zero_add, one_add_one_eq_two] at *
        try simp only [q2, h2] at *
        omega
    · constructor
      · intro hT
        exact_mod_cast hT21 h q hT
      · intro hS
        have := sTwoOne h q hS
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
        unfold sRegion
        try simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.cast_succ, zero_add, one_add_one_eq_two] at *
        try simp only [q2, h2] at *
        omega
  | k + 3, ih =>
    -- m = n + 2 with n = k + 1
    have hn : 0 < k + 1 := by omega
    have hqs := qs_add_two ((k : ℤ) + 1)
    have hhs := hs_add_two ((k : ℤ) + 1)
    have hqh := qs_hs ((k : ℤ) + 1 + 2)
    have ihn := ih (k + 1) (by omega)
    have hT : ∀ i, i < k + 3 → ∀ h q, T (k + 1 + 2) i h q → tRegion (k + 1 + 2 : ℕ) i h q := by
      intro i
      induction i with
      | zero =>
        intro _ h q hT
        have hS := tZero (k + 1) h q hn hT
        have r := (ihn (k + 1 - 1) (by omega) h q).2 hS
        unfold sRegion at r
        unfold tRegion
        push_cast at r ⊢
        rw [hqs, hhs]
        omega
      | succ i iih =>
        intro hi h q hT
        rcases tStep (k + 1) i h q hn (by omega) hT with hA | ⟨hlt, hB⟩ | ⟨heq, e, he, hC⟩
        · have r := iih (by omega) h (q - 1) hA
          unfold tRegion at r ⊢
          push_cast at r ⊢
          omega
        · have r := (ihn i hlt _ _).1 hB
          unfold tRegion at r ⊢
          push_cast at r ⊢
          rw [hqs, hhs]
          omega
        · have r := (ihn (k + 1 - 1) (by omega) _ _).1 hC
          unfold tRegion at r ⊢
          push_cast at r ⊢
          rw [hqs, hhs]
          omega
    have hS : ∀ i, i < k + 3 → ∀ h q, S (k + 1 + 2) i h q → sRegion (k + 1 + 2 : ℕ) i h q := by
      intro i
      induction i with
      | zero =>
        intro _ h q hS
        have r := hT (k + 2) (by omega) h q (sZero (k + 2) h q hS)
        unfold tRegion at r
        unfold sRegion
        push_cast at r ⊢
        omega
      | succ i iih =>
        intro hi h q hS
        rcases sStep (k + 1) i h q hn (by omega) hS with hA | ⟨hpos, hB⟩ | ⟨heq, e, he, hC⟩
        · have r := iih (by omega) h (q - 1) hA
          unfold sRegion at r ⊢
          push_cast at r ⊢
          omega
        · have r := (ihn (i - 1) (by omega) _ _).2 hB
          unfold sRegion at r ⊢
          push_cast at r ⊢
          rw [hqs]
          omega
        · subst heq
          have r := (ihn 0 (by omega) _ _).2 hC
          unfold sRegion at r ⊢
          push_cast at r ⊢
          rw [hqs, hhs]
          omega
    intro i hi h q
    exact ⟨hT i hi h q, hS i hi h q⟩
