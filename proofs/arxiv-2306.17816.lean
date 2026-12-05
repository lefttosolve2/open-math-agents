import OMAStatements.S_arxiv_2306_17816
import Mathlib

open OMA.S_arxiv_2306_17816

theorem OMA.aux_Q (n : ℕ) :
    quarterSquare ((n + 2 : ℕ) : ℤ) = quarterSquare (n : ℤ) + n + 1 := by
  unfold quarterSquare
  have e : ((n + 2 : ℕ) : ℤ) ^ 2 = (n : ℤ) ^ 2 + 4 * n + 4 := by push_cast; ring
  rw [e]
  generalize (n : ℤ) ^ 2 = N
  omega

theorem OMA.aux_H (n : ℕ) :
    halfSquare ((n + 2 : ℕ) : ℤ) = halfSquare (n : ℤ) + 2 * n + 2 := by
  unfold halfSquare
  have e : ((n + 2 : ℕ) : ℤ) ^ 2 = (n : ℤ) ^ 2 + 4 * n + 4 := by push_cast; ring
  rw [e]
  generalize (n : ℤ) ^ 2 = N
  omega

theorem OMA.aux_HQ (m : ℤ) : 2 * quarterSquare m ≤ halfSquare m := by
  unfold quarterSquare halfSquare
  generalize m ^ 2 = N
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816.main := by
  intro T S hs
  have key : ∀ n : ℕ, ∀ i : ℕ, i < n → ∀ h q : ℤ,
      (T n i h q → tRegion n i h q) ∧ (S n i h q → sRegion n i h q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain rfl | rfl | rfl | hn3 : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
      · intro i hi
        omega
      · intro i hi h q
        obtain rfl : i = 0 := by omega
        constructor
        · intro hT
          obtain ⟨rfl, rfl | rfl⟩ := hs.tOne h q hT <;>
            norm_num [tRegion, quarterSquare, halfSquare]
        · intro hS
          obtain ⟨rfl, rfl | rfl⟩ := hs.sOne h q hS <;>
            norm_num [sRegion, quarterSquare, halfSquare]
      · intro i hi h q
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · constructor
          · intro hT
            obtain ⟨rfl, rfl | rfl⟩ := hs.tTwoZero h q hT <;>
              norm_num [tRegion, quarterSquare, halfSquare]
          · intro hS
            have hT : T 2 1 h q := hs.sZero 1 h q hS
            have hmem := hs.tTwoOne h q hT
            simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              norm_num [sRegion, quarterSquare, halfSquare]
        · constructor
          · intro hT
            have hmem := hs.tTwoOne h q hT
            simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              norm_num [tRegion, quarterSquare, halfSquare]
          · intro hS
            have hmem := hs.sTwoOne h q hS
            simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              norm_num [sRegion, quarterSquare, halfSquare]
      · obtain ⟨m, rfl, hm⟩ : ∃ m, n = m + 2 ∧ 0 < m := ⟨n - 2, by omega, by omega⟩
        have P := ih m (by omega)
        have hQ := OMA.aux_Q m
        have hH := OMA.aux_H m
        have hHQ := OMA.aux_HQ ((m + 2 : ℕ) : ℤ)
        have A : ∀ i : ℕ, i < m + 2 → ∀ h q : ℤ,
            T (m + 2) i h q → tRegion ((m + 2 : ℕ) : ℤ) (i : ℤ) h q := by
          intro i
          induction i with
          | zero =>
            intro _ h q hT
            have hS := hs.tZero m h q hm hT
            have hreg := (P (m - 1) (by omega) h q).2 hS
            simp only [tRegion, sRegion] at hreg ⊢
            omega
          | succ i ihi =>
            intro hi h q hT
            rcases hs.tStep m i h q hm (by omega) hT with h1 | ⟨hlt, h2⟩ | ⟨hieq, e, he, h3⟩
            · have hreg := ihi (by omega) h (q - 1) h1
              simp only [tRegion] at hreg ⊢
              omega
            · have hreg := (P i hlt _ _).1 h2
              simp only [tRegion] at hreg ⊢
              omega
            · have hreg := (P (m - 1) (by omega) _ _).1 h3
              simp only [tRegion] at hreg ⊢
              rcases he with rfl | rfl <;> omega
        have B : ∀ i : ℕ, i < m + 2 → ∀ h q : ℤ,
            S (m + 2) i h q → sRegion ((m + 2 : ℕ) : ℤ) (i : ℤ) h q := by
          intro i
          induction i with
          | zero =>
            intro _ h q hS
            have hT : T (m + 2) (m + 1) h q := hs.sZero (m + 1) h q hS
            have hreg := A (m + 1) (by omega) h q hT
            simp only [tRegion, sRegion] at hreg ⊢
            omega
          | succ i ihi =>
            intro hi h q hS
            rcases hs.sStep m i h q hm (by omega) hS with h1 | ⟨hpos, h2⟩ | ⟨hi0, e, he, h3⟩
            · have hreg := ihi (by omega) h (q - 1) h1
              simp only [sRegion] at hreg ⊢
              omega
            · have hreg := (P (i - 1) (by omega) _ _).2 h2
              simp only [sRegion] at hreg ⊢
              omega
            · have hreg := (P 0 hm _ _).2 h3
              simp only [sRegion] at hreg ⊢
              rcases he with rfl | rfl <;> omega
        intro i hi h q
        exact ⟨A i hi h q, B i hi h q⟩
  intro n i hi h q
  exact key n i hi h q
