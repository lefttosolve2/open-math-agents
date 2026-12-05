import OMAStatements.S_arxiv_2306_17816
import Mathlib

/-!
Strong induction on n. The cases n = 1 and n = 2 are the base computations. For n = k + 2 with
k positive, the T-part is proved by induction on i (tZero, tStep) from the statement at level k,
then the S-part by induction on i (sZero uses the T-part at level k + 2, sStep the level k).
Each inclusion of regions is linear arithmetic once the squares are treated as atoms, using
(k + 2)^2 = k^2 + 4k + 4.
-/

open OMA.S_arxiv_2306_17816 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816.main := by
  intro T S hS n
  have kA : ∀ (k : ℕ) (h q : ℤ), 0 < k → sRegion (k : ℤ) ((k - 1 : ℕ) : ℤ) h q →
      tRegion ((k + 2 : ℕ) : ℤ) ((0 : ℕ) : ℤ) h q := by
    intro k h q hk H
    have e2 : ((k + 2 : ℕ) : ℤ) ^ 2 = (k : ℤ) ^ 2 + 4 * k + 4 := by push_cast; ring
    simp only [sRegion, tRegion, quarterSquare, halfSquare] at H ⊢
    rw [e2]
    clear e2
    generalize (k : ℤ) ^ 2 = m at H ⊢
    omega
  have kB1 : ∀ (k i : ℕ) (h q : ℤ), tRegion ((k + 2 : ℕ) : ℤ) (i : ℤ) h (q - 1) →
      tRegion ((k + 2 : ℕ) : ℤ) ((i + 1 : ℕ) : ℤ) h q := by
    intro k i h q H
    simp only [tRegion, quarterSquare, halfSquare] at H ⊢
    generalize ((k + 2 : ℕ) : ℤ) ^ 2 = m at H ⊢
    omega
  have kB2 : ∀ (k i : ℕ) (h q : ℤ),
      tRegion (k : ℤ) (i : ℤ) (h - ((k : ℤ) + 1)) (q - (3 * (k : ℤ) + 2)) →
      tRegion ((k + 2 : ℕ) : ℤ) ((i + 1 : ℕ) : ℤ) h q := by
    intro k i h q H
    have e2 : ((k + 2 : ℕ) : ℤ) ^ 2 = (k : ℤ) ^ 2 + 4 * k + 4 := by push_cast; ring
    simp only [tRegion, quarterSquare, halfSquare] at H ⊢
    rw [e2]
    clear e2
    generalize (k : ℤ) ^ 2 = m at H ⊢
    omega
  have kB3 : ∀ (k i : ℕ) (h q e : ℤ), 0 < k → i = k → (e = -1 ∨ e = 1) →
      tRegion (k : ℤ) ((k - 1 : ℕ) : ℤ) (h - ((k : ℤ) + 1)) (q - (3 * (k : ℤ) + 2) - e) →
      tRegion ((k + 2 : ℕ) : ℤ) ((i + 1 : ℕ) : ℤ) h q := by
    intro k i h q e hk hi he H
    have e2 : ((k + 2 : ℕ) : ℤ) ^ 2 = (k : ℤ) ^ 2 + 4 * k + 4 := by push_cast; ring
    simp only [tRegion, quarterSquare, halfSquare] at H ⊢
    rw [e2]
    clear e2
    generalize (k : ℤ) ^ 2 = m at H ⊢
    omega
  have kC0 : ∀ (k : ℕ) (h q : ℤ), tRegion ((k + 2 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) h q →
      sRegion ((k + 2 : ℕ) : ℤ) ((0 : ℕ) : ℤ) h q := by
    intro k h q H
    simp only [tRegion, sRegion, quarterSquare, halfSquare] at H ⊢
    generalize ((k + 2 : ℕ) : ℤ) ^ 2 = m at H ⊢
    omega
  have kC1 : ∀ (k i : ℕ) (h q : ℤ), sRegion ((k + 2 : ℕ) : ℤ) (i : ℤ) h (q - 1) →
      sRegion ((k + 2 : ℕ) : ℤ) ((i + 1 : ℕ) : ℤ) h q := by
    intro k i h q H
    simp only [sRegion, quarterSquare, halfSquare] at H ⊢
    generalize ((k + 2 : ℕ) : ℤ) ^ 2 = m at H ⊢
    omega
  have kC2 : ∀ (k i : ℕ) (h q : ℤ), 0 < i →
      sRegion (k : ℤ) ((i - 1 : ℕ) : ℤ) (h - ((k : ℤ) + 2)) (q - (3 * (k : ℤ) + 5)) →
      sRegion ((k + 2 : ℕ) : ℤ) ((i + 1 : ℕ) : ℤ) h q := by
    intro k i h q hi H
    have e2 : ((k + 2 : ℕ) : ℤ) ^ 2 = (k : ℤ) ^ 2 + 4 * k + 4 := by push_cast; ring
    simp only [sRegion, quarterSquare, halfSquare] at H ⊢
    rw [e2]
    clear e2
    generalize (k : ℤ) ^ 2 = m at H ⊢
    omega
  have kC3 : ∀ (k i : ℕ) (h q e : ℤ), i = 0 → (e = -1 ∨ e = 1) →
      sRegion (k : ℤ) ((0 : ℕ) : ℤ) (h - ((k : ℤ) + 2)) (q - (3 * (k : ℤ) + 5) - e) →
      sRegion ((k + 2 : ℕ) : ℤ) ((i + 1 : ℕ) : ℤ) h q := by
    intro k i h q e hi he H
    have e2 : ((k + 2 : ℕ) : ℤ) ^ 2 = (k : ℤ) ^ 2 + 4 * k + 4 := by push_cast; ring
    simp only [sRegion, quarterSquare, halfSquare] at H ⊢
    rw [e2]
    clear e2
    generalize (k : ℤ) ^ 2 = m at H ⊢
    omega
  have step : ∀ k : ℕ, 0 < k →
      (∀ i < k, ∀ h q : ℤ, (T k i h q → tRegion (k : ℤ) (i : ℤ) h q) ∧
        (S k i h q → sRegion (k : ℤ) (i : ℤ) h q)) →
      ∀ i < k + 2, ∀ h q : ℤ, (T (k + 2) i h q → tRegion ((k + 2 : ℕ) : ℤ) (i : ℤ) h q) ∧
        (S (k + 2) i h q → sRegion ((k + 2 : ℕ) : ℤ) (i : ℤ) h q) := by
    intro k hk P
    have TP : ∀ i, i < k + 2 → ∀ h q : ℤ, T (k + 2) i h q →
        tRegion ((k + 2 : ℕ) : ℤ) (i : ℤ) h q := by
      intro i
      induction i with
      | zero =>
        intro _ h q hT
        exact kA k h q hk ((P (k - 1) (by omega) h q).2 (hS.tZero k h q hk hT))
      | succ i ih =>
        intro hi h q hT
        rcases hS.tStep k i h q hk (by omega) hT with h1 | ⟨h2, h3⟩ | ⟨h4, e, he, h5⟩
        · exact kB1 k i h q (ih (by omega) h (q - 1) h1)
        · exact kB2 k i h q ((P i h2 _ _).1 h3)
        · exact kB3 k i h q e hk h4 he ((P (k - 1) (by omega) _ _).1 h5)
    have SP : ∀ i, i < k + 2 → ∀ h q : ℤ, S (k + 2) i h q →
        sRegion ((k + 2 : ℕ) : ℤ) (i : ℤ) h q := by
      intro i
      induction i with
      | zero =>
        intro _ h q hS0
        exact kC0 k h q (TP (k + 1) (by omega) h q (hS.sZero (k + 1) h q hS0))
      | succ i ih =>
        intro hi h q hS1
        rcases hS.sStep k i h q hk (by omega) hS1 with h1 | ⟨h2, h3⟩ | ⟨h4, e, he, h5⟩
        · exact kC1 k i h q (ih (by omega) h (q - 1) h1)
        · exact kC2 k i h q h2 ((P (i - 1) (by omega) _ _).2 h3)
        · exact kC3 k i h q e h4 he ((P 0 hk _ _).2 h5)
    intro i hi h q
    exact ⟨TP i hi h q, SP i hi h q⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | _ | k
  · intro i hi
    omega
  · intro i hi h q
    obtain rfl : i = 0 := by omega
    constructor
    · intro hT
      obtain ⟨rfl, hq⟩ := hS.tOne h q hT
      norm_num [tRegion, quarterSquare, halfSquare]
      omega
    · intro hS1
      obtain ⟨rfl, hq⟩ := hS.sOne h q hS1
      norm_num [sRegion, quarterSquare, halfSquare]
      omega
  · intro i hi h q
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · constructor
      · intro hT
        obtain ⟨rfl, hq⟩ := hS.tTwoZero h q hT
        norm_num [tRegion, quarterSquare, halfSquare]
        omega
      · intro hS0
        have hmem := hS.tTwoOne h q (hS.sZero 1 h q hS0)
        simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
        norm_num [sRegion, quarterSquare, halfSquare]
        omega
    · constructor
      · intro hT
        have hmem := hS.tTwoOne h q hT
        simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
        norm_num [tRegion, quarterSquare, halfSquare]
        omega
      · intro hS1
        have hmem := hS.sTwoOne h q hS1
        simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
        norm_num [sRegion, quarterSquare, halfSquare]
        omega
  · exact step (k + 1) (by omega) (fun i hi => ih (k + 1) (by omega) i hi)
