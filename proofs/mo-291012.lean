import OMAStatements.S_mo_291012
import Mathlib

/-!
# Proof of mo-291012

Proves `Nat.card (Quotient (gridSetoid 2 3 2)) = 13` by exhibiting 13 explicit
canonical `2 × 3` binary-grid orbit representatives, listing the `2 × 6` row/column
permutations explicitly to prove surjectivity via `decide +kernel`, using the
column-type multiset invariant for injectivity, and evaluating the cycle-index
polynomial at `k = 2` via `norm_num`.
-/

namespace OMA.P_mo_291012

open OMA.S_mo_291012

private def colPair : Fin 4 → Fin 2 × Fin 2
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | 3 => (1, 1)

private def gridOfCols (c0 c1 c2 : Fin 4) : Fin 2 → Fin 3 → Fin 2 := fun i j =>
  let c := match j with | 0 => c0 | 1 => c1 | 2 => c2
  if i = 0 then (colPair c).1 else (colPair c).2

private def rep : Fin 13 → (Fin 2 → Fin 3 → Fin 2)
  | 0 => gridOfCols 0 0 0
  | 1 => gridOfCols 0 0 1
  | 2 => gridOfCols 0 0 3
  | 3 => gridOfCols 0 1 1
  | 4 => gridOfCols 0 1 2
  | 5 => gridOfCols 0 1 3
  | 6 => gridOfCols 0 3 3
  | 7 => gridOfCols 1 1 1
  | 8 => gridOfCols 1 1 2
  | 9 => gridOfCols 1 1 3
  | 10 => gridOfCols 1 2 3
  | 11 => gridOfCols 1 3 3
  | 12 => gridOfCols 3 3 3

private def mkPerm2 (f g : Fin 2 → Fin 2)
    (hl : ∀ i, g (f i) = i) (hr : ∀ i, f (g i) = i) : Equiv.Perm (Fin 2) :=
  ⟨f, g, hl, hr⟩

private def perm2 : Fin 2 → Equiv.Perm (Fin 2)
  | 0 => mkPerm2 ![0, 1] ![0, 1] (by decide) (by decide)
  | 1 => mkPerm2 ![1, 0] ![1, 0] (by decide) (by decide)

private def mkPerm3 (f g : Fin 3 → Fin 3)
    (hl : ∀ i, g (f i) = i) (hr : ∀ i, f (g i) = i) : Equiv.Perm (Fin 3) :=
  ⟨f, g, hl, hr⟩

private def perm3 : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => mkPerm3 ![0, 1, 2] ![0, 1, 2] (by decide) (by decide)
  | 1 => mkPerm3 ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)
  | 2 => mkPerm3 ![2, 1, 0] ![2, 1, 0] (by decide) (by decide)
  | 3 => mkPerm3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
  | 4 => mkPerm3 ![1, 2, 0] ![2, 0, 1] (by decide) (by decide)
  | 5 => mkPerm3 ![2, 0, 1] ![1, 2, 0] (by decide) (by decide)

private lemma rep_covers_fin :
    ∀ f : Fin 2 → Fin 3 → Fin 2,
      ∃ (k : Fin 13) (b : Fin 2) (p : Fin 6),
        ∀ (i : Fin 2) (j : Fin 3), rep k (perm2 b i) (perm3 p j) = f i j := by
  decide +kernel

private def colCount (f : Fin 2 → Fin 3 → Fin 2) (a b : Fin 2) : ℕ :=
  (Finset.univ.filter fun j : Fin 3 => f 0 j = a ∧ f 1 j = b).card

private def gridKey (f : Fin 2 → Fin 3 → Fin 2) : ℕ × ℕ × ℕ × ℕ :=
  (colCount f 0 0, colCount f 1 1,
    max (colCount f 0 1) (colCount f 1 0), min (colCount f 0 1) (colCount f 1 0))

private lemma colCount_perm_cols (f : Fin 2 → Fin 3 → Fin 2) (τ : Equiv.Perm (Fin 3))
    (a b : Fin 2) : colCount (fun i j => f i (τ j)) a b = colCount f a b := by
  unfold colCount
  refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact τ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hτ : τ (τ⁻¹ j) = j := by simp
    refine ⟨τ⁻¹ j, ?_, hτ⟩
    rw [hτ]
    exact hj

private lemma gridKey_r {f g : Fin 2 → Fin 3 → Fin 2}
    (h : (gridSetoid 2 3 2).r f g) : gridKey f = gridKey g := by
  rcases h with ⟨σ, τ, hfg⟩
  have hrow : (fun i j => g (σ i) j) = (fun i j => f i (τ⁻¹ j)) := by
    funext i j
    have hj : τ (τ⁻¹ j) = j := Equiv.apply_symm_apply τ j
    conv_lhs => rw [← hj]
    exact hfg i (τ⁻¹ j)
  have hkey_g : gridKey (fun i j => g (σ i) j) = gridKey g := by
    have hσ : σ = perm2 0 ∨ σ = perm2 1 := by
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
      have hne : σ 0 ≠ σ 1 := fun heq => absurd (σ.injective heq) (by decide)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exfalso; rw [h0, h1] at hne; exact hne rfl
      · left; ext i; fin_cases i <;> simp [perm2, mkPerm2, h0, h1]
      · right; ext i; fin_cases i <;> simp [perm2, mkPerm2, h0, h1]
      · exfalso; rw [h0, h1] at hne; exact hne rfl
    rcases hσ with rfl | rfl
    · have hid : (fun i j => g (perm2 0 i) j) = g := by
        ext i j; fin_cases i <;> rfl
      rw [hid]
    · have h00 : colCount (fun i j => g (perm2 1 i) j) 0 0 = colCount g 0 0 := by
        unfold colCount; congr 1; ext j
        simp [perm2, mkPerm2, and_comm]
      have h11 : colCount (fun i j => g (perm2 1 i) j) 1 1 = colCount g 1 1 := by
        unfold colCount; congr 1; ext j
        simp [perm2, mkPerm2, and_comm]
      have h01 : colCount (fun i j => g (perm2 1 i) j) 0 1 = colCount g 1 0 := by
        unfold colCount; congr 1; ext j
        simp [perm2, mkPerm2, and_comm]
      have h10 : colCount (fun i j => g (perm2 1 i) j) 1 0 = colCount g 0 1 := by
        unfold colCount; congr 1; ext j
        simp [perm2, mkPerm2, and_comm]
      simp only [gridKey, h00, h11, h01, h10, max_comm, min_comm]
  rw [← hkey_g, hrow]
  simp only [gridKey, colCount_perm_cols]

private lemma gridKey_rep_inj :
    ∀ k₁ k₂ : Fin 13, k₁ ≠ k₂ → gridKey (rep k₁) ≠ gridKey (rep k₂) := by
  decide +kernel

theorem main_proof :
    Nat.card (Quotient (gridSetoid 2 3 2)) = 13 ∧
    ((1 : ℚ) / 12 * 2 ^ 6 + 1 / 4 * 2 ^ 4 + 1 / 3 * 2 ^ 3 + 1 / 6 * 2 ^ 2 + 1 / 6 * 2 = 13) := by
  refine ⟨?_, by norm_num⟩
  have hbij : Function.Bijective (fun k : Fin 13 => Quotient.mk (gridSetoid 2 3 2) (rep k)) := by
    constructor
    · intro k₁ k₂ h
      by_contra hne
      exact gridKey_rep_inj k₁ k₂ hne (gridKey_r (Quotient.exact h))
    · intro q
      induction q using Quotient.inductionOn with
      | h f =>
          obtain ⟨k, b, p, hbp⟩ := rep_covers_fin f
          have hr : (gridSetoid 2 3 2).r f (rep k) := ⟨perm2 b, perm3 p, hbp⟩
          exact ⟨k, Quotient.sound ((gridSetoid 2 3 2).symm hr)⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

end OMA.P_mo_291012

theorem OMA.solution : type_of% @OMA.S_mo_291012.main := OMA.P_mo_291012.main_proof
