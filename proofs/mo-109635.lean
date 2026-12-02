import OMAStatements.S_mo_109635
import Mathlib

namespace OMA.Aux109635

open OMA.S_mo_109635

lemma hd (n : ℕ) (σ : Equiv.Perm (Fin n)) (x y : Fin n → Bool) :
    hammingDist (fun i => x (σ i)) (fun i => y (σ i)) = hammingDist x y := by
  unfold hammingDist
  exact Finset.card_bij (fun i _ => σ i) (by intro i hi; simpa using hi)
    (by intro a _ b _ h; exact σ.injective h)
    (by intro b hb; exact ⟨σ.symm b, by simpa using hb, by simp⟩)

def permCube (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Bool) where
  toFun x := fun i => x (σ i)
  invFun x := fun i => x (σ.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def toAut (n : ℕ) (σ : Equiv.Perm (Fin n)) : CodeAut (∅ : Set (Cube n)) :=
  (Subtype.mk (permCube n σ) ⟨fun x y => hd n σ x y, fun x => by simp⟩ :
    {e : Equiv.Perm (Cube n) // (∀ x y, hammingDist (e x) (e y) = hammingDist x y) ∧
      (∀ x, e x ∈ (∅ : Set (Cube n)) ↔ x ∈ (∅ : Set (Cube n)))})

lemma toAut_inj (n : ℕ) : Function.Injective (toAut n) := by
  intro σ τ h
  have h1 : permCube n σ = permCube n τ := congrArg Subtype.val h
  apply Equiv.ext
  intro i
  have h2 := congrFun (congrArg
    (fun e : Equiv.Perm (Fin n → Bool) => e (fun j => decide (j = σ i))) h1) i
  simp [permCube] at h2
  first
    | exact h2.symm
    | exact h2

end OMA.Aux109635

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109635.main) := by
  rintro ⟨c, hc, N, h⟩
  have hn : N ≤ max N 2 := le_max_left _ _
  have h2 : 2 ≤ max N 2 := le_max_right _ _
  generalize max N 2 = n at hn h2
  have key := h n hn (∅ : Set (OMA.S_mo_109635.Cube n)) (Set.pairwise_empty _)
  have hcard : n.factorial ≤
      Nat.card (OMA.S_mo_109635.CodeAut (∅ : Set (OMA.S_mo_109635.Cube n))) := by
    haveI : Finite (OMA.S_mo_109635.CodeAut (∅ : Set (OMA.S_mo_109635.Cube n))) := by
      unfold OMA.S_mo_109635.CodeAut
      infer_instance
    have h3 := Nat.card_le_card_of_injective _ (OMA.Aux109635.toAut_inj n)
    have h4 : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [h4] at h3
    exact h3
  have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hlt : (n.factorial : ℝ) / (n : ℝ) ^ (c * n) < n.factorial := by
    have h1 : (1 : ℝ) < (n : ℝ) ^ (c * n) := by
      apply Real.one_lt_rpow
      · exact_mod_cast (by omega : 1 < n)
      · have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        positivity
    exact div_lt_self hpos h1
  have h5 : (n.factorial : ℝ) ≤
      Nat.card (OMA.S_mo_109635.CodeAut (∅ : Set (OMA.S_mo_109635.Cube n))) := by
    exact_mod_cast hcard
  linarith
