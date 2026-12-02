import OMAStatements.S_mo_283176
import Mathlib

namespace OMA.W293

open Matrix

def Pm (n k : ℕ) : Matrix (Fin n) (Fin k) ℚ := fun i j => if i.val = j.val then 1 else 0

def Ab (n k : ℕ) (X : Fin k → Fin (n - k) → Bool) : Matrix (Fin n) (Fin n) Bool :=
  fun i j => decide (∃ h : i.val < k, j.val = i.val ∨
    ∃ h' : k ≤ j.val, X ⟨i.val, h⟩ ⟨j.val - k, by omega⟩ = true)

def Qm (n k : ℕ) (X : Fin k → Fin (n - k) → Bool) : Matrix (Fin k) (Fin n) ℚ :=
  fun i j => if (j.val = i.val ∨ ∃ h' : k ≤ j.val, X i ⟨j.val - k, by omega⟩ = true) then 1 else 0

lemma map_eq (n k : ℕ) (hk : k ≤ n) (X : Fin k → Fin (n - k) → Bool) :
    (Ab n k X).map (fun b => if b then (1 : ℚ) else 0) = Pm n k * Qm n k X := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Pm, Ab, Qm, ite_mul, one_mul, zero_mul]
  by_cases hi : i.val < k
  · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
    · simp [hi]
    · intro b _ hb
      rw [if_neg]
      intro h; apply hb; ext; simp [h]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro b _
      rw [if_neg]
      intro h; omega

lemma PtP (n k : ℕ) (hk : k ≤ n) : (Pm n k)ᵀ * Pm n k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pm, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
  · simp [Matrix.one_apply, Fin.ext_iff]
  · intro b _ hb
    split_ifs with h1 h2 <;> try rfl
    exact absurd (Fin.ext h2) hb
  · simp

lemma QR (n k : ℕ) (hk : k ≤ n) (X : Fin k → Fin (n - k) → Bool) :
    Qm n k X * Pm n k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Pm, Qm, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
  · by_cases h : i = j
    · subst h; simp
    · have : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
      simp [h, this]
  · intro b _ hb
    rw [if_neg]
    intro h; exact hb (Fin.ext h)
  · simp

lemma rank_eq (n k : ℕ) (hk : k ≤ n) (X : Fin k → Fin (n - k) → Bool) :
    ((Ab n k X).map (fun b => if b then (1 : ℚ) else 0)).rank = k := by
  rw [map_eq n k hk X]
  apply le_antisymm
  · calc (Pm n k * Qm n k X).rank ≤ (Pm n k).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin k) := Matrix.rank_le_card_width _
      _ = k := Fintype.card_fin k
  · have h1 : (Pm n k)ᵀ * (Pm n k * Qm n k X) * Pm n k = 1 := by
      rw [← Matrix.mul_assoc, PtP n k hk, Matrix.one_mul, QR n k hk X]
    calc k = (1 : Matrix (Fin k) (Fin k) ℚ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = ((Pm n k)ᵀ * (Pm n k * Qm n k X) * Pm n k).rank := by rw [h1]
      _ ≤ ((Pm n k)ᵀ * (Pm n k * Qm n k X)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Pm n k * Qm n k X).rank := Matrix.rank_mul_le_right _ _

lemma Ab_inj (n k : ℕ) (hk : k ≤ n) : Function.Injective (Ab n k) := by
  intro X Y h
  funext i j
  have := congrFun (congrFun h ⟨i.val, by have := i.isLt; omega⟩) ⟨k + j.val, by omega⟩
  simp only [Ab, decide_eq_decide] at this
  have e : ∀ Z : Fin k → Fin (n - k) → Bool,
      (∃ h : i.val < k, k + j.val = i.val ∨
        ∃ h' : k ≤ k + j.val, Z ⟨i.val, h⟩ ⟨k + j.val - k, by omega⟩ = true) ↔ Z i j = true := by
    intro Z
    constructor
    · rintro ⟨_, h | ⟨_, h⟩⟩
      · omega
      · convert h using 2; ext; simp
    · intro h
      refine ⟨i.isLt, Or.inr ⟨by omega, ?_⟩⟩
      convert h using 2; ext; simp
  rw [e X, e Y] at this
  cases hx : X i j <;> cases hy : Y i j <;> simp_all

end OMA.W293

open OMA.W293 in
theorem OMA.solution : type_of% @OMA.S_mo_283176.main := by
  intro n k hk
  let g : (Fin k → Fin (n - k) → Bool) → {A : Matrix (Fin n) (Fin n) Bool //
        (A.map fun b => if b then (1 : ℚ) else 0).rank = k} := fun X => ⟨Ab n k X, rank_eq n k hk X⟩
  have hg : Function.Injective g := by
    intro X Y h
    exact Ab_inj n k hk (congrArg Subtype.val h)
  have := Nat.card_le_card_of_injective g hg
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ← pow_mul, mul_comm] using this

