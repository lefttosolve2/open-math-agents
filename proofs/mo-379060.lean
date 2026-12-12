import OMAStatements.S_mo_379060
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting modularity values without a lower bound on the real gain

An ordered pair of arc weights contributes one coefficient to the quadratic
form for modularity. Shift each pair of arc indicators by one, so that the
coefficients can be stored as natural numbers. Different partitions may have
the same code, but a strict improvement cannot preserve the code.
-/

namespace LouvainBound
open Finset OMA.S_mo_379060

variable {n m r : ℕ} {s : Labels n → ℝ}

/-- Moving to a quotient graph merely composes the two vertex maps.
In particular the argument never counts newly aggregated weights as colors. -/
lemma contract_score (u v : Fin m → Fin n) (k : Fin m → Fin r) (w : Fin r → ℝ)
    (block c : Labels n) :
    score (block ∘ u) (block ∘ v) k w c = score u v k w (c ∘ block) := by
  rfl

/-- Account for every accepted move using any strictly increasing natural
potential. A visit compares at most n distinct community labels. -/
lemma scan_cost (f : Labels n → ℕ) (hf : ∀ c d, s c < s d → f c < f d)
    {c d : Labels n} {h t q : ℕ} (a : Scan s c d h t q) :
    f c + t ≤ f d ∧ q ≤ h*n := by
  induction a with
  | nil => simp
  | stay tests _ ih =>
    have hq : tests.card ≤ n := by simpa using card_le_univ tests
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | move tests _ _ gain _ ih =>
    have hq : tests.card ≤ n := by simpa using card_le_univ tests
    have step := hf _ _ gain
    rw [Nat.add_mul, Nat.one_mul]
    omega

lemma run_cost (f : Labels n → ℕ) (hf : ∀ c d, s c < s d → f c < f d)
    (B : ℕ) (hb : ∀ c, f c ≤ B)
    {c : Labels n} {b : Bool} {t p q : ℕ} (a : Run s c b t p q) :
    f c + t ≤ B ∧ p ≤ 2*t + (if b then 2 else 1) ∧ q ≤ n^2*p := by
  induction a with
  | stop c b => simp [hb c]
  | active scan len _ ih =>
    obtain ⟨inc, work⟩ := scan_cost f hf scan
    have cap := work.trans (Nat.mul_le_mul_right n len)
    simp only [if_true] at ih
    rw [Nat.mul_add (n^2), Nat.mul_one, pow_two]
    rw [pow_two] at ih
    split <;> omega
  | contract scan len _ ih =>
    obtain ⟨inc, work⟩ := scan_cost f hf scan
    have cap := work.trans (Nat.mul_le_mul_right n len)
    simp only [Bool.false_eq_true, if_false, if_true] at ih ⊢
    rw [Nat.mul_add, Nat.mul_one, pow_two]
    rw [pow_two] at ih
    omega
  | finish scan len =>
    have cap := (scan_cost f hf scan).2.trans (Nat.mul_le_mul_right n len)
    simpa [hb, pow_two] using cap

/-- Rank the current partition by the number of strictly lower-scoring
codes. Only codes in the image matter. -/
noncomputable def below {α : Type} [Fintype α] (s : Labels n → ℝ) (code : Labels n → α)
    (c : Labels n) : Finset α := by
  classical
  exact (univ.filter fun x => s x < s c).image code

lemma code_bound {α : Type} [Fintype α] (code : Labels n → α)
    (same : ∀ c d, code c = code d → s c = s d)
    {t p q : ℕ} (a : Run s id false t p q) :
    t < Fintype.card α ∧ p ≤ 2*t + 1 ∧ q ≤ n^2*p := by
  classical
  have absent (c) : code c ∉ below s code c := by
    intro h
    obtain ⟨x, hx, he⟩ := mem_image.mp h
    exact (ne_of_lt (mem_filter.mp hx).2) (same _ _ he)
  have inc (c d) (h : s c < s d) : (below s code c).card < (below s code d).card := by
    have sub : below s code c ⊆ below s code d := by
      apply image_subset_image
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hx).2 h⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨code c, mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, absent c⟩)
  have bound (c) : (below s code c).card < Fintype.card α := by
    rw [← card_univ]
    exact card_lt_card ((ssubset_iff_of_subset (subset_univ _)).mpr
      ⟨code c, mem_univ _, absent c⟩)
  have hi := bound id
  obtain ⟨ht, hp, hq⟩ := run_cost (fun c => (below s code c).card) inc
    (Fintype.card α - 1) (fun c => Nat.le_sub_one_of_lt (bound c)) a
  exact ⟨by omega, hp, hq⟩

variable (u v : Fin m → Fin n) (k : Fin m → Fin r) (w : Fin r → ℝ)

/-- A shifted coefficient of one ordered pair of arcs. -/
def chip (c : Labels n) (x : Fin m × Fin m) : ℕ :=
  (if c (u x.1) = c (v x.1) then 1 else 0) +
  (if c (u x.1) = c (u x.2) then 0 else 1)

def color (x : Fin m × Fin m) := (k x.1, k x.2)

def entry (c : Labels n) (z : Fin r × Fin r) : ℕ :=
  ∑ x : Fin m × Fin m, if color k x = z then chip u v c x else 0

lemma entry_bound (c : Labels n) (z : Fin r × Fin r) :
    entry u v k c z ≤ 2*m^2 := by
  calc
    _ ≤ ∑ _x : Fin m × Fin m, (2 : ℕ) := by
      apply sum_le_sum
      intro x _
      unfold chip
      split_ifs <;> decide
    _ = _ := by simp [sq, mul_comm]

def table (c : Labels n) (z : Fin r × Fin r) : Fin (2*m^2+1) :=
  ⟨entry u v k c z, Nat.lt_succ_of_le (entry_bound u v k c z)⟩

/-- The shift contributes the same constant to every partition. -/
lemma shifted (c : Labels n) :
    score u v k w c + (∑ i, ∑ j, w (k i) * w (k j)) =
    ∑ x : Fin m × Fin m, w (k x.1) * w (k x.2) * (chip u v c x : ℝ) := by
  unfold score
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold chip
  split_ifs <;> push_cast <;> ring

lemma recover (c : Labels n) :
    score u v k w c + (∑ i, ∑ j, w (k i) * w (k j)) =
    ∑ z : Fin r × Fin r, w z.1 * w z.2 * ((table u v k c z).val : ℝ) := by
  rw [shifted]
  simp only [table, entry, Nat.cast_sum, mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (color k x)]
  · simp [color]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

lemma palette {t p q : ℕ} (a : Run (score u v k w) id false t p q) :
    t < (2*m^2+1)^(r*r) := by
  have hc (c d) (e : table u v k c = table u v k d) :
      score u v k w c = score u v k w d := by
    apply add_right_cancel (b := ∑ i, ∑ j, w (k i) * w (k j))
    rw [recover, recover, e]
  have h := (code_bound (table u v k) hc a).1
  simpa [Fintype.card_fun] using h

/-- With unit weights we can use one scalar potential, counting the
pairs whose shifted indicator could increase above the starting value. -/
def potential (c : Labels n) := ∑ x : Fin m × Fin m, chip u v c x

lemma unit_gain (hw : ∀ a, w a = 1) (c d : Labels n)
    (h : score u v k w c < score u v k w d) :
    potential u v c < potential u v d := by
  have hs := add_lt_add_left h (∑ i, ∑ j, w (k i) * w (k j))
  rw [shifted, shifted] at hs
  apply (Nat.cast_lt (α := ℝ)).mp
  simpa [potential, hw, Nat.cast_sum] using hs

lemma cap (c : Labels n) :
    potential u v c ≤ potential u v id + budget u v := by
  unfold potential budget
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [chip, id_eq]
  split_ifs <;> grind

lemma unit_bound {t p q : ℕ} (a : Run (score u v k w) id false t p q)
    (hw : ∀ i, w i = 1) : t ≤ budget u v ∧ budget u v ≤ m^2 := by
  have h := (run_cost (potential u v) (unit_gain u v k w hw) _ (cap u v) a).1
  refine ⟨Nat.le_of_add_le_add_left h, ?_⟩
  calc
    budget u v ≤ ∑ _i : Fin m, ∑ _j : Fin m, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      split <;> decide
    _ = _ := by simp [sq]

end LouvainBound

open LouvainBound OMA.S_mo_379060

theorem OMA.solution : type_of% @OMA.S_mo_379060.main := by
  intro n m r u v k w t p q a
  obtain ⟨ht, hp, hq⟩ := code_bound (fun c : Labels n => c)
    (fun _ _ e => congrArg (score u v k w) e) a
  exact ⟨palette u v k w a, by simpa [Labels, Fintype.card_fun] using ht,
    hp, hq, unit_bound u v k w a⟩
