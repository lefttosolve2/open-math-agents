import OMAStatements.S_oeis_a082630
import Mathlib.Tactic

namespace OMA.P_oeis_a082630
open OMA.S_oeis_a082630

private def pr : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => let (c, s) := pr k; (2 * c + 3 * s, c + 2 * s)

private abbrev C (k : ℕ) := (pr k).1
private abbrev S (k : ℕ) := (pr k).2
private lemma CS (k : ℕ) : C (k + 1) = 2 * C k + 3 * S k ∧ S (k + 1) = C k + 2 * S k := ⟨rfl, rfl⟩

private lemma nb (k : ℕ) : (C k) ^ 2 = 3 * (S k) ^ 2 + 1 ∧ S k < C k ∧ 5 * S k < 3 * C k := by
  induction k with
  | zero => decide
  | succ k ih => rw [(CS k).1, (CS k).2]; exact ⟨by nlinarith only [ih.1], by omega, by omega⟩

private lemma sv (k : ℕ) : stream (2 * k) = (C k + 3 * S k, C k + S k) ∧ stream (2 * k + 1) = (2 * C k + 4 * S k, C k + S k) := by
  have ev : ∀ k, stream (2 * k) = (C k + 3 * S k, C k + S k) → stream (2 * k + 1) = (2 * C k + 4 * S k, C k + S k) := fun k h => by
    have g : ¬ 7 * ((C k + 3 * S k) + (C k + S k)) ≤ 11 * (C k + 3 * S k) := by have := (nb k).2.2; omega
    rw [stream, h]; simp [g]; omega
  suffices h : stream (2 * k) = (C k + 3 * S k, C k + S k) from ⟨h, ev k h⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have g : 7 * ((2 * C k + 4 * S k) + (C k + S k)) ≤ 11 * (2 * C k + 4 * S k) := by omega
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, stream, ev k ih, (CS k).1, (CS k).2]; simp [g]; omega

private lemma nm (k : ℕ) :
    lower (2 * k) = 3 * S k ∧ lower (2 * k + 1) = C k + 3 * S k ∧
    lower (2 * k + 2) = 3 * C k + 6 * S k ∧ lower (2 * k + 3) = 5 * C k + 9 * S k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h4 : lower (2 * k + 4) = 4 * lower (2 * k + 2) - lower (2 * k) := rfl
    have h5 : lower (2 * k + 5) = 4 * lower (2 * k + 3) - lower (2 * k + 1) := rfl
    rw [(CS k).1, (CS k).2]; simp only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd] at *; omega

private lemma dn (k : ℕ) : denominator (2 * k + 1) = C k ∧ denominator (2 * k + 2) = C k + S k ∧ denominator (2 * k + 3) = 2 * C k + 3 * S k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hc : 0 < C k := by have := (nb k).2.1; omega
    have h4 : denominator (2 * k + 4) = 3 * C k + 5 * S k := by
      change (1 + denominator (2 * k + 2) * denominator (2 * k + 3)) / denominator (2 * k + 1) = _
      rw [ih.2.1, ih.2.2, ih.1, show 1 + (C k + S k) * (2 * C k + 3 * S k) = (3 * C k + 5 * S k) * C k by nlinarith only [(nb k).1], Nat.mul_div_cancel _ hc]
    have h5 : denominator (2 * k + 5) = 7 * C k + 12 * S k := by
      change (1 + denominator (2 * k + 3) * denominator (2 * k + 4)) / denominator (2 * k + 2) = _
      rw [ih.2.2, h4, ih.2.1, show 1 + (2 * C k + 3 * S k) * (3 * C k + 5 * S k) = (7 * C k + 12 * S k) * (C k + S k) by nlinarith only [(nb k).1], Nat.mul_div_cancel _ (by omega)]
    rw [(CS k).1, (CS k).2]; simp only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd] at *; omega

private lemma pi {x y : ℕ} : pell x y ↔ 0 < x ∧ (3 * x ^ 2 = y ^ 2 + 2 ∨ 3 * x ^ 2 = y ^ 2 + 3) := by
  have : y ^ 2 % 3 = 0 ∨ y ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]; have := Nat.mod_lt y (by decide : 0 < 3); interval_cases h : y % 3 <;> decide
  unfold pell; omega

private lemma po (x y : ℕ) (hp : pell x y) : ∃ k : ℕ, (x = C k ∧ y = 3 * S k) ∨ (x = C k + S k ∧ y = C k + 3 * S k) := by
  induction x using Nat.strong_induction_on generalizing y with | h x ih =>
  obtain ⟨pos, eq⟩ := pi.mp hp
  by_cases sm : x = 1
  · subst x
    have hy : y ≤ 1 := by by_contra! h; rcases eq with he | he <;> nlinarith
    interval_cases y
    · exact ⟨0, Or.inl (by decide)⟩
    · exact ⟨0, Or.inr (by decide)⟩
  · have hx2 : 2 ≤ x := by omega
    have xy : x < y := by by_contra! h; rcases eq with he | he <;> nlinarith
    have yx : y < 2 * x := by by_contra! h; rcases eq with he | he <;> nlinarith
    have hf : 3 * x ≤ 2 * y := by by_contra! h; rcases eq with he | he <;> nlinarith
    let u := 2 * x - y; let v := 2 * y - 3 * x
    have hb : 3 * u ^ 2 + y ^ 2 = v ^ 2 + 3 * x ^ 2 := by dsimp only [u, v]; zify [yx.le, hf]; ring
    obtain ⟨k, pr | pr⟩ := ih u (by omega) v (pi.mpr ⟨by omega, by omega⟩)
    · exact ⟨k + 1, Or.inl (by rw [(CS k).1, (CS k).2]; omega)⟩
    · exact ⟨k + 1, Or.inr (by rw [(CS k).1, (CS k).2]; omega)⟩

private lemma sol : type_of% @main := by
  have hv k : a (2 * k + 1) = C k + 3 * S k ∧ a (2 * k + 2) = 2 * C k + 4 * S k := by
    simp [a, show 2 * k + 2 - 1 = 2 * k + 1 by omega, (sv k).1, (sv k).2]
  have hl k : lucasU k = S k := by
    induction k using Nat.twoStepInduction with
    | zero | one => decide
    | more k h1 h2 => rw [lucasU, h2, h1, (CS (k + 1)).2, (CS k).1, (CS k).2]; omega
  have hp k j : C (k + j) = C k * C j + 3 * S k * S j ∧ S (k + j) = C k * S j + S k * C j := by
    induction j with
    | zero => simp [C, S, pr]
    | succ j ih => rw [Nat.add_succ, (CS (k + j)).1, (CS (k + j)).2, (CS j).1, (CS j).2, ih.1, ih.2]; constructor <;> ring
  refine ⟨fun n hn => ?_, fun x y p => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩
    · rw [Nat.add_sub_cancel, (dn k).1, (nm k).1, (hv k).1]
      exact ⟨pi.mpr ⟨by have := (nb k).2.1; omega, Or.inr (by nlinarith only [(nb k).1])⟩, by omega⟩
    · rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, (dn k).2.1, (nm k).2.1, (hv k).2]
      exact ⟨pi.mpr ⟨by have := (nb k).2.1; omega, Or.inl (by nlinarith only [(nb k).1])⟩, by omega⟩
  · obtain ⟨k, h | h⟩ := po x y p
    · exact ⟨2 * k + 1, by omega, by rw [(dn k).1, h.1], by rw [Nat.add_sub_cancel, (nm k).1, h.2]⟩
    · exact ⟨2 * k + 2, by omega, by rw [(dn k).2.1, h.1], by rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, (nm k).2.1, h.2]⟩
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩
    · have p : 0 < C k + S k := by have := (nb k).2.1; omega
      have u : S (2 * k + 1) = (C k + 3 * S k) * (C k + S k) := by
        change C (2 * k) + 2 * S (2 * k) = _; rw [show 2 * k = k + k by omega, (hp k k).1, (hp k k).2]; ring
      rw [(hv k).1, hl, u, (dn k).2.1, Nat.mul_div_cancel _ p]
    · have p : 0 < 2 * C k + 3 * S k := by have := (nb k).2.1; omega
      have u : S (2 * k + 2) = (2 * C k + 4 * S k) * (2 * C k + 3 * S k) := by
        rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, (hp (k + 1) (k + 1)).2]
        change (2 * C k + 3 * S k) * (C k + 2 * S k) + (C k + 2 * S k) * (2 * C k + 3 * S k) = _; ring
      rw [(hv k).2, hl, u, (dn k).2.2, Nat.mul_div_cancel _ p]

end OMA.P_oeis_a082630

theorem OMA.solution : type_of% @OMA.S_oeis_a082630.main := OMA.P_oeis_a082630.sol
