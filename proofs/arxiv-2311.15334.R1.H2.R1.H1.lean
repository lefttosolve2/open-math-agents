import OMAReductions.R_arxiv_2311_15334_R1_H2_R1
import Mathlib

/-!
# Soundness of pruning and a quantitative family of caterpillar counts

Credit: @tyagishubham177
-/

namespace LinekBinary

variable (P : ℕ → ℕ → Prop) (init : P 1 1)
  (join : ∀ a b c d, P a b → P c d → P (a * (c + d)) (b * c))

include init join

lemma extend (a b : ℕ) (h : P a b) : P (a + b) a := by
  simpa only [one_mul] using join 1 1 a b init h

lemma leaf (a b : ℕ) (h : P a b) : P (2 * a) b := by
  simpa only [show (1 : ℕ) + 1 = 2 from rfl, mul_one, mul_comm a 2] using
    join a b 1 1 h init

lemma pad (a b : ℕ) (h : P a b) (j : ℕ) : P (2 ^ j * a) b := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact leaf P init join _ _ ih

lemma binary_pairs (n : ℕ) :
    ∃ F : (Fin n → Bool) → ℕ × ℕ, Function.Injective F ∧
      ∀ w, P (F w).1 (F w).2 ∧ 0 < (F w).2 ∧ (F w).2 < (F w).1 ∧
        (F w).1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨fun _ => (2, 1), ?_, ?_⟩
    · intro u v _
      funext i
      exact Fin.elim0 i
    · intro w
      exact ⟨extend P init join 1 1 init, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨F, inj, ok⟩ := ih
    let tail := fun (w : Fin (n + 1) → Bool) (i : Fin n) => w i.succ
    let G := fun w : Fin (n + 1) → Bool =>
      if w 0 = true then ((F (tail w)).1 + (F (tail w)).2, (F (tail w)).1)
      else (2 * (F (tail w)).1, (F (tail w)).2)
    refine ⟨G, ?_, ?_⟩
    · intro u v huv
      obtain ⟨_, pu, lu, _⟩ := ok (tail u)
      obtain ⟨_, pv, lv, _⟩ := ok (tail v)
      have he : u 0 = v 0 ∧ F (tail u) = F (tail v) := by
        cases hu : u 0 <;> cases hv : v 0 <;>
          simp only [G, hu, hv, if_pos rfl, if_neg (by decide : ¬false = true), Prod.mk.injEq] at huv
        · exact ⟨rfl, Prod.ext (by omega) (by omega)⟩
        · omega
        · omega
        · exact ⟨rfl, Prod.ext (by omega) (by omega)⟩
      have ht := inj he.2
      funext i
      cases i using Fin.cases with
      | zero => exact he.1
      | succ j => exact congrFun ht j
    · intro w
      obtain ⟨h, hp, hl, hb⟩ := ok (tail w)
      rw [show (2 : ℕ) ^ (n.succ + 1) = 2 ^ (n + 1) * 2 from pow_succ _ _]
      by_cases hw : w 0 = true
      · simp only [G, if_pos hw]
        exact ⟨extend P init join _ _ h, by omega, by omega, by omega⟩
      · simp only [G, if_neg hw]
        exact ⟨leaf P init join _ _ h, hp, by omega, by omega⟩

/-- At least 2^n distinct sums below (2^(n+1)+1)^2. -/
lemma many (n : ℕ) :
    ∃ F : (Fin n → Bool) → ℕ, Function.Injective F ∧
      ∀ w, F w < (2 ^ (n + 1) + 1) ^ 2 ∧ ∃ a b : ℕ, P a b ∧ F w = a + b := by
  obtain ⟨F, inj, ok⟩ := binary_pairs P init join n
  let M : ℕ := 2 ^ (n + 1)
  let G := fun w => M * (F w).1 + (F w).2
  have small (w) : (F w).2 < M := lt_of_lt_of_le (ok w).2.2.1 (ok w).2.2.2
  have rem (w) : G w % M = (F w).2 := by
    unfold G
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small w)]
  refine ⟨G, ?_, ?_⟩
  · intro u v he
    have hs : (F u).2 = (F v).2 := by rw [← rem, ← rem, he]
    apply inj
    refine Prod.ext ?_ hs
    unfold G at he
    rw [hs] at he
    have hM : 0 < M := pow_pos (by decide) _
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel he)
  · intro w
    refine ⟨?_, _, _, pad P init join _ _ (ok w).1 (n + 1), rfl⟩
    have h : M * (F w).1 ≤ M * M := Nat.mul_le_mul_left M (ok w).2.2.2
    change M * (F w).1 + (F w).2 < (M + 1) ^ 2
    nlinarith only [h, small w, Nat.zero_le M]

end LinekBinary

open LinekBinary

theorem OMA.solution : OMA.R_arxiv_2311_15334_R1_H2_R1.H1 := by
  let D := fun w : ℕ × ℕ =>
    if w.2 < w.1 ∧ w.1 < 2 * w.2 then (w.2, w.1 - w.2)
    else if 2 * w.2 < w.1 ∧ w.1 % 2 = 0 then (w.1 / 2, w.2)
    else w
  change ∀ P : ℕ → ℕ → Prop, P 1 1 →
    (∀ a b c d, P a b → P c d → P (a * (c + d)) (b * c)) →
      ∀ (w : ℕ × ℕ) (n : ℕ), D^[n] w = (2, 1) → P w.1 w.2
  intro P init join w n hn
  induction n generalizing w with
  | zero =>
    change w = (2, 1) at hn
    subst w
    exact LinekBinary.extend P init join 1 1 init
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have h := ih (D w) hn
    obtain ⟨a, b⟩ := w
    change P a b
    dsimp only [D] at h
    split_ifs at h with h₁ h₂
    · change P b (a - b) at h
      have hs := LinekBinary.extend P init join b (a - b) h
      rwa [Nat.add_sub_of_le h₁.1.le] at hs
    · change P (a / 2) b at h
      have hs := LinekBinary.leaf P init join (a / 2) b h
      have he : 2 * (a / 2) = a := by omega
      rwa [he] at hs
    · exact h
