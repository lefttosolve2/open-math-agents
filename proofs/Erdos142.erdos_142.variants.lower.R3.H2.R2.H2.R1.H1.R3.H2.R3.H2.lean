import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H1

Base-12 3-coloring `(0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2)` on `ZMod 12` has no
monochromatic 3-AP `(a, a + t, a + 2 * t)` unless `12 ∣ t`. Iterating over base-12
digits produces `c : ℕ → Fin (3 ^ k)` forcing `12 ^ k ∣ t` on every monochromatic 3-AP.
-/

namespace Erdos142Proof42475H1

private def digit12 (x : ℕ) : Fin 3 :=
  match x % 12 with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨0, by omega⟩
  | 4 => ⟨0, by omega⟩
  | 5 => ⟨1, by omega⟩
  | 6 => ⟨1, by omega⟩
  | 7 => ⟨2, by omega⟩
  | 8 => ⟨2, by omega⟩
  | 9 => ⟨1, by omega⟩
  | 10 => ⟨2, by omega⟩
  | _ => ⟨2, by omega⟩

private lemma digit12_mod (x : ℕ) : digit12 x = digit12 (x % 12) := by
  unfold digit12
  rw [Nat.mod_mod]

private lemma digit12_step_aux :
    ∀ (r s : Fin 12),
      digit12 r.val = digit12 ((r.val + s.val) % 12) →
      digit12 ((r.val + s.val) % 12) = digit12 ((r.val + 2 * s.val) % 12) →
      s.val = 0 := by
  decide

private lemma digit12_step (a t : ℕ)
    (h1 : digit12 a = digit12 (a + t))
    (h2 : digit12 (a + t) = digit12 (a + 2 * t)) : 12 ∣ t := by
  have hm1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := Nat.add_mod a t 12
  have hm2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
  have e1 : digit12 (a % 12) = digit12 ((a % 12 + t % 12) % 12) := by
    rw [← digit12_mod a, ← hm1, ← digit12_mod (a + t)]
    exact h1
  have e2 : digit12 ((a % 12 + t % 12) % 12) = digit12 ((a % 12 + 2 * (t % 12)) % 12) := by
    rw [← hm1, ← digit12_mod (a + t), ← hm2, ← digit12_mod (a + 2 * t)]
    exact h2
  have hs0 := digit12_step_aux ⟨a % 12, Nat.mod_lt a (by omega)⟩
    ⟨t % 12, Nat.mod_lt t (by omega)⟩ e1 e2
  exact Nat.dvd_of_mod_eq_zero hs0

theorem base12_coloring :
    ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ,
      c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨0, by simp⟩, ?_⟩
    intro a t _ _
    simp
  | succ k ih =>
    obtain ⟨tail, htail⟩ := ih
    let c : ℕ → Fin (3 ^ (k + 1)) := fun x =>
      ⟨(digit12 x).val + 3 * (tail (x / 12)).val, by
        rw [pow_succ, Nat.mul_comm (3 ^ k) 3]
        have hd : (digit12 x).val < 3 := (digit12 x).isLt
        have ht : (tail (x / 12)).val < 3 ^ k := (tail (x / 12)).isLt
        have hmul : 3 * ((tail (x / 12)).val + 1) ≤ 3 * 3 ^ k :=
          Nat.mul_le_mul_left 3 ht
        omega⟩
    refine ⟨c, ?_⟩
    have hsplit : ∀ {x y : ℕ}, c x = c y → digit12 x = digit12 y ∧ tail (x / 12) = tail (y / 12) := by
      intro x y hxy
      have hv : (digit12 x).val + 3 * (tail (x / 12)).val =
          (digit12 y).val + 3 * (tail (y / 12)).val := congrArg Fin.val hxy
      have hdx : (digit12 x).val < 3 := (digit12 x).isLt
      have hdy : (digit12 y).val < 3 := (digit12 y).isLt
      have heq_d : (digit12 x).val = (digit12 y).val := by omega
      have heq_t : (tail (x / 12)).val = (tail (y / 12)).val := by omega
      exact ⟨Fin.ext heq_d, Fin.ext heq_t⟩
    intro a t h1 h2
    obtain ⟨hd1, ht1⟩ := hsplit h1
    obtain ⟨hd2, ht2⟩ := hsplit h2
    obtain ⟨u, rfl⟩ := digit12_step a t hd1 hd2
    have hdiv1 : (a + 12 * u) / 12 = a / 12 + u := by omega
    have hdiv2 : (a + 2 * (12 * u)) / 12 = a / 12 + 2 * u := by omega
    rw [hdiv1] at ht1 ht2
    rw [hdiv2] at ht2
    obtain ⟨v, hv⟩ := htail (a / 12) u ht1 ht2
    refine ⟨v, ?_⟩
    rw [hv, pow_succ]
    ring

end Erdos142Proof42475H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3_H2_R3.H2 := Erdos142Proof42475H1.base12_coloring
