import OMAStatements.S_oeis_a081278
import Mathlib

namespace OMA.A081278proof
open OMA.S_oeis_a081278 Finset

noncomputable def g (s : ℕ) (k : ℕ) : ℚ :=
  (2 : ℚ) ^ (k + s) * (((k + s : ℕ) : ℚ) + 1) * (((k + s : ℕ) : ℚ) + 4) / 4

noncomputable def F (n s : ℕ) : ℚ := ∑ k ∈ range (n + 1), (n.choose k : ℚ) * g s k

theorem F_closed (n : ℕ) : ∀ s : ℕ, F n s =
    (2 : ℚ) ^ s * 3 ^ n * (4 * (n : ℚ) ^ 2 + 32 * n + 12 * s * n + 9 * (s : ℚ) ^ 2 + 45 * s + 36) / 36 := by
  induction n with
  | zero =>
    intro s
    simp [F, g]
    ring
  | succ n ih =>
    intro s
    have h := Finset.sum_choose_succ_mul (R := ℚ) (fun i _ => g s i) n
    have e : ∑ i ∈ range (n + 1), (n.choose i : ℚ) * g s (i + 1) = F n (s + 1) := by
      unfold F
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [g, show i + 1 + s = i + (s + 1) by ring]
    have hF : F (n + 1) s = F n s + F n (s + 1) := by
      unfold F at *
      rw [h, e]
    rw [hF, ih s, ih (s + 1)]
    push_cast
    ring

theorem cast_term (k : ℕ) :
    ((2 ^ k * (k + 1) * (k + 4) / 4 : ℕ) : ℚ) = g 0 k := by
  have hd : 4 ∣ 2 ^ k * (k + 1) * (k + 4) := by
    rcases k with _ | k
    · decide
    · rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · subst ht
        exact ⟨2 ^ (t + t) * (t + 1) * (t + t + 5), by ring⟩
      · subst ht
        exact ⟨2 ^ (2 * t) * (2 * t + 3) * (2 * t + 6), by ring⟩
  rw [Nat.cast_div hd (by norm_num)]
  simp [g]

theorem thm : type_of% @OMA.S_oeis_a081278.main := by
  intro n
  have hF := F_closed n 0
  have hq : ((a n : ℕ) : ℚ) = F n 0 := by
    unfold a
    push_cast
    unfold F
    exact Finset.sum_congr rfl (fun k _ => by rw [cast_term])
  have h9 : ((9 * a n : ℕ) : ℚ) = (((n ^ 2 + 8 * n + 9) * 3 ^ n : ℕ) : ℚ) := by
    push_cast
    rw [hq, hF]
    ring
  exact_mod_cast h9

end OMA.A081278proof

theorem OMA.solution : type_of% @OMA.S_oeis_a081278.main := OMA.A081278proof.thm
