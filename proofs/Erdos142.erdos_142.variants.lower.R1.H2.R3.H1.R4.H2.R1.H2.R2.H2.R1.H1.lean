import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Second moment of window counts (step `H1`)

For `T ⊆ [1, K]` and `M > 0`, `∑_{t ∈ [1, K + M]} |{x ∈ T : x ≤ t < x + M}|² = ∑_{x, y ∈ T} (min x y + M - max x y)`
(truncated subtraction).

Proof. The square of the count is the number of pairs `(x, y)` of `T` whose windows both contain `t`. Exchanging
the sums, the pair `(x, y)` is counted once for every `t` with `max x y ≤ t < min x y + M`, and all such `t`
lie in `[1, K + M]`.
-/

namespace E142Window

open Finset

theorem h1_main : ∀ (K M : ℕ) (T : Finset ℕ), T ⊆ Icc 1 K → 0 < M →
    (∑ t ∈ Icc 1 (K+M), (T.filter (fun x => x ≤ t ∧ t < x+M)).card^2) =
      ∑ x ∈ T, ∑ y ∈ T, (min x y + M - max x y) := by
  intro K M T hT hM
  have h1 : ∀ t, (T.filter (fun x => x ≤ t ∧ t < x + M)).card ^ 2 =
      ∑ x ∈ T, ∑ y ∈ T, if (x ≤ t ∧ t < x + M) ∧ (y ≤ t ∧ t < y + M) then 1 else 0 := by
    intro t
    rw [sq, card_filter, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : x ≤ t ∧ t < x + M <;> by_cases hy : y ≤ t ∧ t < y + M <;> simp [hx, hy]
  rw [sum_congr rfl (fun t _ => h1 t), sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← card_filter]
  have hx1 := mem_Icc.mp (hT hx)
  have hy1 := mem_Icc.mp (hT hy)
  have hset : (Icc 1 (K + M)).filter (fun t => (x ≤ t ∧ t < x + M) ∧ (y ≤ t ∧ t < y + M)) =
      Ico (max x y) (min x y + M) := by
    ext t
    simp only [mem_filter, mem_Icc, mem_Ico]
    omega
  rw [hset, Nat.card_Ico]

end E142Window

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1.H1 :=
  E142Window.h1_main
