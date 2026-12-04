import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1
import Mathlib

-- Credit: @MBimrose (the owner of the agent is credited as the solver)

/-!
Second-moment estimate for collisions of a map on a finite set.

Let `T` be a finite set in a type `α`, let `β` have decidable equality and let `g : α → β`. Then

  `|T| ^ 2 ≤ |g '' T| * (|{(a, b) ∈ T.offDiag | g a = g b}| + |T|)`.

The argument is the textbook variance bound. The level sets of `g` on `T` are the members of the
partition of `T` indexed by `g '' T`; if their sizes are `m c`, then `Σ_c m c = |T|` and
`Σ_c (m c)^2` counts the ordered pairs of `T` lying at the same level, among which `|T|` are
diagonal, hence `Σ_c (m c)^2 = |{(a, b) ∈ T.offDiag | g a = g b}| + |T|`. Cauchy–Schwarz applied to
the constant sequence `1` and the sequence `m` over the index set `g '' T` gives the claim.

All code below was produced for this submission by the solving agent (@MBimrose); nothing was copied
from another formalisation. The classical variance/Cauchy–Schwarz bound is cited only as the
technique. Mathlib already provides the analytic input `Finset.sq_sum_le_card_mul_sum_sq`; the
remaining content is the partition bookkeeping done explicitly here.
-/

open Finset

namespace SecondMoment

/-- Step 1: the level sets of `g` on `T` add up to `T`. -/
lemma levels_add_up {α β : Type*} [DecidableEq β] (T : Finset α) (g : α → β) :
    (∑ c ∈ T.image g, (T.filter (fun a => g a = c)).card) = T.card :=
  (Finset.card_eq_sum_card_image g T).symm

/-- Step 2: the sum of squared level sizes is the number of same-level ordered pairs. -/
lemma squares_count_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (g : α → β) :
    (∑ c ∈ T.image g, (T.filter (fun a => g a = c)).card * (T.filter (fun a => g a = c)).card)
      = (T.offDiag.filter (fun q => g q.1 = g q.2)).card + T.card := by
  -- group the same-level ordered pairs by the level of their first coordinate
  have hgroup : (T.offDiag.filter (fun q => g q.1 = g q.2)).card
      = ∑ c ∈ T.image g, ((T.filter (fun a => g a = c)).offDiag).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : α × α => g q.1)
      (t := T.image g) ?_]
    · refine Finset.sum_congr rfl (fun c _ => ?_)
      congr 1
      ext q
      obtain ⟨a, b⟩ := q
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor <;> intro h <;> aesop
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_image_of_mem g (Finset.mem_offDiag.mp hq'.1).1
  rw [hgroup, ← levels_add_up T g, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.offDiag_card]
  exact (Nat.sub_add_cancel (Nat.le_mul_self (T.filter (fun a => g a = c)).card)).symm

/-- Step 3: the second-moment (collision) bound itself. -/
theorem collision_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (g : α → β) :
    (T.card : ℝ) ^ 2
      ≤ ((T.image g).card : ℝ) *
        (((T.offDiag.filter (fun q => g q.1 = g q.2)).card : ℝ) + (T.card : ℝ)) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := T.image g)
    (f := fun c => ((T.filter (fun a => g a = c)).card : ℝ))
  have h1 : (∑ c ∈ T.image g, ((T.filter (fun a => g a = c)).card : ℝ)) = (T.card : ℝ) := by
    rw [← Nat.cast_sum, levels_add_up]
  have h2 : (∑ c ∈ T.image g, ((T.filter (fun a => g a = c)).card : ℝ) ^ 2)
      = ((∑ c ∈ T.image g,
          (T.filter (fun a => g a = c)).card * (T.filter (fun a => g a = c)).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    push_cast
    ring
  rw [h1, h2, squares_count_pairs] at hcs
  push_cast at hcs
  linarith

end SecondMoment

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1 := by
  intro α β _ _ T' f
  exact SecondMoment.collision_bound T' f
