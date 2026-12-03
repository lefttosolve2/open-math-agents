import OMAStatements.S_mo_376403
import Mathlib

-- Problem mo-376403: as indicated in a comment on the MathOverflow question, the problem reduces
-- to a cofinal ω-sequence. Enumerate the countable set of ordinals below α as e 0, e 1, ... and set
-- a 0 = 0, a (n+1) = succ (max (a n) (e n)): a strictly increasing sequence below α (α is a limit),
-- cofinal in α. For β < α let N β be the least n with β < a n, and put f β = a (N β - 2) when
-- N β ≥ 2 and f β = 0 otherwise. Then f β < a (N β - 1) ≤ β, f is monotone because N is, and
-- f (a (k+2)) ≥ a k, so the image of f is cofinal.

open Ordinal Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_376403.main := by
  intro α hα hc
  classical
  have hpos : 0 < α := by simpa using hα.bot_lt
  haveI : Countable (Set.Iio α) := by
    rw [← mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]; exact hc
  haveI : Nonempty (Set.Iio α) := ⟨⟨0, hpos⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio α)
  let a : ℕ → Ordinal.{0} := fun n => Nat.rec 0 (fun n an => Order.succ (max an (e n).1)) n
  have haS : ∀ n, a (n + 1) = Order.succ (max (a n) (e n).1) := fun n => rfl
  have hlt : ∀ n, a n < α := by
    intro n
    induction n with
    | zero => exact hpos
    | succ n ih => rw [haS]; exact hα.succ_lt (max_lt ih (e n).2)
  have hsm : StrictMono a := strictMono_nat_of_lt_succ (fun n => by
    rw [haS]; exact Order.lt_succ_of_le (le_max_left _ _))
  have hcof : ∀ δ < α, ∃ n, δ < a n := by
    intro δ hδ
    obtain ⟨n, hn⟩ := he ⟨δ, hδ⟩
    refine ⟨n + 1, ?_⟩
    rw [haS]
    have : (e n).1 = δ := by rw [hn]
    exact Order.lt_succ_of_le (this ▸ le_max_right _ _)
  let N : Ordinal.{0} → ℕ := fun β => sInf {n | β < a n}
  have hspec : ∀ β < α, β < a (N β) := fun β hβ => Nat.sInf_mem (hcof β hβ)
  have hmin : ∀ β m, m < N β → ¬ β < a m := fun β m hm => Nat.notMem_of_lt_sInf hm
  refine ⟨fun β => if 2 ≤ N β then a (N β - 2) else 0, ?_, ?_, ?_, ?_⟩
  · intro β _
    dsimp only
    split_ifs
    · exact hlt _
    · exact hpos
  · intro β hβ0 hβ
    dsimp only
    split_ifs with h2
    · have hm : ¬ β < a (N β - 1) := hmin β _ (by omega)
      have : a (N β - 2) < a (N β - 1) := hsm (by omega)
      exact lt_of_lt_of_le this (not_lt.1 hm)
    · exact hβ0
  · intro β γ hβγ hγ
    dsimp only
    have hle : N β ≤ N γ := Nat.sInf_le (lt_of_le_of_lt hβγ (hspec γ hγ))
    split_ifs with h1 h2
    · exact hsm.monotone (by omega)
    · omega
    · exact bot_le
    · exact le_rfl
  · intro δ hδ
    obtain ⟨k, hk⟩ := hcof δ hδ
    refine ⟨a (k + 2), hlt (k + 2), ?_⟩
    dsimp only
    have hgt : k + 2 < N (a (k + 2)) := hsm.lt_iff_lt.1 (hspec _ (hlt (k + 2)))
    rw [if_pos (by omega)]
    exact le_trans hk.le (hsm.monotone (by omega))
