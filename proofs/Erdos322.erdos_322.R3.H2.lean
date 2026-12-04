import OMAReductions.R_Erdos322_erdos_322_R3

/-! Group equal-sum arrays by their common sum and count each fiber row by row. -/

-- Credit: @Suaffeng

open Finset Erdos322

namespace OMA.Erdos322FiberCount

private def commonSum {k N : ℕ} (a : Fin k → Fin (2 * N + 1)) : ℕ :=
  ∑ i, (a i : ℕ) ^ k

private def rows (k n : ℕ) : Finset (Fin k → Fin (n + 1)) :=
  Finset.univ.filter fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n

private def arrays (k m N : ℕ) : Finset (Fin (m + 1) → Fin k → Fin (2 * N + 1)) :=
  Finset.univ.filter fun a =>
    (∀ j i, 0 < (a j i : ℕ)) ∧ commonSum (a 0) ∈ Finset.Ioc N (2 * N) ∧
      ∀ j, commonSum (a j) = commonSum (a 0)

private theorem fiber_bound (k m N n : ℕ) (hk : 3 ≤ k) :
    ((arrays k m N).filter (fun a => commonSum (a 0) = n)).card ≤
      representationCount k n ^ (m + 1) := by
  let fiber := (arrays k m N).filter (fun a => commonSum (a 0) = n)
  have spec (a : fiber) :
      (∀ j i, 0 < (a.val j i : ℕ)) ∧ ∀ j, commonSum (a.val j) = n := by
    have h := Finset.mem_filter.mp a.property
    have ha := (Finset.mem_filter.mp h.1).2
    exact ⟨ha.1, fun j => (ha.2.2 j).trans h.2⟩
  have bound (a : fiber) (j : Fin (m + 1)) (i : Fin k) : (a.val j i : ℕ) < n + 1 := by
    have hpow : (a.val j i : ℕ) ≤ (a.val j i : ℕ) ^ k := Nat.le_self_pow (by omega) _
    have hsum : (a.val j i : ℕ) ^ k ≤ commonSum (a.val j) :=
      Finset.single_le_sum (f := fun t => (a.val j t : ℕ) ^ k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (hpow.trans (hsum.trans_eq ((spec a).2 j)))
  let narrow (a : fiber) (j : Fin (m + 1)) (i : Fin k) : Fin (n + 1) :=
    ⟨a.val j i, bound a j i⟩
  let toRows (a : fiber) (j : Fin (m + 1)) : rows k n :=
    ⟨narrow a j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (spec a).1 j, (spec a).2 j⟩⟩
  have injective : Function.Injective toRows := by
    intro a b hab
    apply Subtype.ext
    funext j i
    apply Fin.ext
    exact congrArg (fun r : Fin (m + 1) → rows k n => ((r j).val i : ℕ)) hab
  have hcard := Fintype.card_le_of_injective toRows injective
  rw [Fintype.card_pi_const, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

private theorem solution : OMA.R_Erdos322_erdos_322_R3.H2 := by
  intro k m N hk
  let key (a : Fin (m + 1) → Fin k → Fin (2 * N + 1)) := commonSum (a 0)
  have maps : Set.MapsTo key (arrays k m N : Set (Fin (m + 1) → Fin k → Fin (2 * N + 1)))
      (Finset.Ioc N (2 * N) : Set ℕ) := by
    intro a ha
    exact (Finset.mem_filter.mp ha).2.2.1
  change (arrays k m N).card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise maps]
  exact Finset.sum_le_sum fun n _ => fiber_bound k m N n hk

end OMA.Erdos322FiberCount

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R3.H2 := OMA.Erdos322FiberCount.solution
