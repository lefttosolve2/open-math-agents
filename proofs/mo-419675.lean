import OMAStatements.S_mo_419675
import Mathlib

/-!
# Proof of `OMA.S_mo_419675.main`

We prove `OMA.S_mo_419675.main` by double counting `inc (c d) (c (rot (flip d)))` over all darts
`d : D`:
* Partitioning by `face d : F`, every face other than `outer` sums to `0` while `outer` is nonzero,
  so the total sum is nonzero.
* Reindexing by the involution `flip` (`c (flip d) = c d`), the total sum equals
  `∑ d, inc (c d) (c (rot d))`.
* If no vertex sees all three colors, each vertex `v` misses some color `miss v : Fin 3`, so on
  `Fin 3 \ {miss v}` the signed increment `inc` is exact (`pot (miss v) b - pot (miss v) a`).
  Since `vertex (rot d) = vertex d`, the vertex sum telescopes to `0` via `Equiv.sum_comp rot`,
  a contradiction.
-/

namespace OMA.P_mo_419675

private def pot (m a : Fin 3) : ℤ :=
  if a = m + 2 then 1 else 0

private lemma inc_eq_sub_pot (m a b : Fin 3) (ha : a ≠ m) (hb : b ≠ m) :
    OMA.S_mo_419675.inc a b = pot m b - pot m a := by
  revert m a b ha hb
  decide

private lemma solution_aux : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer hflip _ hrot_v _ hcf houter hother
  by_contra hno
  push Not at hno
  choose miss hmiss using hno
  have hface_sum :
      (∑ d : D, OMA.S_mo_419675.inc (c d) (c (rot (flip d)))) =
        ∑ d : D, if face d = outer then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0 := by
    calc
      (∑ d : D, OMA.S_mo_419675.inc (c d) (c (rot (flip d))))
          = ∑ d : D, ∑ f : F,
              if face d = f then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0 := by
            refine Finset.sum_congr rfl fun d _ => ?_
            simp
      _ = ∑ f : F, ∑ d : D,
              if face d = f then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0 :=
            Finset.sum_comm
      _ = ∑ d : D, if face d = outer then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0 :=
            Finset.sum_eq_single outer (fun f _ hfo => hother f hfo) (fun h => absurd (Finset.mem_univ _) h)
  have hne : (∑ d : D, OMA.S_mo_419675.inc (c d) (c (rot (flip d)))) ≠ 0 := by
    rw [hface_sum]
    exact houter
  let g : D → ℤ := fun d => pot (miss (vertex d)) (c d)
  have hflip_sum :
      (∑ d : D, OMA.S_mo_419675.inc (c d) (c (rot (flip d)))) =
        ∑ d : D, OMA.S_mo_419675.inc (c d) (c (rot d)) := by
    rw [← Equiv.sum_comp flip (fun d => OMA.S_mo_419675.inc (c d) (c (rot (flip d))))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hcf d, hflip d]
  have hzero : (∑ d : D, OMA.S_mo_419675.inc (c d) (c (rot d))) = 0 := by
    have hpt : ∀ d : D, OMA.S_mo_419675.inc (c d) (c (rot d)) = g (rot d) - g d := by
      intro d
      have h1 : c d ≠ miss (vertex d) := hmiss (vertex d) d rfl
      have h2 : c (rot d) ≠ miss (vertex d) := hmiss (vertex d) (rot d) (hrot_v d)
      dsimp [g]
      rw [hrot_v d]
      exact inc_eq_sub_pot (miss (vertex d)) (c d) (c (rot d)) h1 h2
    simp_rw [hpt, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp rot g, sub_self]
  exact hne (hflip_sum.trans hzero)

end OMA.P_mo_419675

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := OMA.P_mo_419675.solution_aux
