import OMAStatements.S_mo_287565
import Mathlib

-- Credit: @Oceanswave

/-!
# Solution to MathOverflow 287565

By the pigeonhole principle applied to the difference map `(i, j) ↦ x j - x i` from the
`n(n - 1)` off-diagonal pairs of `Fin n × Fin n` into the `|G| - 1` nonzero elements of `G`,
there is a nonzero translation `t ∈ G` whose fiber `P` satisfies `n(n - 1) ≤ (|G| - 1) * |P|`.
Injectivity of `x` makes both coordinate projections injective on `P`, and the relation
`x p.2 = x p.1 + t` forces `x p.1 - x q.1 = x p.2 - x q.2` for all `p, q ∈ P`, so `P` is a
partial symmetry of `M`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  intro n hn G _ _ M x hM
  classical
  let S : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  let T : Finset G := (Finset.univ : Finset G).erase 0
  let f : Fin n × Fin n → G := fun p => x p.2 - x p.1
  have hS_card : S.card = n * (n - 1) := by
    simp only [S, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    rw [Nat.mul_sub_one]
  have hT_card : T.card = Fintype.card G - 1 := by
    simp only [T, Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ]
  have hcard_le : n ≤ Fintype.card G := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective x x.injective
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hmaps : (S : Set (Fin n × Fin n)).MapsTo f T := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp (Finset.mem_coe.mp hp)).2.2
    have hsub : f p ≠ 0 := sub_ne_zero.mpr (fun h => hne (x.injective h.symm))
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hsub, Finset.mem_univ _⟩)
  obtain ⟨t, htT, ht_max⟩ :=
    Finset.exists_max_image T (fun u => (S.filter (fun p => f p = u)).card) hT_ne
  let P : Finset (Fin n × Fin n) := S.filter (fun p => f p = t)
  have ht_ne : t ≠ 0 := (Finset.mem_erase.mp htT).1
  have hP_shift : ∀ p ∈ P, x p.2 = x p.1 + t := by
    intro p hp
    have hfp : x p.2 - x p.1 = t := (Finset.mem_filter.mp hp).2
    rw [← hfp]
    abel
  refine ⟨t, P, ht_ne, hP_shift, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp q hq hpq
      have h1 : x p.2 = x q.2 := by
        rw [hP_shift p hp, hP_shift q hq, hpq]
      exact Prod.ext hpq (x.injective h1)
    · intro p hp q hq hpq
      have h1 : x p.1 + t = x q.1 + t := by
        rw [← hP_shift p hp, ← hP_shift q hq, hpq]
      exact Prod.ext (x.injective (add_right_cancel h1)) hpq
    · intro p hp
      exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
    · intro p hp q hq
      apply hM p.1 q.1 p.2 q.2
      rw [hP_shift p hp, hP_shift q hq]
      abel
  · calc n * (n - 1) = S.card := hS_card.symm
      _ = ∑ u ∈ T, (S.filter (fun p => f p = u)).card := Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _u ∈ T, P.card := Finset.sum_le_sum fun u hu => ht_max u hu
      _ = T.card * P.card := by simp only [Finset.sum_const, smul_eq_mul]
      _ = (Fintype.card G - 1) * P.card := by rw [hT_card]
