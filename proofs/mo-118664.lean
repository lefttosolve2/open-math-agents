import OMAStatements.S_mo_118664
import Mathlib

/-!
The two word counts agree (constancy on cycles is the same as invariance under the
permutation), so the claim is Moebius inversion on the Boolean lattice of cut sets:
summing the signed sums over all subsets D of T returns the value at T. Uniqueness of the
coefficients follows by strong induction on T, since the matrix of the fundamental
functions is unitriangular. In degree zero everything is a sum over one-point types.
-/

open OMA.S_mo_118664 in
theorem OMA.solution : type_of% @OMA.S_mo_118664.main := by
  have hfix : ∀ (r : ℕ) (σ : Equiv.Perm (Fin r)) (T : Finset (Fin (r - 1))),
      fixedWords σ T = cyclePowerSumCoord σ T := by
    intro r σ T
    unfold fixedWords cyclePowerSumCoord
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_left' ?_
    constructor
    · intro h i j hij
      have hn : ∀ n : ℕ, ∀ i, w ((σ ^ n) i) = w i := by
        intro n
        induction n with
        | zero =>
          intro i
          simp
        | succ n ih =>
          intro i
          rw [pow_succ, Equiv.Perm.mul_apply, ih, h]
      obtain ⟨n, rfl⟩ := hij.exists_nat_pow_eq
      exact (hn n i).symm
    · intro h i
      exact h (σ i) i (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))
  have hfw : ∀ (σ : Equiv.Perm (Fin 0)) (T : Finset (Fin (0 - 1))), fixedWords σ T = 1 := by
    intro σ T
    unfold fixedWords
    rw [Finset.card_eq_one]
    refine ⟨fun i => i, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      exact Subsingleton.elim _ _
    · intro _
      exact ⟨fun i => i.elim0, Subsingleton.elim _ _⟩
  have hN : (Fintype.card (Equiv.Perm (Fin 0)) : ℂ) = 1 := by
    rw [Fintype.card_unique]
    exact Nat.cast_one
  refine ⟨?_, ?_, ?_⟩
  · intro r χ ψ
    have mob : ∀ (f : Finset (Fin (r - 1)) → ℂ) (T : Finset (Fin (r - 1))),
        ∑ D ∈ T.powerset, ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * f U = f T := by
      intro f T
      rw [Finset.sum_comm' (s' := fun U => T.powerset.filter (fun D => U ⊆ D))
        (t' := T.powerset)
        (by
          intro D U
          simp only [Finset.mem_powerset, Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, h2⟩, h2.trans h1⟩
          · rintro ⟨⟨h1, h2⟩, -⟩
            exact ⟨h1, h2⟩)]
      have inner : ∀ U ∈ T.powerset,
          ∑ D ∈ T.powerset.filter (fun D => U ⊆ D), (-1 : ℂ) ^ (D \ U).card * f U =
            (if T \ U = ∅ then 1 else 0) * f U := by
        intro U hU
        rw [Finset.mem_powerset] at hU
        rw [← Finset.sum_mul]
        congr 1
        have hc : ∑ E ∈ (T \ U).powerset, (-1 : ℂ) ^ E.card = if T \ U = ∅ then 1 else 0 := by
          exact_mod_cast Finset.sum_powerset_neg_one_pow_card (x := T \ U)
        rw [← hc]
        refine Finset.sum_nbij' (fun D => D \ U) (fun E => E ∪ U) ?_ ?_ ?_ ?_ ?_
        · intro D hD
          rw [Finset.mem_filter, Finset.mem_powerset] at hD
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hD.1 (Finset.Subset.refl U))
        · intro E hE
          rw [Finset.mem_powerset] at hE
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hE.trans Finset.sdiff_subset) hU,
            Finset.subset_union_right⟩
        · intro D hD
          rw [Finset.mem_filter] at hD
          exact Finset.sdiff_union_of_subset hD.2
        · intro E hE
          rw [Finset.mem_powerset] at hE
          exact Finset.union_sdiff_cancel_right
            (Finset.disjoint_of_subset_left hE Finset.sdiff_disjoint)
        · intro D _
          rfl
      rw [Finset.sum_congr rfl inner, Finset.sum_eq_single T]
      · rw [Finset.sdiff_self, if_pos rfl, one_mul]
      · intro U hU hne
        rw [Finset.mem_powerset] at hU
        have hTU : T \ U ≠ ∅ := fun h =>
          hne (Finset.Subset.antisymm hU (Finset.sdiff_eq_empty_iff_subset.mp h))
        rw [if_neg hTU, zero_mul]
      · intro h
        exact absurd (Finset.mem_powerset_self T) h
    have e1 : ∀ (T : Finset (Fin (r - 1))) (G : Finset (Fin (r - 1)) → ℂ),
        ∑ D, G D * fundamental D T = ∑ D ∈ T.powerset, G D := by
      intro T G
      calc ∑ D, G D * fundamental D T = ∑ D ∈ T.powerset, G D * fundamental D T :=
            (Finset.sum_subset (Finset.subset_univ _) (fun D _ hD => by
              have hDT : ¬ D ⊆ T := fun h => hD (Finset.mem_powerset.mpr h)
              simp only [fundamental, if_neg hDT, mul_zero])).symm
        _ = ∑ D ∈ T.powerset, G D := Finset.sum_congr rfl (fun D hD => by
              simp only [fundamental, if_pos (Finset.mem_powerset.mp hD), mul_one])
    have hmain : ∀ T, characteristic (χ * ψ) T =
        ∑ D : Finset (Fin (r - 1)), coefficient χ ψ D * fundamental D T := by
      intro T
      rw [e1 T (coefficient χ ψ)]
      simp only [coefficient, characteristic]
      rw [← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_sum, mob (fun U => (fixedWords σ U : ℂ)) T, hfix]
      simp only [Pi.mul_apply]
    refine ⟨hmain, ?_⟩
    intro c hc
    funext T
    induction T using Finset.strongInduction with
    | H T ih =>
      have h2 : ∑ D ∈ T.powerset, c D = ∑ D ∈ T.powerset, coefficient χ ψ D := by
        rw [← e1 T c, ← e1 T (coefficient χ ψ), ← hc T, ← hmain T]
      rw [← Finset.add_sum_erase T.powerset c (Finset.mem_powerset_self T),
        ← Finset.add_sum_erase T.powerset (coefficient χ ψ) (Finset.mem_powerset_self T)] at h2
      have h3 : ∑ D ∈ T.powerset.erase T, c D =
          ∑ D ∈ T.powerset.erase T, coefficient χ ψ D :=
        Finset.sum_congr rfl (fun D hD =>
          ih D (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hD).2, (Finset.mem_erase.mp hD).1⟩))
      rw [h3] at h2
      exact add_right_cancel h2
  · unfold characteristic
    rw [hN, div_one, Fintype.sum_unique, ← hfix 0, hfw]
    simp
  · unfold coefficient
    rw [hN, div_one, Fintype.sum_unique, Finset.powerset_empty, Finset.sum_singleton, hfw]
    simp
