import FormalConjectures.ErdosProblems.«669»
open Finset

/-!
# The pair-counting upper bound for Erdős 669

This refactors the merged Left to Solve proof. Each qualifying line contains at
least $\binom{k}{2}$ pairs. Distinct lines have disjoint sets of pairs because
two distinct points determine their line.
-/

open Erdos669
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.upper_bound := by
  classical
  intro k n hk
  have hk' : 0 < k.choose 2 := Nat.choose_pos hk
  rw [le_div_iff₀ (by exact_mod_cast hk' : 0 < (k.choose 2 : ℝ))]
  exact_mod_cast (show maxLinesAtLeast k n * k.choose 2 ≤ n.choose 2 from by
    apply (Nat.le_div_iff_mul_le hk').1
    apply csSup_le'
    rintro _ ⟨S, rfl, rfl⟩
    apply (Nat.le_div_iff_mul_le hk').2
    let T := linesWithAtLeastPointsFor k (S : Set ℝ²)
    have ht : T.Finite := ((S.finite_toSet.prod S.finite_toSet).image
      (fun z : ℝ² × ℝ² => affineSpan ℝ {z.1, z.2})).subset
      (fun _ ⟨⟨p, hp, q, hq, _, e⟩, _⟩ => ⟨(p, q), ⟨hp, hq⟩, e⟩)
    let P (L : AffineSubspace ℝ ℝ²) := (S.filter (· ∈ L)).powersetCard 2
    rw [Set.ncard_eq_toFinset_card T ht]
    calc
      _ ≤ ∑ L ∈ ht.toFinset, (P L).card := card_nsmul_le_sum _ _ _ fun L h => by
        have he : (↑(S.filter (· ∈ L)) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
          ext; simp [and_comm]
        rw [card_powersetCard]
        apply Nat.choose_le_choose
        rw [← Set.ncard_coe_finset, he]
        exact (ht.mem_toFinset.1 h).2
      _ = (ht.toFinset.biUnion P).card := (card_biUnion (by
        intro L hL M hM hne
        apply disjoint_left.2
        intro U hU hV
        obtain ⟨hU, hc⟩ := mem_powersetCard.1 hU
        have hV := (mem_powersetCard.1 hV).1
        obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.1 (by omega : 1 < U.card)
        have span (L) (hL : L ∈ ht.toFinset) (hp : p ∈ S.filter (· ∈ L))
            (hq : q ∈ S.filter (· ∈ L)) : affineSpan ℝ {p, q} = L := by
          obtain ⟨a, _, b, _, _, rfl⟩ := (ht.mem_toFinset.1 hL).1
          exact affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.1 hp).2
            (mem_filter.1 hq).2 hpq
        exact hne ((span L hL (hU hp) (hU hq)).symm.trans (span M hM (hV hp) (hV hq))))).symm
      _ ≤ _ := (card_le_card (biUnion_subset.2 fun L _ =>
        powersetCard_mono (S.filter_subset _))).trans_eq (card_powersetCard _ _))
