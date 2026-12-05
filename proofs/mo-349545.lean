import OMAStatements.S_mo_349545
import Mathlib

/-!
Johnson bound by double counting. For a point `x`, the blocks through `x`, with `x` removed,
are pairwise disjoint `(k-1)`-subsets of the other `v-1` points, so at most `(v-1)/(k-1)`
blocks pass through `x`. Summing over points counts every block `k` times. The second claim
follows from the first with `k = 6`: `v * ((v-1)/5) / 6 ≤ 550 / 6 = 91`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_349545.main := by
  have key : ∀ v k : ℕ, 2 ≤ k → ∀ B : Finset (Finset (Fin v)), OMA.S_mo_349545.IsPacking v k B →
      B.card ≤ v * ((v - 1) / (k - 1)) / k := by
    intro v k hk B hB
    obtain ⟨hcard, hpair⟩ := hB
    have hloc : ∀ x : Fin v, (B.filter (fun b => x ∈ b)).card ≤ (v - 1) / (k - 1) := by
      intro x
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hdisj : ((B.filter (fun b => x ∈ b)) : Set (Finset (Fin v))).PairwiseDisjoint
          (fun b => b.erase x) := by
        intro b hb c hc hbc
        rw [Finset.mem_coe, Finset.mem_filter] at hb hc
        show Disjoint (b.erase x) (c.erase x)
        rw [Finset.disjoint_left]
        intro y hyb hyc
        rw [Finset.mem_erase] at hyb hyc
        exact hbc (hpair x y (Ne.symm hyb.1) b hb.1 c hc.1 hb.2 hyb.2 hc.2 hyc.2)
      have h1 := Finset.card_biUnion hdisj
      have h2 : ∑ b ∈ B.filter (fun b => x ∈ b), (b.erase x).card
          = (B.filter (fun b => x ∈ b)).card * (k - 1) := by
        rw [Finset.sum_congr rfl (fun b hb => (show (b.erase x).card = k - 1 by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hb).2,
            hcard b (Finset.mem_filter.1 hb).1])), Finset.sum_const, smul_eq_mul]
      have h3 : ((B.filter (fun b => x ∈ b)).biUnion (fun b => b.erase x))
          ⊆ Finset.univ.erase x := by
        intro y hy
        rw [Finset.mem_biUnion] at hy
        obtain ⟨b, _, hyb⟩ := hy
        rw [Finset.mem_erase] at hyb ⊢
        exact ⟨hyb.1, Finset.mem_univ y⟩
      calc (B.filter (fun b => x ∈ b)).card * (k - 1)
          = ∑ b ∈ B.filter (fun b => x ∈ b), (b.erase x).card := h2.symm
        _ = ((B.filter (fun b => x ∈ b)).biUnion (fun b => b.erase x)).card := h1.symm
        _ ≤ (Finset.univ.erase x).card := Finset.card_le_card h3
        _ = v - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    have hdc : ∑ x : Fin v, (B.filter (fun b => x ∈ b)).card = B.card * k := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.univ)
        (t := B) (r := fun (x : Fin v) (b : Finset (Fin v)) => x ∈ b)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
      rw [this, Finset.sum_congr rfl (fun b hb => (show (Finset.univ.filter (fun x => x ∈ b)).card
        = k by simp [hcard b hb])), Finset.sum_const, smul_eq_mul]
    have hle : B.card * k ≤ v * ((v - 1) / (k - 1)) := by
      rw [← hdc]
      calc ∑ x : Fin v, (B.filter (fun b => x ∈ b)).card
          ≤ ∑ _x : Fin v, (v - 1) / (k - 1) := Finset.sum_le_sum (fun x _ => hloc x)
        _ = v * ((v - 1) / (k - 1)) := by simp
    exact (Nat.le_div_iff_mul_le (by omega)).2 hle
  refine ⟨key, fun v hv B hB => ?_⟩
  have h := key v 6 (by norm_num) B hB
  have h5 : (v - 1) / (6 - 1) ≤ 10 := by omega
  have h6 : v * ((v - 1) / (6 - 1)) ≤ 55 * 10 := Nat.mul_le_mul hv h5
  omega
