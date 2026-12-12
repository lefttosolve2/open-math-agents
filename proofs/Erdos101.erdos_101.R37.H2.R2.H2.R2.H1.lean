import OMAReductions.R_Erdos101_erdos_101_R37_H2_R2_H2_R2
import Mathlib
namespace OMAProof107029H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R2.H1 := by
  intro ε hε n B hB hord E hE hrep
  have key : ∀ k : ℕ, ∀ (C : Fin 4 → Finset ℝ²) (F : Finset (ℝ × ℝ)),
      (∑ i, (C i).card) = k →
      (∀ e ∈ F, ∀ i, ∃ p ∈ C i, p 1 = e.1 * p 0 + e.2) →
      ∃ (C' : Fin 4 → Finset ℝ²) (F' : Finset (ℝ × ℝ)), F' ⊆ F ∧ (∀ i, C' i ⊆ C i) ∧
        (F.card : ℝ) ≤ F'.card + ε / 8 * n * k ∧
        (∀ e ∈ F', ∀ i, ∃ p ∈ C' i, p 1 = e.1 * p 0 + e.2) ∧
        ∀ i, ∀ p ∈ C' i, ε / 8 * n ≤ ((F'.filter fun e => p 1 = e.1 * p 0 + e.2).card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro C F hk hF
    by_cases hall : ∀ i, ∀ p ∈ C i,
        ε / 8 * n ≤ ((F.filter fun e => p 1 = e.1 * p 0 + e.2).card : ℝ)
    · refine ⟨C, F, subset_refl _, fun i => subset_refl _, ?_, hF, hall⟩
      have : (0 : ℝ) ≤ ε / 8 * n * k := by positivity
      linarith
    · push Not at hall
      obtain ⟨i, p, hp, hdeg⟩ := hall
      set C1 := Function.update C i ((C i).erase p) with hC1
      set F1 := F.filter (fun e => ¬ (p 1 = e.1 * p 0 + e.2)) with hF1
      have h4 : C1 i = (C i).erase p := by rw [hC1, Function.update_self]
      have hne : ∀ j, j ≠ i → C1 j = C j := fun j hj => by rw [hC1, Function.update_of_ne hj]
      have hk1 : (∑ j, (C1 j).card) + 1 = k := by
        have he := Finset.card_erase_add_one hp
        have h1 : ∑ j, (C1 j).card = (C1 i).card + ∑ j ∈ Finset.univ.erase i, (C1 j).card :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have h2 : ∑ j, (C j).card = (C i).card + ∑ j ∈ Finset.univ.erase i, (C j).card :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have h3 : ∑ j ∈ Finset.univ.erase i, (C1 j).card = ∑ j ∈ Finset.univ.erase i, (C j).card :=
          Finset.sum_congr rfl (fun j hj => by rw [hne j (Finset.ne_of_mem_erase hj)])
        rw [h1, h3, h4]
        rw [h2] at hk
        omega
      have hF1' : ∀ e ∈ F1, ∀ j, ∃ q ∈ C1 j, q 1 = e.1 * q 0 + e.2 := by
        intro e he j
        obtain ⟨heF, hpe⟩ := Finset.mem_filter.mp he
        obtain ⟨q, hq, hqe⟩ := hF e heF j
        by_cases hj : j = i
        · refine ⟨q, ?_, hqe⟩
          rw [hj, h4]
          rw [hj] at hq
          exact Finset.mem_erase.mpr ⟨fun h => hpe (by rw [← h]; exact hqe), hq⟩
        · exact ⟨q, by rw [hne j hj]; exact hq, hqe⟩
      obtain ⟨C', F', hF'sub, hC'sub, hcnt, hrep', hdeg'⟩ :=
        ih (k - 1) (by omega) C1 F1 (by omega) hF1'
      refine ⟨C', F', hF'sub.trans (Finset.filter_subset _ _), fun j => (hC'sub j).trans ?_, ?_,
        hrep', hdeg'⟩
      · by_cases hj : j = i
        · rw [hj, h4]; exact Finset.erase_subset _ _
        · rw [hne j hj]
      · have hsplit := Finset.card_filter_add_card_filter_not (s := F)
          (fun e => p 1 = e.1 * p 0 + e.2)
        have hs : (F.card : ℝ) = (F.filter fun e => p 1 = e.1 * p 0 + e.2).card + F1.card := by
          exact_mod_cast hsplit.symm
        have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hk'] at hcnt
        linarith
  obtain ⟨C, F, hFE, hCB, hcnt, hrepF, hdegF⟩ := key _ B E rfl hrep
  have hsum' : (∑ i, (B i).card) ≤ 4 * n := by
    calc (∑ i, (B i).card) ≤ ∑ _i : Fin 4, n := Finset.sum_le_sum (fun i _ => hB i)
      _ = 4 * n := by simp
  have hsum : ((∑ i, (B i).card : ℕ) : ℝ) ≤ 4 * n := by exact_mod_cast hsum'
  have hm : ε / 8 * n * ((∑ i, (B i).card : ℕ) : ℝ) ≤ ε / 8 * n * (4 * n) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hF2 : ε / 2 * (n : ℝ) ^ 2 ≤ F.card := by nlinarith
  refine ⟨C, F, hCB, hFE, hF2, ?_, hrepF, hdegF⟩
  intro i
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · rw [hn0]; simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  obtain ⟨j, hji⟩ : ∃ j : Fin 4, j ≠ i := ⟨if i = 0 then 1 else 0, by
    split_ifs with h
    · subst h; decide
    · exact fun e => h e.symm⟩
  rcases F.eq_empty_or_nonempty with hF0 | ⟨l0, hl0⟩
  · rw [hF0] at hF2; simp at hF2; nlinarith
  have hne : ∀ l ∈ F, ∃ pq : ℝ² × ℝ², pq.1 ∈ C i ∧ pq.2 ∈ C j ∧
      pq.1 1 = l.1 * pq.1 0 + l.2 ∧ pq.2 1 = l.1 * pq.2 0 + l.2 := by
    intro l hl
    obtain ⟨p, hp, hpl⟩ := hrepF l hl i
    obtain ⟨q, hq, hql⟩ := hrepF l hl j
    exact ⟨(p, q), hp, hq, hpl, hql⟩
  choose! g hg1 hg2 hg3 hg4 using hne
  have hinj : Set.InjOn g (F : Set (ℝ × ℝ)) := by
    intro l hl l' hl' he
    have hl2 := Finset.mem_coe.mp hl
    have hl2' := Finset.mem_coe.mp hl'
    have a1 := hg3 l hl2
    have a2 := hg4 l hl2
    have b1 := hg3 l' hl2'
    have b2 := hg4 l' hl2'
    rw [← he] at b1 b2
    have hx : (g l).1 0 ≠ (g l).2 0 := by
      have hp := hCB i (hg1 l hl2)
      have hq := hCB j (hg2 l hl2)
      rcases lt_or_gt_of_ne hji with h | h
      · exact ne_of_gt (hord j i h _ hq _ hp)
      · exact ne_of_lt (hord i j h _ hp _ hq)
    have hm : (l.1 - l'.1) * ((g l).1 0 - (g l).2 0) = 0 := by
      linear_combination b1 - b2 - a1 + a2
    have e1 : l.1 = l'.1 := by
      have := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hx)
      linarith
    have e2 : l.2 = l'.2 := by
      rw [e1] at a1
      linarith
    exact Prod.ext e1 e2
  have hcard := Finset.card_le_card_of_injOn g
    (fun l hl => Finset.mem_product.mpr ⟨hg1 l hl, hg2 l hl⟩) hinj
  rw [Finset.card_product] at hcard
  have hCj : (C j).card ≤ n := (Finset.card_le_card (hCB j)).trans (hB j)
  have h1 : (F.card : ℝ) ≤ (C i).card * n := by
    have : F.card ≤ (C i).card * n := hcard.trans (Nat.mul_le_mul_left _ hCj)
    exact_mod_cast this
  have h2 : ε / 2 * (n : ℝ) * n ≤ (C i).card * n := by nlinarith
  exact le_of_mul_le_mul_right h2 hnR

end OMAProof107029H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R2.H1 := OMAProof107029H1.main
