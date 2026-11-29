import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1
import Mathlib

open Erdos142

namespace OMAProofSubaddPow


lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

theorem bdd (k N : ℕ) : BddAbove {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N),
    ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem card_le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N :=
  le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩

theorem exists_opt (k N : ℕ) (hk : 1 < k) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  have hmem : r k N ∈ {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply Nat.sSup_mem
    · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
      rw [apFree_iff hk]
      rintro ⟨a, d, -, h⟩
      simpa using h 0 (by omega)
    · exact bdd k N
  obtain ⟨S, hS, hf, hc⟩ := hmem
  exact ⟨S, hS, hf, hc⟩

theorem subadd (k M N : ℕ) (hk : 2 ≤ k) : r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hc⟩ := exists_opt k (M + N) (by omega)
  have hSb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ M + N := fun x hx => Finset.mem_Icc.mp (hS hx)
  set S1 := S.filter (fun x => x ≤ M) with hS1
  set S2' := S.filter (fun x => ¬ x ≤ M) with hS2'
  set S2 := S2'.image (fun x => x - M) with hS2
  have hsplit : S1.card + S2'.card = S.card := Finset.card_filter_add_card_filter_not _
  have hc2 : S2.card = S2'.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    simp only [hS2', Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    simp only at hxy
    omega
  have h1 : S1.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      rw [hS1, Finset.mem_filter] at hx
      have := hSb x hx.1
      rw [Finset.mem_Icc]; omega
    · exact fun t ht => hf t (ht.trans (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have h2 : S2.card ≤ r k N := by
    apply card_le_r
    · intro x hx
      rw [hS2, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hS2', Finset.mem_filter] at hy
      have := hSb y hy.1
      rw [Finset.mem_Icc]; omega
    · rw [apFree_iff (by omega)]
      rintro ⟨a, d, hd, h⟩
      rw [apFree_iff (by omega)] at hf
      apply hf
      refine ⟨a + M, d, hd, fun i hi => ?_⟩
      have := h i hi
      rw [Finset.mem_coe, hS2, Finset.mem_image] at this
      obtain ⟨y, hy, hye⟩ := this
      rw [hS2', Finset.mem_filter] at hy
      have hyx : a + M + i * d = y := by omega
      rw [Finset.mem_coe, hyx]; exact hy.1
  omega

theorem r_le (k N : ℕ) : r k N ≤ N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem mul_le (k M : ℕ) (hk : 2 ≤ k) : ∀ q : ℕ, r k (q * M) ≤ q * r k M
  | 0 => by simpa using r_le k 0
  | q + 1 => by
    have h1 := subadd k (q * M) M hk
    have h2 := mul_le k M hk q
    simp only [add_mul, one_mul]
    omega

/-- Subadditivity iterated: `r 4 (3^m) = r 4 (3^(m-t) * 3^t) ≤ 3^(m-t) * r 4 (3^t)`. -/
theorem solve (m t : ℕ) (htm : t ≤ m) : r 4 (3 ^ m) ≤ 3 ^ (m - t) * r 4 (3 ^ t) := by
  have := mul_le 4 (3 ^ t) (by norm_num) (3 ^ (m - t))
  rwa [← pow_add, Nat.sub_add_cancel htm] at this

end OMAProofSubaddPow

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1.H1 := fun m t _ htm => OMAProofSubaddPow.solve m t htm
