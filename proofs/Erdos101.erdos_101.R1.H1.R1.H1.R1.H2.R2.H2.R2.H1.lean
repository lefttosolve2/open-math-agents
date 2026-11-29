import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2
import Mathlib

namespace E101P56874H1
open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

lemma line_cap_five {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply h (P : Set ℝ²) (Finset.coe_subset.mpr (hP.trans (Finset.filter_subset ..)))
    P.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hP hp)).2
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

theorem h1_sol : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2.H1 := by
  intro η hη
  refine ⟨1, ?_⟩
  intro W1 W2 W3 d12 d13 d23 hN hcap C P _hP hfib hC ab hab
  classical
  let L : AffineSubspace ℝ ℝ² := line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)]
  let F : Finset W3 := (Finset.univ : Finset W3).filter (fun c => (ab.1, ab.2, c) ∈ C)
  let n : ℝ := (W1 ∪ W2 ∪ W3).card
  have hn1 : (1 : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast hN
  have hF_real : η * n ≤ (F.card : ℝ) := hfib ab hab
  have hF_pos_real : (0 : ℝ) < (F.card : ℝ) := lt_of_lt_of_le (mul_pos hη (by linarith)) hF_real
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast hF_pos_real)
  let Z : Finset W3 := (Finset.univ : Finset W3).filter (fun z => (z : ℝ²) ∈ L)
  have hZ_le : Z.card ≤ 2 := by
    let A1 := W1.filter (fun p => p ∈ L)
    let A2 := W2.filter (fun p => p ∈ L)
    let A3 := W3.filter (fun p => p ∈ L)
    have hdisj12 : Disjoint A1 A2 := d12.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hdisj13 : Disjoint A1 A3 := d13.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hdisj23 : Disjoint A2 A3 := d23.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    have hbound := line_cap_five hcap (ab.1 : ℝ²) (ab.2 : ℝ²)
    rw [Finset.filter_union, Finset.filter_union] at hbound
    change (A1 ∪ A2 ∪ A3).card ≤ 4 at hbound
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.card_union_of_disjoint hdisj12] at hbound
    have hA1 : 1 ≤ A1.card := Finset.one_le_card.mpr
      ⟨(ab.1 : ℝ²), Finset.mem_filter.mpr ⟨ab.1.property, left_mem_affineSpan_pair ..⟩⟩
    have hA2 : 1 ≤ A2.card := Finset.one_le_card.mpr
      ⟨(ab.2 : ℝ²), Finset.mem_filter.mpr ⟨ab.2.property, right_mem_affineSpan_pair ..⟩⟩
    have hZ_A3 : Z.card ≤ A3.card := by
      refine Finset.card_le_card_of_injOn (fun z : W3 => (z : ℝ²)) ?_ ?_
      · intro z hz
        exact Finset.mem_filter.mpr ⟨z.property, (Finset.mem_filter.mp hz).2⟩
      · intro z1 _ z2 _ heq
        exact Subtype.ext heq
    omega
  have hex (c : W3) (hc : (ab.1, ab.2, c) ∈ C) :
      ∃ z : W3, (z : ℝ²) ∈ L ∧
        ∃ x : W1, ∃ y : W2,
          (x : ℝ²) ∈ line[ℝ, (ab.2 : ℝ²), (c : ℝ²)] ∧
          (y : ℝ²) ∈ line[ℝ, (ab.1 : ℝ²), (c : ℝ²)] ∧
          (z : ℝ²) ∉ line[ℝ, (x : ℝ²), (y : ℝ²)] := by
    obtain ⟨x, y, z, hx, hy, hz, hnot⟩ := (hC (ab.1, ab.2, c) hc).2
    exact ⟨z, hz, x, y, hx, hy, hnot⟩
  let c₀ : W3 := hF_ne.choose
  have hc₀ : (ab.1, ab.2, c₀) ∈ C := (Finset.mem_filter.mp hF_ne.choose_spec).2
  let z₀ : W3 := (hex c₀ hc₀).choose
  have hz₀Z : z₀ ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, (hex c₀ hc₀).choose_spec.1⟩
  have hZ_ne : Z.Nonempty := ⟨z₀, hz₀Z⟩
  let zf : W3 → W3 := fun c => if hc : (ab.1, ab.2, c) ∈ C then (hex c hc).choose else z₀
  have hmaps : Set.MapsTo zf (F : Set W3) (Z : Set W3) := by
    intro c hcF
    have hc : (ab.1, ab.2, c) ∈ C := (Finset.mem_filter.mp (Finset.mem_coe.mp hcF)).2
    simp only [zf, dif_pos hc, Finset.mem_coe]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex c hc).choose_spec.1⟩
  have hpart : (∑ z ∈ Z, (F.filter (fun c => zf c = z)).card) = F.card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).symm
  obtain ⟨z, hzZ, hzmax⟩ :=
    Finset.exists_max_image Z (fun z => (F.filter (fun c => zf c = z)).card) hZ_ne
  let S : Finset W3 := F.filter (fun c => zf c = z)
  have hF_le_2S : F.card ≤ 2 * S.card := by
    calc
      F.card = ∑ w ∈ Z, (F.filter (fun c => zf c = w)).card := hpart.symm
      _ ≤ ∑ _w ∈ Z, S.card := Finset.sum_le_sum fun w hw => hzmax w hw
      _ = Z.card * S.card := by simp
      _ ≤ 2 * S.card := Nat.mul_le_mul_right S.card hZ_le
  have hS_real : (η / 2) * n ≤ (S.card : ℝ) := by
    have hcast : (F.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hF_le_2S
    linarith
  refine ⟨z, (Finset.mem_filter.mp hzZ).2, S, hS_real, ?_⟩
  intro c hcS
  obtain ⟨hcF, hzf⟩ := Finset.mem_filter.mp hcS
  have hc : (ab.1, ab.2, c) ∈ C := (Finset.mem_filter.mp hcF).2
  have hzeq : (hex c hc).choose = z := by simpa [zf, hc] using hzf
  refine ⟨hc, ?_⟩
  rw [← hzeq]
  exact (hex c hc).choose_spec.2

end E101P56874H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2.H1 := E101P56874H1.h1_sol
