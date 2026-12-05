import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1

/-!
Proof of `Erdos3.erdos_3.variants.gowers.R2.H2.R1.H1`.

We establish monotonicity and subadditivity of `Erdos3.r k = Set.IsAPOfLengthFree.maxCard k`:
1. **Monotonicity**: every `k`-AP-free `S ⊆ Icc 1 M` is a subset of `Icc 1 N` when `M ≤ N`,
   and the defining set is bounded above by `N`.
2. **Subadditivity**: any `k`-AP-free `S ⊆ Icc 1 (M + N)` splits into `S₁ = S.filter (· ≤ M)`
   inside `Icc 1 M` and `S₂ = (S.filter (M < ·)).image (· - M)` inside `Icc 1 N`. Translation
   `x ↦ x + M` preserves `k`-term arithmetic progressions (`IsAPOfLength`), so `S₂` is also
   `k`-AP-free with `S₂.card = (S.filter (M < ·)).card`, giving `S.card ≤ r k M + r k N`.
-/

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R2_H2_R1_H1

open Finset

private lemma bddAbove_apFree (k N : ℕ) :
    BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨S, hS, -, rfl⟩
  exact (Finset.card_le_card hS).trans (by rw [Nat.card_Icc]; omega)

private lemma r_mono (k M N : ℕ) (hMN : M ≤ N) : Erdos3.r k M ≤ Erdos3.r k N := by
  refine csSup_le' ?_
  rintro _ ⟨S, hS, hfree, rfl⟩
  refine le_csSup (bddAbove_apFree k N) ?_
  exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right hMN), hfree, rfl⟩

private lemma isAPOfLength_image_add {X : Set ℕ} {k : ℕ} (M : ℕ) (hX : X.IsAPOfLength k) :
    ((fun x => x + M) '' X).IsAPOfLength k := by
  obtain ⟨a, d, hcard, hset⟩ := hX
  refine ⟨a + M, d, ?_, ?_⟩
  · rw [← hcard]
    exact ENat.card_congr (Equiv.Set.image (fun x => x + M) X (fun _ _ h => Nat.add_right_cancel h)).symm
  · ext y
    simp only [Set.mem_image, hset, Set.mem_setOf_eq, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by omega⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n * d, ⟨n, hn, rfl⟩, by omega⟩

private lemma r_subadd (k M N : ℕ) : Erdos3.r k (M + N) ≤ Erdos3.r k M + Erdos3.r k N := by
  refine csSup_le' ?_
  rintro _ ⟨S, hS, hfree, rfl⟩
  let S₁ := S.filter (fun x => x ≤ M)
  let S₂ := S.filter (fun x => ¬ x ≤ M)
  have hsplit : S.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x ≤ M)).symm
  have hS₁_sub : S₁ ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hS hxS)).1, hxM⟩
  have hS₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k := fun X hX =>
    hfree X (hX.trans (by exact_mod_cast Finset.filter_subset _ S))
  have h1 : S₁.card ≤ Erdos3.r k M :=
    le_csSup (bddAbove_apFree k M) ⟨S₁, hS₁_sub, hS₁_free, rfl⟩
  let T := S₂.image (fun x => x - M)
  have hT_card : T.card = S₂.card := by
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    have hxM : M < x := Nat.lt_of_not_ge (mem_filter.mp hx).2
    have hyM : M < y := Nat.lt_of_not_ge (mem_filter.mp hy).2
    dsimp only at hxy
    omega
  have hT_sub : T ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxS, hxgt⟩ := mem_filter.mp hx
    have hxle := (mem_Icc.mp (hS hxS)).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hT_free : (T : Set ℕ).IsAPOfLengthFree k := by
    intro X hX hAP
    have himg_sub : (fun x => x + M) '' X ⊆ (S : Set ℕ) := by
      rintro _ ⟨y, hy, rfl⟩
      have hyT : y ∈ T := hX hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hyT
      obtain ⟨hxS, hxgt⟩ := mem_filter.mp hx
      have hadd : x - M + M = x := by omega
      dsimp only
      rw [hadd]
      exact hxS
    exact hfree _ himg_sub (isAPOfLength_image_add M hAP)
  have h2 : S₂.card ≤ Erdos3.r k N := by
    rw [← hT_card]
    exact le_csSup (bddAbove_apFree k N) ⟨T, hT_sub, hT_free, rfl⟩
  omega

end OMA.P_Erdos3_erdos_3_variants_gowers_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1.H1 :=
  ⟨OMA.P_Erdos3_erdos_3_variants_gowers_R2_H2_R1_H1.r_mono,
   OMA.P_Erdos3_erdos_3_variants_gowers_R2_H2_R1_H1.r_subadd⟩
