import OMAStatements.S_mo_103384
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proof of MathOverflow 103384: Mean number of n-simplices per (n-2)-simplex in a triangulated n-manifold

We prove all four parts of `OMA.S_mo_103384.main` for all dimensions $n \ge 2$:
1. Exact ridge-facet and bone-facet double-counting identities and rational average bone-degree
   formulas $\mu(F) = \frac{n(n+1)}{2} \frac{f_n}{f_{n-2}} = n \frac{f_{n-1}}{f_{n-2}}$.
2. Universal lower bound $\deg(\tau^{n-2}) \ge 3$ and $\mu(F) \ge 3$ on every closed
   $n$-pseudomanifold.
3. Sharpness on the $(n+1)$-simplex boundary $\partial \Delta^{n+1}$ ($f_n = n+2$,
   $f_{n-1} = \binom{n+2}{2}$, $f_{n-2} = \binom{n+2}{3}$, uniform bone degree $3$, $\mu = 3$).
4. Bistellar $(1 \to n+1)$ stellar subdivision invariance, exact $f$-vector increments
   $(\Delta f_n, \Delta f_{n-1}, \Delta f_{n-2}) = (n, \binom{n+1}{2}, \binom{n+1}{3})$,
   and strict mediant monotonicity toward the $n$-dimensional critical threshold $\frac{3n}{n-1}$.
-/

namespace OMA.P_mo_103384

open OMA.S_mo_103384

private lemma card_sdiff_sub {s t : Finset ℕ} (h : t ⊆ s) : (s \ t).card = s.card - t.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => rfl
    | succ j =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, mul_add, ih]
    have h2 := two_mul_choose_two k
    cases k with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ r =>
        have h2' : 2 * (r + 1 + 1).choose 2 = (r + 1 + 1) * (r + 1) := by
          simpa [Nat.add_sub_cancel] using h2
        have h3 : 6 * (r + 1 + 1).choose 2 = 3 * (2 * (r + 1 + 1).choose 2) := by ring
        have hs1 : r + 1 + 1 - 1 = r + 1 := by omega
        have hs2 : r + 1 + 1 - 2 = r := by omega
        have hs3 : r + 1 + 1 + 1 - 1 = r + 1 + 1 := by omega
        have hs4 : r + 1 + 1 + 1 - 2 = r + 1 := by omega
        rw [h3, h2', hs1, hs2, hs3, hs4]
        ring

private lemma facesOfCard_top {n : ℕ} {F : Finset (Finset ℕ)}
    (hpure : ∀ σ ∈ F, σ.card = n + 1) :
    facesOfCard F (n + 1) = F := by
  ext τ
  simp only [facesOfCard, Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨σ, hσ, hsub, hcard⟩
    have heq : τ = σ := Finset.eq_of_subset_of_card_le hsub (by rw [hpure σ hσ, hcard])
    exact heq ▸ hσ
  · intro hτ
    exact ⟨τ, hτ, Finset.Subset.refl τ, hpure τ hτ⟩

private lemma fVec_top {n : ℕ} {F : Finset (Finset ℕ)}
    (hpure : ∀ σ ∈ F, σ.card = n + 1) :
    fVec F n = F.card := by
  simp only [fVec, facesOfCard_top hpure]

private lemma sum_faceDeg_eq_choose_mul {n m : ℕ} {F : Finset (Finset ℕ)}
    (hpure : ∀ σ ∈ F, σ.card = n + 1) :
    (∑ τ ∈ facesOfCard F m, faceDeg F τ) = (n + 1).choose m * F.card := by
  have h1 : ∀ τ ∈ facesOfCard F m,
      faceDeg F τ = ∑ σ ∈ F, if τ ⊆ σ then 1 else 0 := by
    intro τ _
    simp only [faceDeg, Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ σ ∈ F,
      (∑ τ ∈ facesOfCard F m, if τ ⊆ σ then 1 else 0) = (n + 1).choose m := by
    intro σ hσ
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (facesOfCard F m).filter (fun τ => τ ⊆ σ) = σ.powersetCard m := by
      ext τ
      simp only [Finset.mem_filter, facesOfCard, Finset.mem_biUnion, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, _, _, hcard⟩, hsub⟩
        exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨σ, hσ, hsub, hcard⟩, hsub⟩
    rw [hfilt, Finset.card_powersetCard, hpure σ hσ]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

private lemma ridge_double_count {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hpm : IsClosedPseudomanifold n F) :
    2 * fVec F (n - 1) = (n + 1) * fVec F n := by
  have hsum := sum_faceDeg_eq_choose_mul (m := n) hpm.2.1
  have hdeg2 : ∀ ρ ∈ facesOfCard F n, faceDeg F ρ = 2 := by
    intro ρ hρ
    simp only [facesOfCard, Finset.mem_biUnion, Finset.mem_powersetCard] at hρ
    rcases hρ with ⟨σ, hσ, hsub, hcard⟩
    exact hpm.2.2 ρ hcard ⟨σ, hσ, hsub⟩
  rw [Finset.sum_congr rfl hdeg2, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm] at hsum
  have hch : (n + 1).choose n = n + 1 := by
    have hsym := Nat.choose_symm (by omega : n ≤ n + 1)
    rw [Nat.add_sub_cancel_left] at hsym
    rw [← hsym, Nat.choose_one_right]
  rw [hch, ← fVec_top hpm.2.1] at hsum
  have hnm : n - 1 + 1 = n := by omega
  simpa [fVec, hnm] using hsum

private lemma bone_double_count {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hpm : IsClosedPseudomanifold n F) :
    (∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ) = (n + 1).choose 2 * fVec F n := by
  have hsum := sum_faceDeg_eq_choose_mul (m := n - 1) hpm.2.1
  have hch : (n + 1).choose (n - 1) = (n + 1).choose 2 := by
    have hsym := Nat.choose_symm (by omega : n - 1 ≤ n + 1)
    have hsub : n + 1 - (n - 1) = 2 := by omega
    rw [hsub] at hsym
    exact hsym.symm
  rw [hch, ← fVec_top hpm.2.1] at hsum
  exact hsum

private lemma fVec_bone_pos {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hpm : IsClosedPseudomanifold n F) :
    0 < fVec F (n - 2) := by
  rcases hpm.1 with ⟨σ, hσ⟩
  have hsub : σ.powersetCard (n - 1) ⊆ facesOfCard F (n - 1) := by
    intro τ hτ
    exact Finset.mem_biUnion.mpr ⟨σ, hσ, hτ⟩
  have hcard : (σ.powersetCard (n - 1)).card ≤ (facesOfCard F (n - 1)).card :=
    Finset.card_le_card hsub
  rw [Finset.card_powersetCard, hpm.2.1 σ hσ] at hcard
  have hpos : 0 < (n + 1).choose (n - 1) := Nat.choose_pos (by omega)
  have hnm : n - 2 + 1 = n - 1 := by omega
  rw [fVec, hnm]
  omega

private lemma avgBoneDeg_formulas {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hpm : IsClosedPseudomanifold n F) :
    avgBoneDeg n F = ((n * (n + 1) : ℚ) / 2) * ((fVec F n : ℚ) / (fVec F (n - 2) : ℚ)) ∧
    avgBoneDeg n F = (n : ℚ) * ((fVec F (n - 1) : ℚ) / (fVec F (n - 2) : ℚ)) := by
  have hbone := bone_double_count hn hpm
  have hridge := ridge_double_count hn hpm
  have hsum_q : (∑ τ ∈ facesOfCard F (n - 1), (faceDeg F τ : ℚ)) =
      ((n + 1).choose 2 : ℚ) * (fVec F n : ℚ) := by
    rw [← Nat.cast_sum, hbone, Nat.cast_mul]
  have hch2_nat : 2 * (n + 1).choose 2 = (n + 1) * n := by
    simpa [Nat.add_sub_cancel] using two_mul_choose_two (n + 1)
  have hch2_q : ((n + 1).choose 2 : ℚ) = (n * (n + 1) : ℚ) / 2 := by
    have hq : (2 : ℚ) * ((n + 1).choose 2 : ℚ) = ((n + 1 : ℕ) : ℚ) * (n : ℚ) := by
      exact_mod_cast hch2_nat
    push_cast at hq
    linarith
  have hridge_q : (2 : ℚ) * (fVec F (n - 1) : ℚ) = ((n + 1 : ℕ) : ℚ) * (fVec F n : ℚ) := by
    exact_mod_cast hridge
  have h1 : avgBoneDeg n F = ((n * (n + 1) : ℚ) / 2) * ((fVec F n : ℚ) / (fVec F (n - 2) : ℚ)) := by
    rw [avgBoneDeg, hsum_q, hch2_q, mul_div_assoc]
  have h2 : avgBoneDeg n F = (n : ℚ) * ((fVec F (n - 1) : ℚ) / (fVec F (n - 2) : ℚ)) := by
    rw [h1]
    have hnum : ((n * (n + 1) : ℚ) / 2) * (fVec F n : ℚ) = (n : ℚ) * (fVec F (n - 1) : ℚ) := by
      push_cast at hridge_q
      nlinarith
    rw [← mul_div_assoc, ← mul_div_assoc, hnum]
  exact ⟨h1, h2⟩

private lemma bone_deg_ge_three {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hpm : IsClosedPseudomanifold n F)
    {τ : Finset ℕ} (hτ : τ ∈ facesOfCard F (n - 1)) :
    3 ≤ faceDeg F τ := by
  simp only [facesOfCard, Finset.mem_biUnion, Finset.mem_powersetCard] at hτ
  rcases hτ with ⟨σ, hσ, hτsub, hτcard⟩
  have hsdiff_card : (σ \ τ).card = 2 := by
    rw [card_sdiff_sub hτsub, hpm.2.1 σ hσ, hτcard]
    omega
  rcases Finset.card_eq_two.mp hsdiff_card with ⟨u, v, huv, hsdiff⟩
  have hu_mem : u ∈ σ \ τ := by rw [hsdiff]; simp
  have hv_mem : v ∈ σ \ τ := by rw [hsdiff]; simp
  rw [Finset.mem_sdiff] at hu_mem hv_mem
  let ρ₁ : Finset ℕ := insert u τ
  let ρ₂ : Finset ℕ := insert v τ
  have hρ₁_card : ρ₁.card = n := by
    rw [Finset.card_insert_of_notMem hu_mem.2, hτcard]; omega
  have hρ₂_card : ρ₂.card = n := by
    rw [Finset.card_insert_of_notMem hv_mem.2, hτcard]; omega
  have hρ₁_sub : ρ₁ ⊆ σ := Finset.insert_subset_iff.mpr ⟨hu_mem.1, hτsub⟩
  have hρ₂_sub : ρ₂ ⊆ σ := Finset.insert_subset_iff.mpr ⟨hv_mem.1, hτsub⟩
  have hf1 : (F.filter (fun s => ρ₁ ⊆ s)).card = 2 := hpm.2.2 ρ₁ hρ₁_card ⟨σ, hσ, hρ₁_sub⟩
  have hf2 : (F.filter (fun s => ρ₂ ⊆ s)).card = 2 := hpm.2.2 ρ₂ hρ₂_card ⟨σ, hσ, hρ₂_sub⟩
  have hσ_in1 : σ ∈ F.filter (fun s => ρ₁ ⊆ s) := Finset.mem_filter.mpr ⟨hσ, hρ₁_sub⟩
  have hσ_in2 : σ ∈ F.filter (fun s => ρ₂ ⊆ s) := Finset.mem_filter.mpr ⟨hσ, hρ₂_sub⟩
  have hex1 : ((F.filter (fun s => ρ₁ ⊆ s)).erase σ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hσ_in1, hf1]; omega
  have hex2 : ((F.filter (fun s => ρ₂ ⊆ s)).erase σ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hσ_in2, hf2]; omega
  rcases hex1 with ⟨σ₁, hσ₁⟩
  rcases hex2 with ⟨σ₂, hσ₂⟩
  rw [Finset.mem_erase, Finset.mem_filter] at hσ₁ hσ₂
  have hσ₁_ne_σ₂ : σ₁ ≠ σ₂ := by
    intro heq
    subst heq
    have hσ_sub : σ ⊆ σ₁ := by
      intro x hx
      by_cases hxτ : x ∈ τ
      · exact hσ₁.2.2 (Finset.mem_insert_of_mem hxτ)
      · have hxd : x ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hx, hxτ⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hxd
        rcases hxd with hxu | hxv
        · rw [hxu]; exact hσ₁.2.2 (Finset.mem_insert_self u τ)
        · rw [hxv]; exact hσ₂.2.2 (Finset.mem_insert_self v τ)
    have hσ_eq : σ = σ₁ :=
      Finset.eq_of_subset_of_card_le hσ_sub (by rw [hpm.2.1 σ hσ, hpm.2.1 σ₁ hσ₁.2.1])
    exact hσ₁.1 hσ_eq.symm
  have hsub3 : ({σ, σ₁, σ₂} : Finset (Finset ℕ)) ⊆ F.filter (fun s => τ ⊆ s) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [Finset.mem_filter]
    rcases hs with rfl | rfl | rfl
    · exact ⟨hσ, hτsub⟩
    · exact ⟨hσ₁.2.1, Finset.Subset.trans (Finset.subset_insert u τ) hσ₁.2.2⟩
    · exact ⟨hσ₂.2.1, Finset.Subset.trans (Finset.subset_insert v τ) hσ₂.2.2⟩
  have hcard3 : ({σ, σ₁, σ₂} : Finset (Finset ℕ)).card = 3 := by
    have ha : σ ∉ ({σ₁, σ₂} : Finset (Finset ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hσ₁.1.symm, hσ₂.1.symm⟩
    have hb : σ₁ ∉ ({σ₂} : Finset (Finset ℕ)) := Finset.notMem_singleton.mpr hσ₁_ne_σ₂
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]
  have hle := Finset.card_le_card hsub3
  rw [hcard3] at hle
  exact hle

private lemma avgBoneDeg_ge_three {n : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2 ≤ n) (hpm : IsClosedPseudomanifold n F) :
    (3 : ℚ) ≤ avgBoneDeg n F := by
  have hpos : 0 < fVec F (n - 2) := fVec_bone_pos hn hpm
  have hnm : n - 2 + 1 = n - 1 := by omega
  have hsum_le : (∑ _τ ∈ facesOfCard F (n - 1), (3 : ℚ)) ≤
      ∑ τ ∈ facesOfCard F (n - 1), (faceDeg F τ : ℚ) := by
    refine Finset.sum_le_sum ?_
    intro τ hτ
    exact_mod_cast bone_deg_ge_three hn hpm hτ
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hf_eq : ((facesOfCard F (n - 1)).card : ℚ) = (fVec F (n - 2) : ℚ) := by
    rw [fVec, hnm]
  rw [hf_eq] at hsum_le
  have hpos_q : (0 : ℚ) < (fVec F (n - 2) : ℚ) := by exact_mod_cast hpos
  rw [avgBoneDeg, le_div_iff₀ hpos_q]
  linarith

private lemma simplexBoundary_facesOfCard {n m : ℕ} (hm : m ≤ n + 1) :
    facesOfCard (simplexBoundaryFacets n) m = (Finset.range (n + 2)).powersetCard m := by
  ext τ
  simp only [facesOfCard, simplexBoundaryFacets, Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨σ, ⟨hσsub, _⟩, hτsub, hτcard⟩
    exact ⟨Finset.Subset.trans hτsub hσsub, hτcard⟩
  · rintro ⟨hτsub, hτcard⟩
    have hsdiff : ((Finset.range (n + 2)) \ τ).Nonempty := by
      rw [← Finset.card_pos, card_sdiff_sub hτsub, Finset.card_range, hτcard]
      omega
    rcases hsdiff with ⟨x, hx⟩
    rw [Finset.mem_sdiff] at hx
    refine ⟨(Finset.range (n + 2)).erase x, ?_, ?_, hτcard⟩
    · refine ⟨Finset.erase_subset x _, ?_⟩
      rw [Finset.card_erase_of_mem hx.1, Finset.card_range]
      omega
    · exact Finset.subset_erase.mpr ⟨hτsub, hx.2⟩

private lemma simplexBoundary_faceDeg {n m : ℕ} {τ : Finset ℕ}
    (hτsub : τ ⊆ Finset.range (n + 2)) (hτcard : τ.card = m) (_hm : m ≤ n + 1) :
    faceDeg (simplexBoundaryFacets n) τ = n + 2 - m := by
  let V := Finset.range (n + 2)
  have hfilt : (simplexBoundaryFacets n).filter (fun σ => τ ⊆ σ) =
      (V \ τ).image (fun x => V.erase x) := by
    ext σ
    simp only [Finset.mem_filter, simplexBoundaryFacets, Finset.mem_powersetCard,
      Finset.mem_image, Finset.mem_sdiff, V]
    constructor
    · rintro ⟨⟨hσsub, hσcard⟩, hτσ⟩
      have hsdiff1 : (Finset.range (n + 2) \ σ).card = 1 := by
        rw [card_sdiff_sub hσsub, Finset.card_range, hσcard]; omega
      rcases Finset.card_eq_one.mp hsdiff1 with ⟨x, hx⟩
      have hx_mem : x ∈ Finset.range (n + 2) \ σ := by rw [hx]; simp
      rw [Finset.mem_sdiff] at hx_mem
      refine ⟨x, ⟨hx_mem.1, fun hxτ => hx_mem.2 (hτσ hxτ)⟩, ?_⟩
      ext y
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hyx, hyV⟩
        by_contra hyσ
        have hyd : y ∈ Finset.range (n + 2) \ σ := Finset.mem_sdiff.mpr ⟨hyV, hyσ⟩
        rw [hx, Finset.mem_singleton] at hyd
        exact hyx hyd
      · intro hyσ
        exact ⟨fun hyx => hx_mem.2 (hyx ▸ hyσ), hσsub hyσ⟩
    · rintro ⟨x, ⟨hxV, hxτ⟩, rfl⟩
      refine ⟨⟨Finset.erase_subset x _, ?_⟩, Finset.subset_erase.mpr ⟨hτsub, hxτ⟩⟩
      rw [Finset.card_erase_of_mem hxV, Finset.card_range]
      omega
  rw [faceDeg, hfilt, Finset.card_image_of_injOn]
  · rw [card_sdiff_sub hτsub, Finset.card_range, hτcard]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_sdiff] at hx hy
    by_contra hne
    dsimp only at hxy
    have hx_in : x ∈ V.erase y := Finset.mem_erase.mpr ⟨hne, hx.1⟩
    rw [← hxy] at hx_in
    exact (Finset.notMem_erase x V) hx_in

private lemma simplexBoundary_props (n : ℕ) (hn : 2 ≤ n) :
    IsClosedPseudomanifold n (simplexBoundaryFacets n) ∧
    fVec (simplexBoundaryFacets n) n = n + 2 ∧
    fVec (simplexBoundaryFacets n) (n - 1) = (n + 2).choose 2 ∧
    fVec (simplexBoundaryFacets n) (n - 2) = (n + 2).choose 3 ∧
    (∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
      faceDeg (simplexBoundaryFacets n) τ = 3) ∧
    avgBoneDeg n (simplexBoundaryFacets n) = 3 := by
  have hpm : IsClosedPseudomanifold n (simplexBoundaryFacets n) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.card_pos, simplexBoundaryFacets, Finset.card_powersetCard, Finset.card_range]
      exact Nat.choose_pos (by omega)
    · intro σ hσ
      exact (Finset.mem_powersetCard.mp hσ).2
    · intro ρ hρcard ⟨σ, hσ, hρsub⟩
      have hρV : ρ ⊆ Finset.range (n + 2) :=
        Finset.Subset.trans hρsub (Finset.mem_powersetCard.mp hσ).1
      have hdeg := simplexBoundary_faceDeg hρV hρcard (by omega)
      rw [faceDeg] at hdeg
      omega
  have hfn : fVec (simplexBoundaryFacets n) n = n + 2 := by
    rw [fVec, simplexBoundary_facesOfCard (le_refl (n + 1)), Finset.card_powersetCard,
      Finset.card_range]
    have hsym := Nat.choose_symm (by omega : n + 1 ≤ n + 2)
    rw [show n + 2 - (n + 1) = 1 by omega] at hsym
    rw [← hsym, Nat.choose_one_right]
  have hfn1 : fVec (simplexBoundaryFacets n) (n - 1) = (n + 2).choose 2 := by
    rw [fVec, show n - 1 + 1 = n by omega, simplexBoundary_facesOfCard (by omega),
      Finset.card_powersetCard, Finset.card_range]
    have hsym := Nat.choose_symm (by omega : n ≤ n + 2)
    rw [show n + 2 - n = 2 by omega] at hsym
    exact hsym.symm
  have hfn2 : fVec (simplexBoundaryFacets n) (n - 2) = (n + 2).choose 3 := by
    rw [fVec, show n - 2 + 1 = n - 1 by omega, simplexBoundary_facesOfCard (by omega),
      Finset.card_powersetCard, Finset.card_range]
    have hsym := Nat.choose_symm (by omega : n - 1 ≤ n + 2)
    rw [show n + 2 - (n - 1) = 3 by omega] at hsym
    exact hsym.symm
  have hdeg3 : ∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
      faceDeg (simplexBoundaryFacets n) τ = 3 := by
    intro τ hτ
    rw [simplexBoundary_facesOfCard (by omega), Finset.mem_powersetCard] at hτ
    have hdeg := simplexBoundary_faceDeg hτ.1 hτ.2 (by omega)
    omega
  have havg3 : avgBoneDeg n (simplexBoundaryFacets n) = 3 := by
    rw [avgBoneDeg]
    have hsum : (∑ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
        (faceDeg (simplexBoundaryFacets n) τ : ℚ)) =
        (fVec (simplexBoundaryFacets n) (n - 2) : ℚ) * 3 := by
      have hcongr : ∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
          (faceDeg (simplexBoundaryFacets n) τ : ℚ) = 3 := fun τ hτ => by
        exact_mod_cast hdeg3 τ hτ
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, fVec,
        show n - 2 + 1 = n - 1 by omega]
    have hpos_q : (fVec (simplexBoundaryFacets n) (n - 2) : ℚ) ≠ 0 := by
      exact_mod_cast (fVec_bone_pos hn hpm).ne'
    rw [hsum, mul_div_cancel_left₀ 3 hpos_q]
  exact ⟨hpm, hfn, hfn1, hfn2, hdeg3, havg3⟩

private lemma stellar_cone_inj {σ : Finset ℕ} {v : ℕ} (hvσ : v ∉ σ) :
    Set.InjOn (fun w => insert v (σ.erase w)) (σ : Set ℕ) := by
  intro w₁ hw₁ w₂ hw₂ heq
  simp only [Finset.mem_coe] at hw₁ hw₂
  have her : (insert v (σ.erase w₁)).erase v = (insert v (σ.erase w₂)).erase v :=
    congrArg (fun s => s.erase v) heq
  rw [Finset.erase_insert (fun h => hvσ (Finset.mem_of_mem_erase h)),
    Finset.erase_insert (fun h => hvσ (Finset.mem_of_mem_erase h))] at her
  by_contra hne
  have hw1_in : w₁ ∈ σ.erase w₂ := Finset.mem_erase.mpr ⟨hne, hw₁⟩
  rw [← her] at hw1_in
  exact Finset.notMem_erase w₁ σ hw1_in

private lemma stellar_is_closed {n : ℕ} {F : Finset (Finset ℕ)} {σ : Finset ℕ} {v : ℕ}
    (hn : 2 ≤ n) (hpm : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ) :
    IsClosedPseudomanifold n (stellarSubdivFacets F σ v) := by
  let C : Finset (Finset ℕ) := σ.image (fun w => insert v (σ.erase w))
  have hvσ : v ∉ σ := hv σ hσ
  have hdisj : Disjoint (F.erase σ) C := by
    rw [Finset.disjoint_left]
    intro s hsF hsC
    rw [Finset.mem_image] at hsC
    rcases hsC with ⟨w, _, rfl⟩
    exact hv _ (Finset.mem_of_mem_erase hsF) (Finset.mem_insert_self v _)
  refine ⟨?_, ?_, ?_⟩
  · have hσne : σ.Nonempty := by rw [← Finset.card_pos, hpm.2.1 σ hσ]; omega
    rcases hσne with ⟨w, hw⟩
    exact ⟨insert v (σ.erase w), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)⟩
  · intro s hs
    rw [stellarSubdivFacets, Finset.mem_union] at hs
    rcases hs with hsF | hsC
    · exact hpm.2.1 s (Finset.mem_of_mem_erase hsF)
    · rw [Finset.mem_image] at hsC
      rcases hsC with ⟨w, hw, rfl⟩
      rw [Finset.card_insert_of_notMem (fun h => hvσ (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hw, hpm.2.1 σ hσ]
      omega
  · intro ρ hρcard ⟨s₀, hs₀, hρs₀⟩
    rw [stellarSubdivFacets, Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hdisj)]
    by_cases hvρ : v ∈ ρ
    · have hf0 : ((F.erase σ).filter (fun s => ρ ⊆ s)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s hs hsub
        exact hv s (Finset.mem_of_mem_erase hs) (hsub hvρ)
      have hs₀C : s₀ ∈ C := by
        rw [stellarSubdivFacets, Finset.mem_union] at hs₀
        rcases hs₀ with hs₀F | hs₀C
        · exact False.elim (hv s₀ (Finset.mem_of_mem_erase hs₀F) (hρs₀ hvρ))
        · exact hs₀C
      rw [Finset.mem_image] at hs₀C
      rcases hs₀C with ⟨w₀, _, rfl⟩
      let ρ₀ := ρ.erase v
      have hρ₀_sub : ρ₀ ⊆ σ := by
        intro x hx
        rw [Finset.mem_erase] at hx
        have hx' := hρs₀ hx.2
        rw [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx''
        · exact False.elim (hx.1 rfl)
        · exact Finset.mem_of_mem_erase hx''
      have hρ₀_card : ρ₀.card = n - 1 := by
        rw [Finset.card_erase_of_mem hvρ, hρcard]
      have hfiltC : C.filter (fun s => ρ ⊆ s) =
          (σ \ ρ₀).image (fun w => insert v (σ.erase w)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff, C]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hsub⟩
          refine ⟨w, ⟨hw, ?_⟩, rfl⟩
          intro hwρ₀
          have hwin := hsub (Finset.mem_of_mem_erase hwρ₀)
          rw [Finset.mem_insert] at hwin
          rcases hwin with rfl | hwer
          · exact hvσ hw
          · exact Finset.notMem_erase w σ hwer
        · rintro ⟨w, ⟨hw, hwρ₀⟩, rfl⟩
          refine ⟨⟨w, hw, rfl⟩, ?_⟩
          intro x hx
          by_cases hxv : x = v
          · rw [hxv]; exact Finset.mem_insert_self v _
          · have hxρ₀ : x ∈ ρ₀ := Finset.mem_erase.mpr ⟨hxv, hx⟩
            refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hρ₀_sub hxρ₀⟩)
            intro hxw
            exact hwρ₀ (hxw ▸ hxρ₀)
      rw [hf0, zero_add, hfiltC,
        Finset.card_image_of_injOn ((stellar_cone_inj hvσ).mono (by
          intro w hw; exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp hw).1)),
        card_sdiff_sub hρ₀_sub, hpm.2.1 σ hσ, hρ₀_card]
      omega
    · by_cases hρσ : ρ ⊆ σ
      · have hsdiff1 : (σ \ ρ).card = 1 := by
          rw [card_sdiff_sub hρσ, hpm.2.1 σ hσ, hρcard]; omega
        have hfiltC : C.filter (fun s => ρ ⊆ s) =
            (σ \ ρ).image (fun w => insert v (σ.erase w)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff, C]
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hsub⟩
            refine ⟨w, ⟨hw, ?_⟩, rfl⟩
            intro hwρ
            have hwin := hsub hwρ
            rw [Finset.mem_insert] at hwin
            rcases hwin with rfl | hwer
            · exact hvσ hw
            · exact Finset.notMem_erase w σ hwer
          · rintro ⟨w, ⟨hw, hwρ⟩, rfl⟩
            refine ⟨⟨w, hw, rfl⟩, ?_⟩
            intro x hx
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun hxw => hwρ (hxw ▸ hx), hρσ hx⟩)
        have hCcard : (C.filter (fun s => ρ ⊆ s)).card = 1 := by
          rw [hfiltC, Finset.card_image_of_injOn ((stellar_cone_inj hvσ).mono (by
            intro w hw; exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp hw).1)), hsdiff1]
        have hFcard : ((F.erase σ).filter (fun s => ρ ⊆ s)).card = 1 := by
          have hfeq : (F.erase σ).filter (fun s => ρ ⊆ s) =
              (F.filter (fun s => ρ ⊆ s)).erase σ := by
            ext s; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hσ, hρσ⟩),
            hpm.2.2 ρ hρcard ⟨σ, hσ, hρσ⟩]
        rw [hFcard, hCcard]
      · have hC0 : (C.filter (fun s => ρ ⊆ s)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s hs hsub
          rw [Finset.mem_image] at hs
          rcases hs with ⟨w, _, rfl⟩
          apply hρσ
          intro x hx
          have hxin := hsub hx
          rw [Finset.mem_insert] at hxin
          rcases hxin with rfl | hxer
          · exact False.elim (hvρ hx)
          · exact Finset.mem_of_mem_erase hxer
        have hFex : ∃ s ∈ F, ρ ⊆ s := by
          rw [stellarSubdivFacets, Finset.mem_union] at hs₀
          rcases hs₀ with hs₀F | hs₀C
          · exact ⟨s₀, Finset.mem_of_mem_erase hs₀F, hρs₀⟩
          · rw [Finset.mem_image] at hs₀C
            rcases hs₀C with ⟨w, _, rfl⟩
            apply False.elim (hρσ ?_)
            intro x hx
            have hxin := hρs₀ hx
            rw [Finset.mem_insert] at hxin
            rcases hxin with rfl | hxer
            · exact False.elim (hvρ hx)
            · exact Finset.mem_of_mem_erase hxer
        have hfeq : (F.erase σ).filter (fun s => ρ ⊆ s) = F.filter (fun s => ρ ⊆ s) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hsF⟩, hsub⟩; exact ⟨hsF, hsub⟩
          · rintro ⟨hsF, hsub⟩; exact ⟨⟨fun h => hρσ (h ▸ hsub), hsF⟩, hsub⟩
        rw [hC0, add_zero, hfeq, hpm.2.2 ρ hρcard hFex]

private lemma stellar_facesOfCard {n m : ℕ} {F : Finset (Finset ℕ)} {σ : Finset ℕ} {v : ℕ}
    (hpm : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (facesOfCard (stellarSubdivFacets F σ v) m).card =
      (facesOfCard F m).card + (n + 1).choose (m - 1) := by
  have hvσ : v ∉ σ := hv σ hσ
  let D : Finset (Finset ℕ) := (σ.powersetCard (m - 1)).image (insert v)
  have hdisj : Disjoint (facesOfCard F m) D := by
    rw [Finset.disjoint_left]
    intro τ hτF hτD
    simp only [facesOfCard, Finset.mem_biUnion, Finset.mem_powersetCard] at hτF
    rcases hτF with ⟨s, hs, hsub, _⟩
    simp only [D, Finset.mem_image] at hτD
    rcases hτD with ⟨ρ, _, rfl⟩
    exact hv s hs (hsub (Finset.mem_insert_self v ρ))
  have hunion : facesOfCard (stellarSubdivFacets F σ v) m = facesOfCard F m ∪ D := by
    ext τ
    simp only [facesOfCard, stellarSubdivFacets, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.mem_erase, Finset.mem_image, D]
    constructor
    · rintro ⟨s, hs | ⟨w, hw, rfl⟩, hsub, hcard⟩
      · left; exact ⟨s, hs.2, hsub, hcard⟩
      · by_cases hvτ : v ∈ τ
        · right
          refine ⟨τ.erase v, ⟨?_, ?_⟩, Finset.insert_erase hvτ⟩
          · intro x hx
            rw [Finset.mem_erase] at hx
            have hxin := hsub hx.2
            rw [Finset.mem_insert] at hxin
            rcases hxin with rfl | hxer
            · exact False.elim (hx.1 rfl)
            · exact Finset.mem_of_mem_erase hxer
          · rw [Finset.card_erase_of_mem hvτ, hcard]
        · left
          refine ⟨σ, hσ, ?_, hcard⟩
          intro x hx
          have hxin := hsub hx
          rw [Finset.mem_insert] at hxin
          rcases hxin with rfl | hxer
          · exact False.elim (hvτ hx)
          · exact Finset.mem_of_mem_erase hxer
    · rintro (⟨s, hs, hsub, hcard⟩ | ⟨ρ, ⟨hρsub, hρcard⟩, rfl⟩)
      · by_cases hsσ : s = σ
        · rw [hsσ] at hsub
          have hsdiff : (σ \ τ).Nonempty := by
            rw [← Finset.card_pos, card_sdiff_sub hsub, hpm.2.1 σ hσ, hcard]; omega
          rcases hsdiff with ⟨w, hw⟩
          rw [Finset.mem_sdiff] at hw
          refine ⟨insert v (σ.erase w), Or.inr ⟨w, hw.1, rfl⟩, ?_, hcard⟩
          exact Finset.Subset.trans (Finset.subset_erase.mpr ⟨hsub, hw.2⟩)
            (Finset.subset_insert v _)
        · exact ⟨s, Or.inl ⟨hsσ, hs⟩, hsub, hcard⟩
      · have hsdiff : (σ \ ρ).Nonempty := by
          rw [← Finset.card_pos, card_sdiff_sub hρsub, hpm.2.1 σ hσ, hρcard]; omega
        rcases hsdiff with ⟨w, hw⟩
        rw [Finset.mem_sdiff] at hw
        refine ⟨insert v (σ.erase w), Or.inr ⟨w, hw.1, rfl⟩, ?_, ?_⟩
        · exact Finset.insert_subset_insert v (Finset.subset_erase.mpr ⟨hρsub, hw.2⟩)
        · rw [Finset.card_insert_of_notMem (fun h => hvσ (hρsub h)), hρcard]; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn,
    Finset.card_powersetCard, hpm.2.1 σ hσ]
  intro ρ₁ hρ₁ ρ₂ hρ₂ heq
  simp only [Finset.mem_coe, Finset.mem_powersetCard] at hρ₁ hρ₂
  have her : (insert v ρ₁).erase v = (insert v ρ₂).erase v := congrArg (fun s => s.erase v) heq
  rw [Finset.erase_insert (fun h => hvσ (hρ₁.1 h)),
    Finset.erase_insert (fun h => hvσ (hρ₂.1 h))] at her
  exact her

private lemma stellar_subdiv_props (n : ℕ) (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ)
    (hn : 2 ≤ n) (hpm : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ) :
    let F' := stellarSubdivFacets F σ v
    let c : ℚ := (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ)
    IsClosedPseudomanifold n F' ∧
    fVec F' n = fVec F n + n ∧
    fVec F' (n - 1) = fVec F (n - 1) + (n + 1).choose 2 ∧
    fVec F' (n - 2) = fVec F (n - 2) + (n + 1).choose 3 ∧
    (avgBoneDeg n F < c → avgBoneDeg n F < avgBoneDeg n F' ∧ avgBoneDeg n F' < c) ∧
    (c < avgBoneDeg n F → c < avgBoneDeg n F' ∧ avgBoneDeg n F' < avgBoneDeg n F) ∧
    (avgBoneDeg n F = c → avgBoneDeg n F' = c) := by
  have hpm' : IsClosedPseudomanifold n (stellarSubdivFacets F σ v) :=
    stellar_is_closed hn hpm hσ hv
  have hvσ : v ∉ σ := hv σ hσ
  have hdisj : Disjoint (F.erase σ) (σ.image (fun w => insert v (σ.erase w))) := by
    rw [Finset.disjoint_left]
    intro s hsF hsC
    rw [Finset.mem_image] at hsC
    rcases hsC with ⟨w, _, rfl⟩
    exact hv _ (Finset.mem_of_mem_erase hsF) (Finset.mem_insert_self v _)
  have hfn' : fVec (stellarSubdivFacets F σ v) n = fVec F n + n := by
    rw [fVec_top hpm'.2.1, fVec_top hpm.2.1, stellarSubdivFacets,
      Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hσ,
      Finset.card_image_of_injOn (stellar_cone_inj hvσ), hpm.2.1 σ hσ]
    have hposF : 1 ≤ F.card := Finset.one_le_card.mpr hpm.1
    omega
  have hfn1' : fVec (stellarSubdivFacets F σ v) (n - 1) = fVec F (n - 1) + (n + 1).choose 2 := by
    rw [fVec, fVec, show n - 1 + 1 = n by omega,
      stellar_facesOfCard hpm hσ hv (by omega) (le_refl n)]
    have hsym := Nat.choose_symm (by omega : n - 1 ≤ n + 1)
    rw [show n + 1 - (n - 1) = 2 by omega] at hsym
    rw [hsym]
  have hfn2' : fVec (stellarSubdivFacets F σ v) (n - 2) = fVec F (n - 2) + (n + 1).choose 3 := by
    rw [fVec, fVec, show n - 2 + 1 = n - 1 by omega,
      stellar_facesOfCard hpm hσ hv (by omega) (by omega)]
    have hsym := Nat.choose_symm (by omega : n - 1 - 1 ≤ n + 1)
    rw [show n + 1 - (n - 1 - 1) = 3 by omega] at hsym
    rw [hsym]
  -- Rational mediant comparison
  let A : ℚ := ((n * (n + 1) : ℚ) / 2) * (fVec F n : ℚ)
  let B : ℚ := (fVec F (n - 2) : ℚ)
  let dA : ℚ := ((n * (n + 1) : ℚ) / 2) * (n : ℚ)
  let dB : ℚ := ((n + 1).choose 3 : ℚ)
  let c : ℚ := (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ)
  have hB_pos : 0 < B := by dsimp only [B]; exact_mod_cast fVec_bone_pos hn hpm
  have hdB_pos : 0 < dB := by dsimp only [dB]; exact_mod_cast Nat.choose_pos (show 3 ≤ n + 1 by omega)
  have hnm1_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hB'_pos : 0 < B + dB := add_pos hB_pos hdB_pos
  have hmu : avgBoneDeg n F = A / B := by
    rw [(avgBoneDeg_formulas hn hpm).1, ← mul_div_assoc]
  have hmu' : avgBoneDeg n (stellarSubdivFacets F σ v) = (A + dA) / (B + dB) := by
    rw [(avgBoneDeg_formulas hn hpm').1, ← mul_div_assoc, hfn', hfn2', Nat.cast_add, Nat.cast_add]
    simp only [A, B, dA, dB]
    ring
  have hd_ratio : dA = c * dB := by
    have h6_nat : 6 * (n + 1).choose 3 = (n + 1) * n * (n - 1) := by
      simpa [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] using six_mul_choose_three (n + 1)
    have h6_q : (6 : ℚ) * dB = ((n + 1 : ℕ) : ℚ) * (n : ℚ) * ((n - 1 : ℕ) : ℚ) := by
      dsimp only [dB]; exact_mod_cast h6_nat
    have hnm1_ne : ((n - 1 : ℕ) : ℚ) ≠ 0 := hnm1_pos.ne'
    have hcdB : c * dB = (3 * (n : ℚ) * dB) / ((n - 1 : ℕ) : ℚ) := by
      simp only [c]; ring
    rw [hcdB, eq_div_iff hnm1_ne]
    simp only [dA]
    push_cast at h6_q
    nlinarith
  have hlt : avgBoneDeg n F < c →
      avgBoneDeg n F < avgBoneDeg n (stellarSubdivFacets F σ v) ∧
      avgBoneDeg n (stellarSubdivFacets F σ v) < c := by
    intro h
    rw [hmu, div_lt_iff₀ hB_pos] at h
    rw [hmu, hmu', div_lt_div_iff₀ hB_pos hB'_pos, div_lt_iff₀ hB'_pos]
    constructor <;> nlinarith
  have hgt : c < avgBoneDeg n F →
      c < avgBoneDeg n (stellarSubdivFacets F σ v) ∧
      avgBoneDeg n (stellarSubdivFacets F σ v) < avgBoneDeg n F := by
    intro h
    rw [hmu, lt_div_iff₀ hB_pos] at h
    rw [hmu, hmu', lt_div_iff₀ hB'_pos, div_lt_div_iff₀ hB'_pos hB_pos]
    constructor <;> nlinarith
  have heq : avgBoneDeg n F = c → avgBoneDeg n (stellarSubdivFacets F σ v) = c := by
    intro h
    rw [hmu, div_eq_iff hB_pos.ne'] at h
    rw [hmu', div_eq_iff hB'_pos.ne']
    nlinarith
  exact ⟨hpm', hfn', hfn1', hfn2', hlt, hgt, heq⟩

end OMA.P_mo_103384

theorem OMA.solution : type_of% @OMA.S_mo_103384.main := by
  refine ⟨?_, ?_, OMA.P_mo_103384.simplexBoundary_props, OMA.P_mo_103384.stellar_subdiv_props⟩
  · intro n F hn hpm
    have hf := OMA.P_mo_103384.avgBoneDeg_formulas hn hpm
    exact ⟨OMA.P_mo_103384.ridge_double_count hn hpm,
      OMA.P_mo_103384.bone_double_count hn hpm,
      OMA.P_mo_103384.fVec_bone_pos hn hpm,
      hf.1, hf.2⟩
  · intro n F hn hpm
    exact ⟨fun τ hτ => OMA.P_mo_103384.bone_deg_ge_three hn hpm hτ,
      OMA.P_mo_103384.avgBoneDeg_ge_three hn hpm⟩
