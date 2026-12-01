import OMAReductions.R_opg_fractional_hadwiger_R1
import Mathlib

/-!
# Fractional chromatic number is at most chromatic number

For any finite simple graph `G`, an optimal `k = G.chromaticNumber.toNat` coloring induces a
family of at most `k` independent color classes. Assigning weight `1` to each distinct color
class yields a valid fractional coloring of total weight at most `k = chi G`, whence
`chif G ≤ chi G`.
-/

open OMA.S_opg_fractional_hadwiger Finset SimpleGraph

theorem OMA.solution : OMA.R_opg_fractional_hadwiger_R1.H1 := by
  classical
  intro V _ _ G
  let k : ℕ := G.chromaticNumber.toNat
  have hfin : G.chromaticNumber ≠ ⊤ := by
    have hcol : G.Colorable (Fintype.card V) := G.colorable_of_fintype
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcol.chromaticNumber_le
  have hk_eq : (k : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hfin
  have hcol : G.Colorable k :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hk_eq.symm)
  obtain ⟨col⟩ := hcol
  let S : Fin k → Finset V := fun c => Finset.univ.filter (fun v => col v = c)
  let fam : Finset (Finset V) := Finset.univ.image S
  let w : Finset V → ℝ := fun I => if I ∈ fam then 1 else 0
  have hw_nonneg : ∀ I, 0 ≤ w I := fun I => by
    dsimp [w]; split_ifs <;> norm_num
  have hw_indep : ∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V) := by
    intro I hne
    have hmem : I ∈ fam := by
      by_contra hnot
      simp [w, hnot] at hne
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hmem
    intro u hu v hv _
    have hcu : col u = c := (Finset.mem_filter.mp hu).2
    have hcv : col v = c := (Finset.mem_filter.mp hv).2
    intro hadj
    exact col.valid hadj (hcu.trans hcv.symm)
  have hw_cov : ∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I := by
    intro v
    have hmem : S (col v) ∈ Finset.univ.filter (fun I : Finset V => v ∈ I) := by
      simp [S]
    have h1 : w (S (col v)) = 1 := by
      have : S (col v) ∈ fam := Finset.mem_image.mpr ⟨col v, Finset.mem_univ _, rfl⟩
      simp [w, this]
    rw [← h1]
    exact Finset.single_le_sum (fun I _ => hw_nonneg I) hmem
  have hbdd : BddBelow {s : ℝ | ∃ w' : Finset V → ℝ, (∀ I, 0 ≤ w' I) ∧
      (∀ I, w' I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w' I) ∧
      s = ∑ I, w' I} := by
    refine ⟨0, ?_⟩
    rintro s ⟨w', hw', _, _, rfl⟩
    exact Finset.sum_nonneg fun I _ => hw' I
  have hmem_s : (∑ I, w I) ∈ {s : ℝ | ∃ w' : Finset V → ℝ, (∀ I, 0 ≤ w' I) ∧
      (∀ I, w' I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w' I) ∧
      s = ∑ I, w' I} :=
    ⟨w, hw_nonneg, hw_indep, hw_cov, rfl⟩
  have hsum_eq : (∑ I : Finset V, w I) = (fam.card : ℝ) := by
    simp [w]
  have hcard_le : fam.card ≤ k := by
    calc fam.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  calc chif G ≤ ∑ I, w I := csInf_le hbdd hmem_s
    _ = (fam.card : ℝ) := hsum_eq
    _ ≤ (k : ℝ) := by exact_mod_cast hcard_le
    _ = chi G := rfl
