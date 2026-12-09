import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3

/-!
# Greedy packing proof of `Erdos5.erdos_5.variants.hildebrand_maier_measure.R3.H2`

Given `T > 0`, `ε > 0`, and `volume.real (limitPointSet ∩ Icc 0 T) < T / 8 - ε`,
we construct strictly increasing points `β 0 < β 1 < ⋯ < β 8` in `Icc 0 T` whose
pairwise differences all avoid `limitPointSet`.

The proof works for an arbitrary set `A ⊆ Icc 0 T` without measurability assumptions,
using only outer-measure subadditivity and translation invariance of Lebesgue measure
(matching the greedy `sInf` invariant noted by `@goncalomsdias`).
-/

-- Step Erdos5.erdos_5.variants.hildebrand_maier_measure.R3.H2: hypothesis H2 of reduction Erdos5.erdos_5.variants.hildebrand_maier_measure.R3
-- Credit: @Deathtr0yer

namespace OMA.P_Erdos5_hildebrand_maier_measure_R3_H2

open MeasureTheory Set

private lemma volume_image_add_left (a : ℝ) (A : Set ℝ) :
    volume ((fun t : ℝ => a + t) '' A) = volume A := by
  have heq : (fun t : ℝ => a + t) '' A = (fun y : ℝ => (-a) + y) ⁻¹' A := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
    · intro hy
      exact ⟨-a + y, hy, by ring⟩
  rw [heq]
  exact measure_preimage_add volume (-a) A

private lemma greedy_chain {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {A : Set ℝ} (hA_sub : A ⊆ Icc 0 T) (hA_lt : volume.real A < T / 8 - ε) :
    ∀ k : ℕ, k ≤ 8 →
      ∃ β : Fin (k + 1) → ℝ,
        (∀ i, β i ∈ Icc (0 : ℝ) T) ∧
        StrictMono β ∧
        (∀ i j, i < j → β j - β i ∉ A) ∧
        volume (Icc (0 : ℝ) (β (Fin.last k)) \
          ⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))), (fun t : ℝ => β i + t) '' A) ≤
            ENNReal.ofReal ((k : ℝ) * ε) := by
  have hA_ne : volume A ≠ ⊤ :=
    measure_ne_top_of_subset hA_sub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨le_rfl, hT.le⟩
    · intro i j hij
      exact absurd hij (by omega)
    · intro i j hij
      exact absurd hij (by omega)
    · refine (measure_mono sdiff_subset).trans ?_
      simp
  | succ k ih =>
    obtain ⟨β, hβ_mem, hβ_mono, hβ_diff, hβ_vol⟩ := ih (by omega)
    set b : ℝ := β (Fin.last k)
    set U : Set ℝ := ⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))), (fun t : ℝ => β i + t) '' A
    set G : Set ℝ := Ioc b T \ U
    have hb_mem : b ∈ Icc (0 : ℝ) T := hβ_mem (Fin.last k)
    have hU_vol : volume U ≤ ((k + 1 : ℕ) : ENNReal) * volume A := by
      calc
        volume U ≤ ∑ i ∈ (Finset.univ : Finset (Fin (k + 1))),
            volume ((fun t : ℝ => β i + t) '' A) := measure_biUnion_finset_le _ _
        _ = ∑ _i ∈ (Finset.univ : Finset (Fin (k + 1))), volume A := by
            refine Finset.sum_congr rfl fun i _ => volume_image_add_left (β i) A
        _ = ((k + 1 : ℕ) : ENNReal) * volume A := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hG_ne : G.Nonempty := by
      by_contra hG_empty
      rw [Set.not_nonempty_iff_eq_empty] at hG_empty
      have hIoc_sub : Ioc b T ⊆ U := sdiff_eq_empty.mp hG_empty
      have hIcc_sub : Icc (0 : ℝ) T ⊆ (Icc (0 : ℝ) b \ U) ∪ U := by
        intro y hy
        by_cases hyb : y ≤ b
        · by_cases hyU : y ∈ U
          · exact Or.inr hyU
          · exact Or.inl ⟨⟨hy.1, hyb⟩, hyU⟩
        · exact Or.inr (hIoc_sub ⟨lt_of_not_ge hyb, hy.2⟩)
      have hvol_le : volume (Icc (0 : ℝ) T) ≤
          ENNReal.ofReal ((k : ℝ) * ε) + ((k + 1 : ℕ) : ENNReal) * volume A := by
        calc
          volume (Icc (0 : ℝ) T)
              ≤ volume ((Icc (0 : ℝ) b \ U) ∪ U) := measure_mono hIcc_sub
          _ ≤ volume (Icc (0 : ℝ) b \ U) + volume U := measure_union_le _ _
          _ ≤ ENNReal.ofReal ((k : ℝ) * ε) + ((k + 1 : ℕ) : ENNReal) * volume A :=
              add_le_add hβ_vol hU_vol
      have hrhs_eq : ENNReal.ofReal ((k : ℝ) * ε) + ((k + 1 : ℕ) : ENNReal) * volume A =
          ENNReal.ofReal ((k : ℝ) * ε + ((k + 1 : ℕ) : ℝ) * volume.real A) := by
        have hvolA : volume A = ENNReal.ofReal (volume.real A) :=
          (ENNReal.ofReal_toReal hA_ne).symm
        rw [hvolA, ← ENNReal.ofReal_natCast (k + 1),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg (k + 1)),
          ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) hε.le)
            (mul_nonneg (Nat.cast_nonneg (k + 1)) measureReal_nonneg)]
      have hreal_lt : (k : ℝ) * ε + ((k + 1 : ℕ) : ℝ) * volume.real A < T := by
        have hk7 : (k : ℝ) ≤ 7 := by exact_mod_cast (show k ≤ 7 by omega)
        have hkp1 : ((k + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (show k + 1 ≤ 8 by omega)
        have hA_nonneg : 0 ≤ volume.real A := measureReal_nonneg
        nlinarith only [hT, hε, hA_lt, hk7, hkp1, hA_nonneg]
      have hlt_enn : ENNReal.ofReal ((k : ℝ) * ε + ((k + 1 : ℕ) : ℝ) * volume.real A) <
          ENNReal.ofReal T := (ENNReal.ofReal_lt_ofReal_iff hT).2 hreal_lt
      rw [Real.volume_Icc, sub_zero, hrhs_eq] at hvol_le
      exact not_lt_of_ge hvol_le hlt_enn
    have hG_bdd : BddBelow G := ⟨b, fun y hy => hy.1.1.le⟩
    set g : ℝ := sInf G
    have hlt_g : g < g + ε := by linarith
    obtain ⟨x, hxG, hxg⟩ := exists_lt_of_csInf_lt hG_ne hlt_g
    have hbx : b < x := hxG.1.1
    have hxT : x ≤ T := hxG.1.2
    have hxU : x ∉ U := hxG.2
    let β' : Fin (k + 2) → ℝ := Fin.snoc β x
    refine ⟨β', ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [β', Fin.snoc_last]
        exact ⟨hb_mem.1.trans hbx.le, hxT⟩
      · simp only [β', Fin.snoc_castSucc]
        exact hβ_mem j
    · intro i j hij
      have hi_lt : i.val < k + 1 := by omega
      let i' : Fin (k + 1) := ⟨i.val, hi_lt⟩
      have hi_eq : i = Fin.castSucc i' := Fin.ext rfl
      rw [hi_eq] at hij ⊢
      revert hij
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [β', Fin.snoc_castSucc, Fin.snoc_last]
        have hle : β i' ≤ b := hβ_mono.monotone (Fin.le_last i')
        exact lt_of_le_of_lt hle hbx
      · intro hij
        simp only [β', Fin.snoc_castSucc]
        exact hβ_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i j hij
      have hi_lt : i.val < k + 1 := by omega
      let i' : Fin (k + 1) := ⟨i.val, hi_lt⟩
      have hi_eq : i = Fin.castSucc i' := Fin.ext rfl
      rw [hi_eq] at hij ⊢
      revert hij
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _ hmem
        simp only [β', Fin.snoc_castSucc, Fin.snoc_last] at hmem
        apply hxU
        refine mem_biUnion (Finset.mem_univ i') ?_
        exact ⟨x - β i', hmem, by ring⟩
      · intro hij
        simp only [β', Fin.snoc_castSucc]
        exact hβ_diff i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
    · set U' : Set ℝ :=
        ⋃ i ∈ (Finset.univ : Finset (Fin (k + 2))), (fun t : ℝ => β' i + t) '' A
      have hU_sub_U' : U ⊆ U' := by
        intro y hy
        obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hy
        refine mem_biUnion (Finset.mem_univ (Fin.castSucc i)) ?_
        simpa only [β', Fin.snoc_castSucc] using hi
      have hlast : β' (Fin.last (k + 1)) = x := by simp [β']
      rw [hlast]
      have hdiff_sub : Icc (0 : ℝ) x \ U' ⊆ (Icc (0 : ℝ) b \ U) ∪ Icc g (g + ε) := by
        intro y hy
        have hyU : y ∉ U := fun h => hy.2 (hU_sub_U' h)
        by_cases hyb : y ≤ b
        · exact Or.inl ⟨⟨hy.1.1, hyb⟩, hyU⟩
        · right
          have hyG : y ∈ G := ⟨⟨lt_of_not_ge hyb, hy.1.2.trans hxT⟩, hyU⟩
          exact ⟨csInf_le hG_bdd hyG, hy.1.2.trans hxg.le⟩
      calc
        volume (Icc (0 : ℝ) x \ U')
            ≤ volume ((Icc (0 : ℝ) b \ U) ∪ Icc g (g + ε)) := measure_mono hdiff_sub
        _ ≤ volume (Icc (0 : ℝ) b \ U) + volume (Icc g (g + ε)) := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((k : ℝ) * ε) + ENNReal.ofReal ε := by
            refine add_le_add hβ_vol ?_
            rw [Real.volume_Icc]
            simp
        _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ε) := by
            rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) hε.le) hε.le]
            congr 1
            push_cast
            ring

end OMA.P_Erdos5_hildebrand_maier_measure_R3_H2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3.H2 := by
  intro T hT ε hε hlt
  obtain ⟨β, hmem, hmono, hdiff, _⟩ :=
    OMA.P_Erdos5_hildebrand_maier_measure_R3_H2.greedy_chain hT hε Set.inter_subset_right hlt 8 le_rfl
  refine ⟨β, hmem, hmono, fun i j hij hlim => hdiff i j hij ⟨hlim, ?_, ?_⟩⟩
  · linarith [hmono hij]
  · linarith [(hmem i).1, (hmem j).2]
