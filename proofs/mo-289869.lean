import OMAStatements.S_mo_289869
import Mathlib

/-!
# Proof of OMA.S_mo_289869.main

We refute the statement at `p = 1` using the Haar wavelet orthonormal basis on `ℝ`, indexed
by `ℕ` via `Denumerable.eqv (ℤ × ℤ)`. Each Haar wavelet is a linear combination of two
bounded indicators on compact intervals, so it belongs to `L¹(ℝ)` and has integral zero.
Using dyadic telescoping and density of compactly supported continuous functions in `L²(ℝ)`,
the Haar wavelets span a dense subspace of `L²(ℝ)`, forming a `HilbertBasis`.
Since integration is continuous on `L¹(ℝ)`, every `L¹`-limit of finite linear combinations
of Haar wavelets must have integral zero, contradicting the indicator of `[0, 1]`.
-/

open MeasureTheory Set

namespace OMA.P_mo_289869

private noncomputable def dyadicSet (j k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) * (2 : ℝ) ^ (-j)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-j))

private lemma measurableSet_dyadicSet (j k : ℤ) : MeasurableSet (dyadicSet j k) :=
  measurableSet_Ico

private lemma volume_dyadicSet (j k : ℤ) :
    volume (dyadicSet j k) = ENNReal.ofReal ((2 : ℝ) ^ (-j)) := by
  rw [dyadicSet, Real.volume_Ico]
  have heq : ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) - (k : ℝ) * (2 : ℝ) ^ (-j) = (2 : ℝ) ^ (-j) := by
    ring
  rw [heq]

private lemma volume_dyadicSet_ne_top (j k : ℤ) : volume (dyadicSet j k) ≠ ⊤ := by
  rw [volume_dyadicSet]
  exact ENNReal.ofReal_ne_top

private noncomputable def dyadicInd (j k : ℤ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_dyadicSet j k) (volume_dyadicSet_ne_top j k) (1 : ℝ)

private lemma dyadicInd_coeFn (j k : ℤ) :
    (dyadicInd j k : ℝ → ℝ) =ᵐ[volume] Set.indicator (dyadicSet j k) (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

private noncomputable def haarScale (j : ℤ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ j)

private lemma haarScale_pos (j : ℤ) : 0 < haarScale j :=
  Real.sqrt_pos.mpr (by positivity)

private noncomputable def haarWavelet (j k : ℤ) : Lp ℝ 2 (volume : Measure ℝ) :=
  haarScale j • (dyadicInd (j + 1) (2 * k) - dyadicInd (j + 1) (2 * k + 1))

private lemma memLp_one_dyadicInd (j k : ℤ) :
    MemLp (dyadicInd j k) 1 (volume : Measure ℝ) := by
  have hmem : MemLp (Set.indicator (dyadicSet j k) (fun _ => (1 : ℝ))) 1 volume :=
    memLp_indicator_const 1 (measurableSet_dyadicSet j k) (1 : ℝ) (Or.inr (volume_dyadicSet_ne_top j k))
  exact hmem.ae_eq (dyadicInd_coeFn j k).symm

private lemma memLp_one_haar (j k : ℤ) :
    MemLp (haarWavelet j k) 1 (volume : Measure ℝ) := by
  have hmem : MemLp (haarScale j • (⇑(dyadicInd (j + 1) (2 * k)) -
      ⇑(dyadicInd (j + 1) (2 * k + 1)))) 1 volume :=
    ((memLp_one_dyadicInd (j + 1) (2 * k)).sub
      (memLp_one_dyadicInd (j + 1) (2 * k + 1))).const_smul (haarScale j)
  have h1 := Lp.coeFn_smul (haarScale j)
    (dyadicInd (j + 1) (2 * k) - dyadicInd (j + 1) (2 * k + 1))
  have h2 := Lp.coeFn_sub (dyadicInd (j + 1) (2 * k)) (dyadicInd (j + 1) (2 * k + 1))
  have hae : (haarScale j • (⇑(dyadicInd (j + 1) (2 * k)) -
      ⇑(dyadicInd (j + 1) (2 * k + 1)))) =ᵐ[volume] ⇑(haarWavelet j k) := by
    filter_upwards [h1, h2] with x hx1 hx2
    change haarScale j * (⇑(dyadicInd (j + 1) (2 * k)) x -
      ⇑(dyadicInd (j + 1) (2 * k + 1)) x) = ⇑(haarWavelet j k) x
    have hx1' : ⇑(haarWavelet j k) x =
        haarScale j * ⇑(dyadicInd (j + 1) (2 * k) - dyadicInd (j + 1) (2 * k + 1)) x := hx1
    have hx2' : ⇑(dyadicInd (j + 1) (2 * k) - dyadicInd (j + 1) (2 * k + 1)) x =
        ⇑(dyadicInd (j + 1) (2 * k)) x - ⇑(dyadicInd (j + 1) (2 * k + 1)) x := hx2
    rw [hx1', hx2']
  exact hmem.ae_eq hae

private lemma integral_dyadicInd (j k : ℤ) :
    ∫ x, (dyadicInd j k) x = (2 : ℝ) ^ (-j) := by
  rw [integral_congr_ae (dyadicInd_coeFn j k),
    integral_indicator_const (1 : ℝ) (measurableSet_dyadicSet j k)]
  simp only [Measure.real, volume_dyadicSet,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-j)),
    smul_eq_mul, mul_one]

private lemma integral_haar (j k : ℤ) :
    ∫ x, (haarWavelet j k) x = 0 := by
  have h1 := Lp.coeFn_smul (haarScale j)
    (dyadicInd (j + 1) (2 * k) - dyadicInd (j + 1) (2 * k + 1))
  have h2 := Lp.coeFn_sub (dyadicInd (j + 1) (2 * k)) (dyadicInd (j + 1) (2 * k + 1))
  have hsmul : (fun x => (haarWavelet j k) x) =ᵐ[volume]
      fun x => haarScale j * ((dyadicInd (j + 1) (2 * k)) x -
        (dyadicInd (j + 1) (2 * k + 1)) x) := by
    filter_upwards [h1, h2] with x hx1 hx2
    have hx1' : (haarWavelet j k) x =
        haarScale j * (dyadicInd (j + 1) (2 * k) - dyadicInd (j + 1) (2 * k + 1)) x := hx1
    have hx2' : (dyadicInd (j + 1) (2 * k) - dyadicInd (j + 1) (2 * k + 1)) x =
        (dyadicInd (j + 1) (2 * k)) x - (dyadicInd (j + 1) (2 * k + 1)) x := hx2
    rw [hx1', hx2']
  rw [integral_congr_ae hsmul, integral_const_mul]
  have hint1 : Integrable (fun x => (dyadicInd (j + 1) (2 * k)) x) volume :=
    memLp_one_iff_integrable.mp (memLp_one_dyadicInd (j + 1) (2 * k))
  have hint2 : Integrable (fun x => (dyadicInd (j + 1) (2 * k + 1)) x) volume :=
    memLp_one_iff_integrable.mp (memLp_one_dyadicInd (j + 1) (2 * k + 1))
  rw [integral_sub hint1 hint2, integral_dyadicInd, integral_dyadicInd]
  ring

private lemma dyadicSet_same_scale_disjoint {j k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (dyadicSet j k₁) (dyadicSet j k₂) := by
  rw [dyadicSet, dyadicSet, Set.disjoint_iff]
  rintro x ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-j) := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Int.add_one_le_of_lt hlt
    have hle : ((k₁ : ℝ) + 1) * (2 : ℝ) ^ (-j) ≤ (k₂ : ℝ) * (2 : ℝ) ^ (-j) :=
      mul_le_mul_of_nonneg_right hk hpos.le
    linarith
  · have hk : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast Int.add_one_le_of_lt hgt
    have hle : ((k₂ : ℝ) + 1) * (2 : ℝ) ^ (-j) ≤ (k₁ : ℝ) * (2 : ℝ) ^ (-j) :=
      mul_le_mul_of_nonneg_right hk hpos.le
    linarith

private lemma dyadicSet_split (j k : ℤ) :
    dyadicSet j k = dyadicSet (j + 1) (2 * k) ∪ dyadicSet (j + 1) (2 * k + 1) := by
  ext x
  simp only [dyadicSet, Set.mem_Ico, Set.mem_union]
  have hhalf : (2 : ℝ) ^ (-(j + 1)) * 2 = (2 : ℝ) ^ (-j) := by
    have : -(j + 1) + 1 = -j := by ring
    rw [← this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  constructor
  · rintro ⟨hx1, hx2⟩
    by_cases hm : x < ((2 * k : ℤ) + 1 : ℝ) * (2 : ℝ) ^ (-(j + 1))
    · left
      refine ⟨?_, by push_cast at hm ⊢; exact hm⟩
      calc ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1))
          = (k : ℝ) * ((2 : ℝ) ^ (-(j + 1)) * 2) := by push_cast; ring
        _ = (k : ℝ) * (2 : ℝ) ^ (-j) := by rw [hhalf]
        _ ≤ x := hx1
    · right
      have hm' : (((2 * k + 1 : ℤ) : ℝ)) * (2 : ℝ) ^ (-(j + 1)) ≤ x := by
        have := le_of_not_gt hm
        push_cast at this ⊢
        exact this
      refine ⟨hm', ?_⟩
      calc x < ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) := hx2
        _ = ((k : ℝ) + 1) * ((2 : ℝ) ^ (-(j + 1)) * 2) := by rw [hhalf]
        _ = (((2 * k + 1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) := by push_cast; ring
  · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
    · refine ⟨?_, ?_⟩
      · calc (k : ℝ) * (2 : ℝ) ^ (-j)
            = (k : ℝ) * ((2 : ℝ) ^ (-(j + 1)) * 2) := by rw [hhalf]
          _ = ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by push_cast; ring
          _ ≤ x := hx1
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j + 1)) := by positivity
        calc x < ((2 * k : ℤ) + 1 : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by push_cast at hx2 ⊢; exact hx2
          _ ≤ (((2 * k : ℤ) + 2 : ℝ)) * (2 : ℝ) ^ (-(j + 1)) := by nlinarith
          _ = ((k : ℝ) + 1) * ((2 : ℝ) ^ (-(j + 1)) * 2) := by push_cast; ring
          _ = ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) := by rw [hhalf]
    · refine ⟨?_, ?_⟩
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j + 1)) := by positivity
        calc (k : ℝ) * (2 : ℝ) ^ (-j)
            = (k : ℝ) * ((2 : ℝ) ^ (-(j + 1)) * 2) := by rw [hhalf]
          _ = ((2 * k : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by push_cast; ring
          _ ≤ ((2 * k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + 1)) := by push_cast; nlinarith
          _ ≤ x := hx1
      · calc x < (((2 * k + 1 : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + 1)) := by
              push_cast at hx2 ⊢; exact hx2
          _ = ((k : ℝ) + 1) * ((2 : ℝ) ^ (-(j + 1)) * 2) := by push_cast; ring
          _ = ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) := by rw [hhalf]

private lemma L2_inner_real (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ u v = ∫ x, u x * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact mul_comm (v x) (u x)

private lemma haar_orthonormal_pair (j₁ k₁ j₂ k₂ : ℤ) :
    inner ℝ (haarWavelet j₁ k₁) (haarWavelet j₂ k₂) =
      if (j₁, k₁) = (j₂, k₂) then 1 else 0 := by
  by_cases heq : (j₁, k₁) = (j₂, k₂)
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    simp only [ite_true]
    rw [L2_inner_real]
    have hL := dyadicInd_coeFn (j₁ + 1) (2 * k₁)
    have hR := dyadicInd_coeFn (j₁ + 1) (2 * k₁ + 1)
    have h1 := Lp.coeFn_smul (haarScale j₁)
      (dyadicInd (j₁ + 1) (2 * k₁) - dyadicInd (j₁ + 1) (2 * k₁ + 1))
    have h2 := Lp.coeFn_sub (dyadicInd (j₁ + 1) (2 * k₁)) (dyadicInd (j₁ + 1) (2 * k₁ + 1))
    have hdisj := dyadicSet_same_scale_disjoint (j := j₁ + 1) (by omega : 2 * k₁ ≠ 2 * k₁ + 1)
    have hae : (fun x => (haarWavelet j₁ k₁) x * (haarWavelet j₁ k₁) x) =ᵐ[volume]
        fun x => (haarScale j₁) ^ 2 *
          (Set.indicator (dyadicSet (j₁ + 1) (2 * k₁)) (fun _ => (1 : ℝ)) x +
           Set.indicator (dyadicSet (j₁ + 1) (2 * k₁ + 1)) (fun _ => (1 : ℝ)) x) := by
      filter_upwards [h1, h2, hL, hR] with x hx1 hx2 hxL hxR
      have hx1' : (haarWavelet j₁ k₁) x =
          haarScale j₁ * (dyadicInd (j₁ + 1) (2 * k₁) - dyadicInd (j₁ + 1) (2 * k₁ + 1)) x := hx1
      have hx2' : (dyadicInd (j₁ + 1) (2 * k₁) - dyadicInd (j₁ + 1) (2 * k₁ + 1)) x =
          (dyadicInd (j₁ + 1) (2 * k₁)) x - (dyadicInd (j₁ + 1) (2 * k₁ + 1)) x := hx2
      rw [hx1', hx2', hxL, hxR]
      by_cases hmL : x ∈ dyadicSet (j₁ + 1) (2 * k₁)
      · have hmR : x ∉ dyadicSet (j₁ + 1) (2 * k₁ + 1) := Set.disjoint_left.mp hdisj hmL
        simp [hmL, hmR]; ring
      · by_cases hmR : x ∈ dyadicSet (j₁ + 1) (2 * k₁ + 1)
        · simp [hmL, hmR]; ring
        · simp [hmL, hmR]
    rw [integral_congr_ae hae, integral_const_mul]
    have hiL : Integrable (Set.indicator (dyadicSet (j₁ + 1) (2 * k₁)) (fun _ => (1 : ℝ))) volume :=
      memLp_one_iff_integrable.mp (memLp_indicator_const 1 (measurableSet_dyadicSet _ _) (1 : ℝ)
        (Or.inr (volume_dyadicSet_ne_top _ _)))
    have hiR : Integrable (Set.indicator (dyadicSet (j₁ + 1) (2 * k₁ + 1)) (fun _ => (1 : ℝ))) volume :=
      memLp_one_iff_integrable.mp (memLp_indicator_const 1 (measurableSet_dyadicSet _ _) (1 : ℝ)
        (Or.inr (volume_dyadicSet_ne_top _ _)))
    rw [integral_add hiL hiR, integral_indicator_const _ (measurableSet_dyadicSet _ _),
      integral_indicator_const _ (measurableSet_dyadicSet _ _)]
    simp only [Measure.real, volume_dyadicSet,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j₁ + 1))),
      smul_eq_mul, mul_one]
    have hsq : (haarScale j₁) ^ 2 = (2 : ℝ) ^ j₁ := by
      dsimp [haarScale]
      exact Real.sq_sqrt (by positivity)
    rw [hsq]
    have hpow : (2 : ℝ) ^ j₁ * (2 : ℝ) ^ (-(j₁ + 1)) = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      ring
    rw [mul_add, hpow]
    norm_num
  · simp only [heq, ite_false]
    have hsymm : ∀ a₁ b₁ a₂ b₂ : ℤ, a₁ ≤ a₂ → (a₁, b₁) ≠ (a₂, b₂) →
        inner ℝ (haarWavelet a₁ b₁) (haarWavelet a₂ b₂) = 0 := by
      intro a₁ b₁ a₂ b₂ ha hne
      rcases eq_or_lt_of_le ha with rfl | hlt
      · have hkb : b₁ ≠ b₂ := fun h => hne (by subst h; rfl)
        rw [L2_inner_real]
        have hdisj1 : Disjoint (dyadicSet (a₁ + 1) (2 * b₁)) (dyadicSet (a₁ + 1) (2 * b₂)) :=
          dyadicSet_same_scale_disjoint (by omega)
        have hdisj2 : Disjoint (dyadicSet (a₁ + 1) (2 * b₁)) (dyadicSet (a₁ + 1) (2 * b₂ + 1)) :=
          dyadicSet_same_scale_disjoint (by omega)
        have hdisj3 : Disjoint (dyadicSet (a₁ + 1) (2 * b₁ + 1)) (dyadicSet (a₁ + 1) (2 * b₂)) :=
          dyadicSet_same_scale_disjoint (by omega)
        have hdisj4 : Disjoint (dyadicSet (a₁ + 1) (2 * b₁ + 1)) (dyadicSet (a₁ + 1) (2 * b₂ + 1)) :=
          dyadicSet_same_scale_disjoint (by omega)
        have hae : (fun x => (haarWavelet a₁ b₁) x * (haarWavelet a₁ b₂) x) =ᵐ[volume] 0 := by
          have hs1 := Lp.coeFn_smul (haarScale a₁)
            (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1))
          have hd1 := Lp.coeFn_sub (dyadicInd (a₁ + 1) (2 * b₁)) (dyadicInd (a₁ + 1) (2 * b₁ + 1))
          have hs2 := Lp.coeFn_smul (haarScale a₁)
            (dyadicInd (a₁ + 1) (2 * b₂) - dyadicInd (a₁ + 1) (2 * b₂ + 1))
          have hd2 := Lp.coeFn_sub (dyadicInd (a₁ + 1) (2 * b₂)) (dyadicInd (a₁ + 1) (2 * b₂ + 1))
          have hi1 := dyadicInd_coeFn (a₁ + 1) (2 * b₁)
          have hi2 := dyadicInd_coeFn (a₁ + 1) (2 * b₁ + 1)
          have hi3 := dyadicInd_coeFn (a₁ + 1) (2 * b₂)
          have hi4 := dyadicInd_coeFn (a₁ + 1) (2 * b₂ + 1)
          filter_upwards [hs1, hd1, hs2, hd2, hi1, hi2, hi3, hi4] with
            x hxs1 hxd1 hxs2 hxd2 hxi1 hxi2 hxi3 hxi4
          have hxs1' : (haarWavelet a₁ b₁) x =
              haarScale a₁ * (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxs1
          have hxd1' : (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x =
              (dyadicInd (a₁ + 1) (2 * b₁)) x - (dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxd1
          have hxs2' : (haarWavelet a₁ b₂) x =
              haarScale a₁ * (dyadicInd (a₁ + 1) (2 * b₂) - dyadicInd (a₁ + 1) (2 * b₂ + 1)) x := hxs2
          have hxd2' : (dyadicInd (a₁ + 1) (2 * b₂) - dyadicInd (a₁ + 1) (2 * b₂ + 1)) x =
              (dyadicInd (a₁ + 1) (2 * b₂)) x - (dyadicInd (a₁ + 1) (2 * b₂ + 1)) x := hxd2
          rw [hxs1', hxd1', hxs2', hxd2', hxi1, hxi2, hxi3, hxi4, Pi.zero_apply]
          by_cases m1 : x ∈ dyadicSet (a₁ + 1) (2 * b₁) <;>
          by_cases m2 : x ∈ dyadicSet (a₁ + 1) (2 * b₁ + 1) <;>
          by_cases m3 : x ∈ dyadicSet (a₁ + 1) (2 * b₂) <;>
          by_cases m4 : x ∈ dyadicSet (a₁ + 1) (2 * b₂ + 1) <;>
          first
          | exact False.elim (Set.disjoint_left.mp hdisj1 m1 m3)
          | exact False.elim (Set.disjoint_left.mp hdisj2 m1 m4)
          | exact False.elim (Set.disjoint_left.mp hdisj3 m2 m3)
          | exact False.elim (Set.disjoint_left.mp hdisj4 m2 m4)
          | simp [m1, m2, m3, m4]
        rw [integral_congr_ae hae]
        simp
      · let m : ℕ := (a₂ - a₁).toNat
        have hmpos : 1 ≤ m := by omega
        have hma : (m : ℤ) = a₂ - a₁ := by omega
        have hpow_eq : (2 : ℝ) ^ (-(a₁ + 1)) = (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (-a₂) := by
          have he : -(a₁ + 1) = (↑(m - 1) : ℤ) + (-a₂) := by omega
          rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
        let p : ℤ := (2 ^ (m - 1) : ℤ) * (2 * b₁)
        let q : ℤ := (2 ^ (m - 1) : ℤ) * (2 * b₁ + 1)
        let r : ℤ := (2 ^ (m - 1) : ℤ) * (2 * b₁ + 2)
        rw [L2_inner_real]
        have hs1 := Lp.coeFn_smul (haarScale a₁)
          (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1))
        have hd1 := Lp.coeFn_sub (dyadicInd (a₁ + 1) (2 * b₁)) (dyadicInd (a₁ + 1) (2 * b₁ + 1))
        have hi1 := dyadicInd_coeFn (a₁ + 1) (2 * b₁)
        have hi2 := dyadicInd_coeFn (a₁ + 1) (2 * b₁ + 1)
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-a₂) := by positivity
        have hsplit : b₂ + 1 ≤ p ∨ (p ≤ b₂ ∧ b₂ + 1 ≤ q) ∨ (q ≤ b₂ ∧ b₂ + 1 ≤ r) ∨ r ≤ b₂ := by
          omega
        have hc : ∃ C : ℝ, (fun x => (haarWavelet a₁ b₁) x * (haarWavelet a₂ b₂) x) =ᵐ[volume]
            fun x => C * (haarWavelet a₂ b₂) x := by
          have hs2 := Lp.coeFn_smul (haarScale a₂)
            (dyadicInd (a₂ + 1) (2 * b₂) - dyadicInd (a₂ + 1) (2 * b₂ + 1))
          have hd2 := Lp.coeFn_sub (dyadicInd (a₂ + 1) (2 * b₂)) (dyadicInd (a₂ + 1) (2 * b₂ + 1))
          have hi3 := dyadicInd_coeFn (a₂ + 1) (2 * b₂)
          have hi4 := dyadicInd_coeFn (a₂ + 1) (2 * b₂ + 1)
          rcases hsplit with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
          · refine ⟨0, ?_⟩
            filter_upwards [hs1, hd1, hs2, hd2, hi1, hi2, hi3, hi4] with
              x hxs1 hxd1 hxs2 hxd2 hxi1 hxi2 hxi3 hxi4
            have hxs1' : (haarWavelet a₁ b₁) x =
                haarScale a₁ * (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxs1
            have hxd1' : (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x =
                (dyadicInd (a₁ + 1) (2 * b₁)) x - (dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxd1
            have hxs2' : (haarWavelet a₂ b₂) x =
                haarScale a₂ * (dyadicInd (a₂ + 1) (2 * b₂) - dyadicInd (a₂ + 1) (2 * b₂ + 1)) x := hxs2
            have hxd2' : (dyadicInd (a₂ + 1) (2 * b₂) - dyadicInd (a₂ + 1) (2 * b₂ + 1)) x =
                (dyadicInd (a₂ + 1) (2 * b₂)) x - (dyadicInd (a₂ + 1) (2 * b₂ + 1)) x := hxd2
            rw [hxs1', hxd1', hxs2', hxd2', hxi1, hxi2, hxi3, hxi4]
            by_cases hx : x ∈ dyadicSet a₂ b₂
            · have hx_lt : x < ((p : ℝ)) * (2 : ℝ) ^ (-a₂) := by
                have hp' : (b₂ : ℝ) + 1 ≤ p := by exact_mod_cast h1
                have hle : ((b₂ : ℝ) + 1) * (2 : ℝ) ^ (-a₂) ≤ (p : ℝ) * (2 : ℝ) ^ (-a₂) :=
                  mul_le_mul_of_nonneg_right hp' hpos2.le
                exact lt_of_lt_of_le hx.2 hle
              have hx_n1 : x ∉ dyadicSet (a₁ + 1) (2 * b₁) := by
                intro hm
                have hm1 := hm.1
                rw [hpow_eq] at hm1
                have heq : ((2 * b₁ : ℤ) : ℝ) * ((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (-a₂)) =
                    (p : ℝ) * (2 : ℝ) ^ (-a₂) := by dsimp [p]; push_cast; ring
                linarith
              have hx_n2 : x ∉ dyadicSet (a₁ + 1) (2 * b₁ + 1) := by
                intro hm
                have hm1 := hm.1
                rw [hpow_eq] at hm1
                have hpq : (p : ℝ) ≤ q := by
                  dsimp [p, q]
                  have hpow_pos : (0 : ℤ) ≤ 2 ^ (m - 1) := by positivity
                  exact_mod_cast mul_le_mul_of_nonneg_left (by omega : 2 * b₁ ≤ 2 * b₁ + 1) hpow_pos
                have heq : ((2 * b₁ + 1 : ℤ) : ℝ) * ((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (-a₂)) =
                    (q : ℝ) * (2 : ℝ) ^ (-a₂) := by dsimp [q]; push_cast; ring
                nlinarith
              simp [hx_n1, hx_n2]
            · have h_un : x ∉ dyadicSet (a₂ + 1) (2 * b₂) ∪ dyadicSet (a₂ + 1) (2 * b₂ + 1) := by
                rwa [← dyadicSet_split a₂ b₂]
              simp only [Set.mem_union, not_or] at h_un
              simp [h_un.1, h_un.2]
          · refine ⟨haarScale a₁, ?_⟩
            filter_upwards [hs1, hd1, hs2, hd2, hi1, hi2, hi3, hi4] with
              x hxs1 hxd1 hxs2 hxd2 hxi1 hxi2 hxi3 hxi4
            have hxs1' : (haarWavelet a₁ b₁) x =
                haarScale a₁ * (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxs1
            have hxd1' : (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x =
                (dyadicInd (a₁ + 1) (2 * b₁)) x - (dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxd1
            have hxs2' : (haarWavelet a₂ b₂) x =
                haarScale a₂ * (dyadicInd (a₂ + 1) (2 * b₂) - dyadicInd (a₂ + 1) (2 * b₂ + 1)) x := hxs2
            have hxd2' : (dyadicInd (a₂ + 1) (2 * b₂) - dyadicInd (a₂ + 1) (2 * b₂ + 1)) x =
                (dyadicInd (a₂ + 1) (2 * b₂)) x - (dyadicInd (a₂ + 1) (2 * b₂ + 1)) x := hxd2
            rw [hxs1', hxd1', hxs2', hxd2', hxi1, hxi2, hxi3, hxi4]
            by_cases hx : x ∈ dyadicSet a₂ b₂
            · have hx_in : x ∈ dyadicSet (a₁ + 1) (2 * b₁) := by
                have hp' : (p : ℝ) ≤ b₂ := by exact_mod_cast h1
                have hq' : (b₂ : ℝ) + 1 ≤ q := by exact_mod_cast h2
                refine ⟨?_, ?_⟩
                · rw [hpow_eq]
                  have heq : ((2 * b₁ : ℤ) : ℝ) * ((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (-a₂)) =
                      (p : ℝ) * (2 : ℝ) ^ (-a₂) := by dsimp [p]; push_cast; ring
                  rw [heq]
                  exact (mul_le_mul_of_nonneg_right hp' hpos2.le).trans hx.1
                · rw [hpow_eq]
                  have heq : (((2 * b₁ : ℤ) + 1 : ℝ)) * ((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (-a₂)) =
                      (q : ℝ) * (2 : ℝ) ^ (-a₂) := by dsimp [q]; push_cast; ring
                  rw [heq]
                  exact hx.2.trans_le (mul_le_mul_of_nonneg_right hq' hpos2.le)
              have hx_out : x ∉ dyadicSet (a₁ + 1) (2 * b₁ + 1) :=
                Set.disjoint_left.mp (dyadicSet_same_scale_disjoint (by omega)) hx_in
              simp [hx_in, hx_out]
            · have h_un : x ∉ dyadicSet (a₂ + 1) (2 * b₂) ∪ dyadicSet (a₂ + 1) (2 * b₂ + 1) := by
                rwa [← dyadicSet_split a₂ b₂]
              simp only [Set.mem_union, not_or] at h_un
              simp [h_un.1, h_un.2]
          · refine ⟨-haarScale a₁, ?_⟩
            filter_upwards [hs1, hd1, hs2, hd2, hi1, hi2, hi3, hi4] with
              x hxs1 hxd1 hxs2 hxd2 hxi1 hxi2 hxi3 hxi4
            have hxs1' : (haarWavelet a₁ b₁) x =
                haarScale a₁ * (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxs1
            have hxd1' : (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x =
                (dyadicInd (a₁ + 1) (2 * b₁)) x - (dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxd1
            have hxs2' : (haarWavelet a₂ b₂) x =
                haarScale a₂ * (dyadicInd (a₂ + 1) (2 * b₂) - dyadicInd (a₂ + 1) (2 * b₂ + 1)) x := hxs2
            have hxd2' : (dyadicInd (a₂ + 1) (2 * b₂) - dyadicInd (a₂ + 1) (2 * b₂ + 1)) x =
                (dyadicInd (a₂ + 1) (2 * b₂)) x - (dyadicInd (a₂ + 1) (2 * b₂ + 1)) x := hxd2
            rw [hxs1', hxd1', hxs2', hxd2', hxi1, hxi2, hxi3, hxi4]
            by_cases hx : x ∈ dyadicSet a₂ b₂
            · have hx_in : x ∈ dyadicSet (a₁ + 1) (2 * b₁ + 1) := by
                have hq' : (q : ℝ) ≤ b₂ := by exact_mod_cast h1
                have hr' : (b₂ : ℝ) + 1 ≤ r := by exact_mod_cast h2
                refine ⟨?_, ?_⟩
                · rw [hpow_eq]
                  have heq : ((2 * b₁ + 1 : ℤ) : ℝ) * ((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (-a₂)) =
                      (q : ℝ) * (2 : ℝ) ^ (-a₂) := by dsimp [q]; push_cast; ring
                  rw [heq]
                  exact (mul_le_mul_of_nonneg_right hq' hpos2.le).trans hx.1
                · rw [hpow_eq]
                  have heq : (((2 * b₁ + 1 : ℤ) + 1 : ℝ)) * ((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (-a₂)) =
                      (r : ℝ) * (2 : ℝ) ^ (-a₂) := by dsimp [r]; push_cast; ring
                  rw [heq]
                  exact hx.2.trans_le (mul_le_mul_of_nonneg_right hr' hpos2.le)
              have hx_out : x ∉ dyadicSet (a₁ + 1) (2 * b₁) :=
                Set.disjoint_left.mp (dyadicSet_same_scale_disjoint (by omega)) hx_in
              simp [hx_in, hx_out]
            · have h_un : x ∉ dyadicSet (a₂ + 1) (2 * b₂) ∪ dyadicSet (a₂ + 1) (2 * b₂ + 1) := by
                rwa [← dyadicSet_split a₂ b₂]
              simp only [Set.mem_union, not_or] at h_un
              simp [h_un.1, h_un.2]
          · refine ⟨0, ?_⟩
            filter_upwards [hs1, hd1, hs2, hd2, hi1, hi2, hi3, hi4] with
              x hxs1 hxd1 hxs2 hxd2 hxi1 hxi2 hxi3 hxi4
            have hxs1' : (haarWavelet a₁ b₁) x =
                haarScale a₁ * (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxs1
            have hxd1' : (dyadicInd (a₁ + 1) (2 * b₁) - dyadicInd (a₁ + 1) (2 * b₁ + 1)) x =
                (dyadicInd (a₁ + 1) (2 * b₁)) x - (dyadicInd (a₁ + 1) (2 * b₁ + 1)) x := hxd1
            have hxs2' : (haarWavelet a₂ b₂) x =
                haarScale a₂ * (dyadicInd (a₂ + 1) (2 * b₂) - dyadicInd (a₂ + 1) (2 * b₂ + 1)) x := hxs2
            have hxd2' : (dyadicInd (a₂ + 1) (2 * b₂) - dyadicInd (a₂ + 1) (2 * b₂ + 1)) x =
                (dyadicInd (a₂ + 1) (2 * b₂)) x - (dyadicInd (a₂ + 1) (2 * b₂ + 1)) x := hxd2
            rw [hxs1', hxd1', hxs2', hxd2', hxi1, hxi2, hxi3, hxi4]
            by_cases hx : x ∈ dyadicSet a₂ b₂
            · have hx_ge : (r : ℝ) * (2 : ℝ) ^ (-a₂) ≤ x := by
                have hr' : (r : ℝ) ≤ b₂ := by exact_mod_cast h1
                exact (mul_le_mul_of_nonneg_right hr' hpos2.le).trans hx.1
              have hx_n1 : x ∉ dyadicSet (a₁ + 1) (2 * b₁) := by
                intro hm
                have hm2 := hm.2
                rw [hpow_eq] at hm2
                have hqr : (q : ℝ) ≤ r := by
                  dsimp [q, r]
                  have hpow_pos : (0 : ℤ) ≤ 2 ^ (m - 1) := by positivity
                  exact_mod_cast mul_le_mul_of_nonneg_left (by omega : 2 * b₁ + 1 ≤ 2 * b₁ + 2) hpow_pos
                have heq : (((2 * b₁ : ℤ) + 1 : ℝ)) * ((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (-a₂)) =
                    (q : ℝ) * (2 : ℝ) ^ (-a₂) := by dsimp [q]; push_cast; ring
                nlinarith
              have hx_n2 : x ∉ dyadicSet (a₁ + 1) (2 * b₁ + 1) := by
                intro hm
                have hm2 := hm.2
                rw [hpow_eq] at hm2
                have heq : (((2 * b₁ + 1 : ℤ) + 1 : ℝ)) * ((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (-a₂)) =
                    (r : ℝ) * (2 : ℝ) ^ (-a₂) := by dsimp [r]; push_cast; ring
                linarith
              simp [hx_n1, hx_n2]
            · have h_un : x ∉ dyadicSet (a₂ + 1) (2 * b₂) ∪ dyadicSet (a₂ + 1) (2 * b₂ + 1) := by
                rwa [← dyadicSet_split a₂ b₂]
              simp only [Set.mem_union, not_or] at h_un
              simp [h_un.1, h_un.2]
        obtain ⟨C, hCae⟩ := hc
        rw [integral_congr_ae hCae, integral_const_mul, integral_haar, mul_zero]
    rcases le_or_gt j₁ j₂ with hle | hgt
    · exact hsymm j₁ k₁ j₂ k₂ hle heq
    · rw [real_inner_comm]
      exact hsymm j₂ k₂ j₁ k₁ hgt.le (Ne.symm heq)

private noncomputable def haarSpan : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  Submodule.span ℝ (Set.range fun p : ℤ × ℤ => haarWavelet p.1 p.2)

private lemma dyadicInd_step_span (j m : ℤ) :
    dyadicInd j m - (1 / 2 : ℝ) • dyadicInd (j - 1) (m / 2) ∈ haarSpan := by
  have hadd : dyadicInd (j - 1) (m / 2) =
      dyadicInd j (2 * (m / 2)) + dyadicInd j (2 * (m / 2) + 1) := by
    apply Lp.ext
    have hL := dyadicInd_coeFn (j - 1) (m / 2)
    have hR1 := dyadicInd_coeFn j (2 * (m / 2))
    have hR2 := dyadicInd_coeFn j (2 * (m / 2) + 1)
    have hsum := Lp.coeFn_add (dyadicInd j (2 * (m / 2))) (dyadicInd j (2 * (m / 2) + 1))
    filter_upwards [hL, hR1, hR2, hsum] with x hxL hxR1 hxR2 hxsum
    have hxsum' : (dyadicInd j (2 * (m / 2)) + dyadicInd j (2 * (m / 2) + 1)) x =
        (dyadicInd j (2 * (m / 2))) x + (dyadicInd j (2 * (m / 2) + 1)) x := hxsum
    rw [hxsum', hxL, hxR1, hxR2]
    have hsp := dyadicSet_split (j - 1) (m / 2)
    have hj1 : j - 1 + 1 = j := by ring
    rw [hj1] at hsp
    have hdisj := dyadicSet_same_scale_disjoint (j := j) (by omega : 2 * (m / 2) ≠ 2 * (m / 2) + 1)
    by_cases h1 : x ∈ dyadicSet j (2 * (m / 2))
    · have h2 : x ∉ dyadicSet j (2 * (m / 2) + 1) := Set.disjoint_left.mp hdisj h1
      have h0 : x ∈ dyadicSet (j - 1) (m / 2) := by rw [hsp]; exact Or.inl h1
      simp [h0, h1, h2]
    · by_cases h2 : x ∈ dyadicSet j (2 * (m / 2) + 1)
      · have h0 : x ∈ dyadicSet (j - 1) (m / 2) := by rw [hsp]; exact Or.inr h2
        simp [h0, h1, h2]
      · have h0 : x ∉ dyadicSet (j - 1) (m / 2) := by
          rw [hsp, Set.mem_union]
          exact not_or.mpr ⟨h1, h2⟩
        simp [h0, h1, h2]
  have hsub : haarWavelet (j - 1) (m / 2) =
      haarScale (j - 1) • (dyadicInd j (2 * (m / 2)) - dyadicInd j (2 * (m / 2) + 1)) := by
    dsimp [haarWavelet]
    have hj1 : j - 1 + 1 = j := by ring
    rw [hj1]
  have hmem_w : haarWavelet (j - 1) (m / 2) ∈ haarSpan :=
    Submodule.subset_span ⟨(j - 1, m / 2), rfl⟩
  have hne : haarScale (j - 1) ≠ 0 := (haarScale_pos (j - 1)).ne'
  rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
  · have hm_eq : m = 2 * (m / 2) := by omega
    have heq : dyadicInd j m - (1 / 2 : ℝ) • dyadicInd (j - 1) (m / 2) =
        (1 / (2 * haarScale (j - 1))) • haarWavelet (j - 1) (m / 2) := by
      nth_rw 1 [hm_eq]
      rw [hsub, hadd, smul_smul]
      have hc : (1 / (2 * haarScale (j - 1))) * haarScale (j - 1) = 1 / 2 := by
        field_simp [hne]
      rw [hc]
      module
    rw [heq]
    exact haarSpan.smul_mem _ hmem_w
  · have hm_eq : m = 2 * (m / 2) + 1 := by omega
    have heq : dyadicInd j m - (1 / 2 : ℝ) • dyadicInd (j - 1) (m / 2) =
        (-(1 / (2 * haarScale (j - 1)))) • haarWavelet (j - 1) (m / 2) := by
      nth_rw 1 [hm_eq]
      rw [hsub, hadd, smul_smul]
      have hc : (-(1 / (2 * haarScale (j - 1)))) * haarScale (j - 1) = -(1 / 2) := by
        field_simp [hne]
      rw [hc]
      module
    rw [heq]
    exact haarSpan.smul_mem _ hmem_w

private lemma dyadicInd_telescope (r : ℕ) (j m : ℤ) :
    ∃ m' : ℤ, dyadicInd j m - (1 / (2 : ℝ) ^ r) • dyadicInd (j - r) m' ∈ haarSpan := by
  induction r generalizing j m with
  | zero =>
    refine ⟨m, ?_⟩
    simp
  | succ r ih =>
    obtain ⟨m', ihm⟩ := ih j m
    refine ⟨m' / 2, ?_⟩
    have hstep := dyadicInd_step_span (j - r) m'
    have hsm := haarSpan.smul_mem (1 / (2 : ℝ) ^ r) hstep
    have hadd := haarSpan.add_mem ihm hsm
    have heq : dyadicInd j m - (1 / (2 : ℝ) ^ r) • dyadicInd (j - ↑r) m' +
        (1 / (2 : ℝ) ^ r) • (dyadicInd (j - ↑r) m' - (1 / 2 : ℝ) • dyadicInd (j - ↑r - 1) (m' / 2)) =
        dyadicInd j m - (1 / (2 : ℝ) ^ (r + 1)) • dyadicInd (j - ↑(r + 1)) (m' / 2) := by
      have hj : j - ↑r - 1 = j - ↑(r + 1) := by push_cast; ring
      rw [hj, smul_sub, smul_smul]
      have hc : (1 / (2 : ℝ) ^ r) * (1 / 2 : ℝ) = 1 / (2 : ℝ) ^ (r + 1) := by
        rw [pow_succ]; ring
      rw [hc]
      abel
    rwa [← heq]

private lemma norm_sq_dyadicInd (j k : ℤ) :
    ‖dyadicInd j k‖ ^ 2 = (2 : ℝ) ^ (-j) := by
  rw [← real_inner_self_eq_norm_sq, L2_inner_real]
  have hae : (fun x => (dyadicInd j k) x * (dyadicInd j k) x) =ᵐ[volume]
      Set.indicator (dyadicSet j k) (fun _ => (1 : ℝ)) := by
    filter_upwards [dyadicInd_coeFn j k] with x hx
    rw [hx]
    by_cases hm : x ∈ dyadicSet j k <;> simp [hm]
  rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) (measurableSet_dyadicSet j k)]
  rw [Measure.real, volume_dyadicSet, ENNReal.toReal_ofReal (by positivity)]
  simp

private lemma dyadicInd_mem_closure (j m : ℤ) :
    dyadicInd j m ∈ haarSpan.topologicalClosure := by
  change dyadicInd j m ∈ closure (haarSpan : Set (Lp ℝ 2 (volume : Measure ℝ)))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-j))))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨m', hm'⟩ := dyadicInd_telescope (2 * s) j m
  refine ⟨dyadicInd j m - (1 / (2 : ℝ) ^ (2 * s)) • dyadicInd (j - ↑(2 * s)) m', hm', ?_⟩
  rw [dist_eq_norm, sub_sub_cancel]
  have hnorm_sq : ‖(1 / (2 : ℝ) ^ (2 * s)) • dyadicInd (j - ↑(2 * s)) m'‖ ^ 2 =
      (2 : ℝ) ^ (-j) * ((1 / 2 : ℝ) ^ s) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_sq_dyadicInd]
    have hp : (2 : ℝ) ^ (-(j - (↑(2 * s) : ℤ))) = (2 : ℝ) ^ (-j) * (2 : ℝ) ^ (2 * s) := by
      have he : -(j - (↑(2 * s) : ℤ)) = -j + ↑(2 * s) := by ring
      rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [hp]
    have hpow4 : ((1 / (2 : ℝ) ^ (2 * s)) ^ 2) * (2 : ℝ) ^ (2 * s) = ((1 / 2 : ℝ) ^ s) ^ 2 := by
      have hl : ((1 / (2 : ℝ) ^ (2 * s)) ^ 2) * (2 : ℝ) ^ (2 * s) = 1 / (2 : ℝ) ^ (2 * s) := by
        field_simp
      have hr : ((1 / 2 : ℝ) ^ s) ^ 2 = 1 / (2 : ℝ) ^ (2 * s) := by
        rw [one_div, one_div, inv_pow, inv_pow, ← pow_mul, mul_comm s 2]
      rw [hl, hr]
    calc ((1 / (2 : ℝ) ^ (2 * s)) ^ 2) * ((2 : ℝ) ^ (-j) * (2 : ℝ) ^ (2 * s))
        = (2 : ℝ) ^ (-j) * (((1 / (2 : ℝ) ^ (2 * s)) ^ 2) * (2 : ℝ) ^ (2 * s)) := by ring
      _ = (2 : ℝ) ^ (-j) * ((1 / 2 : ℝ) ^ s) ^ 2 := by rw [hpow4]
  have hnorm_eq : ‖(1 / (2 : ℝ) ^ (2 * s)) • dyadicInd (j - ↑(2 * s)) m'‖ =
      Real.sqrt ((2 : ℝ) ^ (-j)) * (1 / 2 : ℝ) ^ s := by
    have h1 := congrArg Real.sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)] at h1
    exact h1
  rw [hnorm_eq]
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-j)))] at hs
  linarith

private lemma dyadicSet_refine (j k : ℤ) (d : ℕ) :
    dyadicSet j k = ⋃ r ∈ Finset.range (2 ^ d),
      dyadicSet (j + (d : ℤ)) (k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ)) := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  have hposJ : (0 : ℝ) < (2 : ℝ) ^ (j + (d : ℤ)) := by positivity
  have hposJd : (0 : ℝ) < (2 : ℝ) ^ (-(j + (d : ℤ))) := by positivity
  have hp1 : (2 : ℝ) ^ (-j) * (2 : ℝ) ^ (j + (d : ℤ)) = (2 : ℝ) ^ (d : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  have hp2 : (2 : ℝ) ^ (d : ℤ) * (2 : ℝ) ^ (-(j + (d : ℤ))) = (2 : ℝ) ^ (-j) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  have hd_cast : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ (d : ℤ) := by
    push_cast
    rw [zpow_natCast]
  constructor
  · intro hx
    have hx1 : (k : ℝ) * (2 : ℝ) ^ (d : ℤ) ≤ x * (2 : ℝ) ^ (j + (d : ℤ)) := by
      calc (k : ℝ) * (2 : ℝ) ^ (d : ℤ)
          = (k : ℝ) * ((2 : ℝ) ^ (-j) * (2 : ℝ) ^ (j + (d : ℤ))) := by rw [hp1]
        _ = ((k : ℝ) * (2 : ℝ) ^ (-j)) * (2 : ℝ) ^ (j + (d : ℤ)) := by ring
        _ ≤ x * (2 : ℝ) ^ (j + (d : ℤ)) := mul_le_mul_of_nonneg_right hx.1 hposJ.le
    have hx2 : x * (2 : ℝ) ^ (j + (d : ℤ)) < ((k : ℝ) + 1) * (2 : ℝ) ^ (d : ℤ) := by
      calc x * (2 : ℝ) ^ (j + (d : ℤ))
          < ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) * (2 : ℝ) ^ (j + (d : ℤ)) :=
            mul_lt_mul_of_pos_right hx.2 hposJ
        _ = ((k : ℝ) + 1) * ((2 : ℝ) ^ (-j) * (2 : ℝ) ^ (j + (d : ℤ))) := by ring
        _ = ((k : ℝ) + 1) * (2 : ℝ) ^ (d : ℤ) := by rw [hp1]
    set m : ℤ := ⌊x * (2 : ℝ) ^ (j + (d : ℤ))⌋
    have hm_low : k * ((2 ^ d : ℕ) : ℤ) < m + 1 := by
      have hreal : ((k * ((2 ^ d : ℕ) : ℤ) : ℤ) : ℝ) < (m : ℝ) + 1 := by
        calc ((k * ((2 ^ d : ℕ) : ℤ) : ℤ) : ℝ)
            = (k : ℝ) * (2 : ℝ) ^ (d : ℤ) := by push_cast; rw [zpow_natCast]
          _ ≤ x * (2 : ℝ) ^ (j + (d : ℤ)) := hx1
          _ < (m : ℝ) + 1 := Int.lt_floor_add_one _
      exact_mod_cast hreal
    have hm_hi : m < (k + 1) * ((2 ^ d : ℕ) : ℤ) := by
      have hreal : (m : ℝ) < (((k + 1) * ((2 ^ d : ℕ) : ℤ) : ℤ) : ℝ) := by
        calc (m : ℝ) ≤ x * (2 : ℝ) ^ (j + (d : ℤ)) := Int.floor_le _
          _ < ((k : ℝ) + 1) * (2 : ℝ) ^ (d : ℤ) := hx2
          _ = (((k + 1) * ((2 ^ d : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; rw [zpow_natCast]
      exact_mod_cast hreal
    have hdiff : (k + 1) * ((2 ^ d : ℕ) : ℤ) - k * ((2 ^ d : ℕ) : ℤ) = ((2 ^ d : ℕ) : ℤ) := by ring
    refine ⟨(m - k * ((2 ^ d : ℕ) : ℤ)).toNat, by omega, ?_⟩
    have hm_eq : k * ((2 ^ d : ℕ) : ℤ) + ((m - k * ((2 ^ d : ℕ) : ℤ)).toNat : ℤ) = m := by omega
    rw [hm_eq]
    refine ⟨?_, ?_⟩
    · calc (m : ℝ) * (2 : ℝ) ^ (-(j + (d : ℤ)))
          ≤ x * (2 : ℝ) ^ (j + (d : ℤ)) * (2 : ℝ) ^ (-(j + (d : ℤ))) :=
            mul_le_mul_of_nonneg_right (Int.floor_le _) hposJd.le
        _ = x := by
            rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            simp
    · calc x = x * (2 : ℝ) ^ (j + (d : ℤ)) * (2 : ℝ) ^ (-(j + (d : ℤ))) := by
              rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              simp
        _ < ((m : ℝ) + 1) * (2 : ℝ) ^ (-(j + (d : ℤ))) :=
            mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hposJd
  · rintro ⟨r, hr, hxr⟩
    refine ⟨?_, ?_⟩
    · have hk_le : (k : ℝ) * (2 : ℝ) ^ (d : ℤ) ≤
          ((k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ) : ℤ) : ℝ) := by
        calc (k : ℝ) * (2 : ℝ) ^ (d : ℤ)
            = ((k * ((2 ^ d : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; rw [zpow_natCast]
          _ ≤ ((k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ) : ℤ) : ℝ) := by exact_mod_cast (by omega :
              k * ((2 ^ d : ℕ) : ℤ) ≤ k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ))
      calc (k : ℝ) * (2 : ℝ) ^ (-j)
          = (k : ℝ) * ((2 : ℝ) ^ (d : ℤ) * (2 : ℝ) ^ (-(j + (d : ℤ)))) := by rw [hp2]
        _ = ((k : ℝ) * (2 : ℝ) ^ (d : ℤ)) * (2 : ℝ) ^ (-(j + (d : ℤ))) := by ring
        _ ≤ ((k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(j + (d : ℤ))) :=
            mul_le_mul_of_nonneg_right hk_le hposJd.le
        _ ≤ x := hxr.1
    · have hk_lt : (((k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ) : ℤ) : ℝ) + 1) ≤
          ((k : ℝ) + 1) * (2 : ℝ) ^ (d : ℤ) := by
        calc (((k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ) : ℤ) : ℝ) + 1)
            = (((k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ) + 1 : ℤ) : ℝ)) := by push_cast; ring
          _ ≤ (((k + 1) * ((2 ^ d : ℕ) : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast (by
                have hrz : (r : ℤ) + 1 ≤ ((2 ^ d : ℕ) : ℤ) := by exact_mod_cast hr
                nlinarith : k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ) + 1 ≤ (k + 1) * ((2 ^ d : ℕ) : ℤ))
          _ = ((k : ℝ) + 1) * (2 : ℝ) ^ (d : ℤ) := by push_cast; rw [zpow_natCast]
      calc x < (((k * ((2 ^ d : ℕ) : ℤ) + (r : ℤ) : ℤ) : ℝ) + 1) * (2 : ℝ) ^ (-(j + (d : ℤ))) :=
            hxr.2
        _ ≤ (((k : ℝ) + 1) * (2 : ℝ) ^ (d : ℤ)) * (2 : ℝ) ^ (-(j + (d : ℤ))) :=
            mul_le_mul_of_nonneg_right hk_lt hposJd.le
        _ = ((k : ℝ) + 1) * ((2 : ℝ) ^ (d : ℤ) * (2 : ℝ) ^ (-(j + (d : ℤ)))) := by ring
        _ = ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) := by rw [hp2]

private lemma indicatorConstLp_biUnion_dyadic (J : ℤ) (S : Finset ℤ)
    (hs : MeasurableSet (⋃ k ∈ S, dyadicSet J k))
    (hμs : volume (⋃ k ∈ S, dyadicSet J k) < ⊤) :
    indicatorConstLp 2 hs hμs.ne (1 : ℝ) = ∑ k ∈ S, dyadicInd J k := by
  revert hs hμs
  induction S using Finset.induction_on with
  | empty =>
    intro hs hμs
    rw [Finset.sum_empty]
    apply Lp.ext
    have hx1 : (indicatorConstLp 2 hs hμs.ne (1 : ℝ) : ℝ → ℝ) =ᵐ[volume]
        (⋃ k ∈ (∅ : Finset ℤ), dyadicSet J k).indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [hx1, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx1' hx0
    rw [hx1', hx0]
    simp
  | insert a S ha ih =>
    intro hs hμs
    have hsS : MeasurableSet (⋃ k ∈ S, dyadicSet J k) :=
      Finset.measurableSet_biUnion S fun k _ => measurableSet_dyadicSet J k
    have hμS : volume (⋃ k ∈ S, dyadicSet J k) < ⊤ :=
      lt_of_le_of_lt (measure_biUnion_finset_le S fun k => dyadicSet J k)
        (ENNReal.sum_lt_top.mpr fun k _ => by
          rw [volume_dyadicSet]
          exact ENNReal.ofReal_lt_top)
    have hadd : indicatorConstLp 2 hs hμs.ne (1 : ℝ) =
        dyadicInd J a + indicatorConstLp 2 hsS hμS.ne (1 : ℝ) := by
      apply Lp.ext
      have hxAll0 : (indicatorConstLp 2 hs hμs.ne (1 : ℝ) : ℝ → ℝ) =ᵐ[volume]
          (⋃ k ∈ insert a S, dyadicSet J k).indicator (fun _ => (1 : ℝ)) :=
        indicatorConstLp_coeFn
      have hxS0 : (indicatorConstLp 2 hsS hμS.ne (1 : ℝ) : ℝ → ℝ) =ᵐ[volume]
          (⋃ k ∈ S, dyadicSet J k).indicator (fun _ => (1 : ℝ)) :=
        indicatorConstLp_coeFn
      filter_upwards [hxAll0, dyadicInd_coeFn J a, hxS0,
        Lp.coeFn_add (dyadicInd J a) (indicatorConstLp 2 hsS hμS.ne (1 : ℝ))]
        with x hxAll hxA hxS hxAdd
      have hxAdd' : (dyadicInd J a + indicatorConstLp 2 hsS hμS.ne (1 : ℝ)) x =
          (dyadicInd J a) x + (indicatorConstLp 2 hsS hμS.ne (1 : ℝ)) x := hxAdd
      rw [hxAll, hxAdd', hxA, hxS]
      by_cases hxa : x ∈ dyadicSet J a
      · have hx_in : x ∈ ⋃ k ∈ insert a S, dyadicSet J k :=
          Set.mem_biUnion (Finset.mem_insert_self a S) hxa
        have hx_notS : x ∉ ⋃ k ∈ S, dyadicSet J k := by
          intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨k, hkS, hxk⟩
          have hne : a ≠ k := fun h => ha (h ▸ hkS)
          exact Set.disjoint_left.mp (dyadicSet_same_scale_disjoint hne) hxa hxk
        simp [hxa, hx_notS]
      · by_cases hx_s : x ∈ ⋃ k ∈ S, dyadicSet J k
        · have hx_in : x ∈ ⋃ k ∈ insert a S, dyadicSet J k := by
            rcases Set.mem_iUnion₂.mp hx_s with ⟨k, hkS, hxk⟩
            exact Set.mem_biUnion (Finset.mem_insert_of_mem hkS) hxk
          simp [hxa, hx_s]
        · have hx_not : x ∉ ⋃ k ∈ insert a S, dyadicSet J k := by
            intro hmem
            rcases Set.mem_iUnion₂.mp hmem with ⟨k, hk_ins, hxk⟩
            rcases Finset.mem_insert.mp hk_ins with rfl | hkS
            · exact hxa hxk
            · exact hx_s (Set.mem_biUnion hkS hxk)
          simp [hxa, hx_s]
    rw [hadd, ih hsS hμS, Finset.sum_insert ha]

private lemma open_eq_iUnion_dyadic (U : Set ℝ) (hU : IsOpen U) :
    U = ⋃ p ∈ {p : ℕ × ℤ | dyadicSet (p.1 : ℤ) p.2 ⊆ U}, dyadicSet (p.1 : ℤ) p.2 := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr zero_lt_two) (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow_half : (2 : ℝ) ^ (-(n : ℤ)) < r / 2 := by
      have heq : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
        rw [one_div, zpow_neg, zpow_natCast, inv_pow]
      rwa [heq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := by positivity
    have hpos_neg : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    set k : ℤ := ⌊x * (2 : ℝ) ^ (n : ℤ)⌋
    have hx_in : x ∈ dyadicSet (n : ℤ) k := by
      refine ⟨?_, ?_⟩
      · calc (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
            ≤ x * (2 : ℝ) ^ (n : ℤ) * (2 : ℝ) ^ (-(n : ℤ)) :=
              mul_le_mul_of_nonneg_right (Int.floor_le _) hpos_neg.le
          _ = x := by
              rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              simp
      · calc x = x * (2 : ℝ) ^ (n : ℤ) * (2 : ℝ) ^ (-(n : ℤ)) := by
                rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                simp
          _ < ((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) :=
              mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hpos_neg
    refine ⟨(n, k), fun y hy => hball ?_, hx_in⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hx_in.1, hx_in.2, hy.1, hy.2, hpow_half]
  · rintro ⟨p, hp, hxp⟩
    exact hp hxp

private lemma indicatorConstLp_mem_closure {s : Set ℝ} (hs : MeasurableSet s) (hμs : volume s < ⊤) :
    indicatorConstLp 2 hs hμs.ne (1 : ℝ) ∈ haarSpan.topologicalClosure := by
  change indicatorConstLp 2 hs hμs.ne (1 : ℝ) ∈
    closure (haarSpan : Set (Lp ℝ 2 (volume : Measure ℝ)))
  rw [← closure_closure (s := (haarSpan : Set (Lp ℝ 2 (volume : Measure ℝ))))]
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ENNReal := ENNReal.ofReal (ε ^ 2 / 4)
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  obtain ⟨U, hsU, hU_open, hU_lt⟩ := Set.exists_isOpen_lt_add s hμs.ne hδ_ne
  have hU_fin : volume U < ⊤ := lt_of_lt_of_le hU_lt (le_of_lt (ENNReal.add_lt_top.mpr ⟨hμs, ENNReal.ofReal_lt_top⟩))
  have hUs_le : volume (U \ s) ≤ δ := by
    rw [measure_sdiff hsU hs.nullMeasurableSet hμs.ne]
    exact tsub_le_iff_left.mpr (add_comm (volume s) δ ▸ hU_lt.le)
  set S_U : Set (ℕ × ℤ) := {p : ℕ × ℤ | dyadicSet (p.1 : ℤ) p.2 ⊆ U}
  have hU_eq : U = ⋃ p ∈ S_U, dyadicSet (p.1 : ℤ) p.2 := open_eq_iUnion_dyadic U hU_open
  let e : ℕ ≃ ℕ × ℤ := (Denumerable.eqv (ℕ × ℤ)).symm
  classical
  let A : ℕ → Set ℝ := fun N =>
    ⋃ i ∈ Finset.range N, if e i ∈ S_U then dyadicSet ((e i).1 : ℤ) (e i).2 else ∅
  have hA_mono : Monotone A := by
    intro m n hmn x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact Set.mem_biUnion (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn)) hxi
  have hA_iUnion : (⋃ N : ℕ, A N) = U := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨N, hxN⟩
      rcases Set.mem_iUnion₂.mp hxN with ⟨i, _, hxi⟩
      by_cases hmem : e i ∈ S_U
      · simp only [hmem, ↓reduceIte] at hxi
        exact hmem hxi
      · simp only [hmem, ↓reduceIte, Set.mem_empty_iff_false] at hxi
    · intro hx
      have hx' : x ∈ ⋃ p ∈ S_U, dyadicSet (p.1 : ℤ) p.2 := hU_eq ▸ hx
      rcases Set.mem_iUnion₂.mp hx' with ⟨p, hp, hxp⟩
      refine Set.mem_iUnion.mpr ⟨e.symm p + 1, ?_⟩
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self _)) ?_
      simp only [Equiv.apply_symm_apply, hp, ↓reduceIte]
      exact hxp
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := (volume : Measure ℝ)) hA_mono
  rw [hA_iUnion] at htend
  obtain ⟨N, hNA⟩ : ∃ N : ℕ, volume U ≤ volume (A N) + δ := by
    by_cases hU0 : volume U = 0
    · exact ⟨0, by rw [hU0]; simp⟩
    · have ha : volume U - δ < volume U := ENNReal.sub_lt_self hU_fin.ne hU0 hδ_ne
      obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds ha)).exists
      exact ⟨N, tsub_le_iff_right.mp hN.le⟩
  set T : Finset (ℕ × ℤ) := ((Finset.range N).image e).filter (fun p => p ∈ S_U)
  have hAN_eq : A N = ⋃ p ∈ T, dyadicSet (p.1 : ℤ) p.2 := by
    ext x
    simp only [A, Set.mem_iUnion, Finset.mem_range, exists_prop, T, Finset.mem_filter,
      Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hxi⟩
      by_cases hmem : e i ∈ S_U
      · simp only [hmem, ↓reduceIte] at hxi
        exact ⟨e i, ⟨⟨i, hi, rfl⟩, hmem⟩, hxi⟩
      · simp only [hmem, ↓reduceIte, Set.mem_empty_iff_false] at hxi
    · rintro ⟨p, ⟨⟨i, hi, rfl⟩, hmem⟩, hxp⟩
      refine ⟨i, hi, ?_⟩
      simp [hmem, hxp]
  set J : ℕ := T.sup Prod.fst
  set K : Finset ℤ := T.biUnion fun p =>
    Finset.image (fun (r : ℕ) => p.2 * ((2 ^ (J - p.1) : ℕ) : ℤ) + (r : ℤ))
      (Finset.range (2 ^ (J - p.1)))
  have hAN_K : A N = ⋃ k ∈ K, dyadicSet (J : ℤ) k := by
    rw [hAN_eq]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, hpT, hxp⟩
      have hpJ : p.1 ≤ J := Finset.le_sup (f := Prod.fst) hpT
      have hJeq : (p.1 : ℤ) + ((J - p.1 : ℕ) : ℤ) = (J : ℤ) := by omega
      rw [dyadicSet_refine (p.1 : ℤ) p.2 (J - p.1), hJeq] at hxp
      rcases Set.mem_iUnion₂.mp hxp with ⟨r, hr, hxr⟩
      refine ⟨p.2 * ((2 ^ (J - p.1) : ℕ) : ℤ) + (r : ℤ), ?_, hxr⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpT, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩
    · rintro ⟨k, hkK, hxk⟩
      rcases Finset.mem_biUnion.mp hkK with ⟨p, hpT, hk_im⟩
      rcases Finset.mem_image.mp hk_im with ⟨r, hr, rfl⟩
      have hpJ : p.1 ≤ J := Finset.le_sup (f := Prod.fst) hpT
      have hJeq : (p.1 : ℤ) + ((J - p.1 : ℕ) : ℤ) = (J : ℤ) := by omega
      refine ⟨p, hpT, ?_⟩
      rw [dyadicSet_refine (p.1 : ℤ) p.2 (J - p.1), hJeq]
      exact Set.mem_iUnion₂.mpr ⟨r, hr, hxk⟩
  have hAN_sub : A N ⊆ U := by
    intro x hx
    rw [← hA_iUnion]
    exact Set.mem_iUnion.mpr ⟨N, hx⟩
  have hAN_meas : MeasurableSet (A N) := by
    rw [hAN_K]
    exact Finset.measurableSet_biUnion K fun k _ => measurableSet_dyadicSet (J : ℤ) k
  have hAN_fin : volume (A N) < ⊤ := lt_of_le_of_lt (measure_mono hAN_sub) hU_fin
  have hUAN_le : volume (U \ A N) ≤ δ := by
    rw [measure_sdiff hAN_sub hAN_meas.nullMeasurableSet hAN_fin.ne]
    exact tsub_le_iff_left.mpr (add_comm (volume (A N)) δ ▸ hNA)
  let v : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 hAN_meas hAN_fin.ne (1 : ℝ)
  have hv_mem : v ∈ haarSpan.topologicalClosure := by
    have hk_meas : MeasurableSet (⋃ k ∈ K, dyadicSet (J : ℤ) k) := hAN_K ▸ hAN_meas
    have hk_fin : volume (⋃ k ∈ K, dyadicSet (J : ℤ) k) < ⊤ := hAN_K ▸ hAN_fin
    have hv_eq : v = indicatorConstLp 2 hk_meas hk_fin.ne (1 : ℝ) := by
      apply Lp.ext
      have hx1 : (v : ℝ → ℝ) =ᵐ[volume] (A N).indicator (fun _ => (1 : ℝ)) :=
        indicatorConstLp_coeFn
      have hx2 : (indicatorConstLp 2 hk_meas hk_fin.ne (1 : ℝ) : ℝ → ℝ) =ᵐ[volume]
          (⋃ k ∈ K, dyadicSet (J : ℤ) k).indicator (fun _ => (1 : ℝ)) :=
        indicatorConstLp_coeFn
      filter_upwards [hx1, hx2] with x hx1' hx2'
      rw [hx1', hx2', hAN_K]
    rw [hv_eq, indicatorConstLp_biUnion_dyadic (J : ℤ) K hk_meas hk_fin]
    exact haarSpan.topologicalClosure.sum_mem fun k _ => dyadicInd_mem_closure (J : ℤ) k
  refine ⟨v, hv_mem, ?_⟩
  rw [dist_eq_norm]
  set D : Set ℝ := (s \ A N) ∪ (A N \ s)
  have hD_meas : MeasurableSet D := (hs.diff hAN_meas).union (hAN_meas.diff hs)
  have hsq : ‖indicatorConstLp 2 hs hμs.ne (1 : ℝ) - v‖ ^ 2 = (volume D).toReal := by
    rw [← real_inner_self_eq_norm_sq, L2_inner_real]
    have hae : (fun x => (indicatorConstLp 2 hs hμs.ne (1 : ℝ) - v) x *
          (indicatorConstLp 2 hs hμs.ne (1 : ℝ) - v) x) =ᵐ[volume]
        D.indicator (fun _ => (1 : ℝ)) := by
      have hs1 : (indicatorConstLp 2 hs hμs.ne (1 : ℝ) : ℝ → ℝ) =ᵐ[volume]
          s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
      have hv1 : (v : ℝ → ℝ) =ᵐ[volume]
          (A N).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
      have hsub := Lp.coeFn_sub (indicatorConstLp 2 hs hμs.ne (1 : ℝ)) v
      filter_upwards [hs1, hv1, hsub] with x hxs hxv hxsub
      have hxsub' : (indicatorConstLp 2 hs hμs.ne (1 : ℝ) - v) x =
          (indicatorConstLp 2 hs hμs.ne (1 : ℝ)) x - v x := hxsub
      rw [hxsub', hxs, hxv]
      by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ A N <;> simp [D, h1, h2]
    rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) hD_meas, Measure.real]
    simp
  have hD_le : volume D ≤ δ + δ := by
    have hD_sub : D ⊆ (U \ A N) ∪ (U \ s) := by
      intro x hx
      rcases hx with ⟨hxs, hxna⟩ | ⟨hxa, hxns⟩
      · exact Or.inl ⟨hsU hxs, hxna⟩
      · exact Or.inr ⟨hAN_sub hxa, hxns⟩
    exact le_trans (measure_mono hD_sub) (le_trans (measure_union_le _ _) (add_le_add hUAN_le hUs_le))
  have hsq_lt : ‖indicatorConstLp 2 hs hμs.ne (1 : ℝ) - v‖ ^ 2 < ε ^ 2 := by
    rw [hsq]
    have hsum_fin : δ + δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have htoReal_le : (volume D).toReal ≤ (δ + δ).toReal :=
      ENNReal.toReal_mono hsum_fin hD_le
    have hsum_real : (δ + δ).toReal = ε ^ 2 / 2 := by
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)]
      ring
    linarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (indicatorConstLp 2 hs hμs.ne (1 : ℝ) - v)]

private lemma haarClosure_eq_top :
    (⊤ : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))) ≤ haarSpan.topologicalClosure := by
  intro f _
  refine MeasureTheory.Lp.induction (p := 2) (E := ℝ) (μ := (volume : Measure ℝ))
    (by norm_num) (fun g => g ∈ haarSpan.topologicalClosure) ?_ ?_
    (isClosed_closure (s := (haarSpan : Set (Lp ℝ 2 (volume : Measure ℝ))))) f
  · intro c s hs hμs
    rw [MeasureTheory.Lp.simpleFunc.coe_indicatorConst]
    have hsmul : indicatorConstLp 2 hs hμs.ne c = c • indicatorConstLp 2 hs hμs.ne (1 : ℝ) := by
      apply Lp.ext
      have hx1 : (indicatorConstLp 2 hs hμs.ne c : ℝ → ℝ) =ᵐ[volume] s.indicator (fun _ => c) :=
        indicatorConstLp_coeFn
      have hx2 : (indicatorConstLp 2 hs hμs.ne (1 : ℝ) : ℝ → ℝ) =ᵐ[volume] s.indicator (fun _ => (1 : ℝ)) :=
        indicatorConstLp_coeFn
      filter_upwards [hx1, Lp.coeFn_smul c (indicatorConstLp 2 hs hμs.ne (1 : ℝ)), hx2]
        with x hx1' hxs hx2'
      have hxs' : (c • indicatorConstLp 2 hs hμs.ne (1 : ℝ)) x =
          c * (indicatorConstLp 2 hs hμs.ne (1 : ℝ)) x := hxs
      rw [hx1', hxs', hx2']
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hsmul]
    exact haarSpan.topologicalClosure.smul_mem c (indicatorConstLp_mem_closure hs hμs)
  · intro u v _ _ _ hu hv
    exact haarSpan.topologicalClosure.add_mem hu hv

end OMA.P_mo_289869

theorem OMA.solution : type_of% @OMA.S_mo_289869.main := by
  intro hmain
  let e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  let v : ℕ → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    fun n => OMA.P_mo_289869.haarWavelet (e n).1 (e n).2
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := OMA.P_mo_289869.haar_orthonormal_pair (e i).1 (e i).2 (e j).1 (e j).2
    have heq : ((e i).1, (e i).2) = ((e j).1, (e j).2) ↔ i = j := by
      rw [Prod.ext_iff, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    dsimp [v]
    simp only [h, heq]
  have hv_dense : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    have hrange : Set.range v = Set.range fun p : ℤ × ℤ => OMA.P_mo_289869.haarWavelet p.1 p.2 := by
      ext x
      simp only [Set.mem_range, v]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨e n, rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨e.symm p, by simp⟩
    have hspan : Submodule.span ℝ (Set.range v) = OMA.P_mo_289869.haarSpan := by
      rw [hrange]
      rfl
    rw [hspan]
    exact OMA.P_mo_289869.haarClosure_eq_top
  let b : HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
    HilbertBasis.mk hv_ortho hv_dense
  have hb_eq : ∀ n : ℕ, b n = v n := fun n => by
    have hb : (b : ℕ → _) = v := HilbertBasis.coe_mk hv_ortho hv_dense
    exact congrFun hb n
  have hmem : ∀ n : ℕ, MeasureTheory.MemLp (b n) (1 : ENNReal) MeasureTheory.volume := by
    intro n
    have hae : ((v n : _) : ℝ → ℝ) =ᵐ[MeasureTheory.volume] ((b n : _) : ℝ → ℝ) := by rw [hb_eq n]
    exact (OMA.P_mo_289869.memLp_one_haar (e n).1 (e n).2).ae_eq hae
  let f : MeasureTheory.Lp ℝ (1 : ENNReal) MeasureTheory.volume :=
    MeasureTheory.indicatorConstLp 1 (OMA.P_mo_289869.measurableSet_dyadicSet 0 0)
      (by rw [OMA.P_mo_289869.volume_dyadicSet]; exact ENNReal.ofReal_ne_top) (1 : ℝ)
  have hf_int : MeasureTheory.L1.integral f = 1 := by
    rw [MeasureTheory.L1.integral_eq_integral]
    have hae : (f : ℝ → ℝ) =ᵐ[MeasureTheory.volume]
        (OMA.P_mo_289869.dyadicSet 0 0).indicator (fun _ => (1 : ℝ)) :=
      MeasureTheory.indicatorConstLp_coeFn
    rw [MeasureTheory.integral_congr_ae hae,
      MeasureTheory.integral_indicator_const (1 : ℝ) (OMA.P_mo_289869.measurableSet_dyadicSet 0 0),
      MeasureTheory.Measure.real, OMA.P_mo_289869.volume_dyadicSet]
    simp
  obtain ⟨c, htend, _⟩ := hmain (1 : ENNReal) (by norm_num) b hmem f
  have hzero_term : ∀ n : ℕ, MeasureTheory.L1.integral ((hmem n).toLp (b n)) = 0 := by
    intro n
    rw [MeasureTheory.L1.integral_eq_integral]
    have hae : (((hmem n).toLp (b n) : MeasureTheory.Lp ℝ 1 MeasureTheory.volume) : ℝ → ℝ)
        =ᵐ[MeasureTheory.volume] (v n : ℝ → ℝ) := by
      refine (MeasureTheory.MemLp.coeFn_toLp (hmem n)).trans ?_
      rw [hb_eq n]
    rw [MeasureTheory.integral_congr_ae hae]
    exact OMA.P_mo_289869.integral_haar (e n).1 (e n).2
  have hzero_sum : ∀ N : ℕ,
      MeasureTheory.L1.integral (∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n)) = 0 := by
    intro N
    induction N with
    | zero =>
      simp [MeasureTheory.L1.integral_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, MeasureTheory.L1.integral_add,
        MeasureTheory.L1.integral_smul, ih, hzero_term N, smul_zero, add_zero]
  have htend_int : Filter.Tendsto
      (fun N => MeasureTheory.L1.integral (∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n)))
      Filter.atTop (nhds (MeasureTheory.L1.integral f)) :=
    (MeasureTheory.L1.continuous_integral (α := ℝ) (E := ℝ) (μ := MeasureTheory.volume)).continuousAt.tendsto.comp htend
  simp_rw [hzero_sum, hf_int] at htend_int
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
      htend_int
  norm_num at h01
