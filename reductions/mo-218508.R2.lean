import OMAStatements.S_mo_218508

/-!
Reduce the unit-area triangle problem to a signed determinant test at integer
corners of finitely many lattice squares and a compact grid-covering lemma.
Compactness preserves avoidance under perturbations, and interpolation realizes
a target bracket inside three squares. The finite-square approach also appears
in the reduction at https://github.com/lefttosolve2/open-math-agents/pull/158787
by @SantaDemolisher. Here the test uses integer corners.
-/

namespace OMA.R_mo_218508_R2

open Set MeasureTheory Metric
open OMA.S_mo_218508 (cross)

private theorem continuous_cross : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
    cross w.1 w.2.1 w.2.2) := by
  unfold cross
  fun_prop

private theorem thickening_avoids {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hFree : ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K, |cross p q r| / 2 ≠ 1) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ K ⊆ U ∧
      ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, |cross p q r| / 2 ≠ 1 := by
  let V : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := {w | |cross w.1 w.2.1 w.2.2| / 2 ≠ 1}
  have hV : IsOpen V :=
    isOpen_ne_fun (continuous_cross.abs.div_const 2) continuous_const
  have hsub : K ×ˢ (K ×ˢ K) ⊆ V := by
    intro w hw
    exact hFree w.1 hw.1 w.2.1 hw.2.1 w.2.2 hw.2.2
  obtain ⟨ε, hε, hεsub⟩ := (hK.prod (hK.prod hK)).exists_thickening_subset_open hV hsub
  refine ⟨thickening ε K, isOpen_thickening, self_subset_thickening hε K, ?_⟩
  intro p hp q hq r hr
  obtain ⟨p', hp', hpd⟩ := mem_thickening_iff.mp hp
  obtain ⟨q', hq', hqd⟩ := mem_thickening_iff.mp hq
  obtain ⟨r', hr', hrd⟩ := mem_thickening_iff.mp hr
  refine hεsub (a := (p, q, r)) (mem_thickening_iff.mpr ?_)
  refine ⟨(p', q', r'), ⟨hp', hq', hr'⟩, ?_⟩
  change max (dist p p') (max (dist q q') (dist r r')) < ε
  exact max_lt hpd (max_lt hqd hrd)

private theorem interpolate_cross {P Q R : Set (ℝ × ℝ)} (hP : Convex ℝ P)
    (hQ : Convex ℝ Q) (hR : Convex ℝ R) {a b : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
    (ha : a ∈ P ×ˢ (Q ×ˢ R)) (hb : b ∈ P ×ˢ (Q ×ˢ R))
    (hlo : cross a.1 a.2.1 a.2.2 ≤ 2) (hhi : 2 ≤ cross b.1 b.2.1 b.2.2) :
    ∃ p ∈ P, ∃ q ∈ Q, ∃ r ∈ R, cross p q r = 2 := by
  let L : ℝ →ᵃ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := AffineMap.lineMap a b
  let f : ℝ → ℝ := fun t => cross (L t).1 (L t).2.1 (L t).2.2
  have hf : Continuous f := continuous_cross.comp AffineMap.lineMap_continuous
  have h2 : (2 : ℝ) ∈ Icc (f 0) (f 1) := ⟨by simpa [f, L] using hlo, by simpa [f, L] using hhi⟩
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one hf.continuousOn h2
  have hmem := (hP.prod (hQ.prod hR)).lineMap_mem ha hb ht
  exact ⟨(L t).1, hmem.1, (L t).2.1, hmem.2.1, (L t).2.2, hmem.2.2, heq⟩

/-- A large collection of grid cells has two triples of corners bracketing the signed target.
Each pair of corresponding corners belongs to the same cell; cells may repeat. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ F : Finset (ℤ × ℤ), C * n ^ 2 < F.card →
    let det := fun p q r : ℤ × ℤ =>
      (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)
    ∃ i ∈ F, ∃ j ∈ F, ∃ k ∈ F, ∃ a b : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
      a ∈ Icc i (i + 1) ×ˢ (Icc j (j + 1) ×ˢ Icc k (k + 1)) ∧
      b ∈ Icc i (i + 1) ×ˢ (Icc j (j + 1) ×ˢ Icc k (k + 1)) ∧
      det a.1 a.2.1 a.2.2 ≤ 2 * (n : ℤ) ^ 2 ∧ 2 * (n : ℤ) ^ 2 ≤ det b.1 b.2.1 b.2.2

/-- A compact set inside an open set has a finite cover by closed cells of a single lattice grid. -/
def H2 : Prop :=
  ∀ K U : Set (ℝ × ℝ), IsCompact K → IsOpen U → K ⊆ U →
    ∃ (n : ℕ) (F : Finset (ℤ × ℤ)), 0 < n ∧
      let cell := fun i : ℤ × ℤ =>
        Icc ((i.1 : ℝ) / (n : ℝ)) (((i.1 : ℝ) + 1) / (n : ℝ)) ×ˢ
          Icc ((i.2 : ℝ) / (n : ℝ)) (((i.2 : ℝ) + 1) / (n : ℝ))
      let G := ⋃ i ∈ F, cell i
      K ⊆ G ∧ G ⊆ U

theorem main : H1 → H2 → type_of% @OMA.S_mo_218508.main := by
  rintro ⟨C, hC, bracket⟩ cover
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  intro A hA hv
  by_contra! hFree
  obtain ⟨K, hKA, hK, hvK⟩ := hA.exists_lt_isCompact hv
  obtain ⟨U, hU, hKU, huFree⟩ := thickening_avoids hK
    (fun p hp q hq r hr => hFree p (hKA hp) q (hKA hq) r (hKA hr))
  obtain ⟨n, F, hn, hKG, hGU⟩ := cover K U hK hU hKU
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let cell := fun i : ℤ × ℤ =>
    Icc ((i.1 : ℝ) / (n : ℝ)) (((i.1 : ℝ) + 1) / (n : ℝ)) ×ˢ
      Icc ((i.2 : ℝ) / (n : ℝ)) (((i.2 : ℝ) + 1) / (n : ℝ))
  let G := ⋃ i ∈ F, cell i
  have hcellVol (i : ℤ × ℤ) : volume (cell i) = ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    dsimp only [cell]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← sub_div, ← sub_div]
    simp only [add_sub_cancel_left]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (n : ℝ))]
    congr 1
    ring
  have hvol : volume G ≤ ENNReal.ofReal ((F.card : ℝ) * (1 / (n : ℝ) ^ 2)) := by
    dsimp only [G]
    refine (measure_biUnion_finset_le F _).trans_eq ?_
    simp only [hcellVol, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg F.card),
      ENNReal.ofReal_natCast]
  have hmass := (hvK.trans_le (measure_mono hKG)).trans_le hvol
  have hmass' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg C)).mp hmass
  have hcardR : (C : ℝ) * (n : ℝ) ^ 2 < (F.card : ℝ) := by
    apply (lt_div_iff₀ (pow_pos hn' 2)).mp
    simpa only [mul_one_div] using hmass'
  have hcard : C * n ^ 2 < F.card := by exact_mod_cast hcardR
  obtain ⟨i, hi, j, hj, k, hk, a, b, ha, hb, hlo, hhi⟩ := bracket n hn F hcard
  let scale : (ℤ × ℤ) → (ℝ × ℝ) := fun p => ((p.1 : ℝ) / (n : ℝ), (p.2 : ℝ) / (n : ℝ))
  have hscale {p i : ℤ × ℤ} (hp : p ∈ Icc i (i + 1)) : scale p ∈ cell i := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
    exact ⟨⟨div_le_div_of_nonneg_right (by exact_mod_cast h₁) hn'.le,
      div_le_div_of_nonneg_right (by exact_mod_cast h₃) hn'.le⟩,
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast h₂) hn'.le,
      div_le_div_of_nonneg_right (by exact_mod_cast h₄) hn'.le⟩⟩
  have hdet (p q r : ℤ × ℤ) : cross (scale p) (scale q) (scale r) =
      (↑((q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)) : ℝ) / (n : ℝ) ^ 2 := by
    unfold cross
    dsimp only [scale]
    push_cast
    ring
  have hloR : cross (scale a.1) (scale a.2.1) (scale a.2.2) ≤ 2 := by
    rw [hdet]
    apply (div_le_iff₀ (pow_pos hn' 2)).mpr
    exact_mod_cast hlo
  have hhiR : 2 ≤ cross (scale b.1) (scale b.2.1) (scale b.2.2) := by
    rw [hdet]
    apply (le_div_iff₀ (pow_pos hn' 2)).mpr
    exact_mod_cast hhi
  have hc (i : ℤ × ℤ) : Convex ℝ (cell i) := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨p, hp, q, hq, r, hr, heq⟩ := interpolate_cross (hc i) (hc j) (hc k)
    (a := (scale a.1, scale a.2.1, scale a.2.2)) (b := (scale b.1, scale b.2.1, scale b.2.2))
    ⟨hscale ha.1, hscale ha.2.1, hscale ha.2.2⟩
    ⟨hscale hb.1, hscale hb.2.1, hscale hb.2.2⟩ hloR hhiR
  have memU {x : ℝ × ℝ} {m : ℤ × ℤ} (hm : m ∈ F) (hx : x ∈ cell m) : x ∈ U :=
    hGU (mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, hx⟩⟩)
  exact huFree p (memU hi hp) q (memU hj hq) r (memU hk hr) (by rw [heq]; norm_num)

end OMA.R_mo_218508_R2

