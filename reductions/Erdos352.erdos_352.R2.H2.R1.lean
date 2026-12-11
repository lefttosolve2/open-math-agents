import OMAReductions.R_Erdos352_erdos_352_R2

-- Reduction Erdos352.erdos_352.R2.H2.R1 of step Erdos352.erdos_352.R2.H2
-- Credit: @para1lel

open MeasureTheory Set
open scoped ENNReal

namespace OMA.R_Erdos352_erdos_352_R2_H2_R1

private def det₂ (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private theorem det_cyclic (p q r : ℝ × ℝ) : det₂ p q r = det₂ q r p := by
  unfold det₂
  ring

private theorem convex_det_lt (k c : ℝ) (q r : ℝ × ℝ) :
    Convex ℝ {p : ℝ × ℝ | k * det₂ p q r < c} := by
  intro p hp p' hp' a b ha hb hab
  have hdet : det₂ (a • p + b • p') q r = a * det₂ p q r + b * det₂ p' q r := by
    simp only [det₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show a = 1 - b by linarith]
    ring
  change k * det₂ p q r < c at hp
  change k * det₂ p' q r < c at hp'
  change k * det₂ (a • p + b • p') q r < c
  rw [hdet]
  rcases ha.eq_or_lt with hzero | hpos
  · have hb' : b = 1 := by linarith
    simpa [← hzero, hb'] using hp'
  · have hleft := mul_lt_mul_of_pos_left hp hpos
    have hright := mul_le_mul_of_nonneg_left hp'.le hb
    calc
      k * (a * det₂ p q r + b * det₂ p' q r) =
          a * (k * det₂ p q r) + b * (k * det₂ p' q r) := by ring
      _ < a * c + b * c := add_lt_add_of_lt_of_le hleft hright
      _ = c := by rw [← add_mul, hab, one_mul]

private theorem det_lt_on_hulls {A B C : Set (ℝ × ℝ)} {k c : ℝ}
    (h : ∀ p ∈ A, ∀ q ∈ B, ∀ r ∈ C, k * det₂ p q r < c) :
    ∀ p ∈ convexHull ℝ A, ∀ q ∈ convexHull ℝ B, ∀ r ∈ convexHull ℝ C,
      k * det₂ p q r < c := by
  have hA p (hp : p ∈ convexHull ℝ A) q (hq : q ∈ B) r (hr : r ∈ C) :
      k * det₂ p q r < c :=
    convexHull_min (fun x hx => h x hx q hq r hr) (convex_det_lt k c q r) hp
  have hB p (hp : p ∈ convexHull ℝ A) q (hq : q ∈ convexHull ℝ B) r (hr : r ∈ C) :
      k * det₂ p q r < c := by
    rw [det_cyclic p q r]
    exact convexHull_min (fun x hx => by
      change k * det₂ x r p < c
      rw [← det_cyclic p x r]
      exact hA p hp x hx r hr) (convex_det_lt k c r p) hq
  intro p hp q hq r hr
  rw [det_cyclic p q r, det_cyclic q r p]
  exact convexHull_min (fun x hx => by
    change k * det₂ x p q < c
    rw [det_cyclic x p q]
    exact hB p hp q hq x hx) (convex_det_lt k c p q) hr

/-- An avoiding set and any compact preconnected subset have bounded product of areas. -/
def H1 : Prop :=
  let det := fun (p q r : ℝ × ℝ) => (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
  ∀ A K : Set (ℝ × ℝ),
    (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, det p q r ≠ 2) →
    K ⊆ A → IsCompact K → IsPreconnected K → volume A * volume K ≤ 64

/-- The remaining area bound for avoiding packings with many small components. -/
def H2 : Prop :=
  let det := fun (p q r : ℝ × ℝ) => (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
  let U := fun (T : Finset (Finset (ℝ × ℝ))) =>
    {p : ℝ × ℝ | ∃ s ∈ T, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}
  ∃ b : ℕ, 0 < b ∧ ∀ T : Finset (Finset (ℝ × ℝ)),
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) →
    (∀ p ∈ U T, ∀ q ∈ U T, ∀ r ∈ U T, det p q r ≠ 2) →
    (b : ℝ≥0∞) ^ 2 < 64 * (T.card : ℝ≥0∞) →
    (∀ K : Set (ℝ × ℝ), K ⊆ U T → IsCompact K → IsPreconnected K →
      volume K ≤ 64 / (b : ℝ≥0∞)) →
    volume (U T) ≤ (b : ℝ≥0∞)

theorem main : H1 → H2 → OMA.R_Erdos352_erdos_352_R2.H2 := by
  classical
  intro hproduct hfragmented
  obtain ⟨b, _, hbound⟩ := hfragmented
  refine ⟨b, ?_⟩
  intro T hdisjoint hvertices
  let P (s : Finset (ℝ × ℝ)) := convexHull ℝ (s : Set (ℝ × ℝ))
  let U : Set (ℝ × ℝ) := {p | ∃ s ∈ T, p ∈ P s}
  change volume U ≤ (b : ℝ≥0∞)
  have havoid : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, det₂ p q r ≠ 2 := by
    rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩ r ⟨u, hu, hr⟩
    rcases hvertices s hs t ht u hu with hlt | hgt
    · have h := det_lt_on_hulls (k := 1) (c := 2)
        (by simpa only [Finset.mem_coe, det₂, one_mul] using hlt) p hp q hq r hr
      exact ne_of_lt (by simpa using h)
    · have h := det_lt_on_hulls (k := -1) (c := -2)
        (by simpa only [Finset.mem_coe, det₂, neg_one_mul, neg_lt_neg_iff] using hgt) p hp q hq r hr
      exact ne_of_gt (by simpa [neg_lt_neg_iff] using h)
  have hcover : U = ⋃ s : T, P s.val := by
    ext p
    simp only [U, mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor <;> rintro ⟨s, hs, hp⟩ <;> exact ⟨s, hs, hp⟩
  have hcompact (s : T) : IsCompact (P s.val) := s.val.finite_toSet.isCompact_convexHull ℝ
  have hprod (s : T) : volume U * volume (P s.val) ≤ 64 :=
    hproduct U (P s.val) havoid
      (by rw [hcover]; exact subset_iUnion (fun t : T => P t.val) s) (hcompact s)
      (convex_convexHull ℝ _).isPreconnected
  have hsum : volume U ≤ ∑ s : T, volume (P s.val) := by
    rw [hcover]
    simpa only [tsum_fintype] using measure_iUnion_le (μ := volume) (fun s : T => P s.val)
  have hsq : volume U ^ 2 ≤ 64 * (T.card : ℝ≥0∞) := by
    calc
      volume U ^ 2 ≤ volume U * (∑ s : T, volume (P s.val)) := by
        rw [pow_two]
        exact mul_le_mul' le_rfl hsum
      _ = ∑ s : T, volume U * volume (P s.val) := Finset.mul_sum _ _ _
      _ ≤ ∑ _s : T, (64 : ℝ≥0∞) := Finset.sum_le_sum fun s _ => hprod s
      _ = 64 * (T.card : ℝ≥0∞) := by simp [nsmul_eq_mul, mul_comm]
  by_contra! hbig
  have hcount : (b : ℝ≥0∞) ^ 2 < 64 * (T.card : ℝ≥0∞) := by
    refine lt_of_not_ge fun hle => ?_
    have hfinite : volume U ≠ ⊤ := by
      have hcompactU : IsCompact U := hcover ▸ isCompact_iUnion hcompact
      exact (hcompactU.measure_lt_top (μ := volume)).ne
    have hle' := ENNReal.toReal_mono (by simp : (b : ℝ≥0∞) ^ 2 ≠ ⊤) (hsq.trans hle)
    have hlt' := (ENNReal.toReal_lt_toReal (by simp : (b : ℝ≥0∞) ≠ ⊤) hfinite).mpr hbig
    rw [ENNReal.toReal_pow, ENNReal.toReal_pow] at hle'
    exact (not_lt_of_ge ((sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hle')) hlt'
  have hthin (K : Set (ℝ × ℝ)) (hsub : K ⊆ U) (hc : IsCompact K) (hconn : IsPreconnected K) :
      volume K ≤ 64 / (b : ℝ≥0∞) := by
    apply (ENNReal.le_div_iff_mul_le (Or.inr (by norm_num)) (Or.inl (by simp))).mpr
    rw [mul_comm]
    exact (mul_le_mul' hbig.le le_rfl).trans (hproduct U K havoid hsub hc hconn)
  exact hbig.not_ge (hbound T hdisjoint havoid hcount hthin)

end OMA.R_Erdos352_erdos_352_R2_H2_R1
