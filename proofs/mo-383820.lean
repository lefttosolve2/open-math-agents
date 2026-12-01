import OMAStatements.S_mo_383820

open Set
open scoped Topology

namespace OMA.Mo383820

abbrev V := Fin 3 → ℝ

def pt (x y z : ℝ) : V := ![x, y, z]

@[simp] lemma pt_x (x y z : ℝ) : pt x y z 0 = x := rfl
@[simp] lemma pt_y (x y z : ℝ) : pt x y z 1 = y := rfl
@[simp] lemma pt_z (x y z : ℝ) : pt x y z 2 = z := rfl

lemma pt_eta (p : V) : pt (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

noncomputable def hinge (x : ℝ) : ℝ := max 0 (x - 1)

noncomputable def penalty (x : ℝ) : ℝ := hinge x ^ 2 + hinge (-x) ^ 2

noncomputable def D (x : ℝ) : ℝ := 16 - x ^ 2

-- Maximizing G in t recovers the quotient in F.
noncomputable def G (t : ℝ) (p : V) : ℝ :=
  p 2 ^ 2 + penalty (p 0) + 2 * t * p 1 - D (p 0) * t ^ 2

noncomputable def F (p : V) : ℝ := p 2 ^ 2 + penalty (p 0) + p 1 ^ 2 / D (p 0)

def K : Set V := {p | p 0 ∈ Icc (-3 : ℝ) 3 ∧ ∀ t : ℝ, G t p ≤ 1}

def S : Set V := {p ∈ K | F p = 1}

-- Keep only the midpoint of each flat segment at y = 0 and z = ±1.
def A : Set V := {p ∈ S | p 1 ≠ 0 ∨ (p 2)^2 ≠ 1 ∨ p 0 = 0}

lemma hinge_nonneg (x : ℝ) : 0 ≤ hinge x := le_max_left _ _

lemma penalty_nonneg (x : ℝ) : 0 ≤ penalty x := by unfold penalty; positivity

lemma penalty_eq_zero {x : ℝ} (h : penalty x = 0) : x ∈ Icc (-1 : ℝ) 1 := by
  have hr : x - 1 ≤ hinge x := le_max_right _ _
  have hl : -x - 1 ≤ hinge (-x) := le_max_right _ _
  unfold penalty at h
  have h₁ : hinge x = 0 := by nlinarith [sq_nonneg (hinge (-x))]
  have h₂ : hinge (-x) = 0 := by nlinarith [sq_nonneg (hinge x)]
  exact ⟨by linarith, by linarith⟩

lemma D_ge {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) : 7 ≤ D x := by
  unfold D
  nlinarith [mul_nonneg (show 0 ≤ x + 3 by linarith [hx.1])
    (show 0 ≤ 3 - x by linarith [hx.2])]

lemma D_pos {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) : 0 < D x :=
  lt_of_lt_of_le (by norm_num) (D_ge hx)

lemma F_sub_G (p : V) (t : ℝ) (hd : 0 < D (p 0)) :
    F p - G t p = (p 1 - D (p 0) * t)^2 / D (p 0) := by
  unfold F G
  field_simp
  ring

lemma G_opt (p : V) (hd : 0 < D (p 0)) :
    G (p 1 / D (p 0)) p = F p := by
  have h := F_sub_G p (p 1 / D (p 0)) hd
  rw [mul_div_cancel₀ _ hd.ne', sub_self, zero_pow (by decide), zero_div] at h
  linarith

lemma mem_K (p : V) : p ∈ K ↔ p 0 ∈ Icc (-3 : ℝ) 3 ∧ F p ≤ 1 := by
  constructor
  · rintro ⟨hx, hg⟩
    exact ⟨hx, G_opt p (D_pos hx) ▸ hg (p 1 / D (p 0))⟩
  · rintro ⟨hx, hf⟩
    refine ⟨hx, fun t => ?_⟩
    have he := F_sub_G p t (D_pos hx)
    have hnonneg : 0 ≤ (p 1 - D (p 0) * t)^2 / D (p 0) :=
      div_nonneg (sq_nonneg _) (D_pos hx).le
    linarith

lemma hinge_comb (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    hinge (a*x + b*y) ≤ a * hinge x + b * hinge y := by
  unfold hinge
  apply max_le
  · exact add_nonneg (mul_nonneg ha (le_max_left _ _))
      (mul_nonneg hb (le_max_left _ _))
  · have hx := mul_le_mul_of_nonneg_left (le_max_right 0 (x - 1)) ha
    have hy := mul_le_mul_of_nonneg_left (le_max_right 0 (y - 1)) hb
    linarith

lemma sq_comb_gap (a b x y : ℝ) (hab : a + b = 1) :
    a*x^2 + b*y^2 - (a*x+b*y)^2 = a*b*(x-y)^2 := by
  calc
    _ = (a+b)*(a*x^2+b*y^2) - (a*x+b*y)^2 := by rw [hab, one_mul]
    _ = _ := by ring

lemma sq_comb (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have h := sq_comb_gap a b x y hab
  have hh := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  linarith

lemma hinge_sq_comb (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    hinge (a*x+b*y)^2 ≤ a*hinge x^2+b*hinge y^2 := by
  exact (pow_le_pow_left₀ (hinge_nonneg _) (hinge_comb a b x y ha hb hab) 2).trans
    (sq_comb a b (hinge x) (hinge y) ha hb hab)

lemma convex_K : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  change (a * p 0 + b * q 0) ∈ Icc (-3 : ℝ) 3 ∧
    ∀ t : ℝ, G t (a • p + b • q) ≤ 1
  refine ⟨convex_Icc (-3 : ℝ) 3 hp.1 hq.1 ha hb hab, fun t => ?_⟩
  have hz := sq_comb a b (p 2) (q 2) ha hb hab
  have hx := mul_le_mul_of_nonneg_right (sq_comb a b (p 0) (q 0) ha hb hab)
    (sq_nonneg t)
  have h₁ := hinge_sq_comb a b (p 0) (q 0) ha hb hab
  have h₂ := hinge_sq_comb a b (-p 0) (-q 0) ha hb hab
  rw [show a * -p 0 + b * -q 0 = -(a * p 0 + b * q 0) by ring] at h₂
  have hsum := add_le_add (mul_le_mul_of_nonneg_left (hp.2 t) ha)
    (mul_le_mul_of_nonneg_left (hq.2 t) hb)
  simp only [G, D, penalty, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum ⊢
  linear_combination (norm := ring_nf) hsum + hz + hx + h₁ + h₂ + hab * (1 + 16 * t^2)
  exact le_rfl

lemma continuous_penalty : Continuous penalty := by
  unfold penalty hinge
  fun_prop

lemma continuous_G (t : ℝ) : Continuous (G t) := by
  unfold G D
  have h := continuous_penalty
  fun_prop

lemma continuousAt_F {p : V} (hp : 0 < D (p 0)) : ContinuousAt F p := by
  unfold F
  refine ((continuous_apply 2).pow 2 |>.add (continuous_penalty.comp (continuous_apply 0))).continuousAt.add ?_
  refine ((continuous_apply 1).pow 2).continuousAt.div ?_ hp.ne'
  exact (continuous_const.sub ((continuous_apply (0 : Fin 3)).pow 2)).continuousAt

lemma isClosed_K : IsClosed K := by
  have he : K = (fun p : V => p 0) ⁻¹' Icc (-3 : ℝ) 3 ∩ ⋂ t : ℝ, {p | G t p ≤ 1} := by
    ext p
    simp [K]
  rw [he]
  exact (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_iInter fun t => isClosed_le (continuous_G t) continuous_const)

lemma coord_le {p : V} (hp : p ∈ K) : (∀ i, p i ∈ Icc (-4 : ℝ) 4) := by
  obtain ⟨hx, hf⟩ := (mem_K p).1 hp
  have hd := D_pos hx
  have hq := div_nonneg (sq_nonneg (p 1)) hd.le
  have hh := penalty_nonneg (p 0)
  have hz : p 2 ^ 2 ≤ 1 := by unfold F at hf; linarith
  have hyle : p 1 ^ 2 / D (p 0) ≤ 1 := by
    unfold F at hf
    linarith [sq_nonneg (p 2)]
  have hy : p 1 ^ 2 ≤ D (p 0) := by simpa using (div_le_iff₀ hd).1 hyle
  simp only [D] at hy
  intro i
  fin_cases i
  · change p 0 ∈ Icc (-4 : ℝ) 4
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · change p 1 ∈ Icc (-4 : ℝ) 4
    have hh : (p 1)^2 ≤ (4 : ℝ)^2 := by linarith [sq_nonneg (p 0)]
    exact abs_le.mp (by simpa using sq_le_sq.mp hh)
  · change p 2 ∈ Icc (-4 : ℝ) 4
    have hh : (p 2)^2 ≤ (4 : ℝ)^2 := by linarith
    exact abs_le.mp (by simpa using sq_le_sq.mp hh)

lemma isCompact_K : IsCompact K := by
  exact isCompact_Icc.of_isClosed_subset isClosed_K
    (show K ⊆ Icc (fun _ => -4) (fun _ => 4) from fun _ hp =>
      ⟨fun i => (coord_le hp i).1, fun i => (coord_le hp i).2⟩)

lemma coord_lt_three {p : V} (hp : p ∈ K) : p 0 ∈ Ioo (-3 : ℝ) 3 := by
  obtain ⟨hx, hf⟩ := (mem_K p).1 hp
  have hq := div_nonneg (sq_nonneg (p 1)) (D_pos hx).le
  have hh : penalty (p 0) ≤ 1 := by unfold F at hf; linarith [sq_nonneg (p 2)]
  have hr : p 0 - 1 ≤ hinge (p 0) := le_max_right _ _
  have hl : -(p 0) - 1 ≤ hinge (-(p 0)) := le_max_right _ _
  have hb (x : ℝ) (h : x ^ 2 ≤ 1) : x ≤ 1 := by nlinarith
  unfold penalty at hh
  have h₁ := hb (hinge (p 0)) (by linarith [sq_nonneg (hinge (-(p 0)))])
  have h₂ := hb (hinge (-(p 0))) (by linarith [sq_nonneg (hinge (p 0))])
  exact ⟨by linarith, by linarith⟩

lemma mem_interior_K {p : V} (hx : p 0 ∈ Ioo (-3 : ℝ) 3) (hf : F p < 1) :
    p ∈ interior K := by
  rw [mem_interior_iff_mem_nhds]
  have h₁ : ∀ᶠ q in 𝓝 p, q 0 ∈ Ioo (-3 : ℝ) 3 :=
    (continuous_apply (0 : Fin 3)).continuousAt (Ioo_mem_nhds hx.1 hx.2)
  have h₂ : ∀ᶠ q in 𝓝 p, F q < 1 :=
    continuousAt_F (D_pos (Ioo_subset_Icc_self hx)) (Iio_mem_nhds hf)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  exact (mem_K q).2 ⟨Ioo_subset_Icc_self hq₁, hq₂.le⟩

lemma zero_mem_interior_K : pt 0 0 0 ∈ interior K := by
  apply mem_interior_K
  · norm_num
  · norm_num [F, penalty, hinge, D]

lemma frontier_K_subset_S : frontier K ⊆ S := by
  intro p hp
  have hk : p ∈ K := by simpa only [isClosed_K.closure_eq] using hp.1
  have hle := ((mem_K p).1 hk).2
  exact ⟨hk, le_antisymm hle (le_of_not_gt fun h =>
    hp.2 (mem_interior_K (coord_lt_three hk) h))⟩

lemma continuous_pt {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun t => pt (f t) (g t) (h t)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

lemma S_not_interior {p : V} (hp : p ∈ S) : p ∉ interior K := by
  intro hi
  let γ : ℝ → V := fun t => pt (p 0) (p 1) t
  have hc : Continuous γ := continuous_pt continuous_const continuous_const continuous_id
  have he : γ (p 2) = p := pt_eta p
  have hmem : ∀ᶠ t in 𝓝 (p 2), γ t ∈ K :=
    (hc.tendsto' _ _ he).eventually (mem_interior_iff_mem_nhds.1 hi)
  have hz (t : ℝ) (ht : γ t ∈ K) : t^2 ≤ (p 2)^2 := by
    have h := ((mem_K _).1 ht).2
    have hF := hp.2
    simp only [γ, F, pt_x, pt_y, pt_z] at h
    unfold F at hF
    linarith
  by_cases h₀ : 0 ≤ p 2
  · obtain ⟨t, hlt, ht⟩ := hmem.exists_gt
    have hpos := mul_pos (sub_pos.mpr hlt) (show 0 < t + p 2 by linarith)
    nlinarith [hz t ht]
  · obtain ⟨t, hlt, ht⟩ := hmem.exists_lt
    have hpos := mul_pos (sub_pos.mpr hlt) (show 0 < -t - p 2 by linarith)
    nlinarith [hz t ht]

lemma hinge_mid_gap (x y : ℝ) :
    hinge ((1/2 : ℝ)*x+(1/2 : ℝ)*y)^2 + (hinge x-hinge y)^2/4 ≤
      (hinge x^2+hinge y^2)/2 := by
  have hh := hinge_comb (1/2) (1/2) x y (by norm_num) (by norm_num) (by norm_num)
  have hs := pow_le_pow_left₀ (hinge_nonneg _) hh 2
  linear_combination (norm := ring_nf) hs
  exact le_rfl

lemma G_mid_gap (p q : V) (t : ℝ) :
    G t ((1/2 : ℝ) • p + (1/2 : ℝ) • q) +
      ((p 2-q 2)^2 + ((p 0-q 0)*t)^2 + (hinge (p 0)-hinge (q 0))^2 +
        (hinge (-(p 0))-hinge (-(q 0)))^2)/4 ≤ (G t p + G t q)/2 := by
  have h₁ := hinge_mid_gap (p 0) (q 0)
  have h₂ := hinge_mid_gap (-(p 0)) (-(q 0))
  rw [show (1/2 : ℝ) * -(p 0) + (1/2 : ℝ) * -(q 0) =
    -((1/2 : ℝ) * p 0 + (1/2 : ℝ) * q 0) by ring] at h₂
  simp only [G, penalty, D, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (norm := ring_nf) h₁ + h₂
  exact le_rfl

lemma hinge_eq_zero_of_eq {x y : ℝ} (hxy : x ≠ y) (h : hinge x = hinge y) :
    hinge x = 0 := by
  by_contra hn
  have hx : 0 < hinge x := lt_of_le_of_ne (hinge_nonneg x) (Ne.symm hn)
  have hy : 0 < hinge y := h ▸ hx
  have hf (r : ℝ) (hr : 0 < hinge r) : hinge r = r - 1 := by
    unfold hinge at *
    rcases le_total (r - 1) 0 with hle | hle
    · rw [max_eq_left hle] at hr
      exact (lt_irrefl _ hr).elim
    · exact max_eq_right hle
  apply hxy
  rw [hf x hx, hf y hy] at h
  linarith

lemma eq_of_mid_mem_S {p q : V} (hp : p ∈ A) (hq : q ∈ A)
    (hm : (1/2 : ℝ) • p + (1/2 : ℝ) • q ∈ S) : p = q := by
  let m : V := (1/2 : ℝ) • p + (1/2 : ℝ) • q
  let t : ℝ := m 1 / D (m 0)
  change m ∈ S at hm
  have hmG : G t m = 1 := (G_opt m (D_pos hm.1.1)).trans hm.2
  have hgap := G_mid_gap p q t
  change G t m + _ ≤ _ at hgap
  rw [hmG] at hgap
  have hpG := hp.1.1.2 t
  have hqG := hq.1.1.2 t
  have hz₀ := sq_nonneg (p 2-q 2)
  have hx₀ := sq_nonneg ((p 0-q 0)*t)
  have h₁₀ := sq_nonneg (hinge (p 0)-hinge (q 0))
  have h₂₀ := sq_nonneg (hinge (-(p 0))-hinge (-(q 0)))
  have hzp : p 2 = q 2 := by nlinarith only [hgap, hpG, hqG, hx₀, h₁₀, h₂₀]
  have hxt : (p 0-q 0)*t = 0 := by
    nlinarith only [hgap, hpG, hqG, hz₀, h₁₀, h₂₀]
  have hpGt : G t p = 1 := by
    linarith only [hgap, hpG, hqG, hz₀, hx₀, h₁₀, h₂₀]
  have hqGt : G t q = 1 := by
    linarith only [hgap, hpG, hqG, hz₀, hx₀, h₁₀, h₂₀]
  have hy (r : V) (hr : r ∈ S) (hrG : G t r = 1) : r 1 = D (r 0) * t := by
    have hd := D_pos hr.1.1
    have hh := F_sub_G r t hd
    rw [hr.2, hrG, sub_self] at hh
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hh.symm).resolve_right hd.ne'))
  have hyp := hy p hp.1 hpGt
  have hyq := hy q hq.1 hqGt
  -- Distinct x coordinates force the maximizing parameter and both hinges to vanish.
  by_cases he : p 0 = q 0
  · have hye : p 1 = q 1 := by rw [hyp, hyq, he]
    exact (pt_eta p).symm.trans (by rw [he, hye, hzp, pt_eta])
  · have ht : t = 0 := (mul_eq_zero.mp hxt).resolve_left (sub_ne_zero.mpr he)
    rw [ht, mul_zero] at hyp hyq
    have h₁ : hinge (p 0) = hinge (q 0) := by
      nlinarith only [hgap, hpG, hqG, hz₀, hx₀, h₂₀]
    have h₂ : hinge (-(p 0)) = hinge (-(q 0)) := by
      nlinarith only [hgap, hpG, hqG, hz₀, hx₀, h₁₀]
    have h₁z := hinge_eq_zero_of_eq he h₁
    have hne : -(p 0) ≠ -(q 0) := fun h => he (neg_injective h)
    have h₂z := hinge_eq_zero_of_eq hne h₂
    have hps := hp.1.2
    have hqs := hq.1.2
    simp only [F, penalty, hyp, h₁z, h₂z, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hps
    simp only [F, penalty, hyq, ← h₁, ← h₂, h₁z, h₂z,
      zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hqs
    have hx₁ : p 0 = 0 := hp.2.resolve_left (fun h => h hyp) |>.resolve_left (fun h => h hps)
    have hx₂ : q 0 = 0 := hq.2.resolve_left (fun h => h hyq) |>.resolve_left (fun h => h hqs)
    exact (he (hx₁.trans hx₂.symm)).elim

lemma max_not_interior (φ : V →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) {p : V}
    (hp : ∀ q ∈ K, φ q ≤ φ p) : p ∉ interior K := by
  intro hi
  let f : V →L[ℝ] ℝ := ⟨φ, φ.continuous_of_finiteDimensional⟩
  have hs : Function.Surjective f := φ.surjective hφ
  have hsub : K ⊆ f ⁻¹' Iic (f p) := hp
  have hfall := interior_mono hsub hi
  rw [f.interior_preimage hs, interior_Iic] at hfall
  exact (lt_irrefl (f p)) hfall

lemma max_eq_of_mem_A (φ : V →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) {p q : V}
    (hp : p ∈ A) (hq : q ∈ A) (hmax : ∀ r ∈ K, φ r ≤ φ p)
    (he : φ q = φ p) : p = q := by
  let m : V := (1/2 : ℝ) • p + (1/2 : ℝ) • q
  have hm : m ∈ K := convex_K hp.1.1 hq.1.1 (by norm_num) (by norm_num) (by norm_num)
  have hφm : φ m = φ p := by
    simp [m, map_add, map_smul, smul_eq_mul, he]
    ring
  have hnm : m ∉ interior K := max_not_interior φ hφ (by simpa only [hφm] using hmax)
  exact eq_of_mid_mem_S hp hq (frontier_K_subset_S ⟨subset_closure hm, hnm⟩)

lemma flat_retained {z : ℝ} (hz : z^2 = 1) : pt 0 0 z ∈ A := by
  have hF : F (pt 0 0 z) = 1 := by norm_num [F, penalty, hinge, hz]
  exact ⟨⟨(mem_K _).2 ⟨by norm_num, hF.le⟩, hF⟩, Or.inr (Or.inr (by simp))⟩

lemma flat_penalty {x t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    penalty (x+t) ≤ 2*t^2 := by
  have h₁ : hinge (x+t) ≤ |t| :=
    max_le (abs_nonneg _) (by linarith [hx.2, le_abs_self t])
  have h₂ : hinge (-(x+t)) ≤ |t| :=
    max_le (abs_nonneg _) (by linarith [hx.1, neg_le_abs t])
  have h₁' := pow_le_pow_left₀ (hinge_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (hinge_nonneg _) h₂ 2
  rw [sq_abs] at h₁' h₂'
  unfold penalty
  linarith

lemma flat_shift_mem_K {x z t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hz : z^2 = 1) (ht : |t| < 1/2) : pt (x+t) 0 (z*(1-2*t^2)) ∈ K := by
  have htl := abs_lt.mp ht
  have htq : t^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htl.2.le)
      (show 0 ≤ t + 1/2 by linarith [htl.1])]
  have hh := mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t^2 by linarith)
  apply (mem_K _).2
  refine ⟨⟨by simp; linarith [hx.1, htl.1], by simp; linarith [hx.2, htl.2]⟩, ?_⟩
  simp only [F, pt_x, pt_y, pt_z, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, mul_pow, hz,
    one_mul]
  nlinarith only [flat_penalty (t := t) hx, hh]

lemma flat_phi_eq (φ : V →ₗ[ℝ] ℝ) {p : V} (hx : p 0 ∈ Icc (-1 : ℝ) 1)
    (hy : p 1 = 0) (hz : p 2 ^ 2 = 1) (hmax : ∀ q ∈ K, φ q ≤ φ p) :
    φ (pt 0 0 (p 2)) = φ p := by
  -- The curve moves in x to first order while its z coordinate moves only to second order.
  let γ : ℝ → V := fun t => pt (p 0+t) 0 (p 2*(1-2*t^2))
  have hγ (t : ℝ) : γ t = p + t • pt 1 0 0 + (-2*t^2) • pt 0 0 (p 2) := by
    ext i
    fin_cases i <;> simp [γ, Pi.add_apply, Pi.smul_apply, hy] <;> ring
  have hγ₀ : γ 0 = p := by simp [hγ]
  have hmax₀ : IsLocalMax (fun t => φ (γ t)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), φ (γ t) ≤ φ (γ 0)
    filter_upwards [Ioo_mem_nhds (show -(1/2 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1/2 by norm_num)] with t ht
    rw [hγ₀]
    exact hmax _ (flat_shift_mem_K hx hz (abs_lt.mpr ht))
  have hφγ (t : ℝ) : φ (γ t) =
      φ p + t * φ (pt 1 0 0) + (-2*t^2) * φ (pt 0 0 (p 2)) := by
    rw [hγ]
    simp [map_add, map_smul, smul_eq_mul]
  have hder : HasDerivAt (fun t => φ (γ t)) (φ (pt 1 0 0)) 0 := by
    simp only [hφγ]
    have h₁ := (hasDerivAt_id' (0 : ℝ)).mul_const (φ (pt 1 0 0))
    have h₂ := (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (-2 : ℝ)).mul_const
      (φ (pt 0 0 (p 2)))
    have hd := ((hasDerivAt_const (0 : ℝ) (φ p)).add h₁).add h₂
    change HasDerivAt (fun t : ℝ =>
      φ p + t * φ (pt 1 0 0) + (-2*t^2) * φ (pt 0 0 (p 2))) _ 0 at hd
    simpa using hd
  have hzφ := hmax₀.hasDerivAt_eq_zero hder
  have hp : p = pt 0 0 (p 2) + p 0 • pt 1 0 0 := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, hy]
  conv_rhs => rw [hp]
  simp [map_add, map_smul, smul_eq_mul, hzφ]

lemma exists_max_A (φ : V →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    ∃ p ∈ A, ∀ q ∈ K, φ q ≤ φ p := by
  obtain ⟨p, hpK, hp⟩ := isCompact_K.exists_isMaxOn
    ⟨pt 0 0 0, interior_subset zero_mem_interior_K⟩
    φ.continuous_of_finiteDimensional.continuousOn
  have hpmax : ∀ q ∈ K, φ q ≤ φ p := fun _ hq => hp hq
  have hpS : p ∈ S :=
    frontier_K_subset_S ⟨subset_closure hpK, max_not_interior φ hφ hpmax⟩
  by_cases hy : p 1 = 0
  · by_cases hz : p 2 ^ 2 = 1
    · have hpen : penalty (p 0) = 0 := by
        have he := hpS.2
        simp [F, hy, hz] at he
        linarith
      refine ⟨pt 0 0 (p 2), flat_retained hz, ?_⟩
      simpa only [flat_phi_eq φ (penalty_eq_zero hpen) hy hz hpmax] using hpmax
    · exact ⟨p, ⟨hpS, Or.inr (Or.inl hz)⟩, hpmax⟩
  · exact ⟨p, ⟨hpS, Or.inl hy⟩, hpmax⟩

lemma S_subset_closure_A : S ⊆ closure A := by
  intro p hp
  by_cases hy : p 1 = 0
  · by_cases hz : p 2 ^ 2 = 1
    · have hx := hp.1.1
      have hd := D_pos hx
      have hpen : penalty (p 0) = 0 := by
        have hf := hp.2
        simp [F, hy, hz] at hf
        linarith
      let γ : ℝ → V := fun t => pt (p 0) t (p 2 * Real.sqrt (1 - t^2 / D (p 0)))
      have hγ : Continuous γ := by
        apply continuous_pt continuous_const continuous_id
        fun_prop
      have hγ₀ : γ 0 = p := by
        simpa [γ, hy] using pt_eta p
      have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        norm_num
      have hsub : γ '' Ioo (0 : ℝ) 1 ⊆ A := by
        rintro _ ⟨t, ht, rfl⟩
        have htq : 0 ≤ 1 - t^2 / D (p 0) := by
          apply sub_nonneg.mpr
          rw [div_le_iff₀ hd, one_mul]
          have hmul := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
          nlinarith [D_ge hx, ht.2]
        have hF : F (γ t) = 1 := by
          simp [γ, F, mul_pow, hz, Real.sq_sqrt htq, hpen]
        exact ⟨⟨(mem_K _).2 ⟨hx, hF.le⟩, hF⟩, Or.inl (ne_of_gt ht.1)⟩
      exact hγ₀ ▸ closure_mono hsub (mem_closure_image hγ.continuousAt hzero)
    · exact subset_closure ⟨hp, Or.inr (Or.inl hz)⟩
  · exact subset_closure ⟨hp, Or.inl hy⟩

lemma closure_hull_A : closure (convexHull ℝ A) = K := by
  have hA : A ⊆ K := fun _ hp => hp.1.1
  refine subset_antisymm (closure_minimal (convexHull_min hA convex_K) isClosed_K) ?_
  intro p hp
  by_contra hn
  obtain ⟨φ, r, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ A).closure isClosed_closure hn
  have hφ : φ.toLinearMap ≠ 0 := by
    intro h
    have he (q : V) : φ q = 0 := LinearMap.congr_fun h q
    have h₁ := hlt (pt 0 0 1) (subset_closure (subset_convexHull ℝ A
      (flat_retained (by norm_num))))
    rw [he] at h₁ hgt
    exact (lt_asymm h₁ hgt)
  obtain ⟨q, hq, hmax⟩ := exists_max_A φ.toLinearMap hφ
  exact (not_lt_of_ge (hmax p hp)) ((hlt q (subset_closure (subset_convexHull ℝ A hq))).trans hgt)

lemma frontier_hull_A : frontier (convexHull ℝ A) ⊆ closure A := by
  let H := convexHull ℝ A
  have hH : Convex ℝ H := convex_convexHull ℝ A
  have hK : closure H = K := closure_hull_A
  have hspan : affineSpan ℝ K = ⊤ :=
    convex_K.interior_nonempty_iff_affineSpan_eq_top.mp ⟨_, zero_mem_interior_K⟩
  have hsub : affineSpan ℝ K ≤ affineSpan ℝ H := by
    apply affineSpan_le.mpr
    rw [← hK]
    exact closure_minimal (subset_affineSpan ℝ H) (affineSpan ℝ H).closed_of_finiteDimensional
  have hne : (interior H).Nonempty := hH.interior_nonempty_iff_affineSpan_eq_top.mpr
    (top_le_iff.mp (hspan ▸ hsub))
  have hi : interior K = interior H := hK ▸ hH.interior_closure_eq_interior_of_nonempty_interior hne
  have hfront : frontier H = frontier K := by
    unfold frontier
    rw [hK, ← hi, isClosed_K.closure_eq]
  change frontier H ⊆ closure A
  rw [hfront]
  exact frontier_K_subset_S.trans S_subset_closure_A

lemma not_isClosed_A : ¬ IsClosed A := by
  intro hc
  let p := pt (1/2) 0 1
  have hF : F p = 1 := by norm_num [p, F, penalty, hinge]
  have hs : p ∈ S := ⟨(mem_K p).2 ⟨by norm_num [p], hF.le⟩, hF⟩
  have hmem := S_subset_closure_A hs
  rw [hc.closure_eq] at hmem
  have h := hmem.2
  norm_num [p] at h

end OMA.Mo383820

open OMA.Mo383820 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383820.main) := by
  intro h
  apply not_isClosed_A
  refine h 3 A ?_ ?_ frontier_hull_A
  · intro φ hφ
    obtain ⟨p, hp, hmax⟩ := exists_max_A φ hφ
    refine ⟨p, ⟨hp, fun q hq => hmax q hq.1.1⟩, ?_⟩
    rintro q ⟨hq, hqmax⟩
    exact (max_eq_of_mem_A φ hφ hp hq hmax (le_antisymm (hmax q hq.1.1) (hqmax p hp))).symm
  · intro p hp
    obtain ⟨φ, hφ, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point
      convex_K (S_not_interior hp.1) ⟨_, zero_mem_interior_K⟩
    refine ⟨φ.toLinearMap, ?_, fun q hq => hmax q hq.1.1⟩
    intro he
    apply hφ
    ext x
    exact LinearMap.congr_fun he x
