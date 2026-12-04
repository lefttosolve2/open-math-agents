import OMAStatements.S_arxiv_2309_09961
import Mathlib

namespace OMA.X_arxiv_2309_09961

noncomputable def psi (x : ℝ) : ℝ := if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2

noncomputable def sig (x : ℝ) : ℝ := max (-1) (min x 1)

lemma psi_of_le {x : ℝ} (h : |x| ≤ 1) : psi x = x ^ 2 / 2 := by simp [psi, h]

lemma psi_of_ge {x : ℝ} (h : 1 ≤ x) : psi x = x - 1 / 2 := by
  unfold psi
  split_ifs with h1
  · have : x = 1 := le_antisymm (le_trans (le_abs_self x) h1) h
    subst this; norm_num
  · rw [abs_of_nonneg (by linarith)]

lemma psi_of_le' {x : ℝ} (h : x ≤ -1) : psi x = -x - 1 / 2 := by
  unfold psi
  split_ifs with h1
  · have : x = -1 := le_antisymm h (by linarith [neg_abs_le x])
    subst this; norm_num
  · rw [abs_of_nonpos (by linarith)]

lemma sq_half_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
  exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)

lemma psi_hasDerivAt (x : ℝ) : HasDerivAt psi (sig x) x := by
  rcases lt_trichotomy x 1 with h1 | h1 | h1
  · rcases lt_trichotomy x (-1) with h2 | h2 | h2
    · have hs : sig x = -1 := by unfold sig; rw [min_eq_left h1.le]; exact max_eq_left h2.le
      rw [hs]
      have hd : HasDerivAt (fun y : ℝ => -y - 1 / 2) (-1) x := by
        simpa using ((hasDerivAt_id x).neg).sub_const (1 / 2 : ℝ)
      apply hd.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h2] with y hy
      exact psi_of_le' (le_of_lt hy)
    · subst h2
      have hs : sig (-1) = -1 := by unfold sig; norm_num
      rw [hs]
      have hL : HasDerivWithinAt psi (-1) (Set.Iic (-1)) (-1) := by
        have hd : HasDerivAt (fun y : ℝ => -y - 1 / 2) (-1) (-1) := by
          simpa using ((hasDerivAt_id (-1 : ℝ)).neg).sub_const (1 / 2 : ℝ)
        apply hd.hasDerivWithinAt.congr_of_mem
        · intro y hy; exact psi_of_le' hy
        · exact Set.mem_Iic.mpr le_rfl
      have hR : HasDerivWithinAt psi (-1) (Set.Ici (-1)) (-1) := by
        have hd : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (-1) (-1) := by
          exact sq_half_deriv (-1)
        apply hd.hasDerivWithinAt.congr_of_eventuallyEq
        · filter_upwards [inter_mem_nhdsWithin (Set.Ici (-1 : ℝ)) (Iio_mem_nhds (show (-1 : ℝ) < 1 by norm_num))] with y hy
          exact psi_of_le (abs_le.mpr ⟨hy.1, le_of_lt hy.2⟩)
        · exact psi_of_le (by norm_num)
      have := hL.union hR
      rw [Set.Iic_union_Ici] at this
      exact this.hasDerivAt Filter.univ_mem
    · have hs : sig x = x := by unfold sig; rw [min_eq_left h1.le]; exact max_eq_right h2.le
      rw [hs]
      have hd : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        exact sq_half_deriv x
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds h2 h1] with y hy
      exact psi_of_le (abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
  · subst h1
    have hs : sig 1 = 1 := by unfold sig; norm_num
    rw [hs]
    have hR : HasDerivWithinAt psi 1 (Set.Ici 1) 1 := by
      have hd : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).sub_const (1 / 2 : ℝ)
      apply hd.hasDerivWithinAt.congr_of_mem
      · intro y hy; exact psi_of_ge hy
      · exact Set.mem_Ici.mpr le_rfl
    have hL : HasDerivWithinAt psi 1 (Set.Iic 1) 1 := by
      have hd : HasDerivAt (fun y : ℝ => y ^ 2 / 2) 1 1 := by
        exact sq_half_deriv 1
      apply hd.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [inter_mem_nhdsWithin (Set.Iic (1 : ℝ)) (Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num))] with y hy
        exact psi_of_le (abs_le.mpr ⟨le_of_lt hy.2, hy.1⟩)
      · exact psi_of_le (by norm_num)
    have := hL.union hR
    rw [Set.Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · have hs : sig x = 1 := by unfold sig; rw [min_eq_right h1.le]; norm_num
    rw [hs]
    have hd : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h1] with y hy
    exact psi_of_ge (le_of_lt hy)

lemma sig_mono : Monotone sig := fun x y h => max_le_max le_rfl (min_le_min h le_rfl)

lemma sig_lip (x y : ℝ) : |sig x - sig y| ≤ |x - y| := by
  unfold sig
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith [max_le_max (le_refl (-1 : ℝ)) (min_le_min h (le_refl (1:ℝ)))]),
      abs_of_nonpos (by linarith)]
    have h1 := min_le_min h (le_refl (1:ℝ))
    rcases le_total (-1) (min x 1) with h2 | h2 <;> rcases le_total (-1) (min y 1) with h3 | h3 <;>
      rcases le_total x 1 with h4 | h4 <;> rcases le_total y 1 with h5 | h5 <;>
      simp_all [max_eq_right, max_eq_left, min_eq_left, min_eq_right] <;> linarith
  · rw [abs_of_nonneg (by linarith [max_le_max (le_refl (-1 : ℝ)) (min_le_min h (le_refl (1:ℝ)))]),
      abs_of_nonneg (by linarith)]
    rcases le_total (-1) (min x 1) with h2 | h2 <;> rcases le_total (-1) (min y 1) with h3 | h3 <;>
      rcases le_total x 1 with h4 | h4 <;> rcases le_total y 1 with h5 | h5 <;>
      simp_all [max_eq_right, max_eq_left, min_eq_left, min_eq_right] <;> linarith

lemma psi_convex : ConvexOn ℝ Set.univ psi := by
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · exact (fun x _ => (psi_hasDerivAt x).continuousAt.continuousWithinAt)
  · exact fun x _ => (psi_hasDerivAt x).differentiableAt.differentiableWithinAt
  · intro x _ y _ h
    rw [(psi_hasDerivAt x).deriv, (psi_hasDerivAt y).deriv]
    exact sig_mono h

end OMA.X_arxiv_2309_09961
namespace OMA.X_arxiv_2309_09961
open OMA.S_arxiv_2309_09961

lemma cover (a b : ℝ) (h : 8 ≤ 2 * a + b) :
    1 ≤ (a - 1) ^ 2 * |b - 1| ∨ (0 ≤ a ∧ 2 * a + 2 ≤ b) ∨ (2 ≤ a ∧ 0 ≤ b ∧ b ≤ a - 2) := by
  by_cases hB : 1 ≤ (a - 1) ^ 2 * |b - 1|
  · exact Or.inl hB
  right
  simp only [not_le] at hB
  by_cases ha : a ≤ 3 / 2
  · left
    have hb : 5 ≤ b := by linarith
    rw [abs_of_nonneg (by linarith)] at hB
    constructor
    · nlinarith [sq_nonneg (a - 1)]
    · linarith
  · right
    simp only [not_le] at ha
    rcases le_total 1 b with hb | hb
    · rw [abs_of_nonneg (by linarith)] at hB
      by_cases hu : a ≤ 17 / 5
      · exfalso
        have h1 : 5 - 2 * (a - 1) ≤ b - 1 := by linarith
        have h2 : (a - 1) ^ 2 * (5 - 2 * (a - 1)) ≤ (a - 1) ^ 2 * (b - 1) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 * (a - 1) - 1 by linarith)
          (show (0:ℝ) ≤ 1 + 2 * (a - 1) - (a - 1) ^ 2 by nlinarith)]
      · simp only [not_le] at hu
        refine ⟨by linarith, by linarith, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right (show (144 / 25 : ℝ) ≤ (a - 1) ^ 2 by nlinarith)
          (show (0:ℝ) ≤ b - 1 by linarith)]
    · rw [abs_of_nonpos (by linarith)] at hB
      have hu : 5 / 2 ≤ a - 1 := by linarith
      have hsq : 25 / 4 ≤ (a - 1) ^ 2 := by nlinarith
      refine ⟨by linarith, ?_, by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_right hsq (show (0:ℝ) ≤ -(b - 1) by linarith)]

lemma sig_of_abs_le {x : ℝ} (h : |x| ≤ 1) : sig x = x := by
  unfold sig; rw [abs_le] at h; rw [min_eq_left h.2, max_eq_right h.1]

lemma sig_of_ge {x : ℝ} (h : 1 ≤ x) : sig x = 1 := by
  unfold sig; rw [min_eq_right h]; norm_num

lemma sig_of_le {x : ℝ} (h : x ≤ -1) : sig x = -1 := by
  unfold sig; rw [min_eq_left (by linarith)]; exact max_eq_left h

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  unfold psi; split_ifs with h
  · positivity
  · simp only [not_le] at h; linarith

lemma psi_pos {x : ℝ} (hx : x ≠ 0) : 0 < psi x := by
  unfold psi; split_ifs with h
  · positivity
  · simp only [not_le] at h; linarith

lemma psi_abs (x : ℝ) : psi x = psi |x| := by
  unfold psi; rw [abs_abs, sq_abs]

lemma psi_mono {x y : ℝ} (h : |x| ≤ |y|) : psi x ≤ psi y := by
  rw [psi_abs x, psi_abs y]
  have hx := abs_nonneg x
  rcases le_total |y| 1 with hy | hy
  · rw [psi_of_le (by rw [abs_abs]; linarith), psi_of_le (by rw [abs_abs]; linarith)]
    nlinarith
  · rw [psi_of_ge hy]
    rcases le_total |x| 1 with hx1 | hx1
    · rw [psi_of_le (by rw [abs_abs]; linarith)]; nlinarith
    · rw [psi_of_ge hx1]; linarith

noncomputable def e1 : E 1 := EuclideanSpace.single 0 1

noncomputable def F (x : E 1) : ℝ := psi (x 0)

lemma F_hasGradientAt (x : E 1) : HasGradientAt F (sig (x 0) • e1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (psi_hasDerivAt (x 0)).hasFDerivAt.comp x
    (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).hasFDerivAt
  have hEq : (InnerProductSpace.toDual ℝ (E 1)) (sig (x 0) • e1) =
      (ContinuousLinearMap.toSpanSingleton ℝ (sig (x 0))).comp
        (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [e1, inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
  rw [hEq]
  exact h

lemma F_gradient (x : E 1) : gradient F x = sig (x 0) • e1 := (F_hasGradientAt x).gradient

lemma e1_apply : e1 0 = 1 := by simp [e1]

lemma smul_e1_apply (s : ℝ) : (s • e1) 0 = s := by simp [e1]

lemma norm_smul_e1 (s : ℝ) : ‖s • e1‖ = |s| := by
  rw [norm_smul]; simp [e1]

lemma F_smooth : IsSmoothConvex 1 F := by
  refine ⟨?_, fun x => (F_hasGradientAt x).differentiableAt, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := psi_convex.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) ha hb hab
    simpa [F] using this
  · intro x y
    rw [F_gradient, F_gradient, ← sub_smul, norm_smul_e1, one_mul]
    refine le_trans (sig_lip _ _) ?_
    have := PiLp.norm_apply_le (x - y) 0
    simpa using this

noncomputable def rr {t : ℕ} (h : Fin t → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => c
  | k + 1 => if hk : k < t then rr h c k - h ⟨k, hk⟩ * sig (rr h c k) else rr h c k

lemma gd_eq {t : ℕ} (h : Fin t → ℝ) (c : ℝ) (k : ℕ) :
    gdIter F 1 h (c • e1) k = rr h c k • e1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gdIter, rr]
    split_ifs with hk
    · rw [ih, F_gradient, smul_e1_apply, div_one, smul_smul, ← sub_smul]
    · exact ih

lemma core {t : ℕ} (h : Fin t → ℝ) (hS : Straightforward h) (hpos : 0 < ∑ i, h i)
    (c : ℝ) (hc : c ≠ 0) (hgrow : |c| ≤ |rr h c t|) : False := by
  obtain ⟨Δ, hΔ, hS⟩ := hS
  set δ := psi c with hδ
  have hδp : 0 < δ := psi_pos hc
  set D := |c| + 1 + δ / Δ with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg c; have := div_pos hδp hΔ; linarith
  have hDΔ : δ ≤ 1 * D ^ 2 * Δ := by
    have h1 : δ / Δ ≤ D := by have := abs_nonneg c; linarith
    have h2 : D ≤ D ^ 2 := by nlinarith
    have h3 : δ ≤ D * Δ := by rwa [div_le_iff₀ hΔ] at h1
    nlinarith
  have hF0 : F 0 = 0 := by simp [F, psi]
  have hg0 : gradient F (0 : E 1) = 0 := by rw [F_gradient]; simp [sig]
  have hδΔ : 0 ≤ δ / Δ := (div_pos hδp hΔ).le
  have hnorm : ‖c • e1 - 0‖ ≤ D := by rw [sub_zero, norm_smul_e1]; linarith
  have hval : F (c • e1) - F 0 ≤ δ := by rw [hF0, sub_zero]; simp [F, hδ, e1]
  have key := hS 1 D one_pos (by linarith) δ ⟨hδp.le, hDΔ⟩ 1 F (c • e1) 0 F_smooth
    hnorm hval hg0
  rw [gd_eq, hF0, sub_zero] at key
  have hge : δ ≤ F (rr h c t • e1) := by
    simp only [F, smul_e1_apply]; exact psi_mono hgrow
  have hpos2 : 0 < (∑ i, h i) / (1 * D ^ 2) * δ ^ 2 := by positivity
  linarith

end OMA.X_arxiv_2309_09961
namespace OMA.X_arxiv_2309_09961
open OMA.S_arxiv_2309_09961

lemma rr1 (h : Fin 1 → ℝ) (c : ℝ) : rr h c 1 = c - h 0 * sig c := by
  simp [rr]

lemma rr3 (a b c : ℝ) : rr ![a, b, a] c 3 =
    (c - a * sig c - b * sig (c - a * sig c)) -
      a * sig (c - a * sig c - b * sig (c - a * sig c)) := by
  simp [rr]

lemma part1 : ∀ h : Fin 1 → ℝ, Straightforward h → ∑ i, h i < 2 := by
  intro h hS
  by_contra hlt
  simp only [not_lt, Fin.sum_univ_one] at hlt
  refine core h hS (by rw [Fin.sum_univ_one]; linarith) 1 one_ne_zero ?_
  rw [rr1, sig_of_ge le_rfl, abs_one, mul_one, abs_of_nonpos (by linarith)]
  linarith

lemma part2 : ∀ a b : ℝ, Straightforward ![a, b, a] → 2 * a + b < 8 := by
  intro a b hS
  by_contra hlt
  simp only [not_lt] at hlt
  have hsum : 0 < ∑ i, (![a, b, a] : Fin 3 → ℝ) i := by
    simp [Fin.sum_univ_three]; linarith
  rcases cover a b hlt with hB | ⟨ha0, hab⟩ | ⟨ha2, hb0, hba⟩
  · set M := 1 + |1 - a| + |(1 - a) * (1 - b)| with hM
    have hM1 : 1 ≤ M := by have := abs_nonneg (1 - a); have := abs_nonneg ((1 - a) * (1 - b)); linarith
    set c := 1 / M with hc
    have hcpos : 0 < c := by positivity
    have hMc : M * c = 1 := by rw [hc]; field_simp
    have hc1 : |c| ≤ 1 := by
      rw [abs_of_pos hcpos]; nlinarith
    have h1 : |(1 - a) * c| ≤ 1 := by
      rw [abs_mul, abs_of_pos hcpos]
      have : |1 - a| ≤ M := by have := abs_nonneg ((1 - a) * (1 - b)); linarith
      nlinarith
    have h2 : |(1 - a) * (1 - b) * c| ≤ 1 := by
      rw [abs_mul, abs_of_pos hcpos]
      have : |(1 - a) * (1 - b)| ≤ M := by have := abs_nonneg (1 - a); linarith
      nlinarith
    refine core _ hS hsum c hcpos.ne' ?_
    rw [rr3, sig_of_abs_le hc1]
    have e1' : c - a * c = (1 - a) * c := by ring
    rw [e1', sig_of_abs_le h1]
    have e2' : (1 - a) * c - b * ((1 - a) * c) = (1 - a) * (1 - b) * c := by ring
    rw [e2', sig_of_abs_le h2]
    have e3' : (1 - a) * (1 - b) * c - a * ((1 - a) * (1 - b) * c) =
        ((a - 1) ^ 2 * (1 - b)) * c := by ring
    rw [e3', abs_mul, abs_mul, abs_of_pos hcpos, abs_of_nonneg (sq_nonneg _), abs_sub_comm 1 b]
    nlinarith
  · refine core _ hS hsum (1 + a) (by linarith) ?_
    rw [rr3, sig_of_ge (by linarith)]
    have e1' : 1 + a - a * 1 = 1 := by ring
    rw [e1', sig_of_ge le_rfl, sig_of_le (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · refine core _ hS hsum 1 one_ne_zero ?_
    rw [rr3, sig_of_ge le_rfl, sig_of_le (by linarith), sig_of_le (by linarith)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

end OMA.X_arxiv_2309_09961

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961.main := by
  exact ⟨OMA.X_arxiv_2309_09961.part1, OMA.X_arxiv_2309_09961.part2⟩
