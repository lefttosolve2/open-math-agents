import OMAStatements.S_mo_448883
import Mathlib

open Filter MeasureTheory
open scoped Topology

/-- Summable positive weights on the rationals. -/
noncomputable def OMA.c448883 (q : ℚ) : ℝ := (1 / 2 : ℝ) ^ Encodable.encode q

theorem OMA.c_summable448883 : Summable OMA.c448883 := summable_geometric_two_encode

theorem OMA.c_pos448883 (q : ℚ) : 0 < OMA.c448883 q := by
  unfold OMA.c448883
  positivity

/-- A kink at the rational `q`, normalized to vanish at `0`. -/
noncomputable def OMA.psi448883 (q : ℚ) (y : ℝ) : ℝ := |y - q| - |(q : ℝ)|

theorem OMA.psi_lip448883 (q : ℚ) (x y : ℝ) :
    |OMA.psi448883 q y - OMA.psi448883 q x| ≤ |y - x| := by
  unfold OMA.psi448883
  have h1 := abs_sub_abs_le_abs_sub (y - q) (x - q)
  have h2 := abs_sub_abs_le_abs_sub (x - q) (y - q)
  have e1 : y - q - (x - q) = y - x := by ring
  have e2 : x - q - (y - q) = -(y - x) := by ring
  rw [e1] at h1
  rw [e2, abs_neg] at h2
  rw [abs_le]
  constructor <;> linarith

theorem OMA.psi_bound448883 (q : ℚ) (y : ℝ) : |OMA.psi448883 q y| ≤ |y| := by
  have h := OMA.psi_lip448883 q 0 y
  have e : OMA.psi448883 q 0 = 0 := by
    unfold OMA.psi448883
    rw [zero_sub, abs_neg, sub_self]
  rw [e, sub_zero, sub_zero] at h
  exact h

/-- The weighted kinks, with the one at `x` (if `x` is rational) removed. -/
noncomputable def OMA.a448883 (x : ℝ) (q : ℚ) (y : ℝ) : ℝ :=
  if (q : ℝ) = x then 0 else OMA.c448883 q * OMA.psi448883 q y

theorem OMA.a_lip448883 (x : ℝ) (q : ℚ) (y z : ℝ) :
    |OMA.a448883 x q z - OMA.a448883 x q y| ≤ OMA.c448883 q * |z - y| := by
  unfold OMA.a448883
  split_ifs
  · rw [sub_zero, abs_zero]
    exact mul_nonneg (OMA.c_pos448883 q).le (abs_nonneg _)
  · rw [← mul_sub, abs_mul, abs_of_pos (OMA.c_pos448883 q)]
    exact mul_le_mul_of_nonneg_left (OMA.psi_lip448883 q y z) (OMA.c_pos448883 q).le

theorem OMA.a_summable448883 (x y : ℝ) : Summable (fun q => OMA.a448883 x q y) := by
  refine Summable.of_norm_bounded (g := fun q => OMA.c448883 q * |y|)
    (OMA.c_summable448883.mul_right _) (fun q => ?_)
  rw [Real.norm_eq_abs]
  unfold OMA.a448883
  split_ifs
  · rw [abs_zero]
    exact mul_nonneg (OMA.c_pos448883 q).le (abs_nonneg _)
  · rw [abs_mul, abs_of_pos (OMA.c_pos448883 q)]
    exact mul_le_mul_of_nonneg_left (OMA.psi_bound448883 q y) (OMA.c_pos448883 q).le

theorem OMA.slope_bound448883 (x : ℝ) (q : ℚ) (y : ℝ) :
    ‖slope (fun y => OMA.a448883 x q y) x y‖ ≤ OMA.c448883 q := by
  rw [Real.norm_eq_abs, slope_def_field, abs_div]
  have h := OMA.a_lip448883 x q x y
  by_cases hyx : y - x = 0
  · rw [hyx, abs_zero, div_zero]
    exact (OMA.c_pos448883 q).le
  · rw [div_le_iff₀ (abs_pos.2 hyx)]
    exact h

/-- With the kink at `x` removed, the series is differentiable at `x`, with derivative bounded by the
total weight. -/
theorem OMA.key448883 (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun y => ∑' q, OMA.a448883 x q y) d x ∧ |d| ≤ ∑' q, OMA.c448883 q := by
  have hterm : ∀ q : ℚ, ∃ g : ℝ, HasDerivAt (fun y => OMA.a448883 x q y) g x := by
    intro q
    by_cases hq : (q : ℝ) = x
    · refine ⟨0, ?_⟩
      have e : (fun y => OMA.a448883 x q y) = fun _ => (0 : ℝ) := by
        funext y
        unfold OMA.a448883
        rw [if_pos hq]
      rw [e]
      exact hasDerivAt_const x 0
    · have hne : x - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
      have h1 := (hasDerivAt_abs hne).comp x ((hasDerivAt_id' x).sub_const (q : ℝ))
      have h2 := (h1.sub_const |(q : ℝ)|).const_mul (OMA.c448883 q)
      refine ⟨OMA.c448883 q * ((SignType.sign (x - q) : ℝ) * 1), ?_⟩
      have e : (fun y => OMA.a448883 x q y)
          = fun y : ℝ => OMA.c448883 q * (|y - (q : ℝ)| - |(q : ℝ)|) := by
        funext y
        unfold OMA.a448883 OMA.psi448883
        rw [if_neg hq]
      rw [e]
      exact h2
  choose g hg using hterm
  refine ⟨∑' q, g q, ?_, ?_⟩
  · rw [hasDerivAt_iff_tendsto_slope]
    have hslope : slope (fun y => ∑' q, OMA.a448883 x q y) x
        = fun y => ∑' q, slope (fun y => OMA.a448883 x q y) x y := by
      funext y
      rw [slope_def_field]
      have h3 := ((OMA.a_summable448883 x y).hasSum.sub
        (OMA.a_summable448883 x x).hasSum).div_const (y - x)
      rw [← h3.tsum_eq]
      refine tsum_congr fun q => ?_
      rw [slope_def_field]
    rw [hslope]
    refine tendsto_tsum_of_dominated_convergence OMA.c_summable448883 (fun q => ?_) ?_
    · exact hasDerivAt_iff_tendsto_slope.1 (hg q)
    · exact Eventually.of_forall fun y q => OMA.slope_bound448883 x q y
  · have hgb : ∀ q, ‖g q‖ ≤ OMA.c448883 q := by
      intro q
      have ht := (hasDerivAt_iff_tendsto_slope.1 (hg q)).norm
      exact le_of_tendsto ht (Eventually.of_forall fun y => OMA.slope_bound448883 x q y)
    have h4 := tsum_of_norm_bounded OMA.c_summable448883.hasSum hgb
    rwa [Real.norm_eq_abs] at h4

/-- The example: a steep line plus all the weighted kinks. -/
noncomputable def OMA.f448883 (y : ℝ) : ℝ :=
  (1 + ∑' q, OMA.c448883 q) * y + ∑' q : ℚ, OMA.c448883 q * OMA.psi448883 q y

theorem OMA.irr448883 (x : ℝ) (hx : Irrational x) :
    DifferentiableAt ℝ OMA.f448883 x ∧ 1 ≤ deriv OMA.f448883 x := by
  obtain ⟨d, hd, hdb⟩ := OMA.key448883 x
  have e : (fun y => ∑' q, OMA.a448883 x q y)
      = fun y => ∑' q : ℚ, OMA.c448883 q * OMA.psi448883 q y := by
    funext y
    refine tsum_congr fun q => ?_
    unfold OMA.a448883
    rw [if_neg (fun h => hx ⟨q, h⟩)]
  rw [e] at hd
  have hf : HasDerivAt OMA.f448883 ((1 + ∑' q, OMA.c448883 q) * 1 + d) x :=
    ((hasDerivAt_id' x).const_mul (1 + ∑' q, OMA.c448883 q)).add hd
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.deriv]
  have h1 := (abs_le.1 hdb).1
  linarith

theorem OMA.rat448883 (r : ℚ) : deriv OMA.f448883 (r : ℝ) = 0 := by
  apply deriv_zero_of_not_differentiableAt
  intro hdiff
  obtain ⟨d, hd, -⟩ := OMA.key448883 (r : ℝ)
  have hsplit : ∀ y : ℝ, ∑' q : ℚ, OMA.c448883 q * OMA.psi448883 q y
      = OMA.c448883 r * OMA.psi448883 r y + ∑' q, OMA.a448883 (r : ℝ) q y := by
    intro y
    have hs : Summable (fun q : ℚ => OMA.c448883 q * OMA.psi448883 q y) := by
      refine Summable.of_norm_bounded (g := fun q => OMA.c448883 q * |y|)
        (OMA.c_summable448883.mul_right _) (fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (OMA.c_pos448883 q)]
      exact mul_le_mul_of_nonneg_left (OMA.psi_bound448883 q y) (OMA.c_pos448883 q).le
    rw [hs.tsum_eq_add_tsum_ite r]
    congr 1
    refine tsum_congr fun q => ?_
    unfold OMA.a448883
    by_cases hq : q = r
    · rw [if_pos hq, if_pos (by rw [hq])]
    · rw [if_neg hq, if_neg (fun h => hq (Rat.cast_injective h))]
  have hc : OMA.c448883 r ≠ 0 := (OMA.c_pos448883 r).ne'
  have hpsi : DifferentiableAt ℝ (fun y => OMA.psi448883 r y) (r : ℝ) := by
    have e : (fun y => OMA.psi448883 r y)
        = fun y => (OMA.f448883 y - (1 + ∑' q, OMA.c448883 q) * y
            - ∑' q, OMA.a448883 (r : ℝ) q y) / OMA.c448883 r := by
      funext y
      unfold OMA.f448883
      rw [hsplit y]
      field_simp
      ring
    rw [e]
    exact ((hdiff.sub ((differentiableAt_id).const_mul _)).sub hd.differentiableAt).div_const _
  have habs : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have h1 : DifferentiableAt ℝ (fun y => OMA.psi448883 r y + |(r : ℝ)|) ((0 : ℝ) + r) := by
      rw [zero_add]
      exact hpsi.add_const _
    have h2 : DifferentiableAt ℝ (fun t : ℝ => t + r) 0 := (differentiableAt_id).add_const _
    have h3 := DifferentiableAt.comp (0 : ℝ) h1 h2
    have e : (fun t : ℝ => |t|)
        = (fun y => OMA.psi448883 r y + |(r : ℝ)|) ∘ (fun t : ℝ => t + r) := by
      funext t
      unfold OMA.psi448883
      simp
    rw [e]
    exact h3
  exact not_differentiableAt_abs_zero habs

/-- A function that is at least `1` at irrationals and `0` at rationals is not of the first Baire
class. -/
theorem OMA.notBaire448883 (g : ℝ → ℝ) (h1 : ∀ x, Irrational x → 1 ≤ g x)
    (h0 : ∀ q : ℚ, g q = 0) : ¬ OMA.S_mo_448883.BaireOne g := by
  rintro ⟨u, hu, hlim⟩
  have hc : ∀ i : ℕ ⊕ ℕ, IsClosed (Sum.elim (fun N : ℕ => {x : ℝ | ∀ n, N ≤ n → 1 / 2 ≤ u n x})
      (fun N : ℕ => {x : ℝ | ∀ n, N ≤ n → u n x ≤ 1 / 2}) i) := by
    rintro (N | N)
    · show IsClosed {x : ℝ | ∀ n, N ≤ n → 1 / 2 ≤ u n x}
      have e : {x : ℝ | ∀ n, N ≤ n → 1 / 2 ≤ u n x}
          = ⋂ n, ⋂ (_ : N ≤ n), {x : ℝ | 1 / 2 ≤ u n x} := by
        ext x
        simp
      rw [e]
      exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le continuous_const (hu n)
    · show IsClosed {x : ℝ | ∀ n, N ≤ n → u n x ≤ 1 / 2}
      have e : {x : ℝ | ∀ n, N ≤ n → u n x ≤ 1 / 2}
          = ⋂ n, ⋂ (_ : N ≤ n), {x : ℝ | u n x ≤ 1 / 2} := by
        ext x
        simp
      rw [e]
      exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le (hu n) continuous_const
  have hU : ⋃ i : ℕ ⊕ ℕ, Sum.elim (fun N : ℕ => {x : ℝ | ∀ n, N ≤ n → 1 / 2 ≤ u n x})
      (fun N : ℕ => {x : ℝ | ∀ n, N ≤ n → u n x ≤ 1 / 2}) i = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    rw [Set.mem_iUnion]
    by_cases hx : Irrational x
    · have hev : ∀ᶠ n in atTop, 1 / 2 < u n x :=
        (hlim x).eventually (lt_mem_nhds (by linarith [h1 x hx]))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      exact ⟨Sum.inl N, fun n hn => (hN n hn).le⟩
    · have hq : ∃ q : ℚ, (q : ℝ) = x := by
        unfold Irrational at hx
        rw [not_not] at hx
        exact hx
      obtain ⟨q, rfl⟩ := hq
      have hev : ∀ᶠ n in atTop, u n (q : ℝ) < 1 / 2 :=
        (hlim (q : ℝ)).eventually (gt_mem_nhds (by rw [h0 q]; norm_num))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      exact ⟨Sum.inr N, fun n hn => (hN n hn).le⟩
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hc hU
  rcases i with N | N
  · obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior hi
    have hq2 : ∀ n, N ≤ n → 1 / 2 ≤ u n (q : ℝ) := interior_subset hq
    have h3 : (1 / 2 : ℝ) ≤ g q :=
      ge_of_tendsto (hlim (q : ℝ)) (eventually_atTop.2 ⟨N, hq2⟩)
    rw [h0 q] at h3
    norm_num at h3
  · obtain ⟨x, hxirr, hx⟩ := dense_irrational.exists_mem_open isOpen_interior hi
    have hx2 : ∀ n, N ≤ n → u n x ≤ 1 / 2 := interior_subset hx
    have h3 : g x ≤ 1 / 2 := le_of_tendsto (hlim x) (eventually_atTop.2 ⟨N, hx2⟩)
    have h4 := h1 x hxirr
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_448883.main := by
  refine ⟨fun f _ => measurable_deriv f, OMA.f448883, ?_, ?_⟩
  · have hnull : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
      (Set.countable_range _).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    exact (OMA.irr448883 x hx).1
  · exact OMA.notBaire448883 _ (fun x hx => (OMA.irr448883 x hx).2) OMA.rat448883
