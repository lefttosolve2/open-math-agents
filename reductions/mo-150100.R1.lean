import OMAStatements.S_mo_150100

-- Reduction mo-150100.R1 of Are planar Lipschitz curves countable unions of graphs?
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The image of the parameters `t ∈ [0, 1]` at which `γ` has a nonzero derivative is handled here.
For a dense sequence of directions `u n` and radii `r = 1 / (k + 1)`, the set of `t ∈ [0, 1]`
with `(s - t) * ⟪γ s - γ t, u n⟫ ≥ r * (s - t) ^ 2` for all `s ∈ [0, 1]` with `|s - t| < r` is
closed; on each of its pieces of length `r / 2` the projection `⟪γ ·, u n⟫` is strictly
monotone, so the compact image of the piece is a Borel set projecting injectively along `u n`.
If `γ' (t) = w ≠ 0` and `u n` is close to `w`, then `t` lies in such a set.

What remains are the two exceptional parameter sets, whose images are `H¹`-null:
* `H1`: the parameters where `γ` is not differentiable (a Lebesgue-null set, Rademacher);
* `H2`: the critical parameters, where `γ' (t) = 0`.
For each of them one needs countably many Borel subsets of the curve covering its image, each
projecting injectively in some direction.
-/

namespace OMA.R_mo_150100_R1

open Set

private theorem piece_injOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2))
    (r δ a : ℝ) (hδ : 0 < δ) (hr : 0 < r) :
    InjOn (fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ x u)
      (γ '' ({t ∈ Icc (0:ℝ) 1 | ∀ s ∈ Icc (0:ℝ) 1, |s - t| < r →
          δ * (s - t) ^ 2 ≤ (s - t) * inner ℝ (γ s - γ t) u} ∩ Icc a (a + r / 2))) := by
  rintro _ ⟨s, ⟨⟨hs, -⟩, hsa⟩, rfl⟩ _ ⟨t, ⟨⟨-, ht⟩, hta⟩, rfl⟩ heq
  have hst : |s - t| < r := by
    rw [abs_lt]; constructor <;> linarith [hsa.1, hsa.2, hta.1, hta.2]
  have h := ht s hs hst
  simp only at heq
  rw [inner_sub_left, heq, sub_self, mul_zero] at h
  have : (s - t) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have : s = t := by nlinarith [sq_nonneg (s - t)]
  rw [this]

private theorem piece_isClosed (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hc : ContinuousOn γ (Icc 0 1))
    (u : EuclideanSpace ℝ (Fin 2)) (r δ : ℝ) :
    IsClosed {t ∈ Icc (0:ℝ) 1 | ∀ s ∈ Icc (0:ℝ) 1, |s - t| < r →
          δ * (s - t) ^ 2 ≤ (s - t) * inner ℝ (γ s - γ t) u} := by
  have key : ∀ s ∈ Icc (0:ℝ) 1, IsClosed (Icc (0:ℝ) 1 ∩ {t | |s - t| < r →
          δ * (s - t) ^ 2 ≤ (s - t) * inner ℝ (γ s - γ t) u}) := by
    intro s hs
    have e : Icc (0:ℝ) 1 ∩ {t | |s - t| < r →
          δ * (s - t) ^ 2 ≤ (s - t) * inner ℝ (γ s - γ t) u} =
        (Icc (0:ℝ) 1 ∩ {t | r ≤ |s - t|}) ∪
        (Icc (0:ℝ) 1 ∩ (fun t => (s - t) * inner ℝ (γ s - γ t) u - δ * (s - t) ^ 2) ⁻¹' Ici 0) := by
      ext t
      simp only [mem_inter_iff, mem_setOf_eq, mem_union, mem_preimage, mem_Ici]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : |s - t| < r
        · right; exact ⟨h1, by linarith [h2 h]⟩
        · left; exact ⟨h1, not_lt.mp h⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, fun h => absurd h (not_lt.mpr h2)⟩
        · exact ⟨h1, fun _ => by linarith⟩
    rw [e]
    refine IsClosed.union (isClosed_Icc.inter (isClosed_le continuous_const (by fun_prop))) ?_
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc isClosed_Ici
    have hγ : ContinuousOn (fun t => inner ℝ (γ s - γ t) u) (Icc 0 1) :=
      (continuousOn_const.sub hc).inner continuousOn_const
    exact ((continuousOn_const.sub continuousOn_id).mul hγ).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
  have e2 : {t ∈ Icc (0:ℝ) 1 | ∀ s ∈ Icc (0:ℝ) 1, |s - t| < r →
          δ * (s - t) ^ 2 ≤ (s - t) * inner ℝ (γ s - γ t) u} =
      Icc (0:ℝ) 1 ∩ ⋂ s ∈ Icc (0:ℝ) 1, (Icc (0:ℝ) 1 ∩ {t | |s - t| < r →
          δ * (s - t) ^ 2 ≤ (s - t) * inner ℝ (γ s - γ t) u}) := by
    ext t
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun s hs => ⟨h1, h2 s hs⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun s hs => (h2 s hs).2⟩
  rw [e2]
  exact isClosed_Icc.inter (isClosed_biInter key)

private theorem piece_measurable (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hc : ContinuousOn γ (Icc 0 1)) (u : EuclideanSpace ℝ (Fin 2)) (r δ a : ℝ) :
    MeasurableSet (γ '' ({t ∈ Icc (0:ℝ) 1 | ∀ s ∈ Icc (0:ℝ) 1, |s - t| < r →
          δ * (s - t) ^ 2 ≤ (s - t) * inner ℝ (γ s - γ t) u} ∩ Icc a (a + r / 2))) := by
  have hK : IsCompact ({t ∈ Icc (0:ℝ) 1 | ∀ s ∈ Icc (0:ℝ) 1, |s - t| < r →
          δ * (s - t) ^ 2 ≤ (s - t) * inner ℝ (γ s - γ t) u} ∩ Icc a (a + r / 2)) :=
    (isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
      ((piece_isClosed γ hc u r δ).inter isClosed_Icc) (fun x hx => hx.1.1)
  exact (hK.image_of_continuousOn (hc.mono (fun x hx => hx.1.1))).isClosed.measurableSet

private theorem cover_point (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (w u : EuclideanSpace ℝ (Fin 2))
    (hw : HasDerivAt γ w t) (hw0 : w ≠ 0) (hu : dist u w < ‖w‖ / 2) :
    ∃ k : ℕ, ∀ s, |s - t| < 1 / ((k:ℝ) + 1) →
      1 / ((k:ℝ) + 1) * (s - t) ^ 2 ≤ (s - t) * inner ℝ (γ s - γ t) u := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hinner : ‖w‖ ^ 2 / 2 ≤ inner ℝ w u := by
    have h1 : inner ℝ w u = ‖w‖ ^ 2 + inner ℝ w (u - w) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have h2 : |inner ℝ w (u - w)| ≤ ‖w‖ * ‖u - w‖ := abs_real_inner_le_norm _ _
    rw [dist_eq_norm] at hu
    have h3 : ‖w‖ * ‖u - w‖ ≤ ‖w‖ * (‖w‖ / 2) := mul_le_mul_of_nonneg_left hu.le hwpos.le
    have := neg_abs_le (inner ℝ w (u - w))
    nlinarith
  set ε : ℝ := ‖w‖ ^ 2 / (4 * (‖u‖ + 1)) with hε
  have hεpos : 0 < ε := by positivity
  rw [hasDerivAt_iff_isLittleO] at hw
  have hev := hw.def hεpos
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ρ, hρ, hρev⟩ := hev
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hρ (by positivity : (0:ℝ) < ‖w‖ ^ 2 / 4))
  refine ⟨k, fun s hs => ?_⟩
  have hs' : dist s t < ρ := by
    rw [Real.dist_eq]; exact lt_of_lt_of_le hs (le_of_lt (lt_of_lt_of_le hk (min_le_left _ _)))
  have he := hρev hs'
  set e := γ s - γ t - (s - t) • w with he_def
  have hdecomp : γ s - γ t = (s - t) • w + e := by rw [he_def]; abel
  rw [Real.norm_eq_abs] at he
  have hie : |inner ℝ e u| ≤ ‖e‖ * ‖u‖ := abs_real_inner_le_norm _ _
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
  have key : (s - t) * inner ℝ (γ s - γ t) u =
      (s - t) ^ 2 * inner ℝ w u + (s - t) * inner ℝ e u := by
    rw [hdecomp, inner_add_left, inner_smul_left]; simp; ring
  rw [key]
  have hk2 : 1 / ((k:ℝ) + 1) ≤ ‖w‖ ^ 2 / 4 := le_of_lt (lt_of_lt_of_le hk (min_le_right _ _))
  have habs : |(s - t) * inner ℝ e u| ≤ (s - t) ^ 2 * (‖w‖ ^ 2 / 4) := by
    rw [abs_mul]
    have : ‖e‖ * ‖u‖ ≤ ε * |s - t| * ‖u‖ := mul_le_mul_of_nonneg_right he hu0
    have h5 : ε * ‖u‖ ≤ ‖w‖ ^ 2 / 4 := by
      rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ‖w‖]
    calc |s - t| * |inner ℝ e u| ≤ |s - t| * (ε * |s - t| * ‖u‖) :=
          mul_le_mul_of_nonneg_left (hie.trans this) (abs_nonneg _)
      _ = |s - t| ^ 2 * (ε * ‖u‖) := by ring
      _ ≤ |s - t| ^ 2 * (‖w‖ ^ 2 / 4) := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = (s - t) ^ 2 * (‖w‖ ^ 2 / 4) := by rw [sq_abs]
  have hsq : 0 ≤ (s - t) ^ 2 := sq_nonneg _
  have := neg_abs_le ((s - t) * inner ℝ e u)
  have h6 : (s - t) ^ 2 * (1 / ((k:ℝ) + 1)) ≤ (s - t) ^ 2 * (‖w‖ ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left hk2 hsq
  have h7 : (s - t) ^ 2 * (‖w‖ ^ 2 / 2) ≤ (s - t) ^ 2 * inner ℝ w u :=
    mul_le_mul_of_nonneg_left hinner hsq
  nlinarith

private theorem mod3_div3 (m c : ℕ) (hc : c < 3) : (3 * m + c) % 3 = c ∧ (3 * m + c) / 3 = m := by
  omega

/-- The image of the non-differentiability set of a Lipschitz curve is covered by countably many
Borel subsets of the curve, each of which projects injectively in some direction. -/
def H1 : Prop :=
  ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2),
    (∃ K : NNReal, LipschitzOnWith K γ (Set.Icc 0 1)) →
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (v : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, v i ≠ 0) ∧
      (∀ i, A i ⊆ γ '' Set.Icc 0 1) ∧
      γ '' {t ∈ Set.Icc (0:ℝ) 1 | ¬ DifferentiableAt ℝ γ t} ⊆ ⋃ i, A i ∧
      ∀ i, Set.InjOn (fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ x (v i)) (A i)

/-- The image of the critical set (where the derivative vanishes) of a Lipschitz curve is
covered by countably many Borel subsets of the curve, each of which projects injectively in some
direction. -/
def H2 : Prop :=
  ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2),
    (∃ K : NNReal, LipschitzOnWith K γ (Set.Icc 0 1)) →
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (v : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, v i ≠ 0) ∧
      (∀ i, A i ⊆ γ '' Set.Icc 0 1) ∧
      γ '' {t ∈ Set.Icc (0:ℝ) 1 | HasDerivAt γ 0 t} ⊆ ⋃ i, A i ∧
      ∀ i, Set.InjOn (fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ x (v i)) (A i)

theorem main : H1 → H2 → type_of% @OMA.S_mo_150100.main := by
  intro h1 h2 γ hγ
  obtain ⟨K, hK⟩ := hγ
  have hc : ContinuousOn γ (Icc 0 1) := hK.continuousOn
  obtain ⟨A1, v1, hA1m, hv1, hA1s, hA1c, hA1i⟩ := h1 γ ⟨K, hK⟩
  obtain ⟨A2, v2, hA2m, hv2, hA2s, hA2c, hA2i⟩ := h2 γ ⟨K, hK⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin 2))
  have he0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp at this
  -- the pieces of the good part
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Set (EuclideanSpace ℝ (Fin 2)), ∀ m, G m =
      if u m.unpair.1 = 0 then ∅ else
      γ '' ({t ∈ Icc (0:ℝ) 1 | ∀ s ∈ Icc (0:ℝ) 1, |s - t| < 1 / ((m.unpair.2.unpair.1 : ℝ) + 1) →
          1 / ((m.unpair.2.unpair.1 : ℝ) + 1) * (s - t) ^ 2 ≤
            (s - t) * inner ℝ (γ s - γ t) (u m.unpair.1)} ∩
        Icc ((m.unpair.2.unpair.2 : ℝ) * (1 / ((m.unpair.2.unpair.1 : ℝ) + 1) / 2))
          ((m.unpair.2.unpair.2 : ℝ) * (1 / ((m.unpair.2.unpair.1 : ℝ) + 1) / 2) +
            1 / ((m.unpair.2.unpair.1 : ℝ) + 1) / 2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨vG, hvG⟩ : ∃ vG : ℕ → EuclideanSpace ℝ (Fin 2), ∀ m, vG m =
      if u m.unpair.1 = 0 then EuclideanSpace.single 0 1 else u m.unpair.1 := ⟨_, fun _ => rfl⟩
  have hGm : ∀ m, MeasurableSet (G m) := by
    intro m; rw [hG m]; split_ifs
    · exact MeasurableSet.empty
    · exact piece_measurable γ hc _ _ _ _
  have hGs : ∀ m, G m ⊆ γ '' Icc 0 1 := by
    intro m; rw [hG m]; split_ifs
    · exact empty_subset _
    · exact image_mono (fun x hx => hx.1.1)
  have hvG0 : ∀ m, vG m ≠ 0 := by
    intro m; rw [hvG m]; split_ifs with h
    · exact he0
    · exact h
  have hGi : ∀ m, InjOn (fun x : EuclideanSpace ℝ (Fin 2) => inner ℝ x (vG m)) (G m) := by
    intro m; rw [hG m, hvG m]; split_ifs
    · exact injOn_empty _
    · exact piece_injOn γ _ _ _ _ (by positivity) (by positivity)
  refine ⟨fun i => if i % 3 = 0 then A1 (i / 3) else if i % 3 = 1 then A2 (i / 3) else G (i / 3),
    fun i => if i % 3 = 0 then v1 (i / 3) else if i % 3 = 1 then v2 (i / 3) else vG (i / 3),
    ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · exact hA1m _
    · exact hA2m _
    · exact hGm _
  · intro i; dsimp only; split_ifs
    · exact hv1 _
    · exact hv2 _
    · exact hvG0 _
  · apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      simp only [mem_iUnion]
      by_cases hd : DifferentiableAt ℝ γ t
      · have hw := hd.hasDerivAt
        by_cases hw0 : deriv γ t = 0
        · rw [hw0] at hw
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hA2c ⟨t, ⟨ht, hw⟩, rfl⟩)
          refine ⟨3 * i + 1, ?_⟩
          obtain ⟨h3, h4⟩ := mod3_div3 i 1 (by norm_num)
          simp only [h3, h4]; simpa using hi
        · have hwpos : 0 < ‖deriv γ t‖ := norm_pos_iff.mpr hw0
          obtain ⟨n, hn⟩ := hu.exists_dist_lt (deriv γ t) (half_pos hwpos)
          rw [dist_comm] at hn
          have hun : u n ≠ 0 := by
            intro h0
            rw [h0, dist_zero_left] at hn
            linarith
          obtain ⟨k, hk⟩ := cover_point γ t (deriv γ t) (u n) hw hw0 hn
          have hr : (0:ℝ) < 1 / ((k:ℝ) + 1) / 2 := by positivity
          set j := ⌊t / (1 / ((k:ℝ) + 1) / 2)⌋₊ with hj
          have hj1 : (j:ℝ) * (1 / ((k:ℝ) + 1) / 2) ≤ t := by
            have := Nat.floor_le (div_nonneg ht.1 hr.le)
            rw [← hj] at this
            rwa [le_div_iff₀ hr] at this
          have hj2 : t ≤ (j:ℝ) * (1 / ((k:ℝ) + 1) / 2) + 1 / ((k:ℝ) + 1) / 2 := by
            have := Nat.lt_floor_add_one (t / (1 / ((k:ℝ) + 1) / 2))
            rw [← hj, div_lt_iff₀ hr] at this
            linarith
          refine ⟨3 * Nat.pair n (Nat.pair k j) + 2, ?_⟩
          obtain ⟨h3, h4⟩ := mod3_div3 (Nat.pair n (Nat.pair k j)) 2 (by norm_num)
          simp only [h3, h4, show (2:ℕ) ≠ 0 from by norm_num, show (2:ℕ) ≠ 1 from by norm_num,
            if_false]
          rw [hG, if_neg (by simpa using hun)]
          simp only [Nat.unpair_pair]
          exact ⟨t, ⟨⟨ht, fun s _ hs => hk s hs⟩, hj1, hj2⟩, rfl⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hA1c ⟨t, ⟨ht, hd⟩, rfl⟩)
        refine ⟨3 * i, ?_⟩
        obtain ⟨h3, h4⟩ := mod3_div3 i 0 (by norm_num)
        simp only [Nat.add_zero] at h3 h4
        simp only [h3, h4]; simpa using hi
    · refine iUnion_subset fun i => ?_
      split_ifs
      · exact hA1s _
      · exact hA2s _
      · exact hGs _
  · intro i; dsimp only; split_ifs
    · exact hA1i _
    · exact hA2i _
    · exact hGi _

end OMA.R_mo_150100_R1
