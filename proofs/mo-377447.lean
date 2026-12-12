import OMAStatements.S_mo_377447

/-!
# Four collinear sites with no nearest feasible configuration

The three consecutive distances are 1, 2, 1. Positive outer radii force the
two inner radii to be strictly less than 1. No disk then covers the midpoint
of the middle edge. Moving each outer site outward by t allows radii t,1,1,t
and costs 2t. Hence the infimum is zero and is not attained.

The desk note #2396173 by @sturdy4days reports nonattainment for a different
configuration with positive infimum. Here the obstruction is at cost zero.
-/

namespace FourSites

open OMA.S_mo_377447

noncomputable def axis : ℝ →ᵃ[ℝ] Plane :=
  (LinearMap.toSpanSingleton ℝ Plane (PiLp.single 2 (0 : Fin 2) (1 : ℝ))).toAffineMap

lemma axis_dist (a b : ℝ) : dist (axis a) (axis b) = |a - b| := by
  let v : Plane := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  change dist (a • v) (b • v) = _
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  simp [v]

lemma axis_injective : Function.Injective axis := by
  intro a b h
  have := axis_dist a b
  rw [h, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at this
  exact this

variable {x : Fin 4 → ℝ} {i j a b : Fin 4}

def consecutive (i j : Fin 4) : Prop := i.val + 1 = j.val

lemma clear_iff (hx : StrictMono x) : Clear (axis ∘ x) i j ↔ consecutive i j := by
  constructor
  · rintro ⟨hij, h⟩
    by_contra hn
    unfold consecutive at hn
    let k : Fin 4 := ⟨i.val + 1, by omega⟩
    have hik : i < k := by change i.val < i.val + 1; omega
    have hkj : k < j := by change i.val + 1 < j.val; omega
    apply h k
    simp only [Function.comp_apply, ← image_openSegment ℝ axis, openSegment_eq_Ioo (hx hij)]
    exact ⟨x k, ⟨hx hik, hx hkj⟩, rfl⟩
  · intro hij
    unfold consecutive at hij
    have hlt : i < j := by omega
    refine ⟨hlt, fun k h => ?_⟩
    simp only [Function.comp_apply, ← image_openSegment ℝ axis, openSegment_eq_Ioo (hx hlt)] at h
    obtain ⟨u, hu, he⟩ := h
    have he' := axis_injective he
    rw [he'] at hu
    have := hx.lt_iff_lt.mp hu.1
    have := hx.lt_iff_lt.mp hu.2
    omega

lemma separate (hx : StrictMono x) (hij : consecutive i j) (hab : consecutive a b)
    (hne : i ≠ a ∨ j ≠ b) :
    Disjoint (openSegment ℝ (axis (x i)) (axis (x j)))
      (openSegment ℝ (axis (x a)) (axis (x b))) := by
  unfold consecutive at hij hab
  have hi : i < j := by omega
  have ha : a < b := by omega
  rw [← image_openSegment ℝ axis, ← image_openSegment ℝ axis, openSegment_eq_Ioo (hx hi),
    openSegment_eq_Ioo (hx ha), Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  have h := axis_injective he
  subst v
  have := hx.lt_iff_lt.mp (hu.1.trans hv.2)
  have := hx.lt_iff_lt.mp (hv.1.trans hu.2)
  omega

/-- Consecutive vertices admit their diameter circle as an empty circle. -/
lemma chain (hx : StrictMono x) : IsDelaunay (axis ∘ x) consecutive := by
  refine ⟨fun _ _ => (clear_iff hx).mpr, fun _ _ _ _ => separate hx,
    fun _ _ hc hn => (hn ((clear_iff hx).mp hc)).elim, ?_⟩
  intro i j hij
  unfold consecutive at hij
  have h := hx (show i < j by omega)
  refine ⟨axis ((x i + x j) / 2), ?_, ?_⟩
  · simp only [Function.comp_apply, axis_dist]
    rw [abs_of_nonpos (by linarith : x i - (x i + x j) / 2 ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ x j - (x i + x j) / 2)]
    ring
  · intro k
    simp only [Function.comp_apply, axis_dist]
    rw [abs_of_nonpos (by linarith : x i - (x i + x j) / 2 ≤ 0)]
    rcases le_or_gt k i with hk | hk
    · exact le_trans (by linarith [hx.monotone hk]) (neg_le_abs _)
    · exact le_trans (by linarith [hx.monotone (show j ≤ k by omega)]) (le_abs_self _)

lemma required (hx : StrictMono x) {E : Fin 4 → Fin 4 → Prop}
    (hE : IsDelaunay (axis ∘ x) E) (hij : consecutive i j) : E i j := by
  by_contra hn
  obtain ⟨a, b, hab, hd⟩ := hE.2.2.1 i j ((clear_iff hx).mpr hij) hn
  apply hd
  apply separate hx hij ((clear_iff hx).mp (hE.1 a b hab))
  by_cases h : i = a
  · subst a
    exact Or.inr (fun h => hn (h.symm ▸ hab))
  · exact Or.inl h

/-- An arbitrary point of the segment is covered by an endpoint disk
when the sum of the radii equals the length of the segment. -/
lemma cover {r : Fin 4 → ℝ} (h : x i ≤ x j) (hs : r i + r j = x j - x i)
    (z : Plane) (hz : z ∈ segment ℝ (axis (x i)) (axis (x j))) :
    ∃ k, dist z (axis (x k)) ≤ r k := by
  rw [← image_segment ℝ axis, segment_eq_Icc h] at hz
  obtain ⟨u, ⟨hl, hu⟩, rfl⟩ := hz
  by_cases hc : u - x i ≤ r i
  · exact ⟨i, by rw [axis_dist, abs_of_nonneg (sub_nonneg.mpr hl)]; exact hc⟩
  · exact ⟨j, by rw [axis_dist, abs_of_nonpos (sub_nonpos.mpr hu)]; linarith⟩

noncomputable def sites (t : ℝ) : Fin 4 → ℝ := ![-t, 1, 3, 4 + t]
noncomputable def radii (t : ℝ) : Fin 4 → ℝ := ![t, 1, 1, t]
noncomputable def row (t : ℝ) : Fin 4 → Plane := axis ∘ sites t

lemma ordered {t : ℝ} (ht : 0 ≤ t) : StrictMono (sites t) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change -t < 1
    linarith
  · change (1 : ℝ) < 3
    norm_num
  · change (3 : ℝ) < 4 + t
    linarith

lemma feasible_row {t : ℝ} (ht : 0 < t) : Feasible (row t) := by
  have hx := ordered ht.le
  have hsep : ∀ i j : Fin 4, i < j →
      radii t i + radii t j ≤ sites t j - sites t i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      norm_num [sites, radii] <;> linarith
  refine ⟨radii t, consecutive, ?_, ?_, chain hx, ?_⟩
  · intro i
    fin_cases i <;> norm_num [radii] <;> exact ht
  · intro i j hij
    simp only [row, Function.comp_apply, axis_dist]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [abs_sub_comm]
      exact le_trans (hsep i j h) (le_abs_self _)
    · rw [add_comm]
      exact le_trans (hsep j i h) (le_abs_self _)
  · intro i j hij z hz
    have he : radii t i + radii t j = sites t j - sites t i := by
      fin_cases i <;> fin_cases j <;> norm_num [consecutive] at hij <;>
        norm_num [sites, radii] <;> ring
    exact cover (hx ((clear_iff hx).mpr hij).1).le he z hz

lemma impossible : ¬ Feasible (row 0) := by
  rintro ⟨r, E, hr, hsep, hD, hcover⟩
  have h01 := hsep 0 1 (by decide)
  have h23 := hsep 2 3 (by decide)
  change r 0 + r 1 ≤ dist (axis (-0)) (axis 1) at h01
  change r 2 + r 3 ≤ dist (axis 3) (axis (4 + 0)) at h23
  norm_num [axis_dist] at h01 h23
  have hedge : E 1 2 := required (ordered (le_refl 0)) hD (by unfold consecutive; decide)
  have hm : axis 2 ∈ segment ℝ (row 0 1) (row 0 2) := by
    change axis 2 ∈ segment ℝ (axis 1) (axis 3)
    rw [← image_segment ℝ axis, segment_eq_Icc (by norm_num : (1 : ℝ) ≤ 3)]
    exact ⟨2, by norm_num, rfl⟩
  obtain ⟨k, hk⟩ := hcover 1 2 hedge (axis 2) hm
  fin_cases k <;> norm_num [row, sites, axis_dist] at hk <;>
    linarith! [hr 0, hr 1, hr 2, hr 3]

lemma row_cost {t : ℝ} (ht : 0 ≤ t) : cost (row 0) (row t) = 2 * t := by
  rw [cost, Fin.sum_univ_four]
  simp [row, sites, axis_dist, abs_of_nonneg ht]
  ring

end FourSites

open OMA.S_mo_377447 FourSites

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377447.main) := by
  intro h
  obtain ⟨x, hx, hmin⟩ := h 4 (row 0) (axis_injective.comp (ordered (le_refl 0)).injective)
  have hpos : 0 < cost (row 0) x := by
    by_contra! hn
    have hz : cost (row 0) x = 0 :=
      le_antisymm hn (Finset.sum_nonneg fun _ _ => dist_nonneg)
    unfold cost at hz
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => dist_nonneg)).mp hz
    have heq : row 0 = x := funext fun i => dist_eq_zero.mp (he i (Finset.mem_univ _))
    exact impossible (heq.symm ▸ hx)
  have ht : 0 < cost (row 0) x / 4 := by positivity
  have hle := hmin _ (feasible_row ht)
  rw [row_cost ht.le] at hle
  linarith
