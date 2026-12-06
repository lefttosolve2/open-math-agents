import OMAReductions.R_Erdos982_erdos_982_R1_H2_R2

/-! In every nonempty set of vertices on one open side of a diameter,
a vertex minimizing the sum of squared distances has a unique distance to at least one endpoint.
The two distance images then satisfy the strict bound by induction. -/

-- Credit: @zy32tang

private theorem strictCardImagesOfUnique {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : α → γ) (C : Finset α) (hC : C.Nonempty)
    (hUnique : ∀ D : Finset α, D ⊆ C → D.Nonempty →
      ∃ j ∈ D, f j ∉ (D.erase j).image f ∨ g j ∉ (D.erase j).image g) :
    C.card < (C.image f).card + (C.image g).card := by
  revert hC hUnique
  refine Finset.strongInductionOn C ?_
  · intro C ih hC hUnique
    obtain ⟨j, hj, hLabel⟩ := hUnique C (Finset.Subset.refl C) hC
    have hEraseCard := Finset.card_erase_of_mem hj
    by_cases hErase : (C.erase j).Nonempty
    · have hEraseSubset := Finset.erase_subset j C
      have hSmaller := ih (C.erase j) (Finset.erase_ssubset hj) hErase
        (fun D hD => hUnique D (hD.trans hEraseSubset))
      have hf := Finset.card_le_card (Finset.image_subset_image (f := f) hEraseSubset)
      have hg := Finset.card_le_card (Finset.image_subset_image (f := g) hEraseSubset)
      rcases hLabel with hNew | hNew
      · have hImage : C.image f = insert (f j) ((C.erase j).image f) := by
          rw [← Finset.image_insert, Finset.insert_erase hj]
        have hGrow := congrArg Finset.card hImage
        rw [Finset.card_insert_of_notMem hNew] at hGrow
        omega
      · have hImage : C.image g = insert (g j) ((C.erase j).image g) := by
          rw [← Finset.image_insert, Finset.insert_erase hj]
        have hGrow := congrArg Finset.card hImage
        rw [Finset.card_insert_of_notMem hNew] at hGrow
        omega
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hErase
      rw [hEmpty, Finset.card_empty] at hEraseCard
      have hf := (hC.image f).card_pos
      have hg := (hC.image g).card_pos
      omega

open scoped EuclideanGeometry

namespace E982Proof

open EuclideanGeometry

private noncomputable abbrev planeOrientation : Orientation ℝ ℝ² (Fin 2) :=
  Module.Oriented.positiveOrientation

private theorem adjacentAngleSign {n : ℕ} [NeZero n] (p : Fin n → ℝ²)
    (hccw : IsCcwConvexPolygon p) (hn : 3 ≤ n) (i j : Fin n)
    (hi : j ≠ i) (hj : j ≠ finRotate n i) :
    (∡ (p i) (p (finRotate n i)) (p j)).sign = 1 := by
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.mp hn
  by_cases hilast : i = Fin.last (m + 2)
  · subst i
    rw [finRotate_last] at hj ⊢
    exact hccw.sign_oangle'' (Fin.pos_iff_ne_zero.mpr hj) (lt_of_le_of_ne (Fin.le_last _) hi)
  · have hir := lt_finRotate_of_ne_last hilast
    rcases lt_or_gt_of_ne hi with hji | hij
    · exact hccw.sign_oangle' hji hir
    · apply hccw.sign_oangle hir
      rw [Fin.lt_def, coe_finRotate_of_ne_last hilast]
      exact lt_of_le_of_ne (Nat.succ_le_of_lt (Fin.lt_def.mp hij))
        (fun he => hj (Fin.ext (he.symm.trans (coe_finRotate_of_ne_last hilast).symm)))

private theorem areaPosOfAngleSign (a b c : ℝ²) (h : (∡ a b c).sign = 1) :
    0 < planeOrientation.areaForm (a - b) (c - b) := by
  change (Real.Angle.sign ((Complex.arg (planeOrientation.kahler (a-b) (c-b))) :
    Real.Angle)) = 1 at h
  rw [Real.Angle.sign, Real.Angle.sin_coe, Complex.sin_arg, sign_eq_one_iff] at h
  have hIm := ((div_pos_iff.mp h).resolve_right
    (fun hc => (not_lt_of_ge (norm_nonneg _)) hc.2)).1
  simpa [Orientation.kahler_apply_apply, Complex.real_smul] using hIm

/-- The sum of the two adjacent edge functionals strictly exposes the vertex. -/
theorem vertexSupport {n : ℕ} [NeZero n] (p : Fin n → ℝ²)
    (hccw : IsCcwConvexPolygon p) (hn : 3 ≤ n) (i : Fin n) :
    ∃ ℓ : ℝ² →ₗ[ℝ] ℝ, ∀ j, j ≠ i → ℓ (p i) < ℓ (p j) := by
  let k := (finRotate n).symm i
  let l := finRotate n i
  have hki : finRotate n k = i := (finRotate n).apply_symm_apply i
  have hkl : k ≠ l := by
    intro h
    have ha := hccw.sign_oangle_finRotate hn k
    rw [hki] at ha
    simp [l, h] at ha
  let L₁ := planeOrientation.areaForm (p k - p i)
  let L₂ := planeOrientation.areaForm (p i - p l)
  have hL₁ : L₁ (p k - p i) = 0 := planeOrientation.areaForm_apply_self _
  have hL₂ : L₂ (p i - p l) = 0 := planeOrientation.areaForm_apply_self _
  have hleft (j : Fin n) (hji : j ≠ i) (hjk : j ≠ k) : 0 < L₁ (p j - p i) := by
    have h := adjacentAngleSign p hccw hn k j hjk (hki.symm ▸ hji)
    rw [hki] at h
    exact areaPosOfAngleSign _ _ _ h
  have hright (j : Fin n) (hji : j ≠ i) (hjl : j ≠ l) : 0 < L₂ (p j - p i) := by
    have h : 0 < L₂ (p j - p l) :=
      areaPosOfAngleSign _ _ _ (adjacentAngleSign p hccw hn i j hji hjl)
    rw [show p j - p l = (p j - p i) + (p i - p l) by abel, map_add] at h
    simpa only [hL₂, add_zero] using h
  refine ⟨L₁ + L₂, fun j hji => ?_⟩
  rw [← sub_pos, ← map_sub]
  change 0 < L₁ (p j - p i) + L₂ (p j - p i)
  by_cases hjk : j = k
  · have h := hright j hji (hjk ▸ hkl)
    rwa [hjk, hL₁, zero_add, ← hjk]
  · have h := hleft j hji hjk
    by_cases hjl : j = l
    · have hz : L₂ (p l - p i) = 0 := by
        rw [← neg_sub (p i) (p l), map_neg, hL₂, neg_zero]
      rwa [hjl, hz, add_zero, ← hjl]
    · exact add_pos h (hright j hji hjl)

end E982Proof

namespace E982Proof

open EuclideanGeometry

private theorem plane_gram (e w z : ℝ²) (horth : inner ℝ w e = 0) :
    (inner ℝ e z)^2 * inner ℝ w w + (inner ℝ w z)^2 * inner ℝ e e =
      inner ℝ e e * inner ℝ w w * ‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, starRingEnd_apply,
    star_trivial] at horth ⊢
  linear_combination
    (2 * (z 0 * e 0 + z 1 * e 1) * (z 0 * w 0 + z 1 * w 1) -
      (e 0 * w 0 + e 1 * w 1) * (z 0 * z 0 + z 1 * z 1)) * horth

private def blend (t : ℝ) (u v : ℝ²) : ℝ² := (1 - t) • u + t • v

private theorem inner_blend (e a u v : ℝ²) (t : ℝ) :
    inner ℝ e (blend t u v - a) =
      (1 - t) * inner ℝ e (u - a) + t * inner ℝ e (v - a) := by
  simp [blend, inner_sub_right, inner_add_right, real_inner_smul_right]
  ring

private theorem map_blend (L : ℝ² →ₗ[ℝ] ℝ) (t : ℝ) (u v : ℝ²) :
    L (blend t u v) = (1 - t) * L u + t * L v := by
  simp [blend, smul_eq_mul]

theorem diameterSideUniqueRadius {n : ℕ} (p : Fin n → ℝ²)
    (hinj : Function.Injective p)
    (hsupport : ∀ c, 3 ≤ n → ∃ L : ℝ² →ₗ[ℝ] ℝ, ∀ j, j ≠ c → L (p c) < L (p j))
    {a b : Fin n} (hab : a ≠ b)
    (hdiam : ∀ i j, dist (p i) (p j) ≤ dist (p a) (p b))
    (w : ℝ²) (C : Finset (Fin n)) (horth : inner ℝ w (p b - p a) = 0)
    (hne : C.Nonempty) (hside : ∀ j ∈ C, 0 < inner ℝ w (p j - p a)) :
    ∃ c ∈ C,
      (∀ j ∈ C, dist (p a) (p j) = dist (p a) (p c) → j = c) ∨
      (∀ j ∈ C, dist (p b) (p j) = dist (p b) (p c) → j = c) := by
  classical
  let e := p b - p a
  let E := inner ℝ e e
  let W := inner ℝ w w
  let X := fun z : ℝ² => inner ℝ e (z - p a)
  let Y := fun z : ℝ² => inner ℝ w (z - p a)
  let A := fun z : ℝ² => ‖z - p a‖^2
  let B := fun z : ℝ² => ‖z - p b‖^2
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image C (fun j => A (p j) + B (p j)) hne
  have hYc : 0 < Y (p c) := hside c hc
  have he : e ≠ 0 := sub_ne_zero.mpr (hinj.ne hab.symm)
  have hw : w ≠ 0 := by
    intro hh
    simp [Y, hh] at hYc
  have hE : 0 < E := real_inner_self_pos.mpr he
  have hW : 0 < W := real_inner_self_pos.mpr hw
  have hB (z : ℝ²) : B z = A z - 2 * X z + E := by
    have hs : z - p b = (z - p a) - e := by dsimp [e]; abel
    dsimp only [B, A, X, E]
    rw [hs, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm e]
  have hgramA (z : ℝ²) : (X z)^2 * W + (Y z)^2 * E = E * W * A z :=
    plane_gram e w (z - p a) horth
  have hgramB (z : ℝ²) : (X z - E)^2 * W + (Y z)^2 * E = E * W * B z := by
    have hs : z - p b = (z - p a) - e := by dsimp [e]; abel
    have hh := plane_gram e w (z - p b) horth
    have hx : inner ℝ e (z - p b) = X z - E := by rw [hs, inner_sub_right]
    have hy : inner ℝ w (z - p b) = Y z := by rw [hs, inner_sub_right, horth, sub_zero]
    simpa only [hx, hy] using hh
  have hcoord {z z' : ℝ²} (hx : X z = X z') (hy : Y z = Y z') : z = z' := by
    have hx0 : inner ℝ e (z - z') = 0 := by
      dsimp only [X] at hx
      simp only [inner_sub_right] at hx ⊢
      linarith
    have hy0 : inner ℝ w (z - z') = 0 := by
      dsimp only [Y] at hy
      simp only [inner_sub_right] at hy ⊢
      linarith
    have hh := plane_gram e w (z - z') horth
    rw [hx0, hy0, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul, zero_add] at hh
    have hn := (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero hE.ne' hW.ne')
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
  have hdistA (j) : A (p j) = (dist (p a) (p j))^2 := by
    rw [dist_comm (p a), dist_eq_norm]
  have hdistB (j) : B (p j) = (dist (p b) (p j))^2 := by
    rw [dist_comm (p b), dist_eq_norm]
  have hdistE : (dist (p a) (p b))^2 = E := by
    rw [dist_comm, dist_eq_norm]
    exact (real_inner_self_eq_norm_sq e).symm
  have hxrange (j) : 0 ≤ X (p j) ∧ X (p j) ≤ E := by
    have hAle : A (p j) ≤ E := by
      rw [hdistA, ← hdistE]
      exact pow_le_pow_left₀ dist_nonneg (hdiam a j) 2
    have hBle : B (p j) ≤ E := by
      rw [hdistB, ← hdistE]
      exact pow_le_pow_left₀ dist_nonneg (hdiam b j) 2
    have hA0 : 0 ≤ A (p j) := sq_nonneg _
    have hB0 : 0 ≤ B (p j) := sq_nonneg _
    constructor <;> linarith [hB (p j)]
  have hnotEqual (j : Fin n) (hj : j ∈ C) (hjc : j ≠ c)
      (hA : A (p j) = A (p c)) (hB' : B (p j) = B (p c)) : False := by
    have hx : X (p j) = X (p c) := by linarith [hB (p j), hB (p c)]
    have hh := hgramA (p j)
    rw [hx, hA] at hh
    have hsquare : (Y (p j))^2 = (Y (p c))^2 := by
      apply mul_right_cancel₀ hE.ne'
      linarith [hgramA (p c)]
    have hy : Y (p j) = Y (p c) := by
      have hjpos : 0 < Y (p j) := hside j hj
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h | h
      · exact h
      · linarith
    exact hjc (hinj (hcoord hx hy))
  refine ⟨c, hc, ?_⟩
  by_contra! h
  obtain ⟨u, hu, hAu, huc⟩ := h.1
  obtain ⟨v, hv, hBv, hvc⟩ := h.2
  have hAu' : A (p u) = A (p c) := by rw [hdistA, hdistA, hAu]
  have hBv' : B (p v) = B (p c) := by rw [hdistB, hdistB, hBv]
  have hBu : B (p c) < B (p u) := by
    have hh := hmin u hu
    rw [hAu'] at hh
    exact lt_of_le_of_ne (by linarith) fun heq => hnotEqual u hu huc hAu' heq.symm
  have hAv : A (p c) < A (p v) := by
    have hh := hmin v hv
    rw [hBv'] at hh
    exact lt_of_le_of_ne (by linarith) fun heq => hnotEqual v hv hvc heq.symm hBv'
  have hXu : X (p u) < X (p c) := by linarith [hB (p u), hB (p c)]
  have hXv : X (p c) < X (p v) := by linarith [hB (p v), hB (p c)]
  have hYu : Y (p c) < Y (p u) := by
    have hx2 := pow_lt_pow_left₀ hXu (hxrange u).1 (by decide : 2 ≠ 0)
    have hm := mul_lt_mul_of_pos_right hx2 hW
    have hh := hgramA (p u)
    rw [hAu'] at hh
    have ht : (Y (p c))^2 < (Y (p u))^2 := by
      by_contra! hle
      linarith [mul_le_mul_of_nonneg_right hle hE.le, hgramA (p c)]
    by_contra! hle
    exact ht.not_ge (pow_le_pow_left₀ (hside u hu).le hle 2)
  have hYv : Y (p c) < Y (p v) := by
    have hx : E - X (p v) < E - X (p c) := by linarith
    have hx2 := pow_lt_pow_left₀ hx (sub_nonneg.mpr (hxrange v).2) (by decide : 2 ≠ 0)
    have hx2' : (X (p v) - E)^2 < (X (p c) - E)^2 := by linarith only [hx2]
    have hm := mul_lt_mul_of_pos_right hx2' hW
    have hh := hgramB (p v)
    rw [hBv'] at hh
    have ht : (Y (p c))^2 < (Y (p v))^2 := by
      by_contra! hle
      linarith [mul_le_mul_of_nonneg_right hle hE.le, hgramB (p c)]
    by_contra! hle
    exact ht.not_ge (pow_le_pow_left₀ (hside v hv).le hle 2)
  have hca : c ≠ a := by
    rintro rfl
    simp [Y] at hYc
  have hcb : c ≠ b := by
    rintro rfl
    simp [Y, horth] at hYc
  have hn : 3 ≤ n := by
    have h : (2 : ℕ) < n := by
      by_contra! hh
      have ha := a.isLt
      have hb := b.isLt
      have hc := c.isLt
      have hab' := Fin.val_ne_of_ne hab
      have hca' := Fin.val_ne_of_ne hca
      have hcb' := Fin.val_ne_of_ne hcb
      omega
    omega
  obtain ⟨L, hL⟩ := hsupport c hn
  have hblendX (t : ℝ) (u v : ℝ²) :
      X (blend t u v) = (1 - t) * X u + t * X v :=
    inner_blend e (p a) u v t
  have hblendY (t : ℝ) (u v : ℝ²) :
      Y (blend t u v) = (1 - t) * Y u + t * Y v :=
    inner_blend w (p a) u v t
  let t := (X (p c) - X (p u)) / (X (p v) - X (p u))
  let s := X (p c) / E
  let U := blend t (p u) (p v)
  let V := blend s (p a) (p b)
  have hd : 0 < X (p v) - X (p u) := sub_pos.mpr (hXu.trans hXv)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hXu.le) hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hs0 : 0 ≤ s := div_nonneg (hxrange c).1 hE.le
  have hs1 : s ≤ 1 := (div_le_iff₀ hE).mpr (by simpa using (hxrange c).2)
  have hUX : X U = X (p c) := by
    rw [hblendX]
    have hh := div_mul_cancel₀ (X (p c) - X (p u)) hd.ne'
    change t * (X (p v) - X (p u)) = X (p c) - X (p u) at hh
    linarith only [hh]
  have hUY : Y (p c) < Y U := by
    rw [hblendY]
    have h₁ := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hYu.le)
    have h₂ := mul_nonneg ht0 (sub_nonneg.mpr hYv.le)
    by_cases hzero : t = 0
    · simp [hzero, hYu]
    · have h₃ := mul_pos (lt_of_le_of_ne ht0 (Ne.symm hzero)) (sub_pos.mpr hYv)
      linarith only [h₁, h₃]
  have hVX : X V = X (p c) := by
    have hax : X (p a) = 0 := by simp [X]
    have hbx : X (p b) = E := rfl
    rw [hblendX, hax, hbx, mul_zero, zero_add]
    exact div_mul_cancel₀ _ hE.ne'
  have hVY : Y V = 0 := by
    have hay : Y (p a) = 0 := by simp [Y]
    have hby : Y (p b) = 0 := horth
    simp [V, hblendY, hay, hby]
  have hblendL (r : ℝ) (z z' : ℝ²) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
      (hz : L (p c) < L z) (hz' : L (p c) < L z') :
      L (p c) < L (blend r z z') := by
    rw [map_blend]
    by_cases hzero : r = 0
    · simp [hzero, hz]
    · have h₁ := mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hz.le)
      have h₂ := mul_pos (lt_of_le_of_ne hr0 (Ne.symm hzero)) (sub_pos.mpr hz')
      linarith only [h₁, h₂]
  have hLU : L (p c) < L U := hblendL t _ _ ht0 ht1 (hL u huc) (hL v hvc)
  have hLV : L (p c) < L V := hblendL s _ _ hs0 hs1 (hL a hca.symm) (hL b hcb.symm)
  let r := Y (p c) / Y U
  have hYUp : 0 < Y U := hYc.trans hUY
  have hr0 : 0 ≤ r := div_nonneg hYc.le hYUp.le
  have hr1 : r ≤ 1 := (div_le_iff₀ hYUp).mpr (by simpa using hUY.le)
  have heq : blend r V U = p c := by
    apply hcoord
    · rw [hblendX, hVX, hUX]
      ring
    · rw [hblendY, hVY, mul_zero, zero_add]
      exact div_mul_cancel₀ _ hYUp.ne'
  exact (hblendL r _ _ hr0 hr1 hLV hLU).ne (congrArg L heq).symm

end E982Proof

theorem OMA.solution : OMA.R_Erdos982_erdos_982_R1_H2_R2.H1 := by
  classical
  intro n _ p injectivePolygon counterclockwise a b differentEndpoints diameter w C
    orthogonalSide nonemptyC onSide
  apply strictCardImagesOfUnique (fun j => dist (p a) (p j))
    (fun j => dist (p b) (p j)) C nonemptyC
  intro D subsetC nonemptyD
  obtain ⟨c, hc, uniqueA | uniqueB⟩ := E982Proof.diameterSideUniqueRadius p injectivePolygon
    (fun c hn => E982Proof.vertexSupport p counterclockwise hn c)
    differentEndpoints diameter w D orthogonalSide nonemptyD
    (fun j hj => onSide j (subsetC hj))
  · refine ⟨c, hc, Or.inl ?_⟩
    intro repeated
    obtain ⟨j, hj, equalRadius⟩ := Finset.mem_image.mp repeated
    obtain ⟨different, inD⟩ := Finset.mem_erase.mp hj
    exact different (uniqueA j inD equalRadius)
  · refine ⟨c, hc, Or.inr ?_⟩
    intro repeated
    obtain ⟨j, hj, equalRadius⟩ := Finset.mem_image.mp repeated
    obtain ⟨different, inD⟩ := Finset.mem_erase.mp hj
    exact different (uniqueB j inD equalRadius)
