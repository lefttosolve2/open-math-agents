import OMAStatements.S_mo_357839

/-!
# Disproof of Smoothness of solution map for PDE

Counterexample on `S¹ = ℝ / ℤ` with `α = 1/2`, `N = 1`, `m = 1`: `P(u) = u' + u ^ 3`.
For every `k ≥ 1`, `P` extends to a smooth map `C^{k,α}(S¹) → C^{k-1,α}(S¹)` (derivative plus
cube in the Banach algebra `C^{k-1,α}(S¹)`). By Picard-Lindelöf on a clamped vector field,
positive invariance of `[-M, M]`, IVT, and the maximum principle on `w²`, `u' + u³ = f` has
a unique 1-periodic `C¹` solution for every continuous 1-periodic `f`, bootstrapping to a
two-sided inverse `Q : C^∞(S¹) → C^∞(S¹)` with continuous extensions
`Q_k : C^{k,α}(S¹) → C^{k+1,α}(S¹)` inverting `P_{k+1}`. On constant functions,
`Q_0(s³ · 1)(0) = s`, so chain rule at `s = 0` refutes differentiability of `Q_0` at `0`.
-/

namespace MO357839Proof

open OMA.S_mo_357839 BoundedContinuousFunction Set Filter Topology

/-! ### 1. Basic properties of `HolderPer k α` -/

private def toSub {k : ℕ} {α : ℝ} (u : HolderPer k α) : ↥(HolderPerSubmodule k α) := u

private lemma norm_eq_ambient {k : ℕ} {α : ℝ} (u : HolderPer k α) :
    ‖u‖ = ‖(toSub u).1‖ := rfl

private lemma holderPer_iteratedDeriv {k : ℕ} {α : ℝ} (u : HolderPer k α) :
    ∀ (j : ℕ) (hj : j ≤ k) (x : ℝ),
      (toSub u).1.1 ⟨j, Nat.lt_succ_of_le hj⟩ x = iteratedDeriv j (valFun u) x := by
  intro j
  induction j with
  | zero =>
    intro _ x
    simp [valFun, toSub, iteratedDeriv_zero]
  | succ j ih =>
    intro hj x
    have hj' : j < k := hj
    have hfun : iteratedDeriv j (valFun u) =
        fun t => (toSub u).1.1 ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj')⟩ t := by
      ext t
      exact (ih (Nat.le_of_lt hj') t).symm
    rw [iteratedDeriv_succ, hfun]
    have hd : HasDerivAt ((toSub u).1.1 ⟨j, Nat.lt_succ_of_le (Nat.le_of_lt hj')⟩)
        ((toSub u).1.1 ⟨j + 1, Nat.lt_succ_of_le hj⟩ x) x := (toSub u).2.1 ⟨j, hj'⟩ x
    exact hd.deriv.symm

private lemma valFun_injective {k : ℕ} {α : ℝ} :
    Function.Injective (valFun (k := k) (α := α)) := by
  intro u v huv
  change toSub u = toSub v
  apply Subtype.ext
  apply Prod.ext
  · funext j
    ext x
    have h1 := holderPer_iteratedDeriv u j.1 (Nat.le_of_lt_succ j.2) x
    have h2 := holderPer_iteratedDeriv v j.1 (Nat.le_of_lt_succ j.2) x
    rw [h1, h2, huv]
  · ext p
    have h1 := (toSub u).2.2.2 p
    have h2 := (toSub v).2.2.2 p
    have hl1 : (toSub u).1.1 (Fin.last k) p.1.1 = (toSub v).1.1 (Fin.last k) p.1.1 := by
      have a := holderPer_iteratedDeriv u k le_rfl p.1.1
      have b := holderPer_iteratedDeriv v k le_rfl p.1.1
      rw [huv] at a
      exact a.trans b.symm
    have hl2 : (toSub u).1.1 (Fin.last k) p.1.2 = (toSub v).1.1 (Fin.last k) p.1.2 := by
      have a := holderPer_iteratedDeriv u k le_rfl p.1.2
      have b := holderPer_iteratedDeriv v k le_rfl p.1.2
      rw [huv] at a
      exact a.trans b.symm
    rw [h1, h2, hl1, hl2]

private lemma valFun_add {k : ℕ} {α : ℝ} (u v : HolderPer k α) (x : ℝ) :
    valFun (u + v) x = valFun u x + valFun v x := rfl

private lemma valFun_sub {k : ℕ} {α : ℝ} (u v : HolderPer k α) (x : ℝ) :
    valFun (u - v) x = valFun u x - valFun v x := rfl

private lemma valFun_smul {k : ℕ} {α : ℝ} (c : ℝ) (u : HolderPer k α) (x : ℝ) :
    valFun (c • u) x = c * valFun u x := rfl

private lemma abs_deriv_le_norm {k : ℕ} {α : ℝ} (u : HolderPer k α) (j : Fin (k + 1)) (x : ℝ) :
    |(toSub u).1.1 j x| ≤ ‖u‖ := by
  rw [norm_eq_ambient, Prod.norm_def, ← Real.norm_eq_abs]
  have h1 : ‖(toSub u).1.1 j x‖ ≤ ‖(toSub u).1.1 j‖ := norm_coe_le_norm ((toSub u).1.1 j) x
  have h2 : ‖(toSub u).1.1 j‖ ≤ ‖(toSub u).1.1‖ := norm_le_pi_norm (toSub u).1.1 j
  exact h1.trans (h2.trans (le_max_left _ _))

private lemma abs_quot_le_norm {k : ℕ} {α : ℝ} (u : HolderPer k α)
    (p : { p : ℝ × ℝ // p.1 ≠ p.2 }) :
    |(toSub u).1.2 p| ≤ ‖u‖ := by
  rw [norm_eq_ambient, Prod.norm_def, ← Real.norm_eq_abs]
  have h1 : ‖(toSub u).1.2 p‖ ≤ ‖(toSub u).1.2‖ := norm_coe_le_norm (toSub u).1.2 p
  exact h1.trans (le_max_right _ _)

private lemma norm_holderPer_le {k : ℕ} {α : ℝ} (u : HolderPer k α) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ (j : Fin (k + 1)) (x : ℝ), |(toSub u).1.1 j x| ≤ C)
    (h2 : ∀ p : { p : ℝ × ℝ // p.1 ≠ p.2 }, |(toSub u).1.2 p| ≤ C) :
    ‖u‖ ≤ C := by
  rw [norm_eq_ambient, Prod.norm_def]
  apply max_le
  · rw [pi_norm_le_iff_of_nonneg hC]
    intro j
    rw [BoundedContinuousFunction.norm_le hC]
    intro x
    rw [Real.norm_eq_abs]
    exact h1 j x
  · rw [BoundedContinuousFunction.norm_le hC]
    intro p
    rw [Real.norm_eq_abs]
    exact h2 p

private def derivAt {k : ℕ} {α : ℝ} (u : HolderPer k α) (i : ℕ) : ℝ → ℝ :=
  if h : i ≤ k then (toSub u).1.1 ⟨i, Nat.lt_succ_of_le h⟩ else 0

private lemma continuous_derivAt {k : ℕ} {α : ℝ} (u : HolderPer k α) (i : ℕ) :
    Continuous (derivAt u i) := by
  unfold derivAt
  split_ifs with h
  · exact ((toSub u).1.1 ⟨i, Nat.lt_succ_of_le h⟩).continuous
  · exact continuous_const

private lemma abs_derivAt_le {k : ℕ} {α : ℝ} (u : HolderPer k α) (i : ℕ) (x : ℝ) :
    |derivAt u i x| ≤ ‖u‖ := by
  unfold derivAt
  split_ifs with h
  · exact abs_deriv_le_norm u ⟨i, Nat.lt_succ_of_le h⟩ x
  · simp [norm_nonneg]

private lemma hasDerivAt_derivAt {k : ℕ} {α : ℝ} (u : HolderPer k α) {i : ℕ} (hi : i < k)
    (x : ℝ) : HasDerivAt (derivAt u i) (derivAt u (i + 1) x) x := by
  have hi1 : i ≤ k := Nat.le_of_lt hi
  have hi2 : i + 1 ≤ k := hi
  have hf : derivAt u i = (toSub u).1.1 ⟨i, Nat.lt_succ_of_le hi1⟩ := by
    ext t; simp [derivAt, hi1]
  have hv : derivAt u (i + 1) x = (toSub u).1.1 ⟨i + 1, Nat.lt_succ_of_le hi2⟩ x := by
    simp [derivAt, hi2]
  rw [hf, hv]
  exact (toSub u).2.1 ⟨i, hi⟩ x

/-! ### 2. Hölder difference quotient helpers -/

private noncomputable def holderQuot (g : ℝ → ℝ) (α : ℝ)
    (p : { p : ℝ × ℝ // p.1 ≠ p.2 }) : ℝ :=
  (g p.1.1 - g p.1.2) / |p.1.1 - p.1.2| ^ α

private lemma continuous_holderQuot {g : ℝ → ℝ} (hg : Continuous g) (α : ℝ) :
    Continuous (holderQuot g α) := by
  unfold holderQuot
  apply Continuous.div
  · exact (hg.comp (continuous_fst.comp continuous_subtype_val)).sub
      (hg.comp (continuous_snd.comp continuous_subtype_val))
  · exact (((continuous_fst.comp continuous_subtype_val).sub
      (continuous_snd.comp continuous_subtype_val)).abs).rpow_const (fun p => Or.inl
      (abs_ne_zero.mpr (sub_ne_zero.mpr p.2)))
  · intro p
    exact ne_of_gt (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr p.2)) α)

private lemma abs_holderQuot_le_of_hasDeriv {g g' : ℝ → ℝ} {α C0 C1 : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hd : ∀ x, HasDerivAt g (g' x) x)
    (hb0 : ∀ x, |g x| ≤ C0) (hb1 : ∀ x, |g' x| ≤ C1)
    (p : { p : ℝ × ℝ // p.1 ≠ p.2 }) :
    |holderQuot g α p| ≤ max C1 (2 * C0) := by
  unfold holderQuot
  set x := p.1.1
  set y := p.1.2
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr p.2
  have hd_pos : 0 < |x - y| := abs_pos.mpr hxy
  have hr_pos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos hd_pos α
  rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
  by_cases hle : |x - y| ≤ 1
  · have hmvt : ‖g x - g y‖ ≤ C1 * ‖x - y‖ := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (f' := g') (s := univ) (C := C1)
        (fun t _ => (hd t).hasDerivWithinAt)
        (fun t _ => by rw [Real.norm_eq_abs]; exact hb1 t)
        convex_univ (mem_univ y) (mem_univ x)
      simpa using h
    have hpow : |x - y| ≤ |x - y| ^ α := by
      have := Real.rpow_le_rpow_of_exponent_ge hd_pos hle (le_of_lt hα1)
      simpa using this
    have h1 : |g x - g y| ≤ C1 * |x - y| := by simpa [Real.norm_eq_abs] using hmvt
    have h2 : C1 * |x - y| ≤ C1 * |x - y| ^ α := mul_le_mul_of_nonneg_left hpow hC1
    have h3 : C1 * |x - y| ^ α ≤ max C1 (2 * C0) * |x - y| ^ α :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hr_pos)
    exact h1.trans (h2.trans h3)
  · push Not at hle
    have hpow : 1 ≤ |x - y| ^ α := Real.one_le_rpow (le_of_lt hle) (le_of_lt hα0)
    have h1 : |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
    have h2 : |g x| + |g y| ≤ 2 * C0 := by linarith [hb0 x, hb0 y]
    have h3 : 2 * C0 ≤ max C1 (2 * C0) := le_max_right _ _
    have h4 : max C1 (2 * C0) ≤ max C1 (2 * C0) * |x - y| ^ α := by
      have hmax0 : 0 ≤ max C1 (2 * C0) := le_trans hC1 (le_max_left _ _)
      nlinarith
    exact h1.trans (h2.trans (h3.trans h4))

private lemma abs_holderQuot_deriv_le {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u : HolderPer k α) (j : Fin (k + 1)) (p : { p : ℝ × ℝ // p.1 ≠ p.2 }) :
    |holderQuot ((toSub u).1.1 j) α p| ≤ 2 * ‖u‖ := by
  by_cases hlast : j.1 = k
  · have hj : j = Fin.last k := Fin.ext hlast
    rw [hj]
    have heq : holderQuot ((toSub u).1.1 (Fin.last k)) α p = (toSub u).1.2 p :=
      ((toSub u).2.2.2 p).symm
    rw [heq]
    have h := abs_quot_le_norm u p
    linarith [norm_nonneg u]
  · have hlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2) hlast
    have hd : ∀ x, HasDerivAt ((toSub u).1.1 j)
        ((toSub u).1.1 ⟨j.1 + 1, Nat.succ_lt_succ hlt⟩ x) x := by
      intro x
      exact (toSub u).2.1 ⟨j.1, hlt⟩ x
    have h := abs_holderQuot_le_of_hasDeriv hα0 hα1 (norm_nonneg u) (norm_nonneg u)
      hd (abs_deriv_le_norm u j) (abs_deriv_le_norm u ⟨j.1 + 1, Nat.succ_lt_succ hlt⟩) p
    have hmax : max ‖u‖ (2 * ‖u‖) ≤ 2 * ‖u‖ := max_le (by linarith [norm_nonneg u]) le_rfl
    exact h.trans hmax

private lemma abs_holderQuot_derivAt_le {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u : HolderPer k α) (i : ℕ) (p : { p : ℝ × ℝ // p.1 ≠ p.2 }) :
    |holderQuot (derivAt u i) α p| ≤ 2 * ‖u‖ := by
  unfold derivAt
  split_ifs with h
  · exact abs_holderQuot_deriv_le hα0 hα1 u ⟨i, Nat.lt_succ_of_le h⟩ p
  · simp [holderQuot, norm_nonneg]

private lemma periodic_bounded {g : ℝ → ℝ} (hg : Continuous g) (hper : ∀ x, g (x + 1) = g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hg.abs.continuousOn
  refine ⟨|g t₀|, abs_nonneg _, fun x => ?_⟩
  have hshift : ∀ n : ℤ, g (x - n) = g x := by
    intro n
    have hadd : ∀ m : ℤ, ∀ y : ℝ, g (y + m) = g y := by
      intro m
      induction m using Int.induction_on with
      | zero => intro y; simp
      | succ j ih =>
        intro y
        have : y + ((j : ℤ) + 1 : ℤ) = (y + (j : ℤ)) + 1 := by push_cast; ring
        rw [this, hper, ih]
      | pred j ih =>
        intro y
        have : y + (-(j : ℤ) - 1 : ℤ) + 1 = y + (-(j : ℤ) : ℤ) := by push_cast; ring
        rw [← hper, this, ih]
    simpa [sub_eq_add_neg] using hadd (-n) x
  have hmem : x - (⌊x⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
  rw [← hshift ⌊x⌋]
  exact ht₀ hmem

private lemma hasDerivAt_periodic {g g' : ℝ → ℝ} (hper : ∀ x, g (x + 1) = g x)
    (hd : ∀ x, HasDerivAt g (g' x) x) :
    ∀ x, g' (x + 1) = g' x := by
  intro x
  have h1 : HasDerivAt (fun t => g (t + 1)) (g' (x + 1)) x := by
    simpa using (hd (x + 1)).comp_add_const x (1 : ℝ)
  have h2 : (fun t => g (t + 1)) = g := funext hper
  rw [h2] at h1
  exact h1.unique (hd x)

/-! ### 3. Continuous linear operators and Banach algebra structure on `HolderPer` -/

private noncomputable def derivOpFun {k : ℕ} {α : ℝ} (hk : 1 ≤ k) (u : HolderPer k α) :
    HolderPer (k - 1) α :=
  ⟨(fun j => (toSub u).1.1 ⟨j.1 + 1, by omega⟩, (toSub u).1.2), by
    refine ⟨fun j x => ?_, fun x => ?_, fun p => ?_⟩
    · exact (toSub u).2.1 ⟨j.1 + 1, by omega⟩ x
    · exact hasDerivAt_periodic (toSub u).2.2.1 ((toSub u).2.1 ⟨0, by omega⟩) x
    · have h := (toSub u).2.2.2 p
      have hlast : (⟨(Fin.last (k - 1)).1 + 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [← hlast] at h
      exact h⟩

private noncomputable def derivOp (k : ℕ) (α : ℝ) (hk : 1 ≤ k) :
    HolderPer k α →L[ℝ] HolderPer (k - 1) α :=
  LinearMap.mkContinuous
    { toFun := derivOpFun hk
      map_add' := fun u v => by apply valFun_injective; ext x; rfl
      map_smul' := fun c u => by apply valFun_injective; ext x; rfl }
    1 (fun u => by
      rw [one_mul]
      refine norm_holderPer_le _ (norm_nonneg u) (fun j x => ?_) (fun p => ?_)
      · exact abs_deriv_le_norm u ⟨j.1 + 1, by omega⟩ x
      · exact abs_quot_le_norm u p)

private noncomputable def embedOpFun {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 1 ≤ k)
    (u : HolderPer k α) : HolderPer (k - 1) α :=
  ⟨(fun j => (toSub u).1.1 ⟨j.1, by omega⟩,
    ofNormedAddCommGroup
      (holderQuot ((toSub u).1.1 ⟨k - 1, by omega⟩) α)
      (continuous_holderQuot ((toSub u).1.1 ⟨k - 1, by omega⟩).continuous α)
      (2 * ‖u‖)
      (fun p => by
        rw [Real.norm_eq_abs]
        exact abs_holderQuot_deriv_le hα0 hα1 u ⟨k - 1, by omega⟩ p)),
   ⟨fun j x => (toSub u).2.1 ⟨j.1, by omega⟩ x,
    fun x => (toSub u).2.2.1 x,
    fun _ => rfl⟩⟩

private noncomputable def embedOp (k : ℕ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hk : 1 ≤ k) :
    HolderPer k α →L[ℝ] HolderPer (k - 1) α :=
  LinearMap.mkContinuous
    { toFun := embedOpFun hα0 hα1 hk
      map_add' := fun u v => by apply valFun_injective; ext x; rfl
      map_smul' := fun c u => by apply valFun_injective; ext x; rfl }
    2 (fun u => by
      refine norm_holderPer_le _ (by positivity) (fun j x => ?_) (fun p => ?_)
      · change |(toSub u).1.1 ⟨j.1, by omega⟩ x| ≤ 2 * ‖u‖
        have h := abs_deriv_le_norm u ⟨j.1, by omega⟩ x
        linarith [norm_nonneg u]
      · exact abs_holderQuot_deriv_le hα0 hα1 u ⟨k - 1, by omega⟩ p)

private def prodDerivFun {k : ℕ} {α : ℝ} (u v : HolderPer k α) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1),
    (Nat.choose m i : ℝ) * derivAt u i x * derivAt v (m - i) x

private lemma hasDerivAt_prodDerivFun {k : ℕ} {α : ℝ} (u v : HolderPer k α)
    (m : Fin k) (x : ℝ) :
    HasDerivAt (prodDerivFun u v m.1) (prodDerivFun u v (m.1 + 1) x) x := by
  have hsum : HasDerivAt (prodDerivFun u v m.1)
      (∑ i ∈ Finset.range (m.1 + 1),
        ((Nat.choose m.1 i : ℝ) * derivAt u (i + 1) x * derivAt v (m.1 - i) x +
         (Nat.choose m.1 i : ℝ) * derivAt u i x * derivAt v (m.1 - i + 1) x)) x := by
    unfold prodDerivFun
    refine HasDerivAt.fun_sum (fun i hi => ?_)
    have hi_le : i ≤ m.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hu : HasDerivAt (derivAt u i) (derivAt u (i + 1) x) x :=
      hasDerivAt_derivAt u (by omega) x
    have hv : HasDerivAt (derivAt v (m.1 - i)) (derivAt v (m.1 - i + 1) x) x :=
      hasDerivAt_derivAt v (by omega) x
    have hprod := (hu.const_mul (Nat.choose m.1 i : ℝ)).fun_mul hv
    simpa [mul_assoc] using hprod
  convert hsum using 1
  unfold prodDerivFun
  rw [Finset.sum_add_distrib, Finset.sum_range_succ']
  have hsplit :
      (∑ i ∈ Finset.range (m.1 + 1),
        (Nat.choose (m.1 + 1) (i + 1) : ℝ) * derivAt u (i + 1) x *
          derivAt v (m.1 + 1 - (i + 1)) x) =
      (∑ i ∈ Finset.range (m.1 + 1),
        (Nat.choose m.1 i : ℝ) * derivAt u (i + 1) x * derivAt v (m.1 - i) x) +
      (∑ i ∈ Finset.range (m.1 + 1),
        (Nat.choose m.1 (i + 1) : ℝ) * derivAt u (i + 1) x * derivAt v (m.1 - i) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hch : (Nat.choose (m.1 + 1) (i + 1) : ℝ) =
        (Nat.choose m.1 i : ℝ) + (Nat.choose m.1 (i + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m.1 i
    have hsub : m.1 + 1 - (i + 1) = m.1 - i := by omega
    rw [hsub, hch]
    ring
  rw [hsplit, add_assoc]
  congr 1
  rw [Finset.sum_range_succ]
  have hzero : (Nat.choose m.1 (m.1 + 1) : ℝ) = 0 := by
    exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m.1)
  rw [hzero, zero_mul, zero_mul, add_zero]
  rw [Finset.sum_range_succ']
  congr 1
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_lt : i < m.1 := Finset.mem_range.mp hi
    have hsub : m.1 - (i + 1) + 1 = m.1 - i := by omega
    rw [hsub]
  · simp

private lemma sum_choose_le_pow (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ)) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

private lemma abs_prodDerivFun_le {k : ℕ} {α : ℝ} (u v : HolderPer k α)
    (m : Fin (k + 1)) (x : ℝ) :
    |prodDerivFun u v m.1 x| ≤ (2 : ℝ) ^ (k + 2) * ‖u‖ * ‖v‖ := by
  unfold prodDerivFun
  calc |∑ i ∈ Finset.range (m.1 + 1), (Nat.choose m.1 i : ℝ) *
        derivAt u i x * derivAt v (m.1 - i) x|
      ≤ ∑ i ∈ Finset.range (m.1 + 1), |(Nat.choose m.1 i : ℝ) *
        derivAt u i x * derivAt v (m.1 - i) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m.1 + 1), (Nat.choose m.1 i : ℝ) * (‖u‖ * ‖v‖) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (abs_derivAt_le u i x) (abs_derivAt_le v (m.1 - i) x)
            (abs_nonneg _) (norm_nonneg u))
          (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ m.1 * (‖u‖ * ‖v‖) := by
        rw [← Finset.sum_mul, sum_choose_le_pow]
    _ ≤ (2 : ℝ) ^ (k + 2) * (‖u‖ * ‖v‖) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (2 : ℝ) ^ (k + 2) * ‖u‖ * ‖v‖ := by ring

private lemma abs_holderQuot_prodDerivFun_le {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u v : HolderPer k α) (p : { p : ℝ × ℝ // p.1 ≠ p.2 }) :
    |holderQuot (prodDerivFun u v k) α p| ≤ (2 : ℝ) ^ (k + 2) * ‖u‖ * ‖v‖ := by
  unfold holderQuot prodDerivFun
  have hd_pos : 0 < |p.1.1 - p.1.2| ^ α :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr p.2)) α
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  calc |∑ i ∈ Finset.range (k + 1),
        ((Nat.choose k i : ℝ) * derivAt u i p.1.1 * derivAt v (k - i) p.1.1 -
         (Nat.choose k i : ℝ) * derivAt u i p.1.2 * derivAt v (k - i) p.1.2) /
          |p.1.1 - p.1.2| ^ α|
      ≤ ∑ i ∈ Finset.range (k + 1),
        |((Nat.choose k i : ℝ) * derivAt u i p.1.1 * derivAt v (k - i) p.1.1 -
          (Nat.choose k i : ℝ) * derivAt u i p.1.2 * derivAt v (k - i) p.1.2) /
          |p.1.1 - p.1.2| ^ α| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * (4 * ‖u‖ * ‖v‖) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        set c : ℝ := (Nat.choose k i : ℝ)
        set ux := derivAt u i p.1.1
        set uy := derivAt u i p.1.2
        set vx := derivAt v (k - i) p.1.1
        set vy := derivAt v (k - i) p.1.2
        set d := |p.1.1 - p.1.2| ^ α
        have hident : (c * ux * vx - c * uy * vy) / d =
            c * (((ux - uy) / d) * vx + uy * ((vx - vy) / d)) := by
          field_simp [ne_of_gt hd_pos]
          ring
        rw [hident, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hqu : |(ux - uy) / d| ≤ 2 * ‖u‖ :=
          abs_holderQuot_derivAt_le hα0 hα1 u i p
        have hqv : |(vx - vy) / d| ≤ 2 * ‖v‖ :=
          abs_holderQuot_derivAt_le hα0 hα1 v (k - i) p
        have hvx : |vx| ≤ ‖v‖ := abs_derivAt_le v (k - i) p.1.1
        have huy : |uy| ≤ ‖u‖ := abs_derivAt_le u i p.1.2
        calc |((ux - uy) / d) * vx + uy * ((vx - vy) / d)|
            ≤ |((ux - uy) / d) * vx| + |uy * ((vx - vy) / d)| := abs_add_le _ _
          _ = |(ux - uy) / d| * |vx| + |uy| * |(vx - vy) / d| := by rw [abs_mul, abs_mul]
          _ ≤ (2 * ‖u‖) * ‖v‖ + ‖u‖ * (2 * ‖v‖) := by gcongr
          _ = 4 * ‖u‖ * ‖v‖ := by ring
    _ = (2 : ℝ) ^ k * (4 * ‖u‖ * ‖v‖) := by
        rw [← Finset.sum_mul, sum_choose_le_pow]
    _ = (2 : ℝ) ^ (k + 2) * ‖u‖ * ‖v‖ := by ring

private noncomputable def mulHolderFun {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u v : HolderPer k α) : HolderPer k α :=
  ⟨(fun m =>
      ofNormedAddCommGroup
        (prodDerivFun u v m.1)
        (by
          unfold prodDerivFun
          refine continuous_finsetSum _ (fun i _ => ?_)
          exact (continuous_const.mul (continuous_derivAt u i)).mul
            (continuous_derivAt v (m.1 - i)))
        ((2 : ℝ) ^ (k + 2) * ‖u‖ * ‖v‖)
        (fun x => by rw [Real.norm_eq_abs]; exact abs_prodDerivFun_le u v m x),
    ofNormedAddCommGroup
      (holderQuot (prodDerivFun u v k) α)
      (continuous_holderQuot
        (by
          unfold prodDerivFun
          refine continuous_finsetSum _ (fun i _ => ?_)
          exact (continuous_const.mul (continuous_derivAt u i)).mul
            (continuous_derivAt v (k - i)))
        α)
      ((2 : ℝ) ^ (k + 2) * ‖u‖ * ‖v‖)
      (fun p => by rw [Real.norm_eq_abs]; exact abs_holderQuot_prodDerivFun_le hα0 hα1 u v p)), by
    refine ⟨fun j x => hasDerivAt_prodDerivFun u v j x, fun x => ?_, fun _ => rfl⟩
    change prodDerivFun u v 0 (x + 1) = prodDerivFun u v 0 x
    simp [prodDerivFun, derivAt, (toSub u).2.2.1 x, (toSub v).2.2.1 x]⟩

private lemma valFun_mulHolderFun {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u v : HolderPer k α) (x : ℝ) :
    valFun (mulHolderFun hα0 hα1 u v) x = valFun u x * valFun v x := by
  change prodDerivFun u v 0 x = (toSub u).1.1 0 x * (toSub v).1.1 0 x
  simp [prodDerivFun, derivAt]

private noncomputable def mulBilin (k : ℕ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    HolderPer k α →L[ℝ] HolderPer k α →L[ℝ] HolderPer k α :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => mulHolderFun hα0 hα1 u v
          map_add' := fun v1 v2 => by
            apply valFun_injective; ext x
            simp [valFun_mulHolderFun, valFun_add, mul_add]
          map_smul' := fun c v => by
            apply valFun_injective; ext x
            simp [valFun_mulHolderFun, valFun_smul]
            ring }
      map_add' := fun u1 u2 => by
        ext v
        apply valFun_injective; ext x
        simp [valFun_mulHolderFun, valFun_add, add_mul]
      map_smul' := fun c u => by
        ext v
        apply valFun_injective; ext x
        simp [valFun_mulHolderFun, valFun_smul]
        ring }
    ((2 : ℝ) ^ (k + 2))
    (fun u v => by
      change ‖mulHolderFun hα0 hα1 u v‖ ≤ (2 : ℝ) ^ (k + 2) * ‖u‖ * ‖v‖
      have hC : 0 ≤ (2 : ℝ) ^ (k + 2) * ‖u‖ * ‖v‖ := by positivity
      refine norm_holderPer_le _ hC (fun m x => ?_) (fun p => ?_)
      · exact abs_prodDerivFun_le u v m x
      · exact abs_holderQuot_prodDerivFun_le hα0 hα1 u v p)

private noncomputable def cubeOp {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u : HolderPer k α) : HolderPer k α :=
  mulBilin k α hα0 hα1 u (mulBilin k α hα0 hα1 u u)

private lemma valFun_cubeOp {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u : HolderPer k α) (x : ℝ) :
    valFun (cubeOp hα0 hα1 u) x = (valFun u x) ^ 3 := by
  change valFun (mulHolderFun hα0 hα1 u (mulHolderFun hα0 hα1 u u)) x = _
  rw [valFun_mulHolderFun, valFun_mulHolderFun]
  ring

private lemma contDiff_cubeOp {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (cubeOp (k := k) hα0 hα1) := by
  let B := mulBilin k α hα0 hα1
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun u => B u u) := B.contDiff.clm_apply contDiff_id
  exact B.contDiff.clm_apply hsq

/-! ### 4. Operator `P(u) = u' + u^3` and its smooth extensions `Pext` -/

private def Fop (_ : ℝ) (v : Fin 2 → ℝ) : ℝ := v 1 + (v 0) ^ 3

private lemma contDiff_Fop : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Fop) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => p.2 1 + (p.2 0) ^ 3)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => p.2 1) :=
    (contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => p.2 0) :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd
  exact h1.add (h0.pow 3)

private noncomputable def Pop (u : SmoothPer) : SmoothPer :=
  ⟨fun x => deriv u.1 x + (u.1 x) ^ 3,
   ⟨(contDiff_infty_iff_deriv.mp u.2.1).2.add (u.2.1.pow 3),
    fun x => by
      have hd : deriv u.1 (x + 1) = deriv u.1 x :=
        hasDerivAt_periodic u.2.2 (fun t => (u.2.1.differentiable (by simp) t).hasDerivAt) x
      dsimp only
      rw [hd, u.2.2 x]⟩⟩

private lemma isDiffOpWith_Pop : IsDiffOpWith 1 Fop Pop := by
  refine ⟨contDiff_Fop, fun _ _ => rfl, fun u x => ?_⟩
  simp [Pop, Fop, iteratedDeriv_zero, iteratedDeriv_one]

private noncomputable def PextOp (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) (hk : 1 ≤ k) (u : HolderPer k α) : HolderPer (k - 1) α :=
  derivOp k α hk u + cubeOp hα0 hα1 (embedOp k α hα0 hα1 hk u)

private lemma contDiff_PextOp (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk : 1 ≤ k) :
    ContDiff ℝ (⊤ : ℕ∞) (PextOp α hα0 hα1 k hk) := by
  unfold PextOp
  exact (derivOp k α hk).contDiff.add
    ((contDiff_cubeOp hα0 hα1).comp (embedOp k α hα0 hα1 hk).contDiff)

private lemma valFun_PextOp (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk : 1 ≤ k)
    (u : HolderPer k α) (x : ℝ) :
    valFun (PextOp α hα0 hα1 k hk u) x = Fop x (fun j => iteratedDeriv j.1 (valFun u) x) := by
  unfold PextOp Fop
  rw [valFun_add, valFun_cubeOp]
  have h1 : valFun (derivOp k α hk u) x = iteratedDeriv 1 (valFun u) x := by
    change (toSub u).1.1 ⟨1, by omega⟩ x = iteratedDeriv 1 (valFun u) x
    exact holderPer_iteratedDeriv u 1 hk x
  have h0 : valFun (embedOp k α hα0 hα1 hk u) x = iteratedDeriv 0 (valFun u) x := by
    simp [embedOp, embedOpFun, valFun, toSub, iteratedDeriv_zero]
  rw [h1, h0]
  rfl

/-! ### 5. ODE Maximum Principle, Uniqueness, and Existence for `u' + u^3 = f` -/

private lemma cubic_monotone_ineq (a b : ℝ) :
    (1 / 4 : ℝ) * (a - b) ^ 4 ≤ (a - b) * (a ^ 3 - b ^ 3) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

private lemma ode_max_principle {u v f g : ℝ → ℝ}
    (hu_per : ∀ x, u (x + 1) = u x) (hv_per : ∀ x, v (x + 1) = v x)
    (hu : ∀ x, HasDerivAt u (f x - (u x) ^ 3) x)
    (hv : ∀ x, HasDerivAt v (g x - (v x) ^ 3) x)
    {C : ℝ} (hC : 0 ≤ C) (hfg : ∀ x, |f x - g x| ≤ C) :
    ∀ x, |u x - v x| ^ 3 ≤ 4 * C := by
  let w : ℝ → ℝ := fun t => u t - v t
  have hw_cont : Continuous w :=
    (continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)
  have hw_per : ∀ t, w (t + 1) = w t := fun t => by simp [w, hu_per t, hv_per t]
  have hw2_cont : Continuous (fun t => (w t) ^ 2) := hw_cont.pow 2
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hw2_cont.continuousOn
  have hglobal : ∀ t : ℝ, (w t) ^ 2 ≤ (w t₀) ^ 2 := by
    intro t
    have hshift : ∀ m : ℤ, ∀ y : ℝ, w (y + m) = w y := by
      intro m
      induction m using Int.induction_on with
      | zero => intro y; simp
      | succ j ih =>
        intro y
        have : y + ((j : ℤ) + 1 : ℤ) = (y + (j : ℤ)) + 1 := by push_cast; ring
        rw [this, hw_per, ih]
      | pred j ih =>
        intro y
        have : y + (-(j : ℤ) - 1 : ℤ) + 1 = y + (-(j : ℤ) : ℤ) := by push_cast; ring
        rw [← hw_per, this, ih]
    have heq : w (t - (⌊t⌋ : ℝ)) = w t := by
      simpa [sub_eq_add_neg] using hshift (-⌊t⌋) t
    have hmem : t - (⌊t⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩
    rw [← heq]
    exact ht₀ hmem
  have hlocal : IsLocalMax (fun t => (w t) ^ 2) t₀ :=
    Filter.Eventually.of_forall hglobal
  have hdw : HasDerivAt w ((f t₀ - g t₀) - ((u t₀) ^ 3 - (v t₀) ^ 3)) t₀ := by
    have h := (hu t₀).sub (hv t₀)
    have hr : f t₀ - u t₀ ^ 3 - (g t₀ - v t₀ ^ 3) =
        (f t₀ - g t₀) - (u t₀ ^ 3 - v t₀ ^ 3) := by ring
    rwa [hr] at h
  have hdw2 : HasDerivAt (fun t => (w t) ^ 2)
      (2 * w t₀ * ((f t₀ - g t₀) - ((u t₀) ^ 3 - (v t₀) ^ 3))) t₀ := by
    have h := hdw.pow 2
    have hr : (2 : ℕ) * w t₀ ^ (2 - 1) * ((f t₀ - g t₀) - (u t₀ ^ 3 - v t₀ ^ 3)) =
        2 * w t₀ * ((f t₀ - g t₀) - (u t₀ ^ 3 - v t₀ ^ 3)) := by norm_num
    rwa [hr] at h
  have hzero : 2 * w t₀ * ((f t₀ - g t₀) - ((u t₀) ^ 3 - (v t₀) ^ 3)) = 0 := by
    rw [← hdw2.deriv]
    exact hlocal.deriv_eq_zero
  have heq0 : w t₀ * ((u t₀) ^ 3 - (v t₀) ^ 3) = w t₀ * (f t₀ - g t₀) := by linarith
  have hineq := cubic_monotone_ineq (u t₀) (v t₀)
  have h4 : (1 / 4 : ℝ) * (w t₀) ^ 4 ≤ |w t₀| * C := by
    have h1 : w t₀ * (f t₀ - g t₀) ≤ |w t₀| * |f t₀ - g t₀| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : |w t₀| * |f t₀ - g t₀| ≤ |w t₀| * C :=
      mul_le_mul_of_nonneg_left (hfg t₀) (abs_nonneg _)
    linarith [hineq, heq0, h1, h2]
  have h3_t0 : |w t₀| ^ 3 ≤ 4 * C := by
    by_cases hw0 : |w t₀| = 0
    · rw [hw0]; simp; linarith
    · have hpos : 0 < |w t₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hw0)
      have hw4 : (w t₀) ^ 4 = |w t₀| * |w t₀| ^ 3 := by
        have : (w t₀) ^ 4 = (|w t₀| ^ 2) ^ 2 := by simp [sq_abs]; ring
        rw [this]; ring
      nlinarith
  intro x
  have hle : |w x| ≤ |w t₀| := by
    have hx := hglobal x
    have : |w x| ^ 2 ≤ |w t₀| ^ 2 := by simpa [sq_abs] using hx
    nlinarith [abs_nonneg (w x), abs_nonneg (w t₀)]
  calc |w x| ^ 3 ≤ |w t₀| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hle 3
    _ ≤ 4 * C := h3_t0

private lemma ode_unique {u v f : ℝ → ℝ}
    (hu_per : ∀ x, u (x + 1) = u x) (hv_per : ∀ x, v (x + 1) = v x)
    (hu : ∀ x, HasDerivAt u (f x - (u x) ^ 3) x)
    (hv : ∀ x, HasDerivAt v (f x - (v x) ^ 3) x) :
    u = v := by
  ext x
  have h := ode_max_principle hu_per hv_per hu hv (le_refl (0 : ℝ))
    (fun t => by simp) x
  have h0 : |u x - v x| ^ 3 = 0 := le_antisymm (by linarith) (by positivity)
  have h1 : |u x - v x| = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp h0
  exact sub_eq_zero.mp (abs_eq_zero.mp h1)

private def clampM (M y : ℝ) : ℝ := max (-M) (min M y)

private lemma clampM_mem {M : ℝ} (hM : 0 ≤ M) (y : ℝ) :
    -M ≤ clampM M y ∧ clampM M y ≤ M := by
  unfold clampM
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_clampM_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clampM M y| ≤ M :=
  abs_le.mpr (clampM_mem hM y)

private lemma clampM_eq_self {M y : ℝ} (h1 : -M ≤ y) (h2 : y ≤ M) : clampM M y = y := by
  unfold clampM
  rw [min_eq_right h2, max_eq_right h1]

private lemma abs_clampM_sub_le {M : ℝ} (y1 y2 : ℝ) :
    |clampM M y1 - clampM M y2| ≤ |y1 - y2| := by
  unfold clampM
  have hmin : |min M y1 - min M y2| ≤ |y1 - y2| := by
    rcases le_total M y1 with h1 | h1 <;> rcases le_total M y2 with h2 | h2
    · simp [min_eq_left h1, min_eq_left h2]
    · simp only [min_eq_left h1, min_eq_right h2]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp only [min_eq_right h1, min_eq_left h2]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp [min_eq_right h1, min_eq_right h2]
  have hmax : |max (-M) (min M y1) - max (-M) (min M y2)| ≤ |min M y1 - min M y2| := by
    rcases le_total (-M) (min M y1) with h1 | h1 <;> rcases le_total (-M) (min M y2) with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]
    · simp only [max_eq_right h1, max_eq_left h2]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · simp only [max_eq_left h1, max_eq_right h2]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · simp [max_eq_left h1, max_eq_left h2]
  exact hmax.trans hmin

private lemma ode_exists {f : ℝ → ℝ} (hf : Continuous f) (hf_per : ∀ x, f (x + 1) = f x) :
    ∃ u : ℝ → ℝ, (∀ x, u (x + 1) = u x) ∧ ∀ x, HasDerivAt u (f x - (u x) ^ 3) x := by
  obtain ⟨C, hC0, hCb⟩ := periodic_bounded hf hf_per
  set M : ℝ := C + 1
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hM3 : C < M ^ 3 := by
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hM3' : M ^ 2 ≤ M ^ 3 := by nlinarith
    linarith
  let V : ℝ → ℝ → ℝ := fun t y => f t - (clampM M y) ^ 3
  let Mnn : NNReal := ⟨M, hM0⟩
  let Lnn : NNReal := ⟨2 * M ^ 3, by positivity⟩
  let Knn : NNReal := ⟨3 * M ^ 2, by positivity⟩
  let ann : NNReal := ⟨M + 2 * M ^ 3, by positivity⟩
  have hpl : IsPicardLindelof V (⟨0, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)
      (0 : ℝ) ann Mnn Lnn Knn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _
      refine LipschitzOnWith.of_dist_le_mul (fun y1 _ y2 _ => ?_)
      simp only [Real.dist_eq, V, Knn]
      have hc1 : |clampM M y1| ≤ M := abs_clampM_le hM0 y1
      have hc2 : |clampM M y2| ≤ M := abs_clampM_le hM0 y2
      have hfac : f t - (clampM M y1) ^ 3 - (f t - (clampM M y2) ^ 3) =
          (clampM M y2 - clampM M y1) *
            ((clampM M y2) ^ 2 + clampM M y2 * clampM M y1 + (clampM M y1) ^ 2) := by ring
      rw [hfac, abs_mul]
      have hquad : |(clampM M y2) ^ 2 + clampM M y2 * clampM M y1 + (clampM M y1) ^ 2| ≤
          3 * M ^ 2 := by
        have h1 : (clampM M y2) ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hc2]
        have h2 : (clampM M y1) ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hc1]
        have h3 : |clampM M y2 * clampM M y1| ≤ M ^ 2 := by
          rw [abs_mul]
          nlinarith [abs_nonneg (clampM M y1), abs_nonneg (clampM M y2)]
        calc |(clampM M y2) ^ 2 + clampM M y2 * clampM M y1 + (clampM M y1) ^ 2|
            ≤ |(clampM M y2) ^ 2| + |clampM M y2 * clampM M y1| + |(clampM M y1) ^ 2| :=
              (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
          _ = (clampM M y2) ^ 2 + |clampM M y2 * clampM M y1| + (clampM M y1) ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg (clampM M y2)),
                  abs_of_nonneg (sq_nonneg (clampM M y1))]
          _ ≤ M ^ 2 + M ^ 2 + M ^ 2 := by linarith
          _ = 3 * M ^ 2 := by ring
      have hsub : |clampM M y2 - clampM M y1| ≤ |y1 - y2| := by
        rw [abs_sub_comm y1 y2]
        exact abs_clampM_sub_le y2 y1
      calc |clampM M y2 - clampM M y1| *
            |(clampM M y2) ^ 2 + clampM M y2 * clampM M y1 + (clampM M y1) ^ 2|
          ≤ |y1 - y2| * (3 * M ^ 2) :=
            mul_le_mul hsub hquad (abs_nonneg _) (abs_nonneg _)
        _ = 3 * M ^ 2 * |y1 - y2| := by ring
    · intro x _
      exact (hf.sub continuous_const).continuousOn
    · intro t _ x _
      simp only [Real.norm_eq_abs, V, Lnn]
      have hc : |clampM M x| ≤ M := abs_clampM_le hM0 x
      have hc3 : |(clampM M x) ^ 3| ≤ M ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc 3
      calc |f t - (clampM M x) ^ 3| ≤ |f t| + |(clampM M x) ^ 3| := abs_sub _ _
        _ ≤ C + M ^ 3 := add_le_add (hCb t) hc3
        _ ≤ 2 * M ^ 3 := by linarith
    · change (2 * M ^ 3 : ℝ) * max (1 - 0) (0 - 0) ≤ (M + 2 * M ^ 3) - M
      norm_num
  obtain ⟨α, hα, L', hLip⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hcb_eq : Metric.closedBall (0 : ℝ) (Mnn : ℝ) = Icc (-M) M := by
    ext x
    change |x - 0| ≤ M ↔ -M ≤ x ∧ x ≤ M
    rw [sub_zero, abs_le]
  have hinv : ∀ x ∈ Icc (-M) M, ∀ t ∈ Icc (0 : ℝ) 1, α x t ∈ Icc (-M) M := by
    intro x hx t ht
    have hx_cb : x ∈ Metric.closedBall (0 : ℝ) (Mnn : ℝ) := by rwa [hcb_eq]
    have h0 : α x 0 = x := (hα x hx_cb).1
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (α x) (V s (α x s)) (Icc 0 1) s :=
      (hα x hx_cb).2
    have hcont : ContinuousOn (α x) (Icc 0 1) :=
      fun s hs => (hd s hs).continuousWithinAt
    constructor
    · obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont
      by_contra hlt
      push Not at hlt
      have hmin_lt : α x t0 < -M := lt_of_le_of_lt (hmin ht) hlt
      have ht_pos : 0 < t0 := by
        by_contra h0'
        have ht0_eq : t0 = 0 := le_antisymm (not_lt.mp h0') ht0.1
        rw [ht0_eq, h0] at hmin_lt
        linarith [hx.1]
      have hclamp : clampM M (α x t0) = -M := by
        unfold clampM
        rw [min_eq_right (by linarith), max_eq_left (le_of_lt hmin_lt)]
      have hpos_d : 0 < V t0 (α x t0) := by
        simp only [V, hclamp]
        have hft : -C ≤ f t0 := (abs_le.mp (hCb t0)).1
        nlinarith
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hd t0 ht0)
      have hsub : Ico (0 : ℝ) t0 ⊆ Icc (0 : ℝ) 1 \ {t0} :=
        fun s hs => ⟨⟨hs.1, le_trans (le_of_lt hs.2) ht0.2⟩, ne_of_lt hs.2⟩
      have hle_filt : 𝓝[<] t0 ≤ 𝓝[Icc (0 : ℝ) 1 \ {t0}] t0 :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ico_mem_nhdsLT ht_pos) hsub)
      have hev_lt := ((hslope.eventually (lt_mem_nhds hpos_d)).filter_mono hle_filt).and
        (Ico_mem_nhdsLT ht_pos)
      obtain ⟨s, hs_pos, hs_mem⟩ := hev_lt.exists
      rw [slope_def_field] at hs_pos
      have hs_lt : s - t0 < 0 := sub_neg.mpr hs_mem.2
      have hnum : α x s - α x t0 < 0 := by
        have := mul_neg_of_pos_of_neg hs_pos hs_lt
        rwa [div_mul_cancel₀ _ (ne_of_lt hs_lt)] at this
      have hge : α x t0 ≤ α x s := hmin ⟨hs_mem.1, le_trans (le_of_lt hs_mem.2) ht0.2⟩
      linarith
    · obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont
      by_contra hgt
      push Not at hgt
      have hmax_gt : M < α x t0 := lt_of_lt_of_le hgt (hmax ht)
      have ht_pos : 0 < t0 := by
        by_contra h0'
        have ht0_eq : t0 = 0 := le_antisymm (not_lt.mp h0') ht0.1
        rw [ht0_eq, h0] at hmax_gt
        linarith [hx.2]
      have hclamp : clampM M (α x t0) = M := by
        unfold clampM
        rw [min_eq_left (le_of_lt hmax_gt), max_eq_right (by linarith)]
      have hneg_d : V t0 (α x t0) < 0 := by
        simp only [V, hclamp]
        have hft : f t0 ≤ C := (abs_le.mp (hCb t0)).2
        nlinarith
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hd t0 ht0)
      have hsub : Ico (0 : ℝ) t0 ⊆ Icc (0 : ℝ) 1 \ {t0} :=
        fun s hs => ⟨⟨hs.1, le_trans (le_of_lt hs.2) ht0.2⟩, ne_of_lt hs.2⟩
      have hle_filt : 𝓝[<] t0 ≤ 𝓝[Icc (0 : ℝ) 1 \ {t0}] t0 :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ico_mem_nhdsLT ht_pos) hsub)
      have hev_lt := ((hslope.eventually (gt_mem_nhds hneg_d)).filter_mono hle_filt).and
        (Ico_mem_nhdsLT ht_pos)
      obtain ⟨s, hs_neg_sl, hs_mem⟩ := hev_lt.exists
      rw [slope_def_field] at hs_neg_sl
      have hs_lt : s - t0 < 0 := sub_neg.mpr hs_mem.2
      have hnum : 0 < α x s - α x t0 := by
        have := mul_pos_of_neg_of_neg hs_neg_sl hs_lt
        rwa [div_mul_cancel₀ _ (ne_of_lt hs_lt)] at this
      have hle : α x s ≤ α x t0 := hmax ⟨hs_mem.1, le_trans (le_of_lt hs_mem.2) ht0.2⟩
      linarith
  let g : ℝ → ℝ := fun x => α x 1 - x
  have hg_cont : ContinuousOn g (Icc (-M) M) := by
    have h1 : ContinuousOn (fun x => α x 1) (Icc (-M) M) := by
      rw [← hcb_eq]
      exact (hLip 1 ⟨by norm_num, le_refl 1⟩).continuousOn
    exact h1.sub continuousOn_id
  have hg_lo : 0 ≤ g (-M) := by
    have hmem := hinv (-M) ⟨le_refl _, by linarith⟩ 1 ⟨by norm_num, le_refl 1⟩
    simp only [g]; linarith [hmem.1]
  have hg_hi : g M ≤ 0 := by
    have hmem := hinv M ⟨by linarith, le_refl _⟩ 1 ⟨by norm_num, le_refl 1⟩
    simp only [g]; linarith [hmem.2]
  obtain ⟨x0, hx0, hgx⟩ := intermediate_value_Icc' (by linarith : -M ≤ M) hg_cont ⟨hg_hi, hg_lo⟩
  have hfix : α x0 1 = x0 := sub_eq_zero.mp hgx
  have hx0_cb : x0 ∈ Metric.closedBall (0 : ℝ) (Mnn : ℝ) := by rwa [hcb_eq]
  have hα0 : α x0 0 = x0 := (hα x0 hx0_cb).1
  have hαd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (α x0) (f t - (α x0 t) ^ 3) (Icc 0 1) t := by
    intro t ht
    have h := (hα x0 hx0_cb).2 t ht
    have hm := hinv x0 hx0 t ht
    have hc : clampM M (α x0 t) = α x0 t := clampM_eq_self hm.1 hm.2
    simpa [V, hc] using h
  let u : ℝ → ℝ := fun t => α x0 (t - (⌊t⌋ : ℝ))
  have hu_per : ∀ t, u (t + 1) = u t := by
    intro t
    simp only [u, Int.floor_add_one, Int.cast_add, Int.cast_one]
    ring_nf
  have hf_int : ∀ (n : ℤ) (s : ℝ), f (s + n) = f s := by
    intro n
    induction n using Int.induction_on with
    | zero => intro s; simp
    | succ j ih =>
      intro s
      have : s + ((j : ℤ) + 1 : ℤ) = (s + (j : ℤ)) + 1 := by push_cast; ring
      rw [this, hf_per, ih]
    | pred j ih =>
      intro s
      have : s + (-(j : ℤ) - 1 : ℤ) + 1 = s + (-(j : ℤ) : ℤ) := by push_cast; ring
      rw [← hf_per, this, ih]
  refine ⟨u, hu_per, fun t => ?_⟩
  by_cases hint : t = (⌊t⌋ : ℝ)
  · set n : ℤ := ⌊t⌋
    have htn : t = (n : ℝ) := hint
    rw [htn]
    have hfn : f (n : ℝ) = f 0 := by simpa using hf_int n 0
    have hf1 : f 1 = f 0 := by simpa using hf_per 0
    have hun : u (n : ℝ) = x0 := by simp [u, hα0]
    have hright : HasDerivWithinAt u (f (n : ℝ) - (u (n : ℝ)) ^ 3)
        (Ico (n : ℝ) ((n : ℝ) + 1)) (n : ℝ) := by
      have h1 : HasDerivWithinAt (fun s => α x0 (s - (n : ℝ)))
          (f 0 - (α x0 0) ^ 3) (Icc (n : ℝ) ((n : ℝ) + 1)) (n : ℝ) := by
        have hsub : HasDerivWithinAt (fun s : ℝ => s - (n : ℝ)) 1
            (Icc (n : ℝ) ((n : ℝ) + 1)) (n : ℝ) :=
          (hasDerivWithinAt_id (n : ℝ) (Icc (n : ℝ) ((n : ℝ) + 1))).sub_const (n : ℝ)
        have hbase : HasDerivWithinAt (α x0) (f 0 - (α x0 0) ^ 3)
            (Icc 0 1) ((n : ℝ) - (n : ℝ)) := by
          rw [sub_self]; exact hαd 0 ⟨le_refl 0, by norm_num⟩
        have hmaps : MapsTo (fun s : ℝ => s - (n : ℝ)) (Icc (n : ℝ) ((n : ℝ) + 1)) (Icc 0 1) :=
          fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hcomp := HasDerivWithinAt.comp (h := fun s : ℝ => s - (n : ℝ))
          (n : ℝ) hbase hsub hmaps
        rw [mul_one] at hcomp
        exact hcomp
      have hcongr : EqOn u (fun s => α x0 (s - (n : ℝ))) (Ico (n : ℝ) ((n : ℝ) + 1)) := by
        intro s hs
        have hfl : ⌊s⌋ = n := Int.floor_eq_iff.mpr ⟨hs.1, hs.2⟩
        change α x0 (s - (⌊s⌋ : ℝ)) = α x0 (s - (n : ℝ))
        rw [hfl]
      have h2 := (h1.mono Ico_subset_Icc_self).congr hcongr (hcongr ⟨le_refl _, by linarith⟩)
      simpa [hfn, hun, hα0] using h2
    have hleft : HasDerivWithinAt u (f (n : ℝ) - (u (n : ℝ)) ^ 3)
        (Icc ((n : ℝ) - 1) (n : ℝ)) (n : ℝ) := by
      have h1 : HasDerivWithinAt (fun s => α x0 (s - ((n : ℝ) - 1)))
          (f 1 - (α x0 1) ^ 3) (Icc ((n : ℝ) - 1) (n : ℝ)) (n : ℝ) := by
        have hsub : HasDerivWithinAt (fun s : ℝ => s - ((n : ℝ) - 1)) 1
            (Icc ((n : ℝ) - 1) (n : ℝ)) (n : ℝ) :=
          (hasDerivWithinAt_id (n : ℝ) (Icc ((n : ℝ) - 1) (n : ℝ))).sub_const ((n : ℝ) - 1)
        have hbase : HasDerivWithinAt (α x0) (f 1 - (α x0 1) ^ 3) (Icc 0 1)
            ((n : ℝ) - ((n : ℝ) - 1)) := by
          have : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
          rw [this]; exact hαd 1 ⟨by norm_num, le_refl 1⟩
        have hmaps : MapsTo (fun s : ℝ => s - ((n : ℝ) - 1))
            (Icc ((n : ℝ) - 1) (n : ℝ)) (Icc 0 1) :=
          fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hcomp := HasDerivWithinAt.comp (h := fun s : ℝ => s - ((n : ℝ) - 1))
          (n : ℝ) hbase hsub hmaps
        rw [mul_one] at hcomp
        exact hcomp
      have hcongr : EqOn u (fun s => α x0 (s - ((n : ℝ) - 1))) (Icc ((n : ℝ) - 1) (n : ℝ)) := by
        intro s hs
        by_cases hsn : s = (n : ℝ)
        · subst hsn
          simp [u, hα0, hfix]
        · have hlt : s < (n : ℝ) := lt_of_le_of_ne hs.2 hsn
          have hfl : ⌊s⌋ = n - 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; exact hs.1, by push_cast; linarith⟩
          change α x0 (s - (⌊s⌋ : ℝ)) = α x0 (s - ((n : ℝ) - 1))
          rw [hfl]
          push_cast
          rfl
      have h2 := h1.congr hcongr (hcongr ⟨by linarith, le_refl _⟩)
      simpa [hfn, hf1, hun, hfix] using h2
    have hunion := hleft.union hright
    refine hunion.hasDerivAt ?_
    refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : (n : ℝ) - 1 < n)
      (by linarith : (n : ℝ) < n + 1)) (fun s hs => ?_)
    rcases le_or_gt s (n : ℝ) with hle | hgt
    · exact Or.inl ⟨le_of_lt hs.1, hle⟩
    · exact Or.inr ⟨le_of_lt hgt, hs.2⟩
  · set n : ℤ := ⌊t⌋
    have hgt : (n : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (Ne.symm hint)
    have hlt : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
    have h1 : HasDerivWithinAt (fun s => α x0 (s - (n : ℝ)))
        (f (t - (n : ℝ)) - (α x0 (t - (n : ℝ))) ^ 3) (Icc (n : ℝ) ((n : ℝ) + 1)) t := by
      have hsub : HasDerivWithinAt (fun s : ℝ => s - (n : ℝ)) 1
          (Icc (n : ℝ) ((n : ℝ) + 1)) t :=
        (hasDerivWithinAt_id t (Icc (n : ℝ) ((n : ℝ) + 1))).sub_const (n : ℝ)
      have hmaps : MapsTo (fun s : ℝ => s - (n : ℝ)) (Icc (n : ℝ) ((n : ℝ) + 1)) (Icc 0 1) :=
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hcomp := (hαd (t - (n : ℝ)) ⟨by linarith, by linarith⟩).comp t hsub hmaps
      rw [mul_one] at hcomp
      exact hcomp
    have hcongr : EqOn u (fun s => α x0 (s - (n : ℝ))) (Ioo (n : ℝ) ((n : ℝ) + 1)) := by
      intro s hs
      have hfl : ⌊s⌋ = n := Int.floor_eq_iff.mpr ⟨le_of_lt hs.1, hs.2⟩
      change α x0 (s - (⌊s⌋ : ℝ)) = α x0 (s - (n : ℝ))
      rw [hfl]
    have h2 : HasDerivWithinAt u (f (t - (n : ℝ)) - (α x0 (t - (n : ℝ))) ^ 3)
        (Ioo (n : ℝ) ((n : ℝ) + 1)) t :=
      (h1.mono Ioo_subset_Icc_self).congr hcongr (hcongr ⟨hgt, hlt⟩)
    have hft : f (t - (n : ℝ)) = f t := by
      have := hf_int n (t - (n : ℝ))
      simpa using this.symm
    have hut : α x0 (t - (n : ℝ)) = u t := rfl
    rw [hft, hut] at h2
    exact h2.hasDerivAt (Ioo_mem_nhds hgt hlt)

/-! ### 6. Solution operator `Q`, continuous extensions `Qext`, and non-smoothness -/

private noncomputable def solFun (f : ℝ → ℝ) (hf : Continuous f)
    (hf_per : ∀ x, f (x + 1) = f x) : ℝ → ℝ :=
  Classical.choose (ode_exists hf hf_per)

private lemma solFun_spec {f : ℝ → ℝ} (hf : Continuous f) (hf_per : ∀ x, f (x + 1) = f x) :
    (∀ x, solFun f hf hf_per (x + 1) = solFun f hf hf_per x) ∧
    (∀ x, HasDerivAt (solFun f hf hf_per) (f x - (solFun f hf hf_per x) ^ 3) x) :=
  Classical.choose_spec (ode_exists hf hf_per)

private lemma solFun_eq_of_sol {f u : ℝ → ℝ} (hf : Continuous f) (hf_per : ∀ x, f (x + 1) = f x)
    (hu_per : ∀ x, u (x + 1) = u x) (hu : ∀ x, HasDerivAt u (f x - (u x) ^ 3) x) :
    solFun f hf hf_per = u :=
  ode_unique (solFun_spec hf hf_per).1 hu_per (solFun_spec hf hf_per).2 hu

private lemma continuous_valFun {k : ℕ} {α : ℝ} (f : HolderPer k α) :
    Continuous (valFun f) :=
  ((toSub f).1.1 0).continuous

private lemma periodic_valFun {k : ℕ} {α : ℝ} (f : HolderPer k α) :
    ∀ x, valFun f (x + 1) = valFun f x :=
  (toSub f).2.2.1

private noncomputable def liftOne {j : ℕ} {α : ℝ} (u g : HolderPer j α)
    (hd : ∀ x, HasDerivAt (valFun u) (valFun g x) x) : HolderPer (j + 1) α :=
  ⟨(fun m => Fin.cases ((toSub u).1.1 0) (fun i => (toSub g).1.1 i) m, (toSub g).1.2), by
    refine ⟨fun m x => ?_, (toSub u).2.2.1, fun p => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) m
      · change HasDerivAt (valFun u) (valFun g x) x
        exact hd x
      · exact (toSub g).2.1 i x
    · have hlast : (Fin.last (j + 1) : Fin (j + 2)) = (Fin.last j).succ := by
        apply Fin.ext; simp [Fin.last]
      dsimp only
      rw [hlast, Fin.cases_succ]
      exact (toSub g).2.2.2 p⟩

private lemma norm_liftOne_sub_le {j : ℕ} {α : ℝ} (u1 g1 u2 g2 : HolderPer j α)
    (hd1 : ∀ x, HasDerivAt (valFun u1) (valFun g1 x) x)
    (hd2 : ∀ x, HasDerivAt (valFun u2) (valFun g2 x) x) :
    ‖liftOne u1 g1 hd1 - liftOne u2 g2 hd2‖ ≤ max ‖u1 - u2‖ ‖g1 - g2‖ := by
  refine norm_holderPer_le _ (le_trans (norm_nonneg (u1 - u2)) (le_max_left _ _))
    (fun m x => ?_) (fun p => ?_)
  · refine Fin.cases ?_ (fun i => ?_) m
    · exact (abs_deriv_le_norm (u1 - u2) 0 x).trans (le_max_left _ _)
    · exact (abs_deriv_le_norm (g1 - g2) i x).trans (le_max_right _ _)
  · exact (abs_quot_le_norm (g1 - g2) p).trans (le_max_right _ _)

private noncomputable def solHolder0 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : HolderPer 0 α) : HolderPer 0 α :=
  let u := solFun (valFun f) (continuous_valFun f) (periodic_valFun f)
  let hspec := solFun_spec (continuous_valFun f) (periodic_valFun f)
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun t => (hspec.2 t).continuousAt
  let Cu := Classical.choose (periodic_bounded hu_cont hspec.1)
  have hCu := Classical.choose_spec (periodic_bounded hu_cont hspec.1)
  have hderiv_le : ∀ x, |valFun f x - (u x) ^ 3| ≤ ‖f‖ + Cu ^ 3 := fun x => by
    have hf_le : |valFun f x| ≤ ‖f‖ := abs_deriv_le_norm f 0 x
    have hu3 : |(u x) ^ 3| ≤ Cu ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCu.2 x) 3
    exact (abs_sub _ _).trans (add_le_add hf_le hu3)
  ⟨(fun _ => ofNormedAddCommGroup u hu_cont Cu (fun x => by
        rw [Real.norm_eq_abs]; exact hCu.2 x),
    ofNormedAddCommGroup (holderQuot u α) (continuous_holderQuot hu_cont α)
      (max (‖f‖ + Cu ^ 3) (2 * Cu))
      (fun p => by
        rw [Real.norm_eq_abs]
        exact abs_holderQuot_le_of_hasDeriv hα0 hα1 hCu.1
          (add_nonneg (norm_nonneg f) (pow_nonneg hCu.1 3)) hspec.2 hCu.2 hderiv_le p)),
   ⟨fun j => Fin.elim0 j, hspec.1, fun _ => rfl⟩⟩

private lemma continuous_solHolder0 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Continuous (solHolder0 hα0 hα1) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  let u := valFun (solHolder0 hα0 hα1 f)
  have hu_spec := solFun_spec (continuous_valFun f) (periodic_valFun f)
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun t => (hu_spec.2 t).continuousAt
  obtain ⟨Cu, hCu0, hCub⟩ := periodic_bounded hu_cont hu_spec.1
  let B : ℝ := Cu + 1
  have hB0 : 0 ≤ B := by linarith
  let η : ℝ := min 1 (min (ε / 4) (ε / (12 * B ^ 2 + 4)))
  have hη_pos : 0 < η := by
    have h1 : 0 < ε / 4 := by linarith
    have h2 : 0 < 12 * B ^ 2 + 4 := by positivity
    have h3 : 0 < ε / (12 * B ^ 2 + 4) := div_pos hε h2
    exact lt_min zero_lt_one (lt_min h1 h3)
  let δ : ℝ := min (ε / 4) (η ^ 3 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  refine ⟨δ, hδ_pos, fun g hg => ?_⟩
  rw [dist_eq_norm] at hg ⊢
  let v := valFun (solHolder0 hα0 hα1 g)
  have hv_spec := solFun_spec (continuous_valFun g) (periodic_valFun g)
  have hfg : ∀ x, |valFun g x - valFun f x| ≤ ‖g - f‖ :=
    fun x => abs_deriv_le_norm (g - f) 0 x
  have hmax := ode_max_principle hv_spec.1 hu_spec.1 hv_spec.2 hu_spec.2 (norm_nonneg (g - f)) hfg
  have hvu_le : ∀ x, |v x - u x| ≤ η := by
    intro x
    have h3 : |v x - u x| ^ 3 ≤ η ^ 3 := by
      have h1 := hmax x
      have h2 : 4 * ‖g - f‖ ≤ η ^ 3 := by
        have : ‖g - f‖ < η ^ 3 / 4 := lt_of_lt_of_le hg (min_le_right _ _)
        linarith
      exact h1.trans h2
    by_contra hgt
    push Not at hgt
    have : η ^ 3 < |v x - u x| ^ 3 := pow_lt_pow_left₀ hgt (le_of_lt hη_pos) (by norm_num)
    linarith
  have hv_le : ∀ x, |v x| ≤ B := fun x => by
    have h1 : |v x| - |u x| ≤ |v x - u x| := abs_sub_abs_le_abs_sub (v x) (u x)
    have h2 : |v x - u x| ≤ 1 := (hvu_le x).trans (min_le_left _ _)
    linarith [hCub x]
  have hd_sub : ∀ x, HasDerivAt (fun t => v t - u t)
      ((valFun g x - valFun f x) - ((v x) ^ 3 - (u x) ^ 3)) x := fun x => by
    have h : HasDerivAt (fun t => v t - u t)
        (valFun g x - (v x) ^ 3 - (valFun f x - (u x) ^ 3)) x :=
      (hv_spec.2 x).sub (hu_spec.2 x)
    have hr : valFun g x - v x ^ 3 - (valFun f x - u x ^ 3) =
        (valFun g x - valFun f x) - (v x ^ 3 - u x ^ 3) := by ring
    rwa [hr] at h
  have hd_le : ∀ x, |(valFun g x - valFun f x) - ((v x) ^ 3 - (u x) ^ 3)| ≤ ε / 2 := fun x => by
    have hcub : |(v x) ^ 3 - (u x) ^ 3| ≤ 3 * B ^ 2 * η := by
      have hfac : (v x) ^ 3 - (u x) ^ 3 = (v x - u x) * ((v x) ^ 2 + v x * u x + (u x) ^ 2) := by
        ring
      rw [hfac, abs_mul]
      have hu_b : |u x| ≤ B := by linarith [hCub x]
      have hq : |(v x) ^ 2 + v x * u x + (u x) ^ 2| ≤ 3 * B ^ 2 := by
        have h1 : (v x) ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp (hv_le x)]
        have h2 : (u x) ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp hu_b]
        have h3 : |v x * u x| ≤ B ^ 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg (v x), abs_nonneg (u x), hv_le x, hu_b]
        calc |(v x) ^ 2 + v x * u x + (u x) ^ 2|
            ≤ |(v x) ^ 2| + |v x * u x| + |(u x) ^ 2| :=
              (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
          _ = (v x) ^ 2 + |v x * u x| + (u x) ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg (v x)), abs_of_nonneg (sq_nonneg (u x))]
          _ ≤ 3 * B ^ 2 := by linarith
      calc |v x - u x| * |(v x) ^ 2 + v x * u x + (u x) ^ 2|
          ≤ η * (3 * B ^ 2) := mul_le_mul (hvu_le x) hq (abs_nonneg _) (le_of_lt hη_pos)
        _ = 3 * B ^ 2 * η := by ring
    have hη_bound : 3 * B ^ 2 * η ≤ ε / 4 := by
      have hη2 : η ≤ ε / (12 * B ^ 2 + 4) := (min_le_right _ _).trans (min_le_right _ _)
      have hpos : 0 < 12 * B ^ 2 + 4 := by positivity
      have hmul : (12 * B ^ 2 + 4) * η ≤ ε := by
        have := (le_div_iff₀ hpos).mp hη2
        linarith
      nlinarith
    have hfg_b : |valFun g x - valFun f x| ≤ ε / 4 := by
      have h1 : ‖g - f‖ < ε / 4 := lt_of_lt_of_le hg (min_le_left _ _)
      linarith [hfg x]
    calc |(valFun g x - valFun f x) - ((v x) ^ 3 - (u x) ^ 3)|
        ≤ |valFun g x - valFun f x| + |(v x) ^ 3 - (u x) ^ 3| := abs_sub _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add hfg_b (hcub.trans hη_bound)
      _ = ε / 2 := by ring
  have hη_eps : η ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hnorm_le : ‖solHolder0 hα0 hα1 g - solHolder0 hα0 hα1 f‖ ≤ ε / 2 := by
    refine norm_holderPer_le _ (by linarith) (fun j x => ?_) (fun p => ?_)
    · have hj : j = 0 := Fin.eq_zero j
      rw [hj]
      change |v x - u x| ≤ ε / 2
      linarith [hvu_le x, hη_eps]
    · have hq := abs_holderQuot_le_of_hasDeriv hα0 hα1 (le_of_lt hη_pos) (by linarith)
        hd_sub hvu_le hd_le p
      have hmax_le : max (ε / 2) (2 * η) ≤ ε / 2 := max_le le_rfl (by linarith)
      have heq : (toSub (solHolder0 hα0 hα1 g - solHolder0 hα0 hα1 f)).1.2 p =
          holderQuot (fun t => v t - u t) α p :=
        (toSub (solHolder0 hα0 hα1 g - solHolder0 hα0 hα1 f)).2.2.2 p
      rw [heq]
      exact hq.trans hmax_le
  linarith

private noncomputable def QextAux (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (k : ℕ) →
    { q : HolderPer k α → HolderPer (k + 1) α //
      Continuous q ∧
      ∀ (f : HolderPer k α),
        valFun (q f) = solFun (valFun f) (continuous_valFun f) (periodic_valFun f) }
  | 0 =>
    ⟨fun f =>
      let u0 := solHolder0 hα0 hα1 f
      let g0 := f - cubeOp hα0 hα1 u0
      liftOne u0 g0 (fun x => by
        have h := (solFun_spec (continuous_valFun f) (periodic_valFun f)).2 x
        have hg : valFun g0 x = valFun f x - (valFun u0 x) ^ 3 := by
          rw [valFun_sub, valFun_cubeOp]
        rw [hg]
        exact h),
     ⟨by
        rw [Metric.continuous_iff]
        intro f ε hε
        have hu_cont : Continuous (solHolder0 hα0 hα1) := continuous_solHolder0 hα0 hα1
        have hg_cont : Continuous (fun h : HolderPer 0 α =>
            h - cubeOp hα0 hα1 (solHolder0 hα0 hα1 h)) :=
          continuous_id.sub ((contDiff_cubeOp hα0 hα1).continuous.comp hu_cont)
        obtain ⟨δ1, hδ1, hd1⟩ := Metric.continuous_iff.mp hu_cont f ε hε
        obtain ⟨δ2, hδ2, hd2⟩ := Metric.continuous_iff.mp hg_cont f ε hε
        refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun h hh => ?_⟩
        rw [dist_eq_norm]
        have h1 : ‖solHolder0 hα0 hα1 h - solHolder0 hα0 hα1 f‖ < ε := by
          simpa [dist_eq_norm] using hd1 h (lt_of_lt_of_le hh (min_le_left _ _))
        have h2 : ‖(h - cubeOp hα0 hα1 (solHolder0 hα0 hα1 h)) -
            (f - cubeOp hα0 hα1 (solHolder0 hα0 hα1 f))‖ < ε := by
          simpa [dist_eq_norm] using hd2 h (lt_of_lt_of_le hh (min_le_right _ _))
        exact lt_of_le_of_lt (norm_liftOne_sub_le _ _ _ _ _ _) (max_lt h1 h2),
      fun _ => rfl⟩⟩
  | k + 1 =>
    let prev := QextAux α hα0 hα1 k
    let emb := embedOp (k + 1) α hα0 hα1 (Nat.succ_le_succ (Nat.zero_le k))
    ⟨fun f =>
      let uk := prev.1 (emb f)
      let gk := f - cubeOp hα0 hα1 uk
      liftOne uk gk (fun x => by
        have hval : valFun uk = solFun (valFun f) (continuous_valFun f) (periodic_valFun f) :=
          prev.2.2 (emb f)
        have h := (solFun_spec (continuous_valFun f) (periodic_valFun f)).2 x
        have hg : valFun gk x = valFun f x - (valFun uk x) ^ 3 := by
          rw [valFun_sub, valFun_cubeOp]
        rw [hg, hval]
        exact h),
     ⟨by
        rw [Metric.continuous_iff]
        intro f ε hε
        have hu_cont : Continuous (fun h : HolderPer (k + 1) α => prev.1 (emb h)) :=
          prev.2.1.comp emb.continuous
        have hg_cont : Continuous (fun h : HolderPer (k + 1) α =>
            h - cubeOp hα0 hα1 (prev.1 (emb h))) :=
          continuous_id.sub ((contDiff_cubeOp hα0 hα1).continuous.comp hu_cont)
        obtain ⟨δ1, hδ1, hd1⟩ := Metric.continuous_iff.mp hu_cont f ε hε
        obtain ⟨δ2, hδ2, hd2⟩ := Metric.continuous_iff.mp hg_cont f ε hε
        refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun h hh => ?_⟩
        rw [dist_eq_norm]
        have h1 : ‖prev.1 (emb h) - prev.1 (emb f)‖ < ε := by
          simpa [dist_eq_norm] using hd1 h (lt_of_lt_of_le hh (min_le_left _ _))
        have h2 : ‖(h - cubeOp hα0 hα1 (prev.1 (emb h))) -
            (f - cubeOp hα0 hα1 (prev.1 (emb f)))‖ < ε := by
          simpa [dist_eq_norm] using hd2 h (lt_of_lt_of_le hh (min_le_right _ _))
        exact lt_of_le_of_lt (norm_liftOne_sub_le _ _ _ _ _ _) (max_lt h1 h2),
      fun f => prev.2.2 (emb f)⟩⟩

private noncomputable def QextOp (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    HolderPer k α → HolderPer (k + 1) α :=
  (QextAux α hα0 hα1 k).1

private lemma contDiff_of_holderPer {k : ℕ} {α : ℝ} (u : HolderPer k α) :
    ContDiff ℝ (k : ℕ) (valFun u) := by
  have haux : ∀ (m : ℕ) (j : ℕ) (hjm : j + m ≤ k),
      ContDiff ℝ (m : ℕ) ((toSub u).1.1 ⟨j, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro j hjm
      exact contDiff_zero.mpr ((toSub u).1.1 ⟨j, by omega⟩).continuous
    | succ m ih =>
      intro j hjm
      have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [hcast, contDiff_succ_iff_deriv]
      refine ⟨fun x => ((toSub u).2.1 ⟨j, by omega⟩ x).differentiableAt, ?_, ?_⟩
      · simp
      · have hderiv : deriv ((toSub u).1.1 ⟨j, by omega⟩) = (toSub u).1.1 ⟨j + 1, by omega⟩ := by
          ext x
          exact ((toSub u).2.1 ⟨j, by omega⟩ x).deriv
        rw [hderiv]
        exact ih (j + 1) (by omega)
  exact haux k 0 (by omega)

private lemma smooth_to_holder {k : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (f : SmoothPer) :
    ∃ hf : HolderPer k α, valFun hf = f.1 := by
  have hper_it : ∀ (j : ℕ) (x : ℝ), iteratedDeriv j f.1 (x + 1) = iteratedDeriv j f.1 x := by
    intro j
    induction j with
    | zero => simpa [iteratedDeriv_zero] using f.2.2
    | succ j ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hdiff : Differentiable ℝ (iteratedDeriv j f.1) :=
        f.2.1.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
      exact hasDerivAt_periodic ih (fun t => (hdiff t).hasDerivAt) x
  have hcont_it : ∀ j : ℕ, Continuous (iteratedDeriv j f.1) :=
    fun j => f.2.1.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)
  have hbdd : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv j f.1 x| ≤ C :=
    fun j => periodic_bounded (hcont_it j) (hper_it j)
  let C : ℕ → ℝ := fun j => Classical.choose (hbdd j)
  have hC : ∀ j, 0 ≤ C j ∧ ∀ x, |iteratedDeriv j f.1 x| ≤ C j :=
    fun j => Classical.choose_spec (hbdd j)
  have hd_it : ∀ (j : ℕ) (x : ℝ),
      HasDerivAt (iteratedDeriv j f.1) (iteratedDeriv (j + 1) f.1 x) x := by
    intro j x
    rw [iteratedDeriv_succ]
    exact (f.2.1.differentiable_iteratedDeriv j
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x).hasDerivAt
  refine ⟨⟨(fun j => ofNormedAddCommGroup (iteratedDeriv j.1 f.1) (hcont_it j.1) (C j.1)
      (fun x => by rw [Real.norm_eq_abs]; exact (hC j.1).2 x),
    ofNormedAddCommGroup (holderQuot (iteratedDeriv k f.1) α)
      (continuous_holderQuot (hcont_it k) α)
      (max (C (k + 1)) (2 * C k))
      (fun p => by
        rw [Real.norm_eq_abs]
        exact abs_holderQuot_le_of_hasDeriv hα0 hα1 (hC k).1 (hC (k + 1)).1
          (hd_it k) (hC k).2 (hC (k + 1)).2 p)),
    ⟨fun j x => hd_it j.1 x, by simpa [iteratedDeriv_zero] using f.2.2, fun _ => rfl⟩⟩, ?_⟩
  ext x
  simp [valFun, iteratedDeriv_zero]

private noncomputable def Qop (f : SmoothPer) : SmoothPer :=
  ⟨solFun f.1 f.2.1.continuous f.2.2,
   ⟨contDiff_infty.mpr (fun k => by
      have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
      have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
      obtain ⟨hf, hval⟩ := smooth_to_holder (k := k) hα0 hα1 f
      have hq := (QextAux (1 / 2) hα0 hα1 k).2.2 hf
      have hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (valFun (QextOp (1 / 2) hα0 hα1 k hf)) :=
        contDiff_of_holderPer (QextOp (1 / 2) hα0 hα1 k hf)
      have hle : ((k : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_succ k
      have hcd' := hcd.of_le hle
      have heq : valFun (QextOp (1 / 2) hα0 hα1 k hf) = solFun f.1 f.2.1.continuous f.2.2 := by
        change valFun ((QextAux (1 / 2) hα0 hα1 k).1 hf) = _
        rw [hq]
        apply ode_unique (solFun_spec _ _).1 (solFun_spec _ _).1
        · intro x
          have h := (solFun_spec (continuous_valFun hf) (periodic_valFun hf)).2 x
          have hx : valFun hf x = f.1 x := congrFun hval x
          rwa [hx] at h
        · exact (solFun_spec f.2.1.continuous f.2.2).2
      rwa [heq] at hcd'),
    (solFun_spec f.2.1.continuous f.2.2).1⟩⟩

private lemma leftInverse_Qop_Pop : Function.LeftInverse Qop Pop := by
  intro u
  apply Subtype.ext
  change solFun (Pop u).1 (Pop u).2.1.continuous (Pop u).2.2 = u.1
  apply solFun_eq_of_sol
  · exact u.2.2
  · intro x
    have hd : HasDerivAt u.1 (deriv u.1 x) x := (u.2.1.differentiable (by simp) x).hasDerivAt
    have hsub : (Pop u).1 x - (u.1 x) ^ 3 = deriv u.1 x := by
      change deriv u.1 x + (u.1 x) ^ 3 - (u.1 x) ^ 3 = deriv u.1 x
      ring
    rwa [hsub]

private lemma rightInverse_Qop_Pop : Function.RightInverse Qop Pop := by
  intro f
  apply Subtype.ext
  ext x
  change deriv (solFun f.1 f.2.1.continuous f.2.2) x +
    (solFun f.1 f.2.1.continuous f.2.2 x) ^ 3 = f.1 x
  have hd := (solFun_spec f.2.1.continuous f.2.2).2 x
  rw [hd.deriv]
  ring

/-! ### 7. Non-smoothness of `QextOp` at `0` via constant functions -/

private noncomputable def constHolder0 (α : ℝ) (c : ℝ) : HolderPer 0 α :=
  ⟨(fun _ => BoundedContinuousFunction.const ℝ c,
    BoundedContinuousFunction.const _ (0 : ℝ)),
   ⟨fun j => Fin.elim0 j, fun _ => rfl, fun p => by simp⟩⟩

private noncomputable def constCLM (α : ℝ) : ℝ →L[ℝ] HolderPer 0 α :=
  LinearMap.mkContinuous
    { toFun := constHolder0 α
      map_add' := fun a b => by apply valFun_injective; ext x; rfl
      map_smul' := fun r a => by apply valFun_injective; ext x; rfl }
    1 (fun c => by
      rw [one_mul, Real.norm_eq_abs]
      refine norm_holderPer_le _ (abs_nonneg c) (fun _ _ => le_rfl) (fun _ => by
        change |(0 : ℝ)| ≤ |c|; simp))

private noncomputable def eval0CLM (α : ℝ) : HolderPer 1 α →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => valFun u 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_deriv_le_norm u 0 0)

private lemma not_contDiff_QextOp_zero (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ContDiff ℝ (⊤ : ℕ∞) (QextOp α hα0 hα1 0) := by
  intro hsmooth
  let h : ℝ → ℝ := fun c => eval0CLM α (QextOp α hα0 hα1 0 (constCLM α c))
  have hh : ContDiff ℝ (⊤ : ℕ∞) h :=
    (eval0CLM α).contDiff.comp (hsmooth.comp (constCLM α).contDiff)
  have hdiff : DifferentiableAt ℝ h 0 := (hh.differentiable (by simp)) 0
  have hcube : ∀ s : ℝ, h (s ^ 3) = s := by
    intro s
    change valFun (QextOp α hα0 hα1 0 (constHolder0 α (s ^ 3))) 0 = s
    have hq := (QextAux α hα0 hα1 0).2.2 (constHolder0 α (s ^ 3))
    change valFun ((QextAux α hα0 hα1 0).1 (constHolder0 α (s ^ 3))) 0 = s
    rw [hq]
    have hsol : solFun (valFun (constHolder0 α (s ^ 3)))
        (continuous_valFun (constHolder0 α (s ^ 3)))
        (periodic_valFun (constHolder0 α (s ^ 3))) = fun _ => s := by
      apply solFun_eq_of_sol
      · intro _; rfl
      · intro x
        have : valFun (constHolder0 α (s ^ 3)) x - s ^ 3 = 0 := by
          change s ^ 3 - s ^ 3 = 0; ring
        rw [this]
        exact hasDerivAt_const x s
    rw [hsol]
  have hd_cube : HasDerivAt (fun s : ℝ => s ^ 3) 0 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ))
  have hdiff0 : HasDerivAt h (deriv h 0) ((0 : ℝ) ^ 3) := by
    simpa using hdiff.hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => h (s ^ 3)) (deriv h 0 * 0) 0 :=
    HasDerivAt.comp (h := fun s : ℝ => s ^ 3) (0 : ℝ) hdiff0 hd_cube
  have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
  have heq_fun : (fun s : ℝ => h (s ^ 3)) = fun s : ℝ => s := funext hcube
  rw [heq_fun, mul_zero] at hcomp
  have h01 : (0 : ℝ) = 1 := hcomp.unique hid
  norm_num at h01

theorem disproof_main :
    ¬ (∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (N m : ℕ) (F : ℝ → (Fin (N + 1) → ℝ) → ℝ)
        (P : SmoothPer → SmoothPer)
        (Pext : ∀ (k : ℕ), N ≤ k → HolderPer k α → HolderPer (k - N) α)
        (Q : SmoothPer → SmoothPer)
        (Qext : ∀ (k : ℕ), HolderPer k α → HolderPer (k + m) α),
      IsDiffOpWith N F P →
      (∀ (k : ℕ) (hk : N ≤ k),
        ContDiff ℝ (⊤ : ℕ∞) (Pext k hk) ∧
        ∀ (u : HolderPer k α) (x : ℝ),
          valFun (Pext k hk u) x = F x (fun j => iteratedDeriv j.1 (valFun u) x)) →
      Function.LeftInverse Q P →
      Function.RightInverse Q P →
      (∀ (k : ℕ),
        Continuous (Qext k) ∧
        (∀ (f : SmoothPer) (hf : HolderPer k α),
          valFun hf = f.1 → valFun (Qext k hf) = (Q f).1) ∧
        (∀ (hk : N ≤ k + m) (f : HolderPer k α),
          valFun (Pext (k + m) hk (Qext k f)) = valFun f) ∧
        (∀ (hk : N ≤ k) (u : HolderPer k α),
          valFun (Qext (k - N) (Pext k hk u)) = valFun u)) →
      ∀ (k : ℕ), ContDiff ℝ (⊤ : ℕ∞) (Qext k)) := by
  intro H
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hres := H (1 / 2) hα0 hα1 1 1 Fop Pop (PextOp (1 / 2) hα0 hα1) Qop
    (QextOp (1 / 2) hα0 hα1) isDiffOpWith_Pop
    (fun k hk => ⟨contDiff_PextOp (1 / 2) hα0 hα1 k hk, valFun_PextOp (1 / 2) hα0 hα1 k hk⟩)
    leftInverse_Qop_Pop rightInverse_Qop_Pop
    (fun k => by
      refine ⟨(QextAux (1 / 2) hα0 hα1 k).2.1, ?_, ?_, ?_⟩
      · intro f hf hval
        change valFun ((QextAux (1 / 2) hα0 hα1 k).1 hf) = solFun f.1 f.2.1.continuous f.2.2
        rw [(QextAux (1 / 2) hα0 hα1 k).2.2 hf]
        apply ode_unique (solFun_spec _ _).1 (solFun_spec _ _).1
        · intro x
          have h := (solFun_spec (continuous_valFun hf) (periodic_valFun hf)).2 x
          have hx : valFun hf x = f.1 x := congrFun hval x
          rwa [hx] at h
        · exact (solFun_spec f.2.1.continuous f.2.2).2
      · intro hk f
        ext x
        rw [valFun_PextOp (1 / 2) hα0 hα1 (k + 1) hk]
        simp only [Fop, Fin.val_one, Fin.val_zero, iteratedDeriv_zero, iteratedDeriv_one]
        have hq : valFun (QextOp (1 / 2) hα0 hα1 k f) =
            solFun (valFun f) (continuous_valFun f) (periodic_valFun f) :=
          (QextAux (1 / 2) hα0 hα1 k).2.2 f
        rw [hq]
        have hd := (solFun_spec (continuous_valFun f) (periodic_valFun f)).2 x
        rw [hd.deriv]
        ring
      · intro hk u
        change valFun ((QextAux (1 / 2) hα0 hα1 (k - 1)).1 (PextOp (1 / 2) hα0 hα1 k hk u)) =
          valFun u
        rw [(QextAux (1 / 2) hα0 hα1 (k - 1)).2.2]
        apply solFun_eq_of_sol
        · exact periodic_valFun u
        · intro x
          rw [valFun_PextOp (1 / 2) hα0 hα1 k hk u x]
          simp only [Fop, Fin.val_one, Fin.val_zero, iteratedDeriv_zero, iteratedDeriv_one]
          have hd : HasDerivAt (valFun u) ((toSub u).1.1 ⟨1, by omega⟩ x) x :=
            (toSub u).2.1 ⟨0, by omega⟩ x
          have h1 : iteratedDeriv 1 (valFun u) x = (toSub u).1.1 ⟨1, by omega⟩ x :=
            (holderPer_iteratedDeriv u 1 hk x).symm
          rw [iteratedDeriv_one] at h1
          rw [h1]
          have hsub : (toSub u).1.1 ⟨1, by omega⟩ x + (valFun u x) ^ 3 - (valFun u x) ^ 3 =
              (toSub u).1.1 ⟨1, by omega⟩ x := by ring
          rwa [hsub])
    0
  exact not_contDiff_QextOp_zero (1 / 2) hα0 hα1 hres

end MO357839Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357839.main) :=
  MO357839Proof.disproof_main
