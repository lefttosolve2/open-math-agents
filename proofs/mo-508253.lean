import OMAStatements.S_mo_508253

open Set
open scoped ContDiff

namespace MO508253

lemma no_positive_pair {u : ℝ → ℝ} {eig : ℝ}
    (hc : ContinuousOn u (Icc 0 1))
    (h₀ : u 0 = 0) (h₁ : u 1 = 0)
    (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x)
    (hsmooth : ContDiffOn ℝ 2 u (Ioo 0 1))
    (heq : ∀ x ∈ Ioo (0 : ℝ) 1,
      -(x ^ 2 * deriv (deriv u) x) + (-2 * x) * deriv u x = eig * u x) :
    False := by
  let F : ℝ → ℝ := fun x => x ^ 2 * deriv u x
  have hd : DifferentiableOn ℝ u (Ioo 0 1) := hsmooth.differentiableOn (by norm_num)
  have hF (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (-(eig * u x)) x := by
    have hdu : DifferentiableAt ℝ (deriv u) x :=
      ((hsmooth.deriv_of_isOpen isOpen_Ioo (m := 1) (le_refl 2)).contDiffAt
        (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    have hval : 2 * x * deriv u x + x ^ 2 * deriv (deriv u) x = -(eig * u x) := by
      linarith [heq x hx]
    rw [← hval]
    exact hpow.mul hdu.hasDerivAt
  have hFd : DifferentiableOn ℝ F (Ioo 0 1) :=
    fun x hx => (hF x hx).differentiableAt.differentiableWithinAt
  have half : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨p, hp, hp'⟩ := exists_deriv_eq_slope u half.1
    (hc.mono (Icc_subset_Icc le_rfl half.2.le))
    (hd.mono (Ioo_subset_Ioo le_rfl half.2.le))
  have hpU : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans half.2⟩
  have hpF : 0 < F p := by
    dsimp [F]
    rw [hp', h₀, sub_zero, sub_zero]
    exact mul_pos (pow_pos hp.1 _) (div_pos (hpos _ half) half.1)
  by_cases hn : 0 ≤ eig
  · have hdec : AntitoneOn F (Ioo 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hFd.continuousOn
      · simpa only [interior_Ioo] using hFd
      · intro x hx
        rw [interior_Ioo] at hx
        rw [(hF x hx).deriv, neg_nonpos]
        exact mul_nonneg hn (hpos x hx).le
    obtain ⟨z, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hc
    have hM : 0 < u z := (hpos _ half).trans_le (hmax (Ioo_subset_Icc_self half))
    -- The mean value slope on [0, r] gives a flux at most r times the maximum of u.
    let r := min p (F p / (u z + 1))
    have hr₀ : 0 < r := lt_min hp.1 (div_pos hpF (by linarith))
    have hrp : r ≤ p := min_le_left _ _
    have hrU : r ∈ Ioo (0 : ℝ) 1 := ⟨hr₀, hrp.trans_lt hpU.2⟩
    have hrM : r * (u z + 1) ≤ F p :=
      (le_div_iff₀ (by linarith : 0 < u z + 1)).1 (min_le_right _ _)
    obtain ⟨c, hcr, hc'⟩ := exists_deriv_eq_slope u hr₀
      (hc.mono (Icc_subset_Icc le_rfl hrU.2.le))
      (hd.mono (Ioo_subset_Ioo le_rfl hrU.2.le))
    have hcU : c ∈ Ioo (0 : ℝ) 1 := ⟨hcr.1, hcr.2.trans hrU.2⟩
    have hc'₀ : 0 ≤ deriv u c := by
      rw [hc', h₀, sub_zero, sub_zero]
      exact div_nonneg (hpos r hrU).le hr₀.le
    have hbound : F p ≤ r * u z := calc
      F p ≤ F c := hdec hcU hpU (hcr.2.le.trans hrp)
      _ ≤ r ^ 2 * deriv u c := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcr.1.le hcr.2.le _) hc'₀
      _ = r * u r := by
        rw [hc', h₀, sub_zero, sub_zero]
        field_simp
      _ ≤ r * u z := mul_le_mul_of_nonneg_left (hmax (Ioo_subset_Icc_self hrU)) hr₀.le
    linarith [show r * (u z + 1) = r * u z + r by ring]
  · have hinc : MonotoneOn F (Ioo 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hFd.continuousOn
      · simpa only [interior_Ioo] using hFd
      · intro x hx
        rw [interior_Ioo] at hx
        rw [(hF x hx).deriv, ← neg_mul]
        exact mul_nonneg (neg_nonneg.mpr (le_of_not_ge hn)) (hpos x hx).le
    obtain ⟨q, hq, hq'⟩ := exists_deriv_eq_slope u half.2
      (hc.mono (Icc_subset_Icc half.1.le le_rfl))
      (hd.mono (Ioo_subset_Ioo half.1.le le_rfl))
    have hqU : q ∈ Ioo (0 : ℝ) 1 := ⟨half.1.trans hq.1, hq.2⟩
    have hqF : F q < 0 := by
      dsimp [F]
      rw [hq', h₁, zero_sub]
      exact mul_neg_of_pos_of_neg (pow_pos hqU.1 _) (div_neg_of_neg_of_pos
        (neg_lt_zero.mpr (hpos _ half)) (sub_pos.mpr half.2))
    exact (not_lt_of_ge (hinc hpU hqU (hp.2.trans hq.1).le)) (hqF.trans hpF)

end MO508253

open OMA.S_mo_508253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508253.main) := by
  intro h
  have hinterval : {x : ℝ | x * (x - 1) < 0} = Ioo 0 1 := by
    ext x
    change x * (x - 1) < 0 ↔ 0 < x ∧ x < 1
    rw [mul_neg_iff]
    constructor
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> constructor <;> linarith
    · rintro ⟨hx, hy⟩
      exact Or.inl ⟨hx, sub_neg.mpr hy⟩
  have hreg (x : ℝ) (hx : x * (x - 1) = 0) :
      fderiv ℝ (fun y : ℝ => y * (y - 1)) x ≠ 0 := by
    have hρ' : HasDerivAt (fun y : ℝ => y * (y - 1)) (2 * x - 1) x := by
      rw [show 2 * x - 1 = 1 * (x - 1) + x * 1 by ring]
      exact (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)
    intro hzero
    have hdz : deriv (fun y : ℝ => y * (y - 1)) x = 0 := by
      rw [← fderiv_apply_one_eq_deriv, hzero]
      rfl
    rw [hρ'.deriv] at hdz
    rcases mul_eq_zero.mp hx with hx | hx <;> linarith
  have hcase := h ℝ Unit (Module.Basis.singleton Unit ℝ) (fun x => x * (x - 1))
    (by fun_prop) hreg
  simp only [hinterval] at hcase
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo h01.ne
  have ha : Holder 1 (closure (Ioo (0 : ℝ) 1)) (fun x => x ^ 2) := by
    rw [hcl]
    refine ⟨2, by norm_num, ?_⟩
    intro x hx y hy
    rw [Real.rpow_one, Real.dist_eq, show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hx.1 hy.1)]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (abs_nonneg _)
  have hb : Holder 1 (closure (Ioo (0 : ℝ) 1)) (fun x => -2 * x) := by
    refine ⟨2, by norm_num, ?_⟩
    intro x _ y _
    rw [Real.rpow_one, Real.dist_eq, show -2 * x - -2 * y = (-2) * (x - y) by ring, abs_mul]
    norm_num
  have hell (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (ξ : Unit → ℝ) (hξ : ξ ≠ 0) :
      0 < ∑ i, ∑ j, x ^ 2 * ξ i * ξ j := by
    have hξ' : ξ () ≠ 0 := by
      intro hzero
      apply hξ
      funext i
      cases i
      exact hzero
    simp only [Fintype.sum_unique]
    change 0 < x ^ 2 * ξ () * ξ ()
    rw [mul_assoc, ← pow_two]
    exact mul_pos (pow_pos hx.1 _) (sq_pos_of_ne_zero hξ')
  obtain ⟨eig, u, ⟨hsmooth, hcont, hbound, heig⟩, _⟩ := hcase
    (isConnected_Ioo h01) (Metric.isBounded_Ioo 0 1)
    1 (fun _ _ x => x ^ 2) (fun _ x => -2 * x) zero_lt_one le_rfl
    (fun _ _ => ha) (fun _ => hb) (fun _ _ _ _ => by trivial) hell
  rw [frontier_Ioo h01] at hbound
  have h₀ : u 0 = 0 := hbound (by simp)
  have h₁ : u 1 = 0 := hbound (by simp)
  have hpd (f : ℝ → ℝ) (i : Unit) :
      pd (Module.Basis.singleton Unit ℝ) f i = deriv f := by
    funext y
    simp only [pd, Module.Basis.singleton_apply, fderiv_apply_one_eq_deriv]
  have heq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      -(x ^ 2 * deriv (deriv u) x) + (-2 * x) * deriv u x = eig * u x := by
    simpa only [op, Fintype.sum_unique, hpd] using (heig x hx).2
  exact MO508253.no_positive_pair (hcl ▸ hcont) h₀ h₁ (fun x hx => (heig x hx).1) hsmooth heq
