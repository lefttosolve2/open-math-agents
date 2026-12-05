import OMAStatements.S_mo_269970
import Mathlib

namespace OMA.H269970

/-- A homotopy equivalence onto a path-connected space forces any two points to be joined. -/
theorem joined_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (h : ContinuousMap.HomotopyEquiv X Y) (x x' : X) : Joined x x' := by
  obtain ⟨H⟩ := h.left_inv
  have h1 : Joined (h.invFun (h.toFun x)) x := ⟨H.evalAt x⟩
  have h2 : Joined (h.invFun (h.toFun x')) x' := ⟨H.evalAt x'⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (h.toFun x) (h.toFun x')
  have h3 : Joined (h.invFun (h.toFun x)) (h.invFun (h.toFun x')) :=
    ⟨γ.map h.invFun.continuous⟩
  exact h1.symm.trans (h3.trans h2)

/-- A set containing points of norm at most `t` and at least `t` but no point of norm `t`
is not homotopy equivalent to a path-connected set. -/
theorem no_equiv_of_gap {E : Type*} [NormedAddCommGroup E] (L S : Set E)
    (hS : IsPathConnected S) (t : ℝ) (x₁ x₂ : E) (h₁ : x₁ ∈ L) (h₂ : x₂ ∈ L)
    (ht₁ : ‖x₁‖ ≤ t) (ht₂ : t ≤ ‖x₂‖) (hL : ∀ x ∈ L, ‖x‖ ≠ t) :
    IsEmpty (ContinuousMap.HomotopyEquiv L S) := by
  refine ⟨fun h => ?_⟩
  haveI : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp hS
  obtain ⟨γ⟩ := joined_of_homotopyEquiv h (⟨x₁, h₁⟩ : L) ⟨x₂, h₂⟩
  have hc : Continuous fun τ : unitInterval => ‖((γ τ : L) : E)‖ := by fun_prop
  have hi := intermediate_value_univ (0 : unitInterval) 1 hc
  have ht : t ∈ Set.Icc ‖((γ 0 : L) : E)‖ ‖((γ 1 : L) : E)‖ := by simpa using ⟨ht₁, ht₂⟩
  obtain ⟨τ, hτ⟩ := hi ht
  exact hL _ (γ τ).2 hτ

/-- The scale set: zero together with the powers of `q`. -/
noncomputable def ZZ (q : ℝ) : Set ℝ := insert 0 (Set.range fun k : ℕ => q ^ k)

/-- The radial profile. -/
noncomputable def psi (ε q s : ℝ) : ℝ := (1 + ε) * Metric.infDist s (ZZ q)

/-- The modified distance. -/
noncomputable def dd (ε q : ℝ) {E : Type*} [NormedAddCommGroup E] (x y : E) : ℝ :=
  max ‖x - y‖ |psi ε q ‖x‖ - psi ε q ‖y‖|

theorem psi_lip (ε q : ℝ) (hε : 0 < ε) (a b : ℝ) :
    |psi ε q a - psi ε q b| ≤ (1 + ε) * |a - b| := by
  unfold psi
  rw [← mul_sub, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
  have h1 : Metric.infDist a (ZZ q) ≤ Metric.infDist b (ZZ q) + dist a b :=
    Metric.infDist_le_infDist_add_dist
  have h2 : Metric.infDist b (ZZ q) ≤ Metric.infDist a (ZZ q) + dist b a :=
    Metric.infDist_le_infDist_add_dist
  rw [Real.dist_eq] at h1 h2
  rw [abs_sub_comm b a] at h2
  have h3 : |Metric.infDist a (ZZ q) - Metric.infDist b (ZZ q)| ≤ |a - b| :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_left h3 (by linarith)

theorem psi_cont (ε q : ℝ) : Continuous (psi ε q) := by
  unfold psi
  exact continuous_const.mul (Metric.continuous_infDist_pt _)

section metric
variable {E : Type*} [NormedAddCommGroup E] (ε q : ℝ)

theorem dd_self (x : E) : dd ε q x x = 0 := by simp [dd]

theorem dd_eq_zero (x y : E) (h : dd ε q x y = 0) : x = y := by
  have h1 : ‖x - y‖ ≤ 0 := h ▸ le_max_left _ _
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

theorem dd_comm (x y : E) : dd ε q x y = dd ε q y x := by
  unfold dd
  rw [norm_sub_rev, abs_sub_comm]

theorem dd_triangle (x y z : E) : dd ε q x z ≤ dd ε q x y + dd ε q y z := by
  unfold dd
  apply max_le
  · have h := dist_triangle x y z
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
    exact h.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le _ (psi ε q ‖y‖) _).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem le_dd (x y : E) : ‖x - y‖ ≤ dd ε q x y := le_max_left _ _

theorem dd_le (hε : 0 < ε) (x y : E) : dd ε q x y ≤ (1 + ε) * ‖x - y‖ := by
  unfold dd
  apply max_le
  · nlinarith [norm_nonneg (x - y)]
  · exact (psi_lip ε q hε _ _).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by linarith))

theorem dd_zero (hε : 0 < ε) (x : E) : dd ε q x 0 = max ‖x‖ (psi ε q ‖x‖) := by
  have h0 : psi ε q 0 = 0 := by
    unfold psi
    rw [Metric.infDist_zero_of_mem (by simp [ZZ]), mul_zero]
  have hn : 0 ≤ psi ε q ‖x‖ := mul_nonneg (by linarith) Metric.infDist_nonneg
  simp [dd, h0, abs_of_nonneg hn]

end metric

theorem psi_b (ε q : ℝ) (hε : 0 < ε) (hq0 : 0 < q) (k : ℕ) :
    psi ε q ((1 + ε) * q ^ k / (2 + ε)) ≤ (1 + ε) * q ^ k / (2 + ε) := by
  have hQ : 0 < q ^ k := pow_pos hq0 k
  have hmem : q ^ k ∈ ZZ q := Or.inr ⟨k, rfl⟩
  have h := Metric.infDist_le_dist_of_mem (x := (1 + ε) * q ^ k / (2 + ε)) hmem
  rw [Real.dist_eq] at h
  have hb : (1 + ε) * q ^ k / (2 + ε) ≤ q ^ k := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [abs_of_nonpos (by linarith)] at h
  unfold psi
  have he : (1 + ε) * (q ^ k - (1 + ε) * q ^ k / (2 + ε)) = (1 + ε) * q ^ k / (2 + ε) := by
    field_simp; ring
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 + ε)
  linarith

theorem psi_t (ε q : ℝ) (hε : 0 < ε) (hq0 : 0 < q) (hq1 : q < 1)
    (hq : 2 * q * (2 + ε) = ε) (k : ℕ) :
    (1 + ε) * q ^ k / (2 + ε) < psi ε q ((q ^ k + q * q ^ k) / 2) := by
  have hQ : 0 < q ^ k := pow_pos hq0 k
  have hqQ : 0 < q * q ^ k := mul_pos hq0 hQ
  have hqQ' : q * q ^ k < q ^ k := by nlinarith
  have hne : (ZZ q).Nonempty := ⟨0, Or.inl rfl⟩
  have hlow : (q ^ k - q * q ^ k) / 2 ≤ Metric.infDist ((q ^ k + q * q ^ k) / 2) (ZZ q) := by
    rw [Metric.le_infDist hne]
    intro z hz
    rw [Real.dist_eq]
    rcases hz with rfl | ⟨j, rfl⟩
    · exact le_trans (by linarith) (le_abs_self _)
    · rcases le_or_gt j k with hj | hj
      · have h1 : q ^ k ≤ q ^ j := pow_le_pow_of_le_one hq0.le hq1.le hj
        exact le_trans (by linarith) (neg_le_abs _)
      · have h1 : q ^ j ≤ q ^ (k + 1) := pow_le_pow_of_le_one hq0.le hq1.le hj
        rw [pow_succ] at h1
        exact le_trans (by linarith) (le_abs_self _)
  unfold psi
  have e : (1 + ε) * ((q ^ k - q * q ^ k) / 2) * (2 + ε) = (1 + ε) * q ^ k * (1 + ε / 4) := by
    linear_combination (-(1 + ε) * q ^ k / 4) * hq
  have h1 : (1 + ε) * q ^ k / (2 + ε) < (1 + ε) * ((q ^ k - q * q ^ k) / 2) := by
    rw [div_lt_iff₀ (by linarith), e]
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 1 + ε) hQ) hε]
  have h2 := mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ 1 + ε)
  linarith

theorem t_lt_b (ε q : ℝ) (hε : 0 < ε) (hq0 : 0 < q)
    (hq : 2 * q * (2 + ε) = ε) (k : ℕ) :
    (q ^ k + q * q ^ k) / 2 < (1 + ε) * q ^ k / (2 + ε) := by
  have hQ : 0 < q ^ k := pow_pos hq0 k
  rw [lt_div_iff₀ (by linarith)]
  have e : (q ^ k + q * q ^ k) / 2 * (2 + ε) = q ^ k * (1 + 3 * ε / 4) := by
    linear_combination (q ^ k / 4) * hq
  rw [e]
  nlinarith [mul_pos hQ hε]

end OMA.H269970

open OMA.H269970

theorem OMA.solution : type_of% @OMA.S_mo_269970.main := by
  intro n hn ε hε
  have hq0 : 0 < ε / (4 + 2 * ε) := by positivity
  have hq : 2 * (ε / (4 + 2 * ε)) * (2 + ε) = ε := by field_simp; ring
  have hq1 : ε / (4 + 2 * ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  generalize ε / (4 + 2 * ε) = q at hq0 hq hq1
  refine ⟨dd ε q, dd_self ε q, dd_eq_zero ε q, dd_comm ε q, dd_triangle ε q, ?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_⟩
    · rw [inv_mul_le_iff₀ (by linarith)]
      exact dd_le ε q hε x y
    · have h1 := le_dd ε q x y
      nlinarith [norm_nonneg (x - y)]
  · intro r₀ hr₀
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr₀ hq1
    have hQ : 0 < q ^ k := pow_pos hq0 k
    have hpb := psi_b ε q hε hq0 k
    have hpt := psi_t ε q hε hq0 hq1 hq k
    have htb := t_lt_b ε q hε hq0 hq k
    have hb0 : 0 < (1 + ε) * q ^ k / (2 + ε) := by positivity
    have hbQ : (1 + ε) * q ^ k / (2 + ε) < q ^ k := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have ht0 : 0 ≤ (q ^ k + q * q ^ k) / 2 := by positivity
    generalize (1 + ε) * q ^ k / (2 + ε) = b at hpb hpt htb hb0 hbQ
    generalize (q ^ k + q * q ^ k) / 2 = t at hpt htb ht0
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hnorm : ∀ s : ℝ, 0 ≤ s → ‖s • e‖ = s := fun s hs => by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg hs]
    have hx₂ : dd ε q (b • e) 0 = b := by
      rw [dd_zero ε q hε, hnorm b hb0.le]
      exact max_eq_left hpb
    have hcont : Continuous fun s : ℝ => dd ε q (s • e) 0 := by
      have h1 : (fun s : ℝ => dd ε q (s • e) 0)
          = fun s : ℝ => max ‖s • e‖ (psi ε q ‖s • e‖) := funext fun s => dd_zero ε q hε _
      rw [h1]
      have h2 := psi_cont ε q
      fun_prop
    have hivt := intermediate_value_Icc ht0 hcont.continuousOn
    have hmem : b ∈ Set.Icc (dd ε q ((0 : ℝ) • e) 0) (dd ε q (t • e) 0) := by
      constructor
      · rw [zero_smul, dd_self]
        exact hb0.le
      · rw [dd_zero ε q hε, hnorm t ht0]
        exact le_trans hpt.le (le_max_right _ _)
    obtain ⟨s₁, ⟨hs0, hs1⟩, hs⟩ := hivt hmem
    have hgap : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | dd ε q x 0 = b}, ‖x‖ ≠ t := by
      intro x hx hxt
      have h1 : dd ε q x 0 = b := hx
      rw [dd_zero ε q hε, hxt] at h1
      have h2 := le_max_right t (psi ε q t)
      linarith
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hn
    have hx₁ : ‖s₁ • e‖ ≤ t := by rw [hnorm s₁ hs0]; exact hs1
    have hx₂' : t ≤ ‖b • e‖ := by rw [hnorm b hb0.le]; exact htb.le
    refine ⟨b, hb0, lt_trans hbQ hk, ?_, ?_⟩
    · exact no_equiv_of_gap _ _ (isPathConnected_sphere hrank 0 (by positivity)) t
        (s₁ • e) (b • e) hs hx₂ hx₁ hx₂' hgap
    · exact no_equiv_of_gap _ _ (isPathConnected_sphere hrank 0 (by positivity)) t
        (s₁ • e) (b • e) hs hx₂ hx₁ hx₂' hgap
