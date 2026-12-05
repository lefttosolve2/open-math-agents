import OMAStatements.S_mo_435446
import Mathlib

/-!
# Proof for MathOverflow 435446

Source: https://mathoverflow.net/questions/435446

We prove both conjuncts of `OMA.S_mo_435446.main`:
1. Given `closure (convexHull ℝ (T '' A)) ⊆ T '' closure (convexHull ℝ A)`, `A.Nonempty`, and
   `LipschitzWith L T`, every point in `closure (convexHull ℝ (T '' A))` is of the form `T z` with
   `z ∈ closure (convexHull ℝ A)`, so its `infEDist` to `T '' A` is at most `(L : ENNReal) *
   infEDist z A ≤ (L : ENNReal) * nonconvexity A`, while every point in `T '' A` lies in
   `closure (convexHull ℝ (T '' A))` and has `infEDist = 0`.
2. Taking `C = Set.univ`, `T = id`, and `X n = insert 0 {x | ∃ m ≥ n, x = (1 / 3 : ℝ) ^ m}`, each
   `X n` is closed (its complement is open), antitone in `n`, `T`-invariant, nonconvex (since
   `(1 / 2) * (1 / 3) ^ n ∉ X n`), and satisfies `closure (convexHull ℝ (X n)) ⊆ [0, (1 / 3) ^ n]`,
   giving `nonconvexity (X n) ≤ ENNReal.ofReal ((1 / 3) ^ n) → 0`.
-/

namespace OMA.P_mo_435446

open EMetric Metric Filter Set Topology OMA.S_mo_435446

private lemma part1 :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : Set E) (T : E → E) (L : NNReal),
      A.Nonempty → LipschitzWith L T →
      closure (convexHull ℝ (T '' A)) ⊆ T '' closure (convexHull ℝ A) →
      nonconvexity (T '' A) ≤ (L : ENNReal) * nonconvexity A := by
  intro E _ _ A T L hA hLip hsub
  unfold nonconvexity
  refine hausdorffEDist_le_of_infEDist ?_ ?_
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := hsub hx
    have h_inf : infEDist (T z) (T '' A) ≤ (L : ENNReal) * infEDist z A := by
      by_cases hL : L = 0
      · subst hL
        obtain ⟨a₀, ha₀⟩ := hA
        have h1 : infEDist (T z) (T '' A) ≤ edist (T z) (T a₀) :=
          infEDist_le_edist_of_mem (mem_image_of_mem T ha₀)
        have h2 : edist (T z) (T a₀) ≤ ((0 : NNReal) : ENNReal) * edist z a₀ := hLip z a₀
        have h3 : infEDist (T z) (T '' A) = 0 :=
          nonpos_iff_eq_zero.mp (by simpa using h1.trans h2)
        simp [h3]
      · have hL0 : (L : ENNReal) ≠ 0 := by simpa using hL
        have hLtop : (L : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
        rw [← ENNReal.div_le_iff' hL0 hLtop, le_infEDist]
        intro a ha
        rw [ENNReal.div_le_iff' hL0 hLtop]
        exact (infEDist_le_edist_of_mem (mem_image_of_mem T ha)).trans (hLip z a)
    exact h_inf.trans (mul_le_mul_of_nonneg_left (infEDist_le_hausdorffEDist_of_mem hz) zero_le)
  · intro x hx
    have hx_cl : x ∈ closure (convexHull ℝ (T '' A)) :=
      subset_closure (subset_convexHull ℝ (T '' A) hx)
    simp [infEDist_zero_of_mem hx_cl]

private lemma part2 :
    ∃ (C : Set ℝ) (T : ℝ → ℝ) (X : ℕ → Set ℝ),
      MapsTo T C C ∧ Antitone X ∧
      (∀ n, X n ⊆ C ∧ IsClosed (X n) ∧ ¬ Convex ℝ (X n) ∧ MapsTo T (X n) (X n)) ∧
      Tendsto (fun n => nonconvexity (X n)) atTop (𝓝 0) := by
  let X : ℕ → Set ℝ := fun n => insert (0 : ℝ) {x : ℝ | ∃ m : ℕ, n ≤ m ∧ x = (1 / 3 : ℝ) ^ m}
  have h_sub_Icc : ∀ n, X n ⊆ Set.Icc (0 : ℝ) ((1 / 3 : ℝ) ^ n) := by
    intro n x hx
    rcases hx with rfl | ⟨m, hmn, rfl⟩
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨by positivity, pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn⟩
  have h_closed : ∀ n, IsClosed (X n) := by
    intro n
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    rcases lt_or_ge x 0 with hx0 | hx0
    · refine Filter.mem_of_superset (Iio_mem_nhds hx0) ?_
      intro y hy hyX
      have hy0 := (h_sub_Icc n hyX).1
      linarith [mem_Iio.mp hy]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (fun h => hx (by simp [X, h]))
      have h_tend : Tendsto (fun m : ℕ => (1 / 3 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (h_tend.eventually (Iio_mem_nhds (half_pos hx_pos)))
      let F : Finset ℝ := (Finset.Ico n M).image (fun m => (1 / 3 : ℝ) ^ m)
      have hF_sub : (F : Set ℝ) ⊆ X n := by
        intro y hy
        simp only [F, Finset.coe_image, Finset.coe_Ico, mem_image, mem_Ico] at hy
        rcases hy with ⟨m, hm, rfl⟩
        exact Or.inr ⟨m, hm.1, rfl⟩
      have hxF : x ∉ (F : Set ℝ) := fun h => hx (hF_sub h)
      have hU_open : IsOpen (Set.Ioi (x / 2) ∩ (F : Set ℝ)ᶜ) :=
        isOpen_Ioi.inter F.finite_toSet.isClosed.isOpen_compl
      refine Filter.mem_of_superset (hU_open.mem_nhds ⟨show x / 2 < x by linarith, hxF⟩) ?_
      intro y ⟨hy_gt, hy_notF⟩ hyX
      rcases hyX with rfl | ⟨m, hmn, rfl⟩
      · linarith [mem_Ioi.mp hy_gt]
      · have hm_lt : m < M := by
          by_contra hm_ge
          have hm_small := hM m (not_lt.mp hm_ge)
          linarith [mem_Ioi.mp hy_gt]
        exact hy_notF (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨hmn, hm_lt⟩, rfl⟩))
  have h_nonconvex : ∀ n, ¬ Convex ℝ (X n) := by
    intro n hconv
    have h0 : (0 : ℝ) ∈ X n := Or.inl rfl
    have h1 : (1 / 3 : ℝ) ^ n ∈ X n := Or.inr ⟨n, le_rfl, rfl⟩
    have hmid :=
      hconv h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero] at hmid
    have hpos : 0 < (1 / 3 : ℝ) ^ n := by positivity
    rcases hmid with heq | ⟨m, _, heq⟩
    · linarith
    · rcases le_or_gt m n with hm_le | hm_gt
      · have hpow : (1 / 3 : ℝ) ^ n ≤ (1 / 3 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le
        linarith
      · have hm1 : n + 1 ≤ m := hm_gt
        have hpow : (1 / 3 : ℝ) ^ m ≤ (1 / 3 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1
        rw [pow_succ'] at hpow
        linarith
  have h_antitone : Antitone X := by
    intro n₁ n₂ hle x hx
    rcases hx with rfl | ⟨m, hm, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨m, le_trans hle hm, rfl⟩
  have h_le : ∀ n, nonconvexity (X n) ≤ ENNReal.ofReal ((1 / 3 : ℝ) ^ n) := by
    intro n
    unfold nonconvexity
    have h_cl_sub : closure (convexHull ℝ (X n)) ⊆ Set.Icc (0 : ℝ) ((1 / 3 : ℝ) ^ n) :=
      closure_minimal (convexHull_min (h_sub_Icc n) (convex_Icc _ _)) isClosed_Icc
    refine hausdorffEDist_le_of_infEDist ?_ ?_
    · intro x hx
      have hx_icc := h_cl_sub hx
      have h0X : (0 : ℝ) ∈ X n := Or.inl rfl
      refine (infEDist_le_edist_of_mem h0X).trans ?_
      rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx_icc.1]
      exact ENNReal.ofReal_le_ofReal hx_icc.2
    · intro x hx
      have hx_cl : x ∈ closure (convexHull ℝ (X n)) :=
        subset_closure (subset_convexHull ℝ (X n) hx)
      simp [infEDist_zero_of_mem hx_cl]
  have h_pow : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 3 : ℝ) ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num))
  refine ⟨Set.univ, id, X, fun _ _ => trivial, h_antitone, ?_, ?_⟩
  · intro n
    exact ⟨Set.subset_univ _, h_closed n, h_nonconvex n, fun _ hx => hx⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_pow (fun _ => zero_le) h_le

theorem mo_435446_proof : type_of% @OMA.S_mo_435446.main := ⟨part1, part2⟩

end OMA.P_mo_435446

open OMA.P_mo_435446

theorem OMA.solution : type_of% @OMA.S_mo_435446.main := mo_435446_proof
