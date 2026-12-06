import OMAStatements.S_mo_478453

namespace OMA.X_mo_478453

open OMA.S_mo_478453 MeasureTheory Set Filter Topology

lemma subgrad (f : Plane → ℝ) (hf : ConvexOn ℝ univ f) (hc : Continuous f) (x0 : Plane) :
    ∃ l : Plane →L[ℝ] ℝ, ∀ y, f x0 + l (y - x0) ≤ f y := by
  let s : Set (Plane × ℝ) := {p | p.1 ∈ univ ∧ f p.1 < p.2}
  have hs1 : Convex ℝ s := hf.convex_strict_epigraph
  have hs2 : IsOpen s := by
    have : s = {p : Plane × ℝ | f p.1 < p.2} := by ext p; simp [s]
    rw [this]; exact isOpen_lt (hc.comp continuous_fst) continuous_snd
  have hx : ((x0, f x0) : Plane × ℝ) ∉ s := by simp [s]
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hs1 hs2 hx
  let L : Plane →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ Plane ℝ)
  set β : ℝ := φ ((0 : Plane), (1 : ℝ)) with hβdef
  have hsplit : ∀ y t, φ (y, t) = L y + t * β := by
    intro y t
    have : ((y, t) : Plane × ℝ) = (y, 0) + t • ((0 : Plane), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
    rfl
  have hβ : β < 0 := by
    have := hφ (x0, f x0 + 1) (by simp [s])
    rw [hsplit, hsplit] at this
    linarith
  have hb0 : β ≠ 0 := hβ.ne
  have key : ∀ y, L y + f y * β ≤ L x0 + f x0 * β := by
    intro y
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := hφ (y, f y + ε / (-β)) (by simp only [s, mem_ofPred_eq, mem_univ, true_and]; have : 0 < ε / (-β) := div_pos hε (by linarith); linarith)
    rw [hsplit, hsplit] at this
    have e : (f y + ε / -β) * β = f y * β - ε := by field_simp; ring
    rw [e] at this
    linarith
  refine ⟨(1 / (-β)) • L, fun y => ?_⟩
  have hk := key y
  have hnb : 0 < -β := by linarith
  show f x0 + ((1 / -β) • L) (y - x0) ≤ f y
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub]
  have e : f x0 + 1 / -β * (L y - L x0) =
      f y - (1 / -β) * (L x0 + f x0 * β - (L y + f y * β)) := by
    field_simp; ring
  rw [e]
  have := mul_nonneg (le_of_lt (one_div_pos.2 hnb)) (sub_nonneg.2 hk)
  linarith

lemma affineMax_le (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (f : Plane → ℝ)
    (h : ∀ k x, l k x + c k ≤ f x) : ∀ n x, affineMax l c n x ≤ f x := by
  intro n x
  induction n with
  | zero => exact h 0 x
  | succ n ih => exact max_le ih (h _ x)

lemma le_affineMax (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) :
    ∀ n k, k ≤ n → ∀ x, l k x + c k ≤ affineMax l c n x := by
  intro n
  induction n with
  | zero => intro k hk x; obtain rfl : k = 0 := by omega
            exact le_rfl
  | succ n ih =>
    intro k hk x
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact le_trans (ih k (by omega) x) (le_max_left _ _)
    · obtain rfl : k = n + 1 := by omega
      exact le_max_right _ _

lemma affineMax_cont (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) : ∀ n, Continuous (affineMax l c n) := by
  intro n
  induction n with
  | zero => exact (l 0).continuous.add continuous_const
  | succ n ih => exact ih.max ((l (n + 1)).continuous.add continuous_const)

lemma affineMax_convex (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) :
    ∀ n, ConvexOn ℝ univ (affineMax l c n) := by
  have ha : ∀ k, ConvexOn ℝ univ (fun x : Plane => l k x + c k) := fun k =>
    ((l k : Plane →ₗ[ℝ] ℝ).convexOn convex_univ).add (convexOn_const _ convex_univ)
  intro n
  induction n with
  | zero => exact ha 0
  | succ n ih => exact ih.sup (ha (n + 1))

lemma affineMax_growth (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) :
    ∀ n, LinearGrowth (affineMax l c n) := by
  have ha : ∀ k x, |l k x + c k| ≤ (‖l k‖ + |c k|) * (1 + ‖x‖) := by
    intro k x
    have h1 : |l k x| ≤ ‖l k‖ * ‖x‖ := by
      rw [← Real.norm_eq_abs]; exact (l k).le_opNorm x
    have h2 := abs_add_le (l k x) (c k)
    have h3 : 0 ≤ ‖l k‖ := norm_nonneg _
    have h4 : 0 ≤ ‖x‖ := norm_nonneg _
    have h5 : 0 ≤ |c k| := abs_nonneg _
    nlinarith
  intro n
  induction n with
  | zero => exact ⟨_, by positivity, ha 0⟩
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨C + (‖l (n + 1)‖ + |c (n + 1)|), by positivity, fun x => ?_⟩
    have := abs_max_le_max_abs_abs (a := affineMax l c n x) (b := l (n + 1) x + c (n + 1))
    have h1 := hC x
    have h2 := ha (n + 1) x
    have h3 : max |affineMax l c n x| |l (n + 1) x + c (n + 1)| ≤
        |affineMax l c n x| + |l (n + 1) x + c (n + 1)| :=
      max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)
    show |max (affineMax l c n x) (l (n + 1) x + c (n + 1))| ≤ _
    nlinarith

lemma integrable_growth (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : Plane => ‖x‖) μ) (f : Plane → ℝ) (hc : Continuous f)
    (hg : LinearGrowth f) : Integrable f μ := by
  obtain ⟨C, hC0, hC⟩ := hg
  refine Integrable.mono' ((integrable_const C).add (hμ.const_mul C)) hc.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  have := hC x
  simp only [Pi.add_apply]
  linarith

end OMA.X_mo_478453

open OMA.S_mo_478453 OMA.X_mo_478453 MeasureTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_478453.main := by
  intro μ ν _ _ hμ hν
  constructor
  · intro h l c n
    exact h _ (affineMax_convex l c n) (affineMax_growth l c n)
  · intro h f hf hg
    have hc : Continuous f := hf.locallyLipschitz.continuous
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Plane
    choose l hl using fun k => subgrad f hf hc (q k)
    let c : ℕ → ℝ := fun k => f (q k) - l k (q k)
    have hlc : ∀ k x, l k x + c k = f (q k) + l k (x - q k) := by
      intro k x; simp only [c, map_sub]; ring
    have hle : ∀ k x, l k x + c k ≤ f x := fun k x => by rw [hlc]; exact hl k x
    have hA : ∀ n x, affineMax l c n x ≤ f x := affineMax_le l c f hle
    have hB : ∀ n x, l 0 x + c 0 ≤ affineMax l c n x := fun n x =>
      le_affineMax l c n 0 (Nat.zero_le n) x
    have hlim : ∀ x, Tendsto (fun n => affineMax l c n x) atTop (𝓝 (f x)) := by
      intro x
      rw [tendsto_order]
      refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => lt_of_le_of_lt (hA n x) ha⟩
      let U : Set Plane := {y | a < 2 * f y - f ((2 : ℝ) • y - x)}
      have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
      have hxU : x ∈ U := by
        show a < 2 * f x - f ((2 : ℝ) • x - x)
        rw [two_smul, add_sub_cancel_right]; linarith
      obtain ⟨k, hk⟩ := hq.exists_mem_open hU ⟨x, hxU⟩
      refine eventually_atTop.2 ⟨k, fun n hn => ?_⟩
      have h1 := le_affineMax l c n k hn x
      have h2 := hl k ((2 : ℝ) • q k - x)
      have e1 : (2 : ℝ) • q k - x - q k = -(x - q k) := by
        rw [two_smul]; abel
      rw [e1, map_neg] at h2
      have h3 : a < 2 * f (q k) - f ((2 : ℝ) • q k - x) := hk
      rw [hlc] at h1
      linarith
    have hfi : ∀ (m : Measure Plane) [IsProbabilityMeasure m], Integrable (fun x : Plane => ‖x‖) m →
        Tendsto (fun n => ∫ x, affineMax l c n x ∂m) atTop (𝓝 (∫ x, f x ∂m)) := by
      intro m _ hm
      have i1 : Integrable f m := integrable_growth m hm f hc hg
      have i0 : Integrable (fun x => l 0 x + c 0) m :=
        integrable_growth m hm _ ((l 0).continuous.add continuous_const)
          (affineMax_growth l c 0)
      refine tendsto_integral_of_dominated_convergence (fun x => |l 0 x + c 0| + |f x|)
        (fun n => (affineMax_cont l c n).aestronglyMeasurable) (i0.abs.add i1.abs)
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall hlim)
      rw [Real.norm_eq_abs, abs_le]
      have := hA n x
      have := hB n x
      constructor
      · have := neg_abs_le (l 0 x + c 0)
        have := abs_nonneg (f x)
        linarith
      · have := le_abs_self (f x)
        have := abs_nonneg (l 0 x + c 0)
        linarith
    exact le_of_tendsto_of_tendsto' (hfi μ hμ) (hfi ν hν) fun n => h l c n
