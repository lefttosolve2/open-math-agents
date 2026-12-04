import OMAStatements.S_mo_479212

open OMA.S_mo_479212 Set Filter Metric Function
open scoped NNReal Topology

namespace OMA.FlowProof

lemma forward {d : ℕ} {f : E d → E d} (hf : IsTimeOneMap f) :
    ∃ (L : NNReal) (B : ℝ), ∀ N : ℕ, ∃ (n : ℕ) (g : E d → E d),
      N < n ∧ Nat.iterate g n = f ∧ LipschitzWith L (fun x => (n : ℝ) • (g x - x)) ∧
      ‖(n : ℝ) • (g 0 - 0)‖ ≤ B := by
  obtain ⟨V, K, Φ, hK, H⟩ := hf
  have hd : ∀ x t, HasDerivAt (fun s => Φ s x) (V (Φ t x)) t := fun x => (H x).2.1
  have h0 : ∀ x, Φ 0 x = x := fun x => (H x).1
  have hc : ∀ x, Continuous (fun t => Φ t x) := fun x => continuous_iff_continuousAt.mpr fun t => (hd x t).continuousAt
  have hadd (a b : ℝ) (x : E d) : Φ (a + b) x = Φ b (Φ a x) := by
    have hu := ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (t₀ := 0) (K := K)
      (f := fun t => Φ (a + t) x) (g := fun t => Φ t (Φ a x))
      (by intro t y hy z hz; exact hK y z)
      (fun t => ⟨by simpa [add_comm] using (hd x (t + a)).comp_add_const t a, trivial⟩)
      (fun t => ⟨hd (Φ a x) t, trivial⟩) (by simp [h0])
    exact congrFun hu b
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : E d) :
      dist (Φ t x) (Φ t y) ≤ Real.exp K * dist x y := by
    have h := dist_le_of_trajectories_ODE (v := fun _ => V) (f := fun s => Φ s x)
      (g := fun s => Φ s y) (fun _ => hK) (hc x).continuousOn
      (fun s _ => (hd x s).hasDerivWithinAt) (hc y).continuousOn
      (fun s _ => (hd y s).hasDerivWithinAt) (δ := dist x y) (a := 0) (b := 1)
      (by rw [h0, h0]) t ht
    rw [sub_zero] at h
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2, K.2])) dist_nonneg)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (hK.continuous.comp (hc 0)).norm.continuousOn
  refine ⟨K * (Real.exp K).toNNReal, B, fun N => ?_⟩
  let n := N+1
  let h : ℝ := (n : ℝ)⁻¹
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have hh : h ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by dsimp [n]; norm_cast; omega)⟩
  have hnh : (n : ℝ) * h = 1 := mul_inv_cancel₀ hn.ne'
  refine ⟨n, Φ h, Nat.lt_succ_self _, ?_, ?_, ?_⟩
  · have step (m : ℕ) (x : E d) : (Φ h)^[m] x = Φ ((m : ℝ) * h) x := by
      induction m with
      | zero => simp [h0]
      | succ m ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul, hadd]
    funext x
    rw [step, hnh, (H x).2.2]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (f := fun t => Φ t x - Φ t y) (f' := fun t => V (Φ t x) - V (Φ t y))
      (C := (K : ℝ) * Real.exp K * dist x y)
      (fun t _ => ((hd x t).sub (hd y t)).hasDerivWithinAt)
      (fun t ht => by
        rw [← dist_eq_norm, mul_assoc]
        exact (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hg t (Ico_subset_Icc_self ht) x y) K.2)) h hh
    rw [h0, h0, sub_zero] at hm
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hn.le, NNReal.coe_mul,
      Real.coe_toNNReal _ (Real.exp_nonneg _)]
    rw [show Φ h x - x - (Φ h y - y) = Φ h x - Φ h y - (x - y) by abel]
    calc
      _ ≤ (n : ℝ) * ((K : ℝ) * Real.exp K * dist x y * h) := mul_le_mul_of_nonneg_left hm hn.le
      _ = ((n : ℝ) * h) * ((K : ℝ) * Real.exp K * dist x y) := by ring
      _ = _ := by rw [hnh, one_mul]
  · rw [sub_zero, norm_smul, Real.norm_of_nonneg hn.le]
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
      (fun t _ => (hd 0 t).hasDerivWithinAt) (C := B)
      (fun t ht => hB ⟨t, Ico_subset_Icc_self ht, rfl⟩) h hh
    rw [h0, sub_zero, sub_zero] at hm
    calc
      _ ≤ (n : ℝ) * (B * h) := mul_le_mul_of_nonneg_left hm hn.le
      _ = ((n : ℝ) * h) * B := by ring
      _ = B := by rw [hnh, one_mul]

variable {X : Type*} [NormedAddCommGroup X]

lemma growth {V : X → X} {K : NNReal} (hV : LipschitzWith K V) (x : X) :
    ‖V x‖ ≤ ‖V 0‖ + (K : ℝ) * ‖x‖ := by
  have h := hV.dist_le_mul x 0
  rw [dist_eq_norm, dist_zero_right] at h
  linarith [norm_le_insert' (V x) (V 0)]

lemma uniform {W : ℕ → X → X} {V : X → X} {K : NNReal} {l : Filter ℕ}
    (hW : ∀ i, LipschitzWith K (W i)) (hV : LipschitzWith K V)
    (hlim : ∀ x, Tendsto (fun i => W i x) l (𝓝 (V x))) {S : Set X} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ x ∈ S, dist (V x) (W i x) ≤ ε := by
  classical
  let r := ε / (3 * ((K : ℝ) + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : (K : ℝ) * r ≤ ε / 3 := by
    have he : ((K : ℝ) + 1) * r = ε / 3 := by dsimp [r]; field_simp
    linarith
  obtain ⟨J, hJ⟩ := hS.elim_finite_subcover (fun y : X => ball y r)
    (fun _ => isOpen_ball) (fun y _ => mem_iUnion.mpr ⟨y, mem_ball_self hr⟩)
  have hj : ∀ᶠ i in l, ∀ y ∈ J, dist (W i y) (V y) < ε / 3 :=
    (eventually_all_finset J).mpr fun y _ => (Metric.tendsto_nhds.mp (hlim y)) _ (by positivity)
  filter_upwards [hj] with i hi x hx
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hJ hx)
  obtain ⟨hyJ, hxy⟩ := mem_iUnion.mp hy
  have hxy' := mem_ball.mp hxy
  have h₁ := (hV.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hxy'.le K.2)
  have h₂ := ((hW i).dist_le_mul x y).trans (mul_le_mul_of_nonneg_left hxy'.le K.2)
  have h₃ := dist_triangle (V x) (V y) (W i x)
  have h₄ := dist_triangle (V y) (W i y) (W i x)
  rw [dist_comm (V y) (W i y), dist_comm (W i y) (W i x)] at h₄
  linarith [hi y hyJ]

variable [NormedSpace ℝ X]

lemma global [CompleteSpace X] {V : X → X} {K : NNReal} (hV : LipschitzWith K V) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  have localSol (n : ℕ) : ∃ α : ℝ → X, α 0 = x ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), HasDerivAt α (V (α t)) t := by
    let T : NNReal := ⟨(n : ℝ) + 1, by positivity⟩
    have hT : (0 : ℝ) < T := by change 0 < (n : ℝ) + 1; positivity
    let R := max 0 (gronwallBound ‖x‖ K ‖V 0‖ T)
    have hR : 0 ≤ R := le_max_left _ _
    let c : X → ℝ := fun y => min 1 (max 0 (R + 1 - ‖y‖))
    let U : X → X := fun y => c y • V y
    have hc0 (y : X) : 0 ≤ c y := le_min zero_le_one (le_max_left _ _)
    have hc1 (y : X) : c y ≤ 1 := min_le_left _ _
    have hcL : LipschitzWith 1 c := by
      have h : LipschitzWith 1 fun y : X => R + 1 - ‖y‖ := by
        apply LipschitzWith.of_dist_le_mul
        intro y z
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul,
          show R + 1 - ‖y‖ - (R + 1 - ‖z‖) = ‖z‖ - ‖y‖ by ring, abs_sub_comm]
        exact abs_norm_sub_norm_le y z
      exact (h.const_max 0).const_min 1
    have hg (y : X) : ‖U y‖ ≤ ‖V 0‖ + (K : ℝ) * ‖y‖ := by
      rw [show U y = c y • V y from rfl, norm_smul, Real.norm_of_nonneg (hc0 y)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc1 y)).trans (growth hV y)
    let M : NNReal := ⟨‖V 0‖ + (K : ℝ) * (R + 1), by positivity⟩
    have hb (y : X) : ‖U y‖ ≤ M := by
      by_cases h : ‖y‖ ≤ R + 1
      · exact (hg y).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h K.2))
      · have hz : c y = 0 := by dsimp [c]; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
        simp [U, hz]
    let A := M * T
    let P : NNReal := ⟨‖V 0‖ + (K : ℝ) * (‖x‖ + (A : ℝ)), by positivity⟩
    have hUL : LipschitzOnWith (P + K) U (closedBall x A) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      have hy' : ‖y‖ ≤ ‖x‖ + A := by
        have := mem_closedBall.mp hy
        rw [dist_eq_norm] at this
        linarith [norm_le_insert' y x]
      have hV' : ‖V y‖ ≤ P := (growth hV y).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy' K.2))
      have hc := hcL.dist_le_mul y z
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hc
      have hv := hV.dist_le_mul y z
      rw [dist_eq_norm] at hv
      rw [dist_eq_norm, show U y - U z = (c y - c z) • V y + c z • (V y - V z) by
        simp [U, sub_smul, smul_sub]]
      calc
        _ ≤ ‖(c y - c z) • V y‖ + ‖c z • (V y - V z)‖ := norm_add_le _ _
        _ ≤ dist y z * (P : ℝ) + 1 * ((K : ℝ) * dist y z) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hc0 z)]
          exact add_le_add (mul_le_mul hc hV' (norm_nonneg _) dist_nonneg)
            (mul_le_mul (hc1 z) hv (norm_nonneg _) zero_le_one)
        _ = _ := by push_cast; ring
    have h0 : (0 : ℝ) ∈ Icc (-(T : ℝ)) T := ⟨by simp, T.2⟩
    have hPL : IsPicardLindelof (fun _ => U) (⟨0, h0⟩ : Icc (-(T : ℝ)) T) x A 0 M (P + K) :=
      { lipschitzOnWith := fun _ _ => hUL
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ y _ => hb y
        mul_max_le := by simp [A] }
    obtain ⟨α, hx, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hd (t : ℝ) (ht : t ∈ Ioo (-(T : ℝ)) T) : HasDerivAt α (U (α t)) t :=
      (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have aux {β : ℝ → X} {β' : ℝ → X} (hβ0 : β 0 = x) {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ))
        (hβ : ∀ u ∈ Icc 0 s, HasDerivAt β (β' u) u)
        (hb' : ∀ u ∈ Icc 0 s, ‖β' u‖ ≤ ‖V 0‖ + (K : ℝ) * ‖β u‖) : ‖β s‖ ≤ R := by
      have h := norm_le_gronwallBound_of_norm_deriv_right_le (f' := β') (K := K) (ε := ‖V 0‖)
        (a := 0) (b := s) (fun u hu => (hβ u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hβ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (by rw [hβ0])
        (fun u hu => by linarith [hb' u (Ico_subset_Icc_self hu)]) s ⟨hs.1, le_rfl⟩
      rw [sub_zero] at h
      exact h.trans ((gronwallBound_mono (norm_nonneg x) (norm_nonneg (V 0)) K.2 hs.2).trans (le_max_right _ _))
    refine ⟨α, hx, fun t ht => ?_⟩
    change t ∈ Ioo (-(T : ℝ)) T at ht
    have hαt : ‖α t‖ ≤ R := by
      rcases le_total 0 t with ht0 | ht0
      · exact aux hx ⟨ht0, ht.2.le⟩ (fun u hu => hd u ⟨by linarith [hu.1], hu.2.trans_lt ht.2⟩)
          (fun u _ => hg (α u))
      · have h := aux (β := fun s => α (-s)) (β' := fun s => -U (α (-s))) (by simpa using hx)
          (s := -t) ⟨by linarith, by linarith [ht.1]⟩
          (fun u hu => by
            have hh := (hd (-u) ⟨by linarith [hu.2, ht.1], by linarith [hu.1]⟩).scomp u (hasDerivAt_neg u)
            simpa [Function.comp_def] using hh)
          (fun u _ => by simpa using hg (α (-u)))
        simpa using h
    have heq : c (α t) = 1 := min_eq_left (le_max_of_le_right (by linarith))
    simpa [U, heq] using hd t ht
  choose α h0 hd using localSol
  have key (n m : ℕ) (hnm : n ≤ m) : EqOn (α n) (α m) (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    have hc : (n : ℝ) ≤ m := by exact_mod_cast hnm
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ) (t₀ := 0) (K := K)
    · exact fun _ _ => hV.lipschitzOnWith
    · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact ⟨by linarith, hn⟩
    · exact fun t ht => ⟨hd n t ht, trivial⟩
    · exact fun t ht => ⟨hd m t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩
    · rw [h0, h0]
  have hmem (t : ℝ) : t ∈ Ioo (-((⌈|t|⌉₊ : ℝ) + 1)) ((⌈|t|⌉₊ : ℝ) + 1) := by
    have := Nat.le_ceil |t|
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  refine ⟨fun t => α ⌈|t|⌉₊ t, h0 _, fun t => ?_⟩
  refine (hd _ t (hmem t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (hmem t).1 (hmem t).2] with s hs
  rcases le_total ⌈|s|⌉₊ ⌈|t|⌉₊ with h | h
  · exact key _ _ h (hmem s)
  · exact (key _ _ h hs).symm

lemma limitField {d : ℕ} {W : ℕ → E d → E d} {K : NNReal} {B : ℝ}
    (hW : ∀ i, LipschitzWith K (W i)) (hB : ∀ i, ‖W i 0‖ ≤ B) :
    ∃ V : E d → E d, LipschitzWith K V ∧ ∀ x, Tendsto (fun i => W i x) (↑(hyperfilter ℕ)) (𝓝 (V x)) := by
  have h (x : E d) : ∃ y, Tendsto (fun i => W i x) (↑(hyperfilter ℕ)) (𝓝 y) := by
    have hm : ∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), W i x ∈ closedBall (0 : E d) (B + (K : ℝ) * ‖x‖) :=
      Eventually.of_forall fun i => by
        rw [mem_closedBall, dist_zero_right]
        linarith [growth (hW i) x, hB i]
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : E d) (B + (K : ℝ) * ‖x‖)).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map (fun i => W i x)) hm
    exact ⟨y, hy⟩
  choose V hV using h
  refine ⟨V, LipschitzWith.of_dist_le_mul (fun x y => ?_), hV⟩
  exact le_of_tendsto ((hV x).dist (hV y)) (Eventually.of_forall fun i => (hW i).dist_le_mul x y)

lemma euler {V W g : X → X} {K : NNReal} {γ : ℝ → X} (hV : LipschitzWith K V)
    (hW : LipschitzWith K W) (hd : ∀ t, HasDerivAt γ (V (γ t)) t)
    {n : ℕ} (hn : 0 < n) (hstep : ∀ x, g x = x + (n : ℝ)⁻¹ • W x)
    {M ε : ℝ} (hM0 : 0 ≤ M) (hε : 0 ≤ ε)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖V (γ t)‖ ≤ M)
    (hclose : ∀ t ∈ Icc (0 : ℝ) 1, dist (V (γ t)) (W (γ t)) ≤ ε) :
    dist (g^[n] (γ 0)) (γ 1) ≤ ((K : ℝ) * M * (n : ℝ)⁻¹ + ε) * Real.exp K := by
  let h : ℝ := (n : ℝ)⁻¹
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 ≤ h := by positivity
  have hnh : (n : ℝ) * h = 1 := mul_inv_cancel₀ hn'.ne'
  let A := (K : ℝ) * M * h + ε
  have hA : 0 ≤ A := by positivity
  have hg (x y : X) : dist (g x) (g y) ≤ Real.exp ((K : ℝ) * h) * dist x y := by
    have H := hW.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at H
    rw [hstep x, hstep y, dist_eq_norm, dist_eq_norm,
      show x + h • W x - (y + h • W y) = (x - y) + h • (W x - W y) by rw [smul_sub]; abel]
    calc
      _ ≤ ‖x - y‖ + ‖h • (W x - W y)‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + h * ((K : ℝ) * ‖x - y‖) := by
        rw [norm_smul, Real.norm_of_nonneg hh]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left H hh)
      _ = ((K : ℝ) * h + 1) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)
  have defect {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (heq : b - a = h) :
      dist (g (γ a)) (γ b) ≤ A * h := by
    have H := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b)
      (f := fun t => γ t - (t - a) • W (γ a)) (f' := fun t => V (γ t) - W (γ a)) (C := A)
      (fun t _ => by
        have hh' := ((hasDerivAt_id' t).sub_const a).smul_const (W (γ a))
        simpa [Pi.sub_def] using ((hd t).sub hh').hasDerivWithinAt)
      (fun t ht => by
        have Ht := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b)
          (f := γ) (f' := fun s => V (γ s)) (C := M)
          (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hM s ⟨ha.trans hs.1, hs.2.le.trans hb⟩)
          t (Ico_subset_Icc_self ht)
        have Ht' : dist (γ t) (γ a) ≤ M * h := by
          rw [dist_eq_norm]
          exact Ht.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM0)
        rw [← dist_eq_norm]
        have H' := (hV.dist_le_mul (γ t) (γ a)).trans (mul_le_mul_of_nonneg_left Ht' K.2)
        have H'' := hclose a ⟨ha, hab.trans hb⟩
        exact (dist_triangle _ (V (γ a)) _).trans (by dsimp [A]; linarith only [H', H''])) b ⟨hab, le_rfl⟩
    rw [heq, sub_self, zero_smul, sub_zero,
      show γ b - h • W (γ a) - γ a = γ b - (γ a + h • W (γ a)) by abel,
      ← dist_eq_norm, dist_comm] at H
    rw [hstep]
    exact H
  have iter (k : ℕ) (hk : k ≤ n) :
      dist (g^[k] (γ 0)) (γ ((k : ℝ) * h)) ≤ A * ((k : ℝ) * h) * Real.exp ((K : ℝ) * ((k : ℝ) * h)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let a := (k : ℝ) * h
      let b := ((k + 1 : ℕ) : ℝ) * h
      have hba : b = a + h := by dsimp [a, b]; push_cast; ring
      have ha : 0 ≤ a := by positivity
      have hab : a ≤ b := by linarith
      have hb : b ≤ 1 := by
        rw [← hnh]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh
      have hD := defect ha hab hb (by linarith : b - a = h)
      have hE := ih (by omega : k ≤ n)
      change dist (g^[k] (γ 0)) (γ a) ≤ A * a * Real.exp ((K : ℝ) * a) at hE
      change dist (g^[k+1] (γ 0)) (γ b) ≤ A * b * Real.exp ((K : ℝ) * b)
      rw [Function.iterate_succ_apply']
      calc
        _ ≤ dist (g (g^[k] (γ 0))) (g (γ a)) + dist (g (γ a)) (γ b) := dist_triangle _ _ _
        _ ≤ Real.exp ((K : ℝ) * h) * (A * a * Real.exp ((K : ℝ) * a)) + A * h :=
          add_le_add ((hg _ _).trans (mul_le_mul_of_nonneg_left hE (Real.exp_nonneg _))) hD
        _ = A * a * Real.exp ((K : ℝ) * b) + A * h := by
          rw [hba, mul_add, Real.exp_add]; ring
        _ ≤ A * a * Real.exp ((K : ℝ) * b) + (A * h) * Real.exp ((K : ℝ) * b) := by
          apply add_le_add le_rfl
          exact le_mul_of_one_le_right (mul_nonneg hA hh) (Real.one_le_exp (by positivity))
        _ = _ := by rw [hba]; ring
  simpa [hnh, A, h] using iter n le_rfl

lemma timeSteps (n : ℕ → ℕ) (hn : ∀ i, i < n i) :
    Tendsto (fun i => (n i : ℝ)⁻¹) (↑(hyperfilter ℕ)) (𝓝 0) := by
  have h : Tendsto n atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop b).mono fun i hi => hi.trans (hn i).le
  exact ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h))).mono_left Nat.hyperfilter_le_atTop

lemma identify {d : ℕ} {V : E d → E d} {K : NNReal} {n : ℕ → ℕ} {g W : ℕ → E d → E d}
    {f : E d → E d} (hV : LipschitzWith K V) (hn : ∀ i, i < n i)
    (hg : ∀ i, (g i)^[n i] = f) (hWdef : ∀ i x, W i x = (n i : ℝ) • (g i x - x))
    (hW : ∀ i, LipschitzWith K (W i))
    (hlim : ∀ x, Tendsto (fun i => W i x) (↑(hyperfilter ℕ)) (𝓝 (V x)))
    {γ : ℝ → E d} (hd : ∀ t, HasDerivAt γ (V (γ t)) t) : f (γ 0) = γ 1 := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (hV.continuous.comp hc).norm.continuousOn
  have hM' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖V (γ t)‖ ≤ M := hM ⟨t, ht, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0 (by simp))
  have hstep (i : ℕ) (x : E d) : g i x = x + (n i : ℝ)⁻¹ • W i x := by
    have hni : (0 : ℝ) < n i := by exact_mod_cast ((Nat.zero_le i).trans_lt (hn i))
    rw [hWdef, smul_smul, inv_mul_cancel₀ hni.ne', one_smul]
    abel
  have bound (ε : ℝ) (hε : 0 < ε) : dist (f (γ 0)) (γ 1) ≤ ε * Real.exp K := by
    have he := uniform hW hV hlim ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hc) hε
    have ht := (((tendsto_const_nhds (x := (K : ℝ) * M)).mul (timeSteps n hn)).add
      (tendsto_const_nhds (x := ε))).mul (tendsto_const_nhds (x := Real.exp K))
    simp only [mul_zero, zero_add] at ht
    apply ge_of_tendsto ht
    filter_upwards [he] with i hi
    have h := euler hV (hW i) hd ((Nat.zero_le i).trans_lt (hn i)) (hstep i) hM0 hε.le hM'
      (fun t ht => hi (γ t) ⟨t, ht, rfl⟩)
    rwa [hg i] at h
  apply dist_eq_zero.mp
  by_contra hne
  have hpos : 0 < dist (f (γ 0)) (γ 1) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  have h := bound (dist (f (γ 0)) (γ 1) / (2 * Real.exp K)) (by positivity)
  have he : dist (f (γ 0)) (γ 1) / (2 * Real.exp K) * Real.exp K = dist (f (γ 0)) (γ 1) / 2 := by
    field_simp
  linarith

end OMA.FlowProof

open OMA.FlowProof

theorem OMA.solution : type_of% @OMA.S_mo_479212.main := by
  intro d f _ _
  constructor
  · exact forward
  · rintro ⟨K, B, H⟩
    change ∀ N : ℕ, ∃ (n : ℕ) (g : E d → E d), N < n ∧ (g^[n]) = f ∧
      LipschitzWith K (fun x => (n : ℝ) • (g x - x)) ∧ ‖(n : ℝ) • (g 0 - 0)‖ ≤ B at H
    choose n g hn hg hW hB using H
    let W (i : ℕ) (x : E d) := (n i : ℝ) • (g i x - x)
    obtain ⟨V, hV, hlim⟩ := limitField (W := W) hW hB
    have hsol : ∀ x, ∃ γ : ℝ → E d, γ 0 = x ∧ ∀ t, HasDerivAt γ (V (γ t)) t := global hV
    choose γ h0 hd using hsol
    refine ⟨V, K, fun t x => γ x t, hV, fun x => ⟨h0 x, hd x, ?_⟩⟩
    simpa only [h0 x] using identify hV hn hg (W := W) (fun _ _ => rfl) hW hlim (hd x)
