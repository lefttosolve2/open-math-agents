import OMAStatements.S_mo_269970

/-!
# Proof for MathOverflow 269970

For any dimension `n ≥ 2` and any `ε > 0`, set `q = ε / (4 + 2 * ε)` and `S = {0} ∪ {q^k | k : ℕ}`.
With `ψ(s) = (1 + ε) * dist(s, S)` and `d(x, y) = max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖|`, the metric `d`
is `(1 + ε)`-bi-Lipschitz equivalent to the Euclidean metric on `ℝ^n`. For large `k` with
`q^k < r₀`, picking `r` strictly between `((1 + ε)/(2 + ε)) * q^k` and `min (q^k) (ψ m)` where
`m = (q^(k+1) + q^k)/2` produces points of norms `s₁ < m` and `r > m` in `{x | d x 0 = r}`, while
no point of norm `m` lies in `{x | d x 0 = r}`. Hence `{x | d x 0 = r}` is not path-connected and
cannot be homotopy equivalent to any path-connected Euclidean sphere of positive radius in `ℝ^n`.
-/

namespace OMA.Proof_mo_269970

/-- For any nonempty set `S ⊆ ℝ`, `infDist · S` is `1`-Lipschitz. -/
private lemma abs_infDist_sub_le (S : Set ℝ) (hS : S.Nonempty) (s t : ℝ) :
    |Metric.infDist s S - Metric.infDist t S| ≤ |s - t| := by
  have h1 : Metric.infDist s S - Metric.infDist t S ≤ |s - t| := by
    have hle : Metric.infDist s S - |s - t| ≤ Metric.infDist t S := by
      refine (Metric.le_infDist hS).mpr fun y hy => ?_
      have hxy := Metric.infDist_le_dist_of_mem (x := s) hy
      have htri : dist s y ≤ dist s t + dist t y := dist_triangle s t y
      rw [Real.dist_eq s t] at htri
      linarith
    linarith
  have h2 : Metric.infDist t S - Metric.infDist s S ≤ |s - t| := by
    have hle : Metric.infDist t S - |s - t| ≤ Metric.infDist s S := by
      refine (Metric.le_infDist hS).mpr fun y hy => ?_
      have hxy := Metric.infDist_le_dist_of_mem (x := t) hy
      have htri : dist t y ≤ dist t s + dist s y := dist_triangle t s y
      rw [Real.dist_eq t s, abs_sub_comm] at htri
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- If `X` is homotopy equivalent to a path-connected space `Y`, any two points of `X` are
joined by a path. -/
private lemma nonempty_path_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (hY : PathConnectedSpace Y)
    (x₁ x₂ : X) : Nonempty (Path x₁ x₂) := by
  obtain ⟨γ⟩ := @PathConnectedSpace.joined Y _ hY (e.toFun x₁) (e.toFun x₂)
  obtain ⟨H⟩ := e.left_inv
  let p₁₀ : Path (e.invFun (e.toFun x₁)) x₁ :=
    { toFun := fun t => H (t, x₁)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.apply_zero x₁
      target' := H.apply_one x₁ }
  let p₂ : Path (e.invFun (e.toFun x₁)) (e.invFun (e.toFun x₂)) :=
    { toFun := fun t => e.invFun (γ t)
      continuous_toFun := e.invFun.continuous.comp γ.continuous
      source' := by simp
      target' := by simp }
  let p₃ : Path (e.invFun (e.toFun x₂)) x₂ :=
    { toFun := fun t => H (t, x₂)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.apply_zero x₂
      target' := H.apply_one x₂ }
  exact ⟨(p₁₀.symm.trans p₂).trans p₃⟩

end OMA.Proof_mo_269970

/-- Proof of `OMA.S_mo_269970.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_269970.main := by
  intro n hn ε hε
  let q : ℝ := ε / (4 + 2 * ε)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt_half : q < 1 / 2 := by
    dsimp [q]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hq_lt_one : q < 1 := by linarith
  let S : Set ℝ := insert 0 (Set.range fun k : ℕ => q ^ k)
  have hS_ne : S.Nonempty := ⟨0, Set.mem_insert 0 _⟩
  let ψ : ℝ → ℝ := fun s => (1 + ε) * Metric.infDist s S
  let d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y => max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖|
  have hψ_lip : ∀ s t : ℝ, |ψ s - ψ t| ≤ (1 + ε) * |s - t| := by
    intro s t
    have h1 := OMA.Proof_mo_269970.abs_infDist_sub_le S hS_ne s t
    have hmul : |(1 + ε) * Metric.infDist s S - (1 + ε) * Metric.infDist t S| =
        (1 + ε) * |Metric.infDist s S - Metric.infDist t S| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith)]
    dsimp [ψ]
    rw [hmul]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hψ_nonneg : ∀ s, 0 ≤ ψ s := fun s =>
    mul_nonneg (by linarith) Metric.infDist_nonneg
  have hψ_zero : ψ 0 = 0 := by
    dsimp [ψ]
    rw [Metric.infDist_zero_of_mem (Set.mem_insert 0 _), mul_zero]
  have hd_nonneg : ∀ x y, 0 ≤ d x y := fun x y => le_max_of_le_left (norm_nonneg _)
  have hd_refl : ∀ x, d x x = 0 := fun x => by simp [d]
  have hd_eq : ∀ x y, d x y = 0 → x = y := by
    intro x y hxy
    have hnx : ‖x - y‖ ≤ 0 := by rw [← hxy]; exact le_max_left _ _
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnx)
  have hd_symm : ∀ x y, d x y = d y x := by
    intro x y
    dsimp [d]
    rw [norm_sub_rev, abs_sub_comm]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := by
    intro x y z
    dsimp [d]
    refine max_le ?_ ?_
    · calc
        ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
        _ ≤ max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖| + max ‖y - z‖ |ψ ‖y‖ - ψ ‖z‖| :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc
        |ψ ‖x‖ - ψ ‖z‖| ≤ |ψ ‖x‖ - ψ ‖y‖| + |ψ ‖y‖ - ψ ‖z‖| := abs_sub_le _ _ _
        _ ≤ max ‖x - y‖ |ψ ‖x‖ - ψ ‖y‖| + max ‖y - z‖ |ψ ‖y‖ - ψ ‖z‖| :=
          add_le_add (le_max_right _ _) (le_max_right _ _)
  have hd_bilip : ∀ x y, (1 + ε)⁻¹ * d x y ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ (1 + ε) * d x y := by
    intro x y
    constructor
    · rw [inv_mul_le_iff₀ (by linarith)]
      refine max_le ?_ ?_
      · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
      · calc
          |ψ ‖x‖ - ψ ‖y‖| ≤ (1 + ε) * |‖x‖ - ‖y‖| := hψ_lip ‖x‖ ‖y‖
          _ ≤ (1 + ε) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by linarith)
    · calc
        ‖x - y‖ ≤ d x y := le_max_left _ _
        _ ≤ (1 + ε) * d x y := le_mul_of_one_le_left (hd_nonneg x y) (by linarith)
  refine ⟨d, hd_refl, hd_eq, hd_symm, hd_tri, hd_bilip, ?_⟩
  intro r₀ hr₀
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr₀ hq_lt_one
  let a : ℝ := q ^ (k + 1)
  let b : ℝ := q ^ k
  have hb_pos : 0 < b := pow_pos hq_pos k
  have ha_pos : 0 < a := pow_pos hq_pos (k + 1)
  have ha_eq : a = q * b := by simp [a, b, pow_succ']
  have hab : a < b := by rw [ha_eq]; nlinarith
  have hS_dichotomy : ∀ y ∈ S, y ≤ a ∨ b ≤ y := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨j, rfl⟩
    · exact Or.inl ha_pos.le
    · by_cases hjk : j ≤ k
      · exact Or.inr (pow_le_pow_of_le_one hq_pos.le hq_lt_one.le hjk)
      · have hkj : k + 1 ≤ j := by omega
        exact Or.inl (pow_le_pow_of_le_one hq_pos.le hq_lt_one.le hkj)
  have hinf_eq : ∀ s, a ≤ s → s ≤ b → Metric.infDist s S = min (s - a) (b - s) := by
    intro s hsa hsb
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · have haS : a ∈ S := Set.mem_insert_of_mem 0 ⟨k + 1, rfl⟩
        calc
          Metric.infDist s S ≤ dist s a := Metric.infDist_le_dist_of_mem haS
          _ = s - a := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsa)]
      · have hbS : b ∈ S := Set.mem_insert_of_mem 0 ⟨k, rfl⟩
        calc
          Metric.infDist s S ≤ dist s b := Metric.infDist_le_dist_of_mem hbS
          _ = b - s := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsb)]
    · refine (Metric.le_infDist hS_ne).mpr fun y hy => ?_
      rcases hS_dichotomy y hy with hya | hby
      · calc
          min (s - a) (b - s) ≤ s - a := min_le_left _ _
          _ ≤ s - y := sub_le_sub_left hya s
          _ ≤ |s - y| := le_abs_self _
          _ = dist s y := (Real.dist_eq s y).symm
      · calc
          min (s - a) (b - s) ≤ b - s := min_le_right _ _
          _ ≤ y - s := sub_le_sub_right hby s
          _ ≤ |y - s| := le_abs_self _
          _ = dist s y := by rw [Real.dist_eq, abs_sub_comm]
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hψm_eq : ψ m = (1 + ε) * ((b - a) / 2) := by
    dsimp [ψ]
    rw [hinf_eq m ham.le hmb.le]
    have hmin : min (m - a) (b - m) = (b - a) / 2 := by
      have hm1 : m - a = (b - a) / 2 := by dsimp [m]; ring
      have hm2 : b - m = (b - a) / 2 := by dsimp [m]; ring
      rw [hm1, hm2, min_self]
    rw [hmin]
  have hm_lt_ψm : m < ψ m := by
    have hq_id : (4 + 2 * ε) * q = ε := by
      dsimp [q]
      field_simp [show (4 + 2 * ε : ℝ) ≠ 0 by positivity]
    have hdiff : ψ m - m = (ε / 4) * b := by
      rw [hψm_eq]
      dsimp [m]
      rw [ha_eq]
      nlinarith
    have : 0 < (ε / 4) * b := by positivity
    linarith
  let sstar : ℝ := ((1 + ε) / (2 + ε)) * b
  have hm_lt_sstar : m < sstar := by
    have hq_id : (4 + 2 * ε) * q = ε := by
      dsimp [q]
      field_simp [show (4 + 2 * ε : ℝ) ≠ 0 by positivity]
    have hcoef : (1 + q) / 2 < (1 + ε) / (2 + ε) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hm_eq : m = ((1 + q) / 2) * b := by
      dsimp [m]
      rw [ha_eq]
      ring
    rw [hm_eq]
    exact mul_lt_mul_of_pos_right hcoef hb_pos
  have hsstar_lt_b : sstar < b := by
    dsimp [sstar]
    have hlt : (1 + ε) / (2 + ε) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith
  have hsstar_lt_ψm : sstar < ψ m := by
    have h1 : (1 + ε) * (b - sstar) = sstar := by
      dsimp [sstar]
      field_simp [show (2 + ε : ℝ) ≠ 0 by positivity]
      ring
    have h2 : b - sstar < (b - a) / 2 := by
      have : b - m = (b - a) / 2 := by dsimp [m]; ring
      linarith
    rw [← h1, hψm_eq]
    exact mul_lt_mul_of_pos_left h2 (by linarith)
  let r : ℝ := (sstar + min b (ψ m)) / 2
  have hsstar_lt_r : sstar < r := by
    have hmin : sstar < min b (ψ m) := lt_min hsstar_lt_b hsstar_lt_ψm
    dsimp [r]
    linarith
  have hr_lt_min : r < min b (ψ m) := by
    have hmin : sstar < min b (ψ m) := lt_min hsstar_lt_b hsstar_lt_ψm
    dsimp [r]
    linarith
  have hr_lt_b : r < b := lt_of_lt_of_le hr_lt_min (min_le_left _ _)
  have hr_lt_ψm : r < ψ m := lt_of_lt_of_le hr_lt_min (min_le_right _ _)
  have hm_lt_r : m < r := lt_trans hm_lt_sstar hsstar_lt_r
  have hr_pos : 0 < r := lt_trans ha_pos (lt_trans ham hm_lt_r)
  have hr_lt_r0 : r < r₀ := lt_trans hr_lt_b hk
  let s₁ : ℝ := a + r / (1 + ε)
  have ha_lt_s₁ : a < s₁ := by
    have : 0 < r / (1 + ε) := by positivity
    dsimp [s₁]
    linarith
  have hs₁_lt_m : s₁ < m := by
    have hdiv : r / (1 + ε) < (b - a) / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith [hψm_eq, hr_lt_ψm]
    dsimp [s₁, m]
    linarith
  have hs₁_pos : 0 < s₁ := lt_trans ha_pos ha_lt_s₁
  have hψs₁ : ψ s₁ = r := by
    dsimp [ψ]
    rw [hinf_eq s₁ ha_lt_s₁.le (le_trans hs₁_lt_m.le hmb.le)]
    have hmin : min (s₁ - a) (b - s₁) = s₁ - a := by
      refine min_eq_left ?_
      have : s₁ < (a + b) / 2 := hs₁_lt_m
      linarith
    rw [hmin]
    dsimp [s₁]
    field_simp [show (1 + ε : ℝ) ≠ 0 by positivity]
    ring
  have hds₁ : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = s₁ → d x 0 = r := by
    intro x hx
    dsimp [d]
    rw [sub_zero, norm_zero, hψ_zero, sub_zero, hx, abs_of_nonneg (hψ_nonneg s₁), hψs₁]
    exact max_eq_right (le_trans hs₁_lt_m.le hm_lt_r.le)
  have hψr_lt_r : ψ r < r := by
    have hbS : b ∈ S := Set.mem_insert_of_mem 0 ⟨k, rfl⟩
    have hinf_le : Metric.infDist r S ≤ b - r := by
      calc
        Metric.infDist r S ≤ dist r b := Metric.infDist_le_dist_of_mem hbS
        _ = b - r := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr_lt_b.le)]
    have hψ_le : ψ r ≤ (1 + ε) * (b - r) :=
      mul_le_mul_of_nonneg_left hinf_le (by linarith)
    have hlt1 : (1 + ε) * (b - r) < (1 + ε) * (b - sstar) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have h1 : (1 + ε) * (b - sstar) = sstar := by
      dsimp [sstar]
      field_simp [show (2 + ε : ℝ) ≠ 0 by positivity]
      ring
    linarith
  have hdr : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = r → d x 0 = r := by
    intro x hx
    dsimp [d]
    rw [sub_zero, norm_zero, hψ_zero, sub_zero, hx, abs_of_nonneg (hψ_nonneg r)]
    exact max_eq_left hψr_lt_r.le
  have hdm_ne : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = m → d x 0 ≠ r := by
    intro x hx
    dsimp [d]
    rw [sub_zero, norm_zero, hψ_zero, sub_zero, hx, abs_of_nonneg (hψ_nonneg m)]
    have : r < max m (ψ m) := lt_of_lt_of_le hr_lt_ψm (le_max_right _ _)
    exact ne_of_gt this
  let i0 : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x₁ : {x : EuclideanSpace ℝ (Fin n) | d x 0 = r} :=
    ⟨s₁ • e₀, hds₁ (s₁ • e₀) (by rw [norm_smul, he₀, Real.norm_of_nonneg hs₁_pos.le, mul_one])⟩
  let x₂ : {x : EuclideanSpace ℝ (Fin n) | d x 0 = r} :=
    ⟨r • e₀, hdr (r • e₀) (by rw [norm_smul, he₀, Real.norm_of_nonneg hr_pos.le, mul_one])⟩
  have hnot_path : ∀ R : ℝ, 0 < R →
      IsEmpty (ContinuousMap.HomotopyEquiv {x : EuclideanSpace ℝ (Fin n) | d x 0 = r}
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R)) := by
    intro R hR
    refine ⟨fun he => ?_⟩
    have hdim : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n)
    have hpc_set : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R) :=
      isPathConnected_sphere hdim 0 hR.le
    have hpc_space : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R) :=
      isPathConnected_iff_pathConnectedSpace.mp hpc_set
    obtain ⟨P⟩ := OMA.Proof_mo_269970.nonempty_path_of_homotopyEquiv he hpc_space x₁ x₂
    let g : ℝ → ℝ := fun t => ‖(P (Set.projIcc 0 1 zero_le_one t) : EuclideanSpace ℝ (Fin n))‖
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (continuous_norm.comp (continuous_subtype_val.comp
        (P.continuous.comp continuous_projIcc))).continuousOn
    have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) :=
      Subtype.ext (by simp [Set.projIcc])
    have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) :=
      Subtype.ext (by simp [Set.projIcc])
    have hg0 : g 0 = s₁ := by
      calc
        g 0 = ‖(P (Set.projIcc (0 : ℝ) 1 zero_le_one 0) : EuclideanSpace ℝ (Fin n))‖ := rfl
        _ = ‖(P (0 : unitInterval) : EuclideanSpace ℝ (Fin n))‖ := by rw [hproj0]
        _ = ‖(x₁ : EuclideanSpace ℝ (Fin n))‖ := by rw [P.source]
        _ = s₁ := by
          dsimp [x₁]
          rw [norm_smul, he₀, Real.norm_of_nonneg hs₁_pos.le, mul_one]
    have hg1 : g 1 = r := by
      calc
        g 1 = ‖(P (Set.projIcc (0 : ℝ) 1 zero_le_one 1) : EuclideanSpace ℝ (Fin n))‖ := rfl
        _ = ‖(P (1 : unitInterval) : EuclideanSpace ℝ (Fin n))‖ := by rw [hproj1]
        _ = ‖(x₂ : EuclideanSpace ℝ (Fin n))‖ := by rw [P.target]
        _ = r := by
          dsimp [x₂]
          rw [norm_smul, he₀, Real.norm_of_nonneg hr_pos.le, mul_one]
    have hm_mem : m ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont hm_mem
    exact hdm_ne (P (Set.projIcc 0 1 zero_le_one t)).1 hgt (P (Set.projIcc 0 1 zero_le_one t)).2
  exact ⟨r, hr_pos, hr_lt_r0, hnot_path ((1 + ε) * r) (by positivity),
    hnot_path ((1 + ε)⁻¹ * r) (by positivity)⟩
