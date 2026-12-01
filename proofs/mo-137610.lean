import OMAStatements.S_mo_137610

/-!
# Lyapunov function of polynomial growth for existence of a solution of an SDE

Proof of `OMA.S_mo_137610.main`.
Given any C^2 Lyapunov function `V` with `L V <= c V` and `V(x) -> infinity` as `|x| -> infinity`,
we shift `V` by a constant so `U(x) := V(x) + A >= 1`, still satisfying `L U <= c U` and
`U(x) -> infinity`. Choosing `M k >= max (2^(k+1)) (2^k * sup_{|x| <= k+1} U(x))`, we define
the concave increasing C^2 series

  `phi(u) := 2 + tsum (fun k => u / (u + M k))`

on `u > -1`, and set `W(x) := phi(U(x))`. Because `phi' >= 0`, `phi'' <= 0`, and `u * phi'(u) <= phi(u)`
for `u >= 0`, `W` is C^2, coercive, and satisfies `L W <= c W`, while `W(x) <= 4 * (1 + |x|)`
follows by splitting the series at `m = floor |x|`.
-/

namespace OMA.Proof_mo_137610

open OMA.S_mo_137610

private noncomputable def psi (M : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  u / (u + M k)

private noncomputable def psi' (M : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  M k / (u + M k) ^ 2

private noncomputable def psi'' (M : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  -(2 * M k) / (u + M k) ^ 3

private noncomputable def phi (M : ℕ → ℝ) (u : ℝ) : ℝ :=
  2 + ∑' k : ℕ, psi M k u

private noncomputable def phi' (M : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, psi' M k u

private noncomputable def phi'' (M : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, psi'' M k u

private lemma den_ge_half {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {k : ℕ} {u : ℝ} (hu : -1 < u) : M k / 2 ≤ u + M k := by
  have hk2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := by
      gcongr
      · norm_num
      · omega
    simpa using this
  have hMk2 : 2 ≤ M k := le_trans hk2 (hM k)
  linarith

private lemma den_pos {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {k : ℕ} {u : ℝ} (hu : -1 < u) : 0 < u + M k := by
  have hk0 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hMk0 : 0 < M k := lt_of_lt_of_le hk0 (hM k)
  have h := den_ge_half hM hu (k := k)
  linarith

private lemma hasDerivAt_psi (M : ℕ → ℝ) {k : ℕ} {u : ℝ} (hden : u + M k ≠ 0) :
    HasDerivAt (psi M k) (psi' M k u) u := by
  have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have h2 : HasDerivAt (fun x : ℝ => x + M k) 1 u := h1.add_const (M k)
  refine (h1.div h2 hden).congr_deriv ?_
  unfold psi'
  ring

private lemma hasDerivAt_psi' (M : ℕ → ℝ) {k : ℕ} {u : ℝ} (hden : u + M k ≠ 0) :
    HasDerivAt (psi' M k) (psi'' M k u) u := by
  have h1 : HasDerivAt (fun x : ℝ => x + M k) 1 u := (hasDerivAt_id u).add_const (M k)
  have h2 : HasDerivAt (fun x : ℝ => (x + M k) ^ 2) (2 * (u + M k)) u := by
    refine (h1.pow 2).congr_deriv ?_
    norm_num
  have hsq : (u + M k) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  refine ((hasDerivAt_const u (M k)).div h2 hsq).congr_deriv ?_
  unfold psi''
  field_simp
  ring

private lemma norm_psi'_le {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    (k : ℕ) {u : ℝ} (hu : -1 < u) :
    ‖psi' M k u‖ ≤ 2 * (1 / 2 : ℝ) ^ k := by
  have hMk_pow : (2 : ℝ) ^ (k + 1) ≤ M k := hM k
  have hMk0 : 0 < M k := lt_of_lt_of_le (by positivity) hMk_pow
  have hden : M k / 2 ≤ u + M k := den_ge_half hM hu
  have hsq : (M k / 2) ^ 2 ≤ (u + M k) ^ 2 := by
    gcongr
  have hpos : 0 ≤ psi' M k u := by
    unfold psi'
    positivity
  rw [Real.norm_of_nonneg hpos]
  unfold psi'
  calc
    M k / (u + M k) ^ 2 ≤ M k / (M k / 2) ^ 2 := by
      gcongr
    _ = 4 / M k := by
      have : M k ≠ 0 := hMk0.ne'
      field_simp
      ring
    _ ≤ 4 / (2 : ℝ) ^ (k + 1) := by
      gcongr
    _ = 2 * (1 / 2 : ℝ) ^ k := by
      rw [pow_succ', one_div, inv_pow]
      ring

private lemma norm_psi''_le {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    (k : ℕ) {u : ℝ} (hu : -1 < u) :
    ‖psi'' M k u‖ ≤ 4 * (1 / 4 : ℝ) ^ k := by
  have hMk_pow : (2 : ℝ) ^ (k + 1) ≤ M k := hM k
  have hMk0 : 0 < M k := lt_of_lt_of_le (by positivity) hMk_pow
  have hden : M k / 2 ≤ u + M k := den_ge_half hM hu
  have hcube : (M k / 2) ^ 3 ≤ (u + M k) ^ 3 := by
    gcongr
  have hnonpos : psi'' M k u ≤ 0 := by
    unfold psi''
    rw [neg_div]
    have hden0 : 0 < u + M k := den_pos hM hu
    have : 0 ≤ 2 * M k / (u + M k) ^ 3 := by positivity
    linarith
  rw [Real.norm_of_nonpos hnonpos]
  have hneg : -psi'' M k u = 2 * M k / (u + M k) ^ 3 := by
    unfold psi''
    ring
  rw [hneg]
  have hpow2 : (2 : ℝ) ^ (2 * k + 2) ≤ (M k) ^ 2 := by
    have : ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ (M k) ^ 2 := by
      gcongr
    calc
      (2 : ℝ) ^ (2 * k + 2) = ((2 : ℝ) ^ (k + 1)) ^ 2 := by
        rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring]
      _ ≤ (M k) ^ 2 := this
  calc
    2 * M k / (u + M k) ^ 3 ≤ 2 * M k / (M k / 2) ^ 3 := by
      gcongr
    _ = 16 / (M k) ^ 2 := by
      have : M k ≠ 0 := hMk0.ne'
      field_simp
      ring
    _ ≤ 16 / (2 : ℝ) ^ (2 * k + 2) := by
      gcongr
    _ = 4 * (1 / 4 : ℝ) ^ k := by
      rw [pow_add, pow_mul, one_div, inv_pow]
      norm_num
      ring

private lemma summable_half : Summable (fun k : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2

private lemma summable_quarter : Summable (fun k : ℕ => (4 : ℝ) * (1 / 4 : ℝ) ^ k) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4

private lemma hasDerivAt_phi {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {u : ℝ} (hu : -1 < u) : HasDerivAt (phi M) (phi' M u) u := by
  have hsum0 : Summable (fun k : ℕ => psi M k 0) := by
    simp [psi]
  have hd : HasDerivAt (fun x => ∑' k : ℕ, psi M k x) (∑' k : ℕ, psi' M k u) u :=
    hasDerivAt_tsum_of_isPreconnected summable_half isOpen_Ioi isPreconnected_Ioi
      (fun k y hy => hasDerivAt_psi M (den_pos hM hy).ne')
      (fun k y hy => norm_psi'_le hM k hy)
      (show (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) by norm_num) hsum0 hu
  exact hd.const_add 2

private lemma hasDerivAt_phi' {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {u : ℝ} (hu : -1 < u) : HasDerivAt (phi' M) (phi'' M u) u := by
  have hsum0 : Summable (fun k : ℕ => psi' M k 0) :=
    Summable.of_norm_bounded summable_half
      (fun k => norm_psi'_le hM k (by norm_num))
  exact hasDerivAt_tsum_of_isPreconnected summable_quarter isOpen_Ioi isPreconnected_Ioi
    (fun k y hy => hasDerivAt_psi' M (den_pos hM hy).ne')
    (fun k y hy => norm_psi''_le hM k hy)
    (show (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) by norm_num) hsum0 hu

private lemma continuousOn_phi' {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k) :
    ContinuousOn (phi' M) (Set.Ioi (-1 : ℝ)) := by
  refine continuousOn_tsum (fun k => ?_) summable_half (fun k y hy => norm_psi'_le hM k hy)
  unfold psi'
  refine ContinuousOn.div continuousOn_const ?_ (fun y hy => pow_ne_zero 2 (den_pos hM hy).ne')
  exact (continuousOn_id.add continuousOn_const).pow 2

private lemma continuousOn_phi'' {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k) :
    ContinuousOn (phi'' M) (Set.Ioi (-1 : ℝ)) := by
  refine continuousOn_tsum (fun k => ?_) summable_quarter (fun k y hy => norm_psi''_le hM k hy)
  unfold psi''
  refine ContinuousOn.div continuousOn_const ?_ (fun y hy => pow_ne_zero 3 (den_pos hM hy).ne')
  exact (continuousOn_id.add continuousOn_const).pow 3

private lemma summable_psi {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {u : ℝ} (hu : 0 ≤ u) : Summable (fun k : ℕ => psi M k u) := by
  have hmaj : Summable (fun k : ℕ => u * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left u
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hmaj
  · have hden : 0 < u + M k := den_pos hM (by linarith)
    unfold psi
    positivity
  · have hMk : (2 : ℝ) ^ k ≤ M k := by
      have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        gcongr
        · norm_num
        · omega
      exact le_trans this (hM k)
    have hden : (2 : ℝ) ^ k ≤ u + M k := by linarith
    have hden0 : 0 < u + M k := den_pos hM (by linarith)
    unfold psi
    calc
      u / (u + M k) ≤ u / (2 : ℝ) ^ k := by
        gcongr
      _ = u * (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow, div_eq_mul_inv]

private lemma summable_psi' {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {u : ℝ} (hu : -1 < u) : Summable (fun k : ℕ => psi' M k u) :=
  Summable.of_norm_bounded summable_half (fun k => norm_psi'_le hM k hu)

private lemma summable_psi'' {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {u : ℝ} (hu : -1 < u) : Summable (fun k : ℕ => psi'' M k u) :=
  Summable.of_norm_bounded summable_quarter (fun k => norm_psi''_le hM k hu)

private lemma phi'_nonneg {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {u : ℝ} (_hu : -1 < u) : 0 ≤ phi' M u := by
  refine tsum_nonneg fun k => ?_
  have hMk0 : 0 ≤ M k := le_trans (by positivity) (hM k)
  unfold psi'
  positivity

private lemma phi''_nonpos {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {u : ℝ} (hu : -1 < u) : phi'' M u ≤ 0 := by
  rw [← neg_nonneg]
  unfold phi''
  rw [← tsum_neg]
  refine tsum_nonneg fun k => ?_
  have hden0 : 0 < u + M k := den_pos hM hu
  have hMk0 : 0 ≤ M k := le_trans (by positivity) (hM k)
  unfold psi''
  rw [neg_div, neg_neg]
  positivity

private lemma mul_phi'_le_phi {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    {u : ℝ} (hu : 0 ≤ u) : u * phi' M u ≤ phi M u := by
  have hs1 : Summable (fun k : ℕ => u * psi' M k u) := (summable_psi' hM (by linarith)).mul_left u
  have hs2 : Summable (fun k : ℕ => psi M k u) := summable_psi hM hu
  have hle : ∀ k : ℕ, u * psi' M k u ≤ psi M k u := by
    intro k
    have hden0 : 0 < u + M k := den_pos hM (by linarith)
    unfold psi' psi
    have hmul : u * (M k / (u + M k) ^ 2) = (u / (u + M k)) * (M k / (u + M k)) := by
      field_simp
    rw [hmul]
    calc
      (u / (u + M k)) * (M k / (u + M k)) ≤ (u / (u + M k)) * 1 := by
        refine mul_le_mul_of_nonneg_left ((div_le_one hden0).mpr (by linarith)) ?_
        exact div_nonneg hu hden0.le
      _ = u / (u + M k) := mul_one _
  have htsum : u * phi' M u ≤ ∑' k : ℕ, psi M k u := by
    unfold phi'
    rw [← (summable_psi' hM (by linarith)).tsum_mul_left]
    exact hs1.tsum_le_tsum hle hs2
  unfold phi
  linarith

private lemma phi_coercive {M : ℕ → ℝ} (hM : ∀ k, (2 : ℝ) ^ (k + 1) ≤ M k)
    (B : ℝ) : ∃ R : ℝ, ∀ u : ℝ, R < u → B ≤ phi M u := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * B)
  refine ⟨max (∑ k ∈ Finset.range N, M k) 0, fun u hu => ?_⟩
  have hu0 : 0 ≤ u := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu)
  have hR : ∑ k ∈ Finset.range N, M k < u := lt_of_le_of_lt (le_max_left _ _) hu
  have hs : Summable (fun k : ℕ => psi M k u) := summable_psi hM hu0
  have hnonneg : ∀ k : ℕ, 0 ≤ psi M k u := fun k => by
    have hden0 : 0 < u + M k := den_pos hM (by linarith)
    unfold psi
    positivity
  have hterm : ∀ k ∈ Finset.range N, (1 / 2 : ℝ) ≤ psi M k u := by
    intro k hk
    have hMk_le_sum : M k ≤ ∑ j ∈ Finset.range N, M j :=
      Finset.single_le_sum (fun j _ => le_trans (by positivity) (hM j)) hk
    have hMku : M k ≤ u := le_of_lt (lt_of_le_of_lt hMk_le_sum hR)
    have hden0 : 0 < u + M k := den_pos hM (by linarith)
    unfold psi
    rw [div_le_div_iff₀ (by norm_num) hden0]
    linarith
  have hsum_ge : (N : ℝ) / 2 ≤ ∑ k ∈ Finset.range N, psi M k u := by
    have h1 : (N : ℝ) / 2 = ∑ _k ∈ Finset.range N, (1 / 2 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1]
    exact Finset.sum_le_sum hterm
  have hsum_le_tsum : ∑ k ∈ Finset.range N, psi M k u ≤ ∑' k : ℕ, psi M k u :=
    hs.sum_le_tsum (Finset.range N) (fun k _ => hnonneg k)
  unfold phi
  linarith

theorem main_proof : ∀ a b : ℝ → ℝ,
    (∀ R : ℝ, 0 < R → ∃ K : ℝ,
      (∀ x y : ℝ, |x| < R → |y| < R → |a x - a y| + |b x - b y| ≤ K * |x - y|) ∧
      (∀ x : ℝ, |x| < R → |a x| + |b x| ≤ K * (1 + |x|))) →
    (∃ V : ℝ → ℝ, IsLyapunov a b V) →
    ∃ W : ℝ → ℝ, IsLyapunov a b W ∧
      ∃ (n : ℕ) (C : ℝ), ∀ x : ℝ, |W x| ≤ C * (1 + |x|) ^ n := by
  intro a b _ ⟨V, hV2, ⟨c, hc_pos, hLV⟩, hV_inf⟩
  obtain ⟨R₀, hR₀⟩ := hV_inf 0
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hIcc_ne : (Set.Icc (-R) R).Nonempty := ⟨0, by simp [hR_nonneg]⟩
  obtain ⟨x_min, -, hx_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hV2.continuous.continuousOn
  let A : ℝ := 1 - min 0 (V x_min)
  have hA_ge1 : 1 ≤ A := by
    have : min 0 (V x_min) ≤ 0 := min_le_left 0 _
    linarith
  have hA_nonneg : 0 ≤ A := by linarith
  let U : ℝ → ℝ := fun x => V x + A
  have hU_ge1 : ∀ x : ℝ, 1 ≤ U x := by
    intro x
    by_cases hxr : |x| ≤ R
    · have hxmem : x ∈ Set.Icc (-R) R := abs_le.mp hxr
      have hmin : V x_min ≤ V x := hx_min hxmem
      have : min 0 (V x_min) ≤ V x := le_trans (min_le_right 0 _) hmin
      change 1 ≤ V x + (1 - min 0 (V x_min))
      linarith
    · have hlt : R₀ < |x| := lt_of_le_of_lt (le_max_left R₀ 0) (lt_of_not_ge hxr)
      have hv : 0 ≤ V x := hR₀ x hlt
      change 1 ≤ V x + A
      linarith
  have hU2 : ContDiff ℝ 2 U := hV2.add contDiff_const
  have hLU : ∀ x : ℝ, a x * deriv U x + b x ^ 2 / 2 * deriv (deriv U) x ≤ c * U x := by
    intro x
    have hd1 : deriv U = deriv V := by
      ext y
      exact deriv_add_const A
    rw [hd1]
    have h1 := hLV x
    have h2 : c * V x ≤ c * (V x + A) := by
      nlinarith
    exact le_trans h1 h2
  have hU_inf : ∀ B : ℝ, ∃ R₁ : ℝ, ∀ x : ℝ, R₁ < |x| → B ≤ U x := by
    intro B
    obtain ⟨R₁, hR₁⟩ := hV_inf B
    exact ⟨R₁, fun x hx => by
      have : B ≤ V x := hR₁ x hx
      change B ≤ V x + A
      linarith⟩
  have hM_exists : ∀ k : ℕ, ∃ m : ℝ, (2 : ℝ) ^ (k + 1) ≤ m ∧
      ∀ x : ℝ, |x| ≤ (k : ℝ) + 1 → (2 : ℝ) ^ k * U x ≤ m := by
    intro k
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hne : (Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)).Nonempty :=
      ⟨0, by constructor <;> linarith⟩
    obtain ⟨x_max, -, hx_max⟩ :=
      isCompact_Icc.exists_isMaxOn hne hU2.continuous.continuousOn
    refine ⟨max ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ k * U x_max), le_max_left _ _, fun x hx => ?_⟩
    have hxmem : x ∈ Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := abs_le.mp hx
    have hUx : U x ≤ U x_max := hx_max hxmem
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left hUx h2pos) (le_max_right _ _)
  let M : ℕ → ℝ := fun k => Classical.choose (hM_exists k)
  have hM_pow : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) ≤ M k :=
    fun k => (Classical.choose_spec (hM_exists k)).1
  have hM_dom : ∀ k : ℕ, ∀ x : ℝ, |x| ≤ (k : ℝ) + 1 → (2 : ℝ) ^ k * U x ≤ M k :=
    fun k => (Classical.choose_spec (hM_exists k)).2
  let W : ℝ → ℝ := fun x => phi M (U x)
  have hU_diff : Differentiable ℝ U := hU2.differentiable (by decide)
  have hU_c1 : ContDiff ℝ 1 (deriv U) :=
    (contDiff_succ_iff_deriv.mp (hU2 : ContDiff ℝ (1 + 1) U)).2.2
  have hdU_diff : Differentiable ℝ (deriv U) := hU_c1.differentiable (by decide)
  have hd2U_cont : Continuous (deriv (deriv U)) :=
    (contDiff_one_iff_deriv.mp hU_c1).2
  have hW_hasDeriv : ∀ x : ℝ, HasDerivAt W (phi' M (U x) * deriv U x) x := by
    intro x
    have hu : -1 < U x := by linarith [hU_ge1 x]
    exact (hasDerivAt_phi hM_pow hu).comp x (hU_diff x).hasDerivAt
  have hW_diff : Differentiable ℝ W := fun x => (hW_hasDeriv x).differentiableAt
  have hderivW : deriv W = fun x => phi' M (U x) * deriv U x := by
    ext x
    exact (hW_hasDeriv x).deriv
  have hdW_hasDeriv : ∀ x : ℝ,
      HasDerivAt (deriv W)
        (phi'' M (U x) * deriv U x * deriv U x + phi' M (U x) * deriv (deriv U) x) x := by
    intro x
    rw [hderivW]
    have hu : -1 < U x := by linarith [hU_ge1 x]
    have h1 : HasDerivAt (fun y => phi' M (U y)) (phi'' M (U x) * deriv U x) x :=
      (hasDerivAt_phi' hM_pow hu).comp x (hU_diff x).hasDerivAt
    exact h1.mul (hdU_diff x).hasDerivAt
  have hdW_diff : Differentiable ℝ (deriv W) := fun x => (hdW_hasDeriv x).differentiableAt
  have hderiv2W : deriv (deriv W) =
      fun x => phi'' M (U x) * deriv U x * deriv U x + phi' M (U x) * deriv (deriv U) x := by
    ext x
    exact (hdW_hasDeriv x).deriv
  have hd2W_cont : Continuous (deriv (deriv W)) := by
    rw [hderiv2W]
    have hc1 : Continuous (fun x => phi'' M (U x)) :=
      (continuousOn_phi'' hM_pow).comp_continuous hU2.continuous fun x =>
        show -1 < U x by linarith [hU_ge1 x]
    have hc2 : Continuous (fun x => phi' M (U x)) :=
      (continuousOn_phi' hM_pow).comp_continuous hU2.continuous fun x =>
        show -1 < U x by linarith [hU_ge1 x]
    exact ((hc1.mul hU_c1.continuous).mul hU_c1.continuous).add (hc2.mul hd2U_cont)
  have hW_c1 : ContDiff ℝ 1 (deriv W) := contDiff_one_iff_deriv.mpr ⟨hdW_diff, hd2W_cont⟩
  have hW2 : ContDiff ℝ 2 W :=
    contDiff_succ_iff_deriv.mpr ⟨hW_diff, fun h => by simp at h, hW_c1⟩
  have hLW : ∀ x : ℝ, a x * deriv W x + b x ^ 2 / 2 * deriv (deriv W) x ≤ c * W x := by
    intro x
    rw [hderiv2W, hderivW]
    have hu0 : 0 ≤ U x := by linarith [hU_ge1 x]
    have hu1 : -1 < U x := by linarith
    have h1 : phi' M (U x) * (a x * deriv U x + b x ^ 2 / 2 * deriv (deriv U) x) ≤
        phi' M (U x) * (c * U x) :=
      mul_le_mul_of_nonneg_left (hLU x) (phi'_nonneg hM_pow hu1)
    have h2 : b x ^ 2 / 2 * (phi'' M (U x) * deriv U x * deriv U x) ≤ 0 := by
      have hpp := phi''_nonpos hM_pow hu1
      have hsq1 : 0 ≤ b x ^ 2 / 2 := by positivity
      have hsq2 : 0 ≤ deriv U x * deriv U x := mul_self_nonneg (deriv U x)
      have h2a : phi'' M (U x) * (deriv U x * deriv U x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpp hsq2
      rw [mul_assoc (phi'' M (U x))]
      exact mul_nonpos_of_nonneg_of_nonpos hsq1 h2a
    have h3 : phi' M (U x) * (c * U x) ≤ c * W x := by
      have hm := mul_phi'_le_phi hM_pow hu0
      change phi' M (U x) * (c * U x) ≤ c * phi M (U x)
      nlinarith
    linarith
  have hW_inf : ∀ B : ℝ, ∃ R₁ : ℝ, ∀ x : ℝ, R₁ < |x| → B ≤ W x := by
    intro B
    obtain ⟨Ru, hRu⟩ := phi_coercive hM_pow B
    obtain ⟨Rx, hRx⟩ := hU_inf (Ru + 1)
    exact ⟨Rx, fun x hx => hRu (U x) (by linarith [hRx x hx])⟩
  refine ⟨W, ⟨hW2, ⟨c, hc_pos, hLW⟩, hW_inf⟩, 1, 4, fun x => ?_⟩
  have hu0 : 0 ≤ U x := by linarith [hU_ge1 x]
  have hs : Summable (fun k : ℕ => psi M k (U x)) := summable_psi hM_pow hu0
  have hpsi_nonneg : ∀ k : ℕ, 0 ≤ psi M k (U x) := fun k => by
    have hden0 : 0 < U x + M k := den_pos hM_pow (by linarith [hU_ge1 x])
    unfold psi
    positivity
  have hW_nonneg : 0 ≤ W x := by
    change 0 ≤ 2 + ∑' k : ℕ, psi M k (U x)
    have hts : 0 ≤ ∑' k : ℕ, psi M k (U x) := tsum_nonneg hpsi_nonneg
    linarith
  rw [abs_of_nonneg hW_nonneg]
  let m : ℕ := ⌊|x|⌋₊
  have hsplit : (∑ k ∈ Finset.range m, psi M k (U x)) + ∑' j : ℕ, psi M (j + m) (U x) =
      ∑' k : ℕ, psi M k (U x) :=
    hs.sum_add_tsum_nat_add m
  have hhead : ∑ k ∈ Finset.range m, psi M k (U x) ≤ |x| := by
    have hterm : ∀ k ∈ Finset.range m, psi M k (U x) ≤ 1 := by
      intro k _
      have hden0 : 0 < U x + M k := den_pos hM_pow (by linarith [hU_ge1 x])
      have hMk0 : 0 ≤ M k := le_trans (by positivity) (hM_pow k)
      unfold psi
      rw [div_le_one hden0]
      linarith
    have h1 : ∑ k ∈ Finset.range m, psi M k (U x) ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_le_sum hterm
    have h2 : ∑ _k ∈ Finset.range m, (1 : ℝ) = (m : ℝ) := by simp
    exact le_trans h1 (h2 ▸ Nat.floor_le (abs_nonneg x))
  have htail_le : ∀ j : ℕ, psi M (j + m) (U x) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hx_lt : |x| < (m : ℝ) + 1 := Nat.lt_floor_add_one |x|
    have hx_le : |x| ≤ ((j + m : ℕ) : ℝ) + 1 := by
      have : (m : ℝ) ≤ ((j + m : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left m j
      linarith
    have hdom := hM_dom (j + m) x hx_le
    have hden0 : 0 < U x + M (j + m) := den_pos hM_pow (by linarith [hU_ge1 x])
    have hMk0 : 0 < M (j + m) := lt_of_lt_of_le (by positivity) (hM_pow (j + m))
    have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + m) := by
      gcongr
      · norm_num
      · omega
    have h1 : psi M (j + m) (U x) ≤ U x / M (j + m) := by
      unfold psi
      gcongr
      linarith
    have h2 : U x / M (j + m) ≤ (1 / 2 : ℝ) ^ (j + m) := by
      rw [one_div, inv_pow, div_le_iff₀ hMk0]
      calc
        U x = (2 ^ (j + m))⁻¹ * ((2 : ℝ) ^ (j + m) * U x) := by
          field_simp
        _ ≤ (2 ^ (j + m))⁻¹ * M (j + m) := by
          gcongr
    have h3 : (1 / 2 : ℝ) ^ (j + m) ≤ (1 / 2 : ℝ) ^ j := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right j m)
    exact le_trans (le_trans h1 h2) h3
  have htail_sum : Summable (fun j : ℕ => psi M (j + m) (U x)) :=
    (summable_nat_add_iff m).mpr hs
  have hgeom2 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail : ∑' j : ℕ, psi M (j + m) (U x) ≤ 2 := by
    calc
      ∑' j : ℕ, psi M (j + m) (U x) ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
        htail_sum.tsum_le_tsum htail_le hgeom2
      _ = 2 := tsum_geometric_two
  change 2 + ∑' k : ℕ, psi M k (U x) ≤ 4 * (1 + |x|) ^ 1
  have habs0 : 0 ≤ |x| := abs_nonneg x
  linarith

end OMA.Proof_mo_137610

theorem OMA.solution : type_of% @OMA.S_mo_137610.main := OMA.Proof_mo_137610.main_proof
