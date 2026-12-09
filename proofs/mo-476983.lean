import OMAStatements.S_mo_476983

-- Crux. For every d : ℕ, Ω : Set (Fin d → ℝ), p : ℝ≥0∞,
-- and f : (Fin d → ℝ) → ℝ, if 0 < d, 1 ≤ p, Ω is bounded and f is
-- a continuous finite affine selection, there exist a measurable F agreeing
-- with f on Ω and a real C ≥ 0 such that eLpNorm F p volume < ⊤ and, for
-- every h : Fin d → ℝ with ‖h‖ ≤ 1, the third difference of F has
-- Lp norm at most C * ENNReal.ofReal (‖h‖ ^ (1 + p.toReal⁻¹)).

open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.S_mo_476983

private theorem diff_last {d : ℕ} (F : (Fin d → ℝ) → ℝ) (h : Fin d → ℝ)
    (m : ℕ) (x : Fin d → ℝ)
    (hz : ∀ j : ℕ, j < m → F (x + (j : ℝ) • h) = 0) :
    difference h F m x = F (x + (m : ℝ) • h) := by
  induction m generalizing x with
  | zero => simp [difference]
  | succ m ih =>
    have hs (j : ℕ) : x + h + (j : ℝ) • h = x + ((j + 1 : ℕ) : ℝ) • h := by
      push_cast
      rw [add_comm (j : ℝ), add_smul, one_smul, add_assoc]
    change difference h F m (x + h) - difference h F m x = _
    rw [ih (x + h) (fun j hj => by rw [hs]; exact hz (j + 1) (by omega)),
      ih x (fun j hj => hz j (by omega)), hs, hz m (by omega), sub_zero]

private theorem kink_selection {d : ℕ} (i : Fin d) (c : Fin d → ℝ) :
    AffineSelection (fun x : Fin d → ℝ => max 0 (x i - c i)) := by
  refine ⟨by fun_prop, 2, ![0, ContinuousLinearMap.proj i], ![0, -c i], ?_⟩
  intro x
  by_cases hx : x i - c i ≤ 0
  · exact ⟨0, by simp [max_eq_left hx]⟩
  · refine ⟨1, ?_⟩
    change max 0 (x i - c i) = _
    rw [max_eq_right (by linarith : 0 ≤ x i - c i)]; simp [sub_eq_add_neg]

private theorem kink_box {d : ℕ} (i : Fin d) (c : Fin d → ℝ)
    {Ω : Set (Fin d → ℝ)} {r : ℝ} (hr : 0 < r) (hΩ : Metric.ball c r ⊆ Ω)
    (F : (Fin d → ℝ) → ℝ) (hF : EqOn F (fun x => max 0 (x i - c i)) Ω)
    {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (hmt : (m : ℝ) * t < r) :
    let h : Fin d → ℝ := Pi.single i t
    let a : Fin d → ℝ := fun j => if j = i then c j - (m : ℝ) * t + t / 4 else c j - r / 2
    let b : Fin d → ℝ := fun j => if j = i then c j - (m : ℝ) * t + t / 2 else c j + r / 2
    ∀ x ∈ Set.pi Set.univ (fun j => Ioo (a j) (b j)), t / 4 ≤ difference h F m x := by
  classical
  dsimp only
  intro x hx
  have hb (j : Fin d) :
      (if j = i then c j - (m : ℝ) * t + t / 4 else c j - r / 2) < x j ∧
        x j < (if j = i then c j - (m : ℝ) * t + t / 2 else c j + r / 2) :=
    hx j (mem_univ j)
  have hv1 : c i - (m : ℝ) * t + t / 4 < x i := by simpa using (hb i).1
  have hv2 : x i < c i - (m : ℝ) * t + t / 2 := by simpa using (hb i).2
  have ht_r : t < r := by
    have hn : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hh := mul_le_mul_of_nonneg_right hn ht.le
    linarith only [hh, hmt]
  have hball (l : ℕ) (hl : l ≤ m) : x + (l : ℝ) • Pi.single i t ∈ Ω := by
    apply hΩ
    rw [Metric.mem_ball, dist_eq_norm]
    let y : Fin d → ℝ := x + (l : ℝ) • Pi.single i t - c
    change ‖y‖ < r
    suffices hh : ∀ j : Fin d, ‖y j‖ < r by
      exact (pi_norm_lt_iff hr).mpr hh
    intro j
    dsimp only [y]
    rw [Real.norm_eq_abs, abs_lt]
    have hl' : (l : ℝ) ≤ m := by exact_mod_cast hl
    have hl0 : (0 : ℝ) ≤ l := by positivity
    by_cases hj : j = i
    · subst j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, Pi.sub_apply]
      change -r < x i + (l : ℝ) * t - c i ∧ x i + (l : ℝ) * t - c i < r
      constructor <;> nlinarith only [hv1, hv2, hmt, ht, ht_r, mul_nonneg hl0 ht.le,
        mul_nonneg (sub_nonneg.mpr hl') ht.le]
    · obtain ⟨hvj1, hvj2⟩ := hb j
      simp only [if_neg hj] at hvj1 hvj2
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero,
        add_zero, Pi.sub_apply]
      change -r < x j - c j ∧ x j - c j < r
      constructor <;> linarith only [hvj1, hvj2, hr]
  rw [diff_last]
  · rw [hF (hball m le_rfl)]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    change t / 4 ≤ max 0 (x i + (m : ℝ) * t - c i)
    exact le_trans (show t / 4 ≤ x i + (m : ℝ) * t - c i by linarith only [hv1]) (le_max_right _ _)
  · intro l hl
    rw [hF (hball l hl.le)]
    apply max_eq_left
    have hl' : (l : ℝ) + 1 ≤ m := by exact_mod_cast hl
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    change x i + (l : ℝ) * t - c i ≤ 0
    nlinarith only [hv2, ht, mul_nonneg (sub_nonneg.mpr hl') ht.le]

private theorem indicator_norm {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) (hpos : 0 < volume S)
    {a : ℝ} (ha : 0 ≤ a) :
    eLpNorm (S.indicator (fun _ => a)) p volume =
      ENNReal.ofReal a * (volume S) ^ p.toReal⁻¹ := by
  by_cases hp' : p = ⊤
  · subst p
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS, eLpNorm_exponent_top,
      eLpNormEssSup_const, Real.enorm_eq_ofReal ha]
    · simp
    · intro he
      have he' := congrArg (fun μ : Measure (Fin d → ℝ) => μ univ) he
      simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at he'
      exact hpos.ne' he'
  · rw [eLpNorm_indicator_const hS hp hp', Real.enorm_eq_ofReal ha, one_div]

private theorem kink_lower {d : ℕ} (i : Fin d) (c : Fin d → ℝ)
    {Ω : Set (Fin d → ℝ)} {r : ℝ} (hr : 0 < r) (hΩ : Metric.ball c r ⊆ Ω)
    {p : ℝ≥0∞} (hp : p ≠ 0)
    (F : (Fin d → ℝ) → ℝ) (hF : EqOn F (fun x => max 0 (x i - c i)) Ω)
    {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → (m : ℝ) * t < r →
      ENNReal.ofReal (C * t ^ (1 + p.toReal⁻¹)) ≤
        eLpNorm (difference (Pi.single i t) F m) p volume := by
  classical
  let V : ℝ := (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, r) / 4
  have hV : 0 < V := by
    dsimp [V]
    exact div_pos (Finset.prod_pos (fun _ _ => hr)) (by norm_num)
  refine ⟨V ^ p.toReal⁻¹ / 4, by positivity, ?_⟩
  intro t ht hmt
  let a : Fin d → ℝ := fun j => if j = i then c j - (m : ℝ) * t + t / 4 else c j - r / 2
  let b : Fin d → ℝ := fun j => if j = i then c j - (m : ℝ) * t + t / 2 else c j + r / 2
  let S : Set (Fin d → ℝ) := Set.pi univ (fun j => Ioo (a j) (b j))
  have hwidth (j : Fin d) : b j - a j = if j = i then t / 4 else r := by
    dsimp [a, b]
    split <;> ring
  have hvol : volume S = ENNReal.ofReal (V * t) := by
    simp only [S, Real.volume_pi_Ioo, hwidth]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
    have hp' : (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
        ENNReal.ofReal (if j = i then t / 4 else r)) =
        ENNReal.ofReal (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, r) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => hr.le)]
      apply Finset.prod_congr rfl
      intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj)]
    rw [hp', ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [V]
    ring
  have hS : MeasurableSet S := by
    exact (measurableSet_pi (to_countable _)).2 (Or.inl (fun _ _ => measurableSet_Ioo))
  have hpos : 0 < volume S := by rw [hvol]; positivity
  have hl := eLpNorm_mono (p := p) (μ := (volume : Measure (Fin d → ℝ)))
    (f := S.indicator (fun _ => t / 4)) (g := difference (Pi.single i t) F m) (fun x => by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
        exact (kink_box i c hr hΩ F hF hm ht hmt x hx).trans (le_abs_self _)
      · simp [indicator_of_notMem hx])
  rw [indicator_norm hp hS hpos (by positivity), hvol,
    ENNReal.ofReal_rpow_of_pos (mul_pos hV ht), ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow hV.le ht.le] at hl
  rw [Real.rpow_add ht, Real.rpow_one]
  convert hl using 2 <;> ring

private theorem dyadic_pos (k : ℕ) : 0 < dyadic k := by
  unfold dyadic
  positivity

private theorem dyadic_le_one (k : ℕ) : dyadic k ≤ 1 := by
  unfold dyadic
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

private theorem dyadic_power (k : ℕ) (v : ℝ) :
    dyadic k ^ v = ((2 : ℝ) ^ (-v)) ^ k := by
  have h2 : 0 ≤ (2 : ℝ) := by norm_num
  have hk : 0 ≤ (2 : ℝ) ^ k := by positivity
  rw [dyadic, Real.inv_rpow hk, ← Real.rpow_neg hk]
  calc
    _ = (2 : ℝ) ^ ((k : ℝ) * (-v)) := (Real.rpow_natCast_mul h2 k (-v)).symm
    _ = _ := by rw [mul_comm, Real.rpow_mul h2, Real.rpow_natCast]

private theorem kink_necessity {d : ℕ} (hd : 0 < d) {Ω : Set (Fin d → ℝ)}
    (ho : IsOpen Ω) (hne : Ω.Nonempty) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {s : ℝ} (hs : 0 < s) (hall : ∀ f, AffineSelection f → BesovOn p q s Ω f) :
    s < 1 + p.toReal⁻¹ ∨ (s = 1 + p.toReal⁻¹ ∧ q = ⊤) := by
  classical
  by_cases hs' : s < 1 + p.toReal⁻¹
  · exact Or.inl hs'
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hΩ⟩ := Metric.isOpen_iff.mp ho c hc
  let i : Fin d := ⟨0, hd⟩
  obtain ⟨F, m, _, hF, hm, _, hsum⟩ := hall _ (kink_selection i c)
  have hm' : 0 < m := by exact_mod_cast hs.trans hm
  have hp' : p ≠ 0 := by intro h; simp [h] at hp
  obtain ⟨C, hC, hlow⟩ := kink_lower i c hr hΩ hp' F hF hm'
  have htend : Tendsto dyadic atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0)
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2
    (r / (m : ℝ)) (by positivity))
  let a : ℝ := 1 + p.toReal⁻¹ - s
  have ha : a ≤ 0 := by dsimp [a]; linarith
  have hwt (k : ℕ) (hk : K ≤ k) :
      ENNReal.ofReal (C * dyadic k ^ a) ≤ weightedModulus p s m F k := by
    have h := hlow (dyadic k) (dyadic_pos k)
      (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp (hK k hk))
    have hh : ‖(Pi.single i (dyadic k) : Fin d → ℝ)‖ ≤ dyadic k := by
      rw [Pi.norm_single, Real.norm_of_nonneg (dyadic_pos k).le]
    unfold weightedModulus
    calc
      _ = ENNReal.ofReal (dyadic k ^ (-s)) *
          ENNReal.ofReal (C * dyadic k ^ (1 + p.toReal⁻¹)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadic_pos k).le _)]
        congr 1
        rw [mul_comm (dyadic k ^ (-s)), mul_assoc, ← Real.rpow_add (dyadic_pos k)]
        congr 2

      _ ≤ _ := by
        gcongr
        refine h.trans ((le_iSup (fun _ : ‖(Pi.single i (dyadic k) : Fin d → ℝ)‖ ≤ dyadic k =>
          eLpNorm (difference (Pi.single i (dyadic k)) F m) p volume) hh).trans ?_)
        exact le_iSup (fun v : Fin d → ℝ => ⨆ _ : ‖v‖ ≤ dyadic k,
          eLpNorm (difference v F m) p volume) (Pi.single i (dyadic k))
  split at hsum
  next hqtop =>
    right
    refine ⟨le_antisymm (le_of_not_gt ?_) (le_of_not_gt hs'), hqtop⟩
    intro hgt
    have hbase : 1 < (2 : ℝ) ^ (-a) := Real.one_lt_rpow (by norm_num) (by dsimp [a]; linarith)
    let M := ⨆ k, weightedModulus p s m F k
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt hbase)) (M.toReal / C + 1))
    let k := max K N
    have hb := (hwt k (le_max_left _ _)).trans (le_iSup (weightedModulus p s m F) k)
    have hb' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hsum.ne).mpr hb
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (dyadic_pos k).le _)), dyadic_power] at hb'
    have hN' := hN k (le_max_right _ _)
    have hmDiv : M.toReal / C * C = M.toReal := div_mul_cancel₀ _ hC.ne'
    change C * ((2 : ℝ) ^ (-a)) ^ k ≤ M.toReal at hb'
    nlinarith [mul_le_mul_of_nonneg_right hN' hC.le]
  next hqtop =>
    exfalso
    have hq' : q ≠ 0 := by intro h; simp [h] at hq
    have hqpos := ENNReal.toReal_pos hq' hqtop
    let D := (ENNReal.ofReal C) ^ q.toReal
    have hD : D ≠ 0 := (ENNReal.rpow_pos (by positivity) ENNReal.ofReal_ne_top).ne'
    have hl (j : ℕ) : D ≤ (weightedModulus p s m F (K + j)) ^ q.toReal := by
      apply ENNReal.rpow_le_rpow _ hqpos.le
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hwt _ (by omega))
      apply le_mul_of_one_le_right hC.le
      simpa using Real.rpow_le_rpow_of_exponent_ge (dyadic_pos (K + j))
        (dyadic_le_one (K + j)) ha
    have hdiv : (∑' _ : ℕ, D) = ⊤ := by
      rw [ENNReal.tsum_const]
      simp [hD]
    have hle := calc
      (∑' _ : ℕ, D) ≤ ∑' j : ℕ, (weightedModulus p s m F (K + j)) ^ q.toReal :=
        ENNReal.summable.tsum_le_tsum hl ENNReal.summable
      _ ≤ ∑' k, (weightedModulus p s m F k) ^ q.toReal :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun j : ℕ => K + j)
          (fun _ _ h => Nat.add_left_cancel h) _
    rw [hdiv] at hle
    exact hsum.not_ge hle

private theorem selection_increment {d : ℕ} {ι : Type*} [Fintype ι]
    (F : (Fin d → ℝ) → ℝ) (hF : Continuous F)
    (A : ι → (Fin d → ℝ) →L[ℝ] ℝ) (B : ι → ℝ)
    (hsel : ∀ x, ∃ i, F x = A i x + B i) (x h : Fin d → ℝ) :
    ‖F (x + h) - F x‖ ≤ (∑ i, 2 * ‖A i‖) * ‖h‖ := by
  classical
  let g : ℝ → ℝ := fun u => F (x + u • h)
  let E : ι → Set ℝ := fun i =>
    Icc (A i x + B i - ‖A i‖ * ‖h‖) (A i x + B i + ‖A i‖ * ‖h‖)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hcover : g '' Icc 0 1 ⊆ ⋃ i, E i := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨i, hi⟩ := hsel (x + u • h)
    apply mem_iUnion.2
    refine ⟨i, ?_⟩
    have hA : ‖A i (u • h)‖ ≤ ‖A i‖ * ‖h‖ := by
      refine (A i).le_opNorm _ |>.trans ?_
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      gcongr
      simpa using mul_le_mul_of_nonneg_right hu.2 (norm_nonneg h)
    rw [Real.norm_eq_abs, abs_le] at hA
    change A i x + B i - ‖A i‖ * ‖h‖ ≤ F (x + u • h) ∧
      F (x + u • h) ≤ A i x + B i + ‖A i‖ * ‖h‖
    rw [hi, map_add]
    constructor <;> linarith only [hA.1, hA.2]
  have hIcc (a b : ℝ) (ha : a ∈ g '' Icc 0 1) (hb : b ∈ g '' Icc 0 1) :
      b - a ≤ (∑ i, 2 * ‖A i‖) * ‖h‖ := by
    have hsub : Icc a b ⊆ ⋃ i, E i :=
      ((convex_Icc 0 1).isPreconnected.image g hg.continuousOn).ordConnected.out ha hb |>.trans hcover
    have hv : (volume : Measure ℝ) (Icc a b) ≤ ∑ i, volume (E i) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le volume E)
    have hmeasure (i : ι) : volume (E i) = ENNReal.ofReal ((2 * ‖A i‖) * ‖h‖) := by
      rw [show volume (E i) = _ by exact Real.volume_Icc]
      congr 1
      ring
    simp_rw [hmeasure] at hv
    rw [Real.volume_Icc, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
      ← Finset.sum_mul] at hv
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv
  have h0 : F x ∈ g '' Icc 0 1 := ⟨0, by norm_num, by simp [g]⟩
  have h1 : F (x + h) ∈ g '' Icc 0 1 := ⟨1, by norm_num, by simp [g]⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hIcc _ _ h1 h0], hIcc _ _ h0 h1⟩

private theorem selection_third_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (F : (Fin d → ℝ) → ℝ) (hF : Continuous F)
    (A : ι → (Fin d → ℝ) →L[ℝ] ℝ) (B : ι → ℝ)
    (hsel : ∀ x, ∃ i, F x = A i x + B i) (x h : Fin d → ℝ)
    (hsep : ∀ i j, (A i, B i) ≠ (A j, B j) →
      3 * ‖A i - A j‖ * ‖h‖ < |(A i - A j) x + (B i - B j)|) :
    difference h F 3 x = 0 := by
  classical
  let g : ℝ → ℝ := fun u => F (x + u • h)
  let G : ι → ℝ → ℝ := fun i u => A i (x + u • h) + B i
  let E : ι → Set ℝ := fun i => {u | g u = G i u}
  obtain ⟨i, hi⟩ := hsel x
  have hE (j : ι) : IsClosed (E j) := by
    apply isClosed_eq <;> dsimp [g, G] <;> fun_prop
  let D : Set ℝ := ⋃ j : {j : ι // (A i, B i) ≠ (A j, B j)}, E j
  have hD : IsClosed D := isClosed_iUnion_of_finite (fun j => hE j)
  have hzero : (0 : ℝ) ∈ E i := by simpa [E, g, G] using hi
  have hcover : Icc (0 : ℝ) 3 ⊆ E i ∪ D := by
    intro u _
    obtain ⟨j, hj⟩ := hsel (x + u • h)
    by_cases he : (A i, B i) = (A j, B j)
    · obtain ⟨ha, hb⟩ := Prod.mk.inj he
      exact Or.inl (by simpa only [E, mem_setOf_eq, g, G, ha, hb] using hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, he⟩, hj⟩)
  have hdis : Disjoint (Icc (0 : ℝ) 3 ∩ E i) (Icc (0 : ℝ) 3 ∩ D) := by
    apply Set.disjoint_left.2
    rintro u ⟨hu, hi'⟩ ⟨_, hj'⟩
    obtain ⟨⟨j, hj⟩, hj''⟩ := mem_iUnion.1 hj'
    have he : G i u = G j u := hi'.symm.trans hj''
    have habs : |(A i - A j) x + (B i - B j)| = ‖(A i - A j) (u • h)‖ := by
      rw [Real.norm_eq_abs, ← abs_neg ((A i - A j) (u • h))]
      congr 1
      dsimp [G] at he
      simp only [map_add, ContinuousLinearMap.sub_apply] at he ⊢
      linarith only [he]
    have hle := (A i - A j).le_opNorm (u • h)
    rw [norm_smul, Real.norm_of_nonneg hu.1] at hle
    have hle' : ‖A i - A j‖ * (u * ‖h‖) ≤ 3 * ‖A i - A j‖ * ‖h‖ := by
      calc
        _ = u * (‖A i - A j‖ * ‖h‖) := by ring
        _ ≤ 3 * (‖A i - A j‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_right hu.2 (by positivity)
        _ = _ := by ring
    exact (hsep i j hj).not_ge (by rw [habs]; exact hle.trans hle')
  have hfixed : Icc (0 : ℝ) 3 ⊆ E i := by
    have hconn := (convex_Icc (0 : ℝ) 3).isPreconnected
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn (E i) D (hE i) hD hcover
      (Set.eq_empty_iff_forall_notMem.mpr (fun _ h =>
        Set.disjoint_left.1 hdis ⟨h.1, h.2.1⟩ ⟨h.1, h.2.2⟩)) with h | h
    · exact h
    · exact False.elim (Set.disjoint_left.1 hdis
        ⟨by norm_num, hzero⟩ ⟨by norm_num, h (by norm_num)⟩)
  have hval (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 3) :
      F (x + u • h) = A i x + u * A i h + B i := by
    have hv : g u = G i u := hfixed hu
    simpa [g, G, map_add, map_smul, smul_eq_mul] using hv
  have h0 := hval 0 (by norm_num)
  have h1 := hval 1 (by norm_num)
  have h2 := hval 2 (by norm_num)
  have h3 := hval 3 (by norm_num)
  simp only [zero_smul, add_zero, one_smul] at h0 h1
  have hx2 : x + h + h = x + (2 : ℝ) • h := by module
  have hx3 : x + h + h + h = x + (3 : ℝ) • h := by module
  change (F (x + h + h + h) - F (x + h + h) - (F (x + h + h) - F (x + h))) -
    (F (x + h + h) - F (x + h) - (F (x + h) - F x)) = 0
  rw [hx3, hx2, h3, h2, h1, h0]
  ring

private theorem compact_selection {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ : Bornology.IsBounded Ω) {f : (Fin d → ℝ) → ℝ} (hf : AffineSelection f) :
    ∃ (F : (Fin d → ℝ) → ℝ) (R : ℝ) (ι : Type) (_ : Fintype ι)
      (A : ι → (Fin d → ℝ) →L[ℝ] ℝ) (B : ι → ℝ),
      0 < R ∧ Continuous F ∧ EqOn F f Ω ∧
      (∀ x, R ≤ ‖x‖ → F x = 0) ∧ (∀ x, ∃ i, F x = A i x + B i) := by
  classical
  obtain ⟨hfc, n, a, b, hsel⟩ := hf
  obtain ⟨r, hr⟩ := hΩ.subset_ball 0
  let K : ℝ := ∑ i, 2 * ‖a i‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let R := 1 + |f 0| + (K + d) * max r 0
  have hR : 0 < R := by dsimp [R]; positivity
  let P : (Fin d → ℝ) → ℝ := fun x => max 0 (R - ∑ i, |x i|)
  let F : (Fin d → ℝ) → ℝ := fun x => max (-P x) (min (f x) (P x))
  let σmap (σ : Fin d → Bool) : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ j, (if σ j then (1 : ℝ) else -1) • ContinuousLinearMap.proj j
  let ι := Option (Fin n ⊕ ((Fin d → Bool) × Bool))
  let A : ι → (Fin d → ℝ) →L[ℝ] ℝ
    | none => 0
    | some (.inl i) => a i
    | some (.inr (σ, true)) => -(σmap σ)
    | some (.inr (σ, false)) => σmap σ
  let B : ι → ℝ
    | none => 0
    | some (.inl i) => b i
    | some (.inr (_, true)) => R
    | some (.inr (_, false)) => -R
  refine ⟨F, R, ι, inferInstanceAs (Fintype (Option (Fin n ⊕ ((Fin d → Bool) × Bool)))),
    A, B, hR, ?_, ?_, ?_, ?_⟩
  · dsimp [F, P]
    fun_prop
  · intro x hx
    have hx' : ‖x‖ ≤ max r 0 := (by simpa [Metric.mem_ball, dist_zero_right] using hr hx :
      ‖x‖ < r).le.trans (le_max_left _ _)
    have hsum : ∑ i : Fin d, |x i| ≤ (d : ℝ) * max r 0 := by
      calc
        _ ≤ ∑ _ : Fin d, max r 0 := Finset.sum_le_sum (fun j _ =>
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j : |x j| ≤ ‖x‖).trans hx')
        _ = _ := by simp
    have hinc := selection_increment f hfc a b hsel 0 x
    simp only [zero_add, Real.norm_eq_abs] at hinc
    have hval : |f x| ≤ K * max r 0 + |f 0| := calc
      |f x| ≤ |f x - f 0| + |f 0| := by simpa using abs_add_le (f x - f 0) (f 0)
      _ ≤ _ := add_le_add_left (hinc.trans (mul_le_mul_of_nonneg_left hx' hK)) _
    have hP : |f x| ≤ P x := by
      apply le_trans _ (le_max_right 0 _)
      dsimp [R]
      nlinarith only [hsum, hval]
    change max (-P x) (min (f x) (P x)) = f x
    rw [min_eq_left (le_trans (le_abs_self _) hP)]
    exact max_eq_right (by linarith only [(abs_le.mp hP).1])
  · intro x hx
    have hsum : ‖x‖ ≤ ∑ j : Fin d, |x j| := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ j)
    have hP : P x = 0 := max_eq_left (sub_nonpos.mpr (hx.trans hsum))
    simp [F, hP]
  · intro x
    let σ : Fin d → Bool := fun j => decide (0 ≤ x j)
    have hσ : σmap σ x = ∑ j, |x j| := by
      simp only [σmap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : 0 ≤ x j
      · simp [σ, hj, abs_of_nonneg hj]
      · simp [σ, hj, abs_of_neg (lt_of_not_ge hj)]
    have hP : P x = 0 ∨ P x = R - σmap σ x := by
      rw [hσ]
      exact max_choice _ _
    have hchoice : F x = f x ∨ F x = P x ∨ F x = -P x := by
      rcases max_choice (-P x) (min (f x) (P x)) with h | h
      · exact Or.inr (Or.inr h)
      · rcases min_choice (f x) (P x) with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
    rcases hchoice with h | h | h
    · obtain ⟨i, hi⟩ := hsel x
      exact ⟨some (.inl i), h.trans hi⟩
    · rcases hP with hp | hp
      · exact ⟨none, by simpa [A, B] using h.trans hp⟩
      · exact ⟨some (.inr (σ, true)), by simpa [A, B, sub_eq_neg_add] using h.trans hp⟩
    · rcases hP with hp | hp
      · exact ⟨none, by simp [A, B, h, hp]⟩
      · exact ⟨some (.inr (σ, false)), by simp [A, B, h, hp, sub_eq_add_neg, add_comm]⟩

private theorem slab_bound {d : ℕ} (hd : 0 < d) (R : ℝ) (hR : 0 < R)
    (a : (Fin d → ℝ) →L[ℝ] ℝ) (ha : a ≠ 0) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 ≤ v →
      volume {x : Fin d → ℝ | ‖x‖ < R ∧ |a x + b| ≤ v} ≤ ENNReal.ofReal (C * v) := by
  classical
  cases d with
  | zero => omega
  | succ n =>
    have hex : ∃ i : Fin (n + 1), a (Pi.single i 1) ≠ 0 := by
      by_contra! h
      apply ha
      ext x
      change a x = 0
      have hx : x = ∑ i : Fin (n + 1), x i • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite,
          Finset.sum_ite_eq', Finset.sum_ite_eq]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, h]
    obtain ⟨i, hi⟩ := hex
    let k : ℝ := a (Pi.single i 1)
    have hk : k ≠ 0 := hi
    have hkpos : 0 < |k| := abs_pos.mpr hk
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hmp : MeasurePreserving E volume ((volume : Measure ℝ).prod
        (volume : Measure (Fin n → ℝ))) := by
      simpa only [E, volume_pi] using measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => (volume : Measure ℝ)) i
    have he (u : ℝ) (y : Fin n → ℝ) :
        E.symm (u, y) = u • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) + E.symm (0, y) := by
      change i.insertNth (α := fun _ => ℝ) u y = _ + i.insertNth (α := fun _ => ℝ) 0 y
      ext j
      by_cases hj : j = i
      · subst j
        simp [Fin.insertNth_apply_same, Pi.single_apply, smul_eq_mul]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.insertNth_apply_succAbove, Pi.single_apply, i.succAbove_ne, smul_eq_mul]
    let C := (2 * R) ^ n * (2 / |k|)
    refine ⟨C, by dsimp [C]; positivity, ?_⟩
    intro v hv
    let S : Set (Fin (n + 1) → ℝ) := {x | ‖x‖ < R ∧ |a x + b| ≤ v}
    have hS : MeasurableSet S := by
      exact (isOpen_lt (f := fun x : Fin (n + 1) → ℝ => ‖x‖) continuous_norm
        continuous_const).measurableSet.inter
        (isClosed_le (f := fun x : Fin (n + 1) → ℝ => |a x + b|)
          (by fun_prop) continuous_const).measurableSet
    let T : Set (ℝ × (Fin n → ℝ)) := E '' S
    have hT : MeasurableSet T := E.measurableSet_image.mpr hS
    have hvT : volume S = ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) T := by
      have hp := hmp.measure_preimage hT.nullMeasurableSet
      simpa [T, E.injective.preimage_image] using hp
    change volume S ≤ _
    rw [hvT, Measure.prod_apply_symm hT]
    let D := Metric.ball (0 : Fin n → ℝ) R
    have hsection (y : Fin n → ℝ) :
        volume ((fun u : ℝ => (u, y)) ⁻¹' T) ≤
          D.indicator (fun _ => ENNReal.ofReal (2 * (v / |k|))) y := by
      have hmem {u : ℝ} (hu : (u, y) ∈ T) : E.symm (u, y) ∈ S := by
        obtain ⟨x, hx, hxy⟩ := hu
        simpa [← hxy] using hx
      by_cases hy : y ∈ D
      · rw [indicator_of_mem hy]
        let z : ℝ := -(a (E.symm (0, y)) + b) / k
        have hsub : (fun u : ℝ => (u, y)) ⁻¹' T ⊆ Icc (z - v / |k|) (z + v / |k|) := by
          intro u hu
          have hs : |a (E.symm (u, y)) + b| ≤ v := (hmem hu).2
          rw [he, map_add, map_smul, smul_eq_mul] at hs
          change |u * k + a (E.symm (0, y)) + b| ≤ v at hs
          have hz : z * k = -(a (E.symm (0, y)) + b) := div_mul_cancel₀ _ hk
          have hnorm : |u - z| * |k| ≤ v := by
            rw [← abs_mul, sub_mul, hz]
            simpa only [sub_neg_eq_add, add_assoc] using hs
          have hdist := abs_le.mp ((le_div_iff₀ hkpos).mpr hnorm)
          exact ⟨by linarith only [hdist.1], by linarith only [hdist.2]⟩
        refine (measure_mono hsub).trans_eq ?_
        rw [Real.volume_Icc]
        congr 1
        ring
      · rw [indicator_of_notMem hy]
        have hempty : (fun u : ℝ => (u, y)) ⁻¹' T = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro u hu
          apply hy
          have hh : ‖E.symm (u, y)‖ < R := (hmem hu).1
          change dist y 0 < R
          rw [dist_zero_right]
          apply (pi_norm_lt_iff hR).2
          intro j
          have heval : E.symm (u, y) (i.succAbove j) = y j :=
            Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i u y j
          rw [← heval]
          exact (norm_le_pi_norm _ _).trans_lt hh
        simp [hempty]
    refine (lintegral_mono hsection).trans_eq ?_
    rw [lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_pi_ball 0 hR, ← ENNReal.ofReal_mul (by positivity)]
    simp only [Fintype.card_fin]
    congr 1
    dsimp [C]
    ring

private theorem norm_from_support {d : ℕ} (p : ℝ≥0∞)
    (G : (Fin d → ℝ) → ℝ) {S : Set (Fin d → ℝ)} (hS : MeasurableSet S)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ S, ‖G x‖ ≤ M)
    (hzero : ∀ x ∉ S, G x = 0) :
    eLpNorm G p volume ≤ volume S ^ p.toReal⁻¹ * ENNReal.ofReal M := by
  calc
    _ ≤ eLpNorm (S.indicator (fun _ => M)) p volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ S
      · simpa [hx, Real.norm_of_nonneg hM] using hbound x hx
      · simp [indicator_of_notMem hx, hzero x hx]
    _ = eLpNorm (fun _ => M) p (volume.restrict S) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hS
    _ ≤ _ := by
      rw [← Measure.restrict_apply_univ]
      exact eLpNorm_le_of_ae_bound (Eventually.of_forall (fun _ => (Real.norm_of_nonneg hM).le))

private theorem difference_bound {d : ℕ} (F : (Fin d → ℝ) → ℝ) (h : Fin d → ℝ)
    (L : ℝ) (hinc : ∀ x, ‖F (x + h) - F x‖ ≤ L) (m : ℕ) (x : Fin d → ℝ) :
    ‖difference h F (m + 1) x‖ ≤ 2 ^ m * L := by
  induction m generalizing x with
  | zero => simpa [difference] using hinc x
  | succ m ih =>
    change ‖difference h F (m + 1) (x + h) - difference h F (m + 1) x‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    calc
      _ ≤ 2 ^ m * L + 2 ^ m * L := add_le_add (ih _) (ih _)
      _ = _ := by rw [pow_succ]; ring

private theorem third_outside {d : ℕ} (F : (Fin d → ℝ) → ℝ) {R : ℝ}
    (hF : ∀ x, R ≤ ‖x‖ → F x = 0) {h : Fin d → ℝ} (hh : ‖h‖ ≤ 1)
    {x : Fin d → ℝ} (hx : R + 3 ≤ ‖x‖) : difference h F 3 x = 0 := by
  have hz (j : ℕ) (hj : j ≤ 3) : F (x + (j : ℝ) • h) = 0 := by
    apply hF
    have hnorm : ‖x‖ ≤ ‖x + (j : ℝ) • h‖ + ‖(j : ℝ) • h‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + (j : ℝ) • h) ((j : ℝ) • h)
    have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    have hbound : ‖(j : ℝ) • h‖ ≤ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by simpa using hj')
    linarith only [hnorm, hbound, hx]
  rw [diff_last _ _ _ _ (fun j hj => hz j hj.le), hz 3 le_rfl]

private theorem selection_estimate {d : ℕ} (hd : 0 < d) {Ω : Set (Fin d → ℝ)}
    (hΩ : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : (Fin d → ℝ) → ℝ} (hf : AffineSelection f) :
    ∃ (F : (Fin d → ℝ) → ℝ) (C : ℝ), 0 ≤ C ∧ Measurable F ∧ EqOn F f Ω ∧
      eLpNorm F p volume < ⊤ ∧ ∀ h : Fin d → ℝ, ‖h‖ ≤ 1 →
        eLpNorm (difference h F 3) p volume ≤
          ENNReal.ofReal (C * ‖h‖ ^ (1 + p.toReal⁻¹)) := by
  classical
  obtain ⟨F, R, ι, hι, A, B, hR, hF, heq, hzero, hsel⟩ := compact_selection hΩ hf
  letI : Fintype ι := hι
  let K : ℝ := ∑ i, 2 * ‖A i‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let e := p.toReal⁻¹
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hmem : eLpNorm F p volume < ⊤ := by
    let M := K * R + ‖F 0‖
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hnorm := norm_from_support p F (S := Metric.ball 0 R) measurableSet_ball hM
      (fun x hx => by
        have hx' : ‖x‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hx :
          ‖x‖ < R).le
        have hh := selection_increment F hF A B hsel 0 x
        rw [zero_add] at hh
        calc
          ‖F x‖ ≤ ‖F x - F 0‖ + ‖F 0‖ := by simpa using norm_add_le (F x - F 0) (F 0)
          _ ≤ M := add_le_add (hh.trans (mul_le_mul_of_nonneg_left hx' hK)) le_rfl)
      (fun x hx => hzero x (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx))
    refine hnorm.trans_lt (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
    rw [Real.volume_pi_ball 0 hR, ENNReal.ofReal_rpow_of_nonneg (by positivity) he]
    exact ENNReal.ofReal_lt_top
  let I := {ij : ι × ι // (A ij.1, B ij.1) ≠ (A ij.2, B ij.2)}
  let a : I → (Fin d → ℝ) →L[ℝ] ℝ := fun ij => A ij.val.1 - A ij.val.2
  let b : I → ℝ := fun ij => B ij.val.1 - B ij.val.2
  let S (h : Fin d → ℝ) (ij : I) : Set (Fin d → ℝ) :=
    {x | ‖x‖ < R + 3 ∧ |a ij x + b ij| ≤ 3 * ‖a ij‖ * ‖h‖}
  have hS (h : Fin d → ℝ) (j : I) : MeasurableSet (S h j) :=
    (isOpen_lt (f := fun x : Fin d → ℝ => ‖x‖) continuous_norm
      continuous_const).measurableSet.inter
      (isClosed_le (f := fun x : Fin d → ℝ => |a j x + b j|)
        (by fun_prop) continuous_const).measurableSet
  have hvol (ij : I) : ∃ D : ℝ, 0 ≤ D ∧ ∀ h, volume (S h ij) ≤ ENNReal.ofReal (D * ‖h‖) := by
    by_cases hn : a ij = 0
    · refine ⟨0, le_rfl, fun h => ?_⟩
      have hb : b ij ≠ 0 := by
        intro hb
        apply ij.prop
        exact Prod.ext (sub_eq_zero.mp hn) (sub_eq_zero.mp hb)
      have hempty : S h ij = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro x hx
        have hx' := hx.2
        rw [hn] at hx'
        simpa [abs_eq_zero, hb] using hx'
      simp [hempty]
    · obtain ⟨D, hD, hbound⟩ := slab_bound hd (R + 3) (by linarith) (a ij) hn (b ij)
      refine ⟨D * (3 * ‖a ij‖), by positivity, fun h => ?_⟩
      rw [mul_assoc]
      exact hbound _ (by positivity)
  choose D hD hbound using hvol
  let V : ℝ := ∑ j, D j
  have hV : 0 ≤ V := Finset.sum_nonneg (fun j _ => hD j)
  refine ⟨F, V ^ e * (4 * K), by positivity, hF.measurable, heq, hmem, ?_⟩
  intro h hh
  let U := ⋃ j, S h j
  have hU : volume U ≤ ENNReal.ofReal (V * ‖h‖) := by
    refine (measure_iUnion_fintype_le volume (S h)).trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hD j) (norm_nonneg h))]
    exact Finset.sum_le_sum (fun j _ => hbound j h)
  have hdiff : eLpNorm (difference h F 3) p volume ≤
      volume U ^ e * ENNReal.ofReal (4 * K * ‖h‖) := by
    apply norm_from_support p _ (MeasurableSet.iUnion (hS h)) (by positivity)
    · intro x _
      simpa [mul_assoc, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
        difference_bound F h (K * ‖h‖) (fun x => selection_increment F hF A B hsel x h) 2 x
    · intro x hx
      by_cases hR' : R + 3 ≤ ‖x‖
      · exact third_outside F hzero hh hR'
      · apply selection_third_zero F hF A B hsel x h
        intro i j hij
        apply lt_of_not_ge
        intro hslab
        exact hx (mem_iUnion.2 ⟨⟨(i,j), hij⟩, lt_of_not_ge hR', hslab⟩)
  refine hdiff.trans ?_
  calc
    _ ≤ ENNReal.ofReal (V * ‖h‖) ^ e * ENNReal.ofReal (4 * K * ‖h‖) :=
      mul_le_mul_left (ENNReal.rpow_le_rpow hU he) _
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) he,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        Real.mul_rpow hV (norm_nonneg h), Real.rpow_add_of_nonneg (norm_nonneg h) (by norm_num) he,
        Real.rpow_one]
      congr 1
      ring
private theorem selection_sufficient {d : ℕ} (hd : 0 < d) {Ω : Set (Fin d → ℝ)}
    (hΩ : Bornology.IsBounded Ω) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {s : ℝ} (hs : s < 1 + p.toReal⁻¹ ∨ (s = 1 + p.toReal⁻¹ ∧ q = ⊤))
    {f : (Fin d → ℝ) → ℝ} (hf : AffineSelection f) : BesovOn p q s Ω f := by
  obtain ⟨F, C, hC, hF, heq, hLp, hest⟩ := selection_estimate hd hΩ hp hf
  have hpinv : p.toReal⁻¹ ≤ 1 := by
    by_cases h : p = ⊤
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono h hp)
  have hsle : s ≤ 1 + p.toReal⁻¹ := hs.elim le_of_lt (fun h => h.1.le)
  refine ⟨F, 3, hF, heq, by norm_num; linarith only [hsle, hpinv], hLp, ?_⟩
  let a : ℝ := 1 + p.toReal⁻¹ - s
  have ha : 0 ≤ a := sub_nonneg.mpr hsle
  have hwt (k : ℕ) : weightedModulus p s 3 F k ≤ ENNReal.ofReal (C * dyadic k ^ a) := by
    have hb : (⨆ h : Fin d → ℝ, ⨆ (_ : ‖h‖ ≤ dyadic k), eLpNorm (difference h F 3) p volume)
        ≤ ENNReal.ofReal (C * dyadic k ^ (1 + p.toReal⁻¹)) := by
      refine iSup_le (fun h => iSup_le (fun hh => (hest h (hh.trans (dyadic_le_one k))).trans ?_))
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hh (by positivity)) hC)
    unfold weightedModulus
    calc
      _ ≤ ENNReal.ofReal (dyadic k ^ (-s)) *
          ENNReal.ofReal (C * dyadic k ^ (1 + p.toReal⁻¹)) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (dyadic_pos k).le _)]
        congr 1
        rw [mul_comm (dyadic k ^ (-s)), mul_assoc, ← Real.rpow_add (dyadic_pos k)]
        congr 2
  split
  next hqtop =>
    refine lt_of_le_of_lt (b := ENNReal.ofReal C) (iSup_le ?_) ENNReal.ofReal_lt_top
    intro k
    refine (hwt k).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (dyadic_pos k).le (dyadic_le_one k) ha) hC
  next hqtop =>
    have ha' : 0 < a := sub_pos.mpr (hs.resolve_right (fun h => hqtop h.2))
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq
    have hqpos := ENNReal.toReal_pos hq0 hqtop
    let b : ℝ := (2 : ℝ) ^ (-(a * q.toReal))
    have hb₀ : 0 ≤ b := by dsimp [b]; positivity
    have hb₁ : b < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (mul_pos ha' hqpos))
    have he (k : ℕ) : (ENNReal.ofReal (C * dyadic k ^ a)) ^ q.toReal =
        ENNReal.ofReal (C ^ q.toReal * b ^ k) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (dyadic_pos k).le _))
        hqpos.le, Real.mul_rpow hC (Real.rpow_nonneg (dyadic_pos k).le _),
        ← Real.rpow_mul (dyadic_pos k).le, dyadic_power]
    refine lt_of_le_of_lt (b := ∑' k : ℕ, ENNReal.ofReal (C ^ q.toReal * b ^ k))
      (ENNReal.summable.tsum_le_tsum ?_ ENNReal.summable) ?_
    · intro k
      exact (ENNReal.rpow_le_rpow (hwt k) hqpos.le).trans (he k).le
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((summable_geometric_of_lt_one hb₀ hb₁).mul_left (C ^ q.toReal))]
      exact ENNReal.ofReal_lt_top

theorem OMA.solution : type_of% @OMA.S_mo_476983.main := by
  intro d Ω p q s hd ho hb hn _ _ hp hq hs
  exact ⟨kink_necessity hd ho hn hp hq hs, fun hh _ hf => selection_sufficient hd hb hp hq hh hf⟩
