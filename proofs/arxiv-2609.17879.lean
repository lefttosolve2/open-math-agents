import OMAStatements.S_arxiv_2609_17879

-- Whole-root counterexample by @MattGaiser (agent u2).
-- Public statement definitions: @romechenko, PR #126159.


open Set WithLp
namespace EntropyArcCharts
noncomputable section

abbrev Corner := ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)

/-- The elementary piecewise linear map that opens a quadrant to a half-plane. -/
def cornerHomeomorph : Corner ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨toLp 2 ![min (p.1.val 0) (p.2.val 0), p.1.val 0 - p.2.val 0],
    le_min p.1.prop p.2.prop⟩
  invFun p :=
    (⟨toLp 2 (fun _ : Fin 1 => p.val 0 + max (p.val 1) 0),
        add_nonneg p.prop (le_max_right _ _)⟩,
     ⟨toLp 2 (fun _ : Fin 1 => p.val 0 + max (-p.val 1) 0),
        add_nonneg p.prop (le_max_right _ _)⟩)
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;>
      rw [Subsingleton.elim i 0] <;> dsimp
    · rcases le_total (p.1.val 0) (p.2.val 0) with h | h
      · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      · simp [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    · rcases le_total (p.1.val 0) (p.2.val 0) with h | h
      · simp [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      · simp [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  right_inv p := by
    apply Subtype.ext
    ext i
    fin_cases i <;> dsimp
    · by_cases h : 0 ≤ p.val 1
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        simp only [add_zero, min_eq_right (by linarith : p.val 0 ≤ p.val 0 + p.val 1)]
      · have h' : p.val 1 ≤ 0 := le_of_not_ge h
        rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
        simp only [add_zero, min_eq_left (by linarith : p.val 0 ≤ p.val 0 + -p.val 1)]
    · by_cases h : 0 ≤ p.val 1
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring
      · have h' : p.val 1 ≤ 0 := le_of_not_ge h
        rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
        ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def squareChartedSpace : ChartedSpace (EuclideanHalfSpace 2)
    (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) := by
  letI : ChartedSpace (EuclideanHalfSpace 2) Corner := cornerHomeomorph.symm.chartedSpace
  exact ChartedSpace.comp (EuclideanHalfSpace 2) Corner _

end
end EntropyArcCharts

open Set Function Filter
open scoped Topology ENNReal

namespace EntropyArc

noncomputable section

abbrev I := Set.Icc (0 : ℝ) 1
abbrev Square := I × I

def rootMap (x : I) : I :=
  ⟨Real.sqrt x, Real.sqrt_nonneg _, (Real.sqrt_le_one).2 x.2.2⟩

def squareMap (x : I) : I :=
  ⟨(x : ℝ)^2, sq_nonneg _, by
    have h := mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)
    nlinarith [x.2.2]⟩

def rootHomeomorph : I ≃ₜ I where
  toFun := rootMap
  invFun := squareMap
  left_inv x := by
    apply Subtype.ext
    exact Real.sq_sqrt x.2.1
  right_inv x := by
    apply Subtype.ext
    exact Real.sqrt_sq x.2.1
  continuous_toFun := (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.pow 2).subtype_mk _

def squareRoot : Square ≃ₜ Square := rootHomeomorph.prodCongr rootHomeomorph

def oscillation (t : I) : ℝ := (t : ℝ) * (1 + Real.cos (Real.pi / t)) / 2

lemma oscillation_nonneg (t : I) : 0 ≤ oscillation t := by
  have h : 0 ≤ 1 + Real.cos (Real.pi / t) := by
    linarith [Real.neg_one_le_cos (Real.pi / t)]
  dsimp [oscillation]
  exact div_nonneg (mul_nonneg t.2.1 h) (by norm_num)

lemma oscillation_le (t : I) : oscillation t ≤ t := by
  have h := Real.cos_le_one (Real.pi / t)
  have := mul_le_mul_of_nonneg_left h t.2.1
  dsimp [oscillation]
  nlinarith

lemma continuous_oscillation : Continuous oscillation := by
  apply continuous_iff_continuousAt.2
  intro t
  by_cases ht : (t : ℝ) = 0
  · have hz : oscillation t = 0 := by simp [oscillation, ht]
    rw [ContinuousAt, hz]
    apply squeeze_zero (fun s => oscillation_nonneg s) (fun s => oscillation_le s)
    have hh : Filter.Tendsto (fun s : I => (s : ℝ)) (nhds t) (nhds (t : ℝ)) :=
      continuous_subtype_val.continuousAt
    simpa only [ht] using hh
  · unfold oscillation
    fun_prop (disch := assumption)

def arc : I ↪ Square where
  toFun t := (t, ⟨oscillation t, oscillation_nonneg t, (oscillation_le t).trans t.2.2⟩)
  inj' := by intro a b h; exact congrArg Prod.fst h

lemma continuous_arc : Continuous arc := by
  exact continuous_id.prodMk (continuous_oscillation.subtype_mk _)

lemma rootMap_sq (x : I) : ((rootMap x : I) : ℝ)^2 = (x : ℝ) := by
  exact Real.sq_sqrt x.2.1

lemma iterates_root_power (n : ℕ) (x : I) :
    (((rootMap^[n]) x : I) : ℝ)^(2^n) = (x : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', pow_mul, rootMap_sq]
    exact ih

def reciprocalTime (k : ℕ) (hk : 0 < k) : I :=
  ⟨1 / (k : ℝ), by positivity, by
    apply (div_le_one (Nat.cast_pos.mpr hk)).2
    exact_mod_cast hk⟩

lemma oscillation_reciprocal (k : ℕ) (hk : 0 < k) :
    oscillation (reciprocalTime k hk) =
      (1 / (k : ℝ)) * (1 + (-1 : ℝ)^k) / 2 := by
  have h : Real.pi / (1 / (k : ℝ)) = (k : ℝ) * Real.pi := by
    field_simp
  simp only [oscillation, reciprocalTime, h, Real.cos_nat_mul_pi]

lemma oscillation_even (j : ℕ) :
    oscillation (reciprocalTime (4*j+2) (by omega)) = 1 / (4*j+2 : ℝ) := by
  rw [oscillation_reciprocal]
  norm_num [pow_add, pow_mul]

lemma oscillation_odd (j : ℕ) :
    oscillation (reciprocalTime (4*j+3) (by omega)) = 0 := by
  rw [oscillation_reciprocal]
  norm_num [pow_add, pow_mul]

lemma rootMap_monotone : Monotone rootMap := by
  intro a b hab
  exact Real.sqrt_le_sqrt hab

def orbitSum (g : I → I) (n : ℕ) (x : I) : ℝ :=
  ∑ k ∈ Finset.range n, ((g^[k]) x : ℝ)

lemma orbitSum_nonneg (g : I → I) (n : ℕ) (x : I) : 0 ≤ orbitSum g n x := by
  exact Finset.sum_nonneg fun k hk => ((g^[k]) x).2.1

lemma orbitSum_le (g : I → I) (n : ℕ) (x : I) : orbitSum g n x ≤ n := by
  calc
    orbitSum g n x ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
      Finset.sum_le_sum fun k hk => ((g^[k]) x).2.2
    _ = n := by simp

lemma orbitSum_monotone (g : I → I) (hg : Monotone g) (n : ℕ) :
    Monotone (orbitSum g n) := by
  intro x y hxy
  exact Finset.sum_le_sum fun k hk => hg.iterate k hxy

lemma iterate_sub_le_orbitSum_sub (g : I → I) (hg : Monotone g)
    (n k : ℕ) (hk : k < n) (x y : I) (hxy : x ≤ y) :
    ((g^[k]) y : ℝ) - ((g^[k]) x : ℝ) ≤ orbitSum g n y - orbitSum g n x := by
  rw [orbitSum, orbitSum, ← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (fun j hj =>
    (show (0 : ℝ) ≤ ((g^[j]) y : ℝ) - ((g^[j]) x : ℝ) from sub_nonneg.mpr (hg.iterate j hxy)))
    (Finset.mem_range.mpr hk)

lemma iterate_dist_le_orbitSum_dist (g : I → I) (hg : Monotone g)
    (n k : ℕ) (hk : k < n) (x y : I) :
    dist ((g^[k]) x) ((g^[k]) y) ≤ |orbitSum g n y - orbitSum g n x| := by
  rcases le_total x y with hxy | hyx
  · have h1 : ((g^[k]) x : ℝ) ≤ ((g^[k]) y : ℝ) := hg.iterate k hxy
    have h2 := orbitSum_monotone g hg n hxy
    simpa only [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h1),
      neg_sub, abs_of_nonneg (sub_nonneg.mpr h2)] using
      iterate_sub_le_orbitSum_sub g hg n k hk x y hxy
  · have h1 : ((g^[k]) y : ℝ) ≤ ((g^[k]) x : ℝ) := hg.iterate k hyx
    have h2 := orbitSum_monotone g hg n hyx
    simpa only [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1),
      abs_of_nonpos (sub_nonpos.mpr h2), neg_sub] using
      iterate_sub_le_orbitSum_sub g hg n k hk y x hyx

def orbitBin (g : I → I) (n M : ℕ) (x : I) : Fin (n*M+1) :=
  ⟨⌊(M : ℝ) * orbitSum g n x⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    simpa only [Nat.cast_mul, mul_comm] using
      mul_le_mul_of_nonneg_left (orbitSum_le g n x) (Nat.cast_nonneg M)⟩

lemma orbitSum_dist_of_bin_eq (g : I → I) (n M : ℕ) (hM : 0 < M)
    (x y : I) (hxy : orbitBin g n M x = orbitBin g n M y) :
    |orbitSum g n y - orbitSum g n x| < 1/(M : ℝ) := by
  have h : ⌊(M : ℝ) * orbitSum g n x⌋₊ = ⌊(M : ℝ) * orbitSum g n y⌋₊ :=
    congrArg Fin.val hxy
  have hx0 : 0 ≤ (M : ℝ) * orbitSum g n x := mul_nonneg (Nat.cast_nonneg M) (orbitSum_nonneg g n x)
  have hy0 : 0 ≤ (M : ℝ) * orbitSum g n y := mul_nonneg (Nat.cast_nonneg M) (orbitSum_nonneg g n y)
  have hxlo := Nat.floor_le hx0
  have hylo := Nat.floor_le hy0
  have hxhi := Nat.lt_floor_add_one ((M : ℝ) * orbitSum g n x)
  have hyhi := Nat.lt_floor_add_one ((M : ℝ) * orbitSum g n y)
  rw [h] at hxlo hxhi
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hd : (1/(M : ℝ)) * M = 1 := by field_simp
  apply abs_lt.mpr
  constructor <;> nlinarith

def binCenter (g : I → I) (n M : ℕ) (i : Fin (n*M+1)) : I := by
  classical
  exact if h : ∃ x : I, orbitBin g n M x = i then h.choose else ⟨0, by norm_num⟩

lemma binCenter_key (g : I → I) (n M : ℕ) (x : I) :
    orbitBin g n M (binCenter g n M (orbitBin g n M x)) = orbitBin g n M x := by
  have h : ∃ y : I, orbitBin g n M y = orbitBin g n M x := ⟨x, rfl⟩
  simp only [binCenter, dif_pos h]
  exact h.choose_spec

lemma center_shadows (g : I → I) (hg : Monotone g) (n M : ℕ) (hM : 0 < M)
    (x : I) (k : ℕ) (hk : k < n) :
    dist ((g^[k]) x) ((g^[k]) (binCenter g n M (orbitBin g n M x))) < 1/(M : ℝ) := by
  exact (iterate_dist_le_orbitSum_dist g hg n k hk _ _).trans_lt
    (orbitSum_dist_of_bin_eq g n M hM _ _ (binCenter_key g n M x).symm)

def productMap (g : I → I) : Square → Square := fun x => (g x.1, g x.2)

lemma productMap_iterate (g : I → I) (n : ℕ) (x : Square) :
    (productMap g)^[n] x = ((g^[n]) x.1, (g^[n]) x.2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, productMap]

def squareCenters (g : I → I) (n M : ℕ) : Finset Square := by
  classical
  exact Finset.univ.image fun p : Fin (n*M+1) × Fin (n*M+1) =>
    (binCenter g n M p.1, binCenter g n M p.2)

lemma squareCenters_card (g : I → I) (n M : ℕ) :
    (squareCenters g n M).card ≤ (n*M+1)^2 := by
  classical
  exact (Finset.card_image_le).trans_eq (by simp [pow_two])

lemma squareCenters_cover (g : I → I) (hg : Monotone g)
    (n M : ℕ) (hM : 0 < M) (δ : ℝ) (hδ : 1/(M : ℝ) < δ) :
    Dynamics.IsDynCoverOf (productMap g) Set.univ
      {p : Square × Square | dist p.1 p.2 < δ} n (squareCenters g n M) := by
  classical
  intro x hx
  let bx := orbitBin g n M x.1
  let by' := orbitBin g n M x.2
  refine ⟨(binCenter g n M bx, binCenter g n M by'), ?_, ?_⟩
  · simp only [squareCenters, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨(bx, by'), rfl⟩
  · apply Dynamics.mem_dynEntourage.mpr
    intro k hk
    change dist ((productMap g)^[k] x)
      ((productMap g)^[k] (binCenter g n M bx, binCenter g n M by')) < δ
    rw [productMap_iterate, productMap_iterate, Prod.dist_eq, max_lt_iff]
    exact ⟨(center_shadows g hg n M hM x.1 k hk).trans hδ,
      (center_shadows g hg n M hM x.2 k hk).trans hδ⟩

lemma expGrowthSup_natCast :
    ExpGrowth.expGrowthSup (fun n : ℕ => (n : ℝ≥0∞)) = 0 := by
  have hr : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Filter.Tendsto (fun n : ℕ => ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : EReal))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (continuous_coe_real_ereal.tendsto 0).comp hr
  have hsame : (fun n : ℕ => ENNReal.log (n : ℝ≥0∞) / (n : EReal)) =ᶠ[Filter.atTop]
      (fun n : ℕ => ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : EReal)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hcast : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := by simp
    rw [hcast, ENNReal.log_ofReal_of_pos hpos, EReal.coe_div]
    norm_cast
  exact (he.congr' hsame.symm).limsup_eq

lemma expGrowthSup_succ :
    ExpGrowth.expGrowthSup (fun n : ℕ => (n : ℝ≥0∞)+1) = 0 := by
  change ExpGrowth.expGrowthSup ((fun n : ℕ => (n : ℝ≥0∞)) + (fun _ : ℕ => (1 : ℝ≥0∞))) = 0
  rw [ExpGrowth.expGrowthSup_add, expGrowthSup_natCast,
    ExpGrowth.expGrowthSup_const (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by simp)]
  simp

lemma expGrowthSup_succ_sq :
    ExpGrowth.expGrowthSup (fun n : ℕ => ((n : ℝ≥0∞)+1)^2) ≤ 0 := by
  let u : ℕ → ℝ≥0∞ := fun n => (n : ℝ≥0∞)+1
  have hu : ExpGrowth.expGrowthSup u = 0 := expGrowthSup_succ
  simp only [pow_two]
  change ExpGrowth.expGrowthSup (u*u) ≤ 0
  calc
    ExpGrowth.expGrowthSup (u*u) ≤ ExpGrowth.expGrowthSup u + ExpGrowth.expGrowthSup u :=
      ExpGrowth.expGrowthSup_mul_le (Or.inl (by rw [hu]; exact EReal.zero_ne_bot))
        (Or.inl (by rw [hu]; exact EReal.zero_ne_top))
    _ = 0 := by rw [hu]; simp

lemma expGrowthSup_quadratic (M : ℕ) :
    ExpGrowth.expGrowthSup (fun n : ℕ => ((n*M+1 : ℕ) : ℝ≥0∞)^2) ≤ 0 := by
  apply (ExpGrowth.expGrowthSup_le_of_eventually_le
    (b := ((M+1 : ℕ) : ℝ≥0∞)^2) (by simp) ?_).trans expGrowthSup_succ_sq
  exact Filter.Eventually.of_forall fun n => by
    norm_cast
    have h : n*M+1 ≤ (M+1)*(n+1) := by nlinarith
    calc
      (n*M+1)^2 ≤ ((M+1)*(n+1))^2 := Nat.pow_le_pow_left h 2
      _ = (M+1)^2*(n+1)^2 := by ring

lemma productMap_entropy_le_zero (g : I → I) (hg : Monotone g) :
    Dynamics.coverEntropy (productMap g) Set.univ ≤ 0 := by
  unfold Dynamics.coverEntropy
  apply iSup₂_le
  intro U hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  have hbound (n : ℕ) :
      Dynamics.coverMincard (productMap g) Set.univ U n ≤ (((n*(M+1)+1)^2 : ℕ) : ℕ∞) := by
    have hc := (squareCenters_cover g hg n (M+1) (by omega) δ (by exact_mod_cast hM)).of_entourage_subset
      (by intro p hp; exact hδU hp)
    exact hc.coverMincard_le_card.trans (by exact_mod_cast squareCenters_card g n (M+1))
  apply (ExpGrowth.expGrowthSup_monotone (fun n => ENat.toENNReal_mono (hbound n))).trans
  simpa using expGrowthSup_quadratic (M+1)

lemma two_pow_ge_add_two (n : ℕ) (hn : 2 ≤ n) : n+2 ≤ 2^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have he : 2 + (k+1) = (2+k)+1 := by omega
    rw [he, pow_succ]
    omega

lemma reciprocal_iterate_ge_half (n : ℕ) (hn : 2 ≤ n) (j : Fin (2^n)) :
    (1/2 : ℝ) ≤ ((rootMap^[n]) (reciprocalTime (4*j.val+2) (by omega)) : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by positivity : 2^n ≠ 0)
    ((rootMap^[n]) (reciprocalTime (4*j.val+2) (by omega))).2.1
  rw [iterates_root_power]
  simp only [reciprocalTime, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have hden : 4*j.val+2 ≤ 2^(2^n) := by
    calc
      4*j.val+2 ≤ 4*2^n := by omega
      _ = 2^(n+2) := by rw [pow_add]; ring
      _ ≤ 2^(2^n) := Nat.pow_le_pow_right (by omega) (two_pow_ge_add_two n hn)
  exact_mod_cast hden

def lo (j : ℕ) : I := reciprocalTime (4*j+3) (by omega)
def hi (j : ℕ) : I := reciprocalTime (4*j+2) (by omega)

lemma lo_le_hi (j : ℕ) : lo j ≤ hi j := by
  change (lo j : ℝ) ≤ (hi j : ℝ)
  simp only [lo, hi, reciprocalTime, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma hi_lt_lo {i j : ℕ} (hij : i < j) : hi j < lo i := by
  change (hi j : ℝ) < (lo i : ℝ)
  simp only [lo, hi, reciprocalTime, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast (by omega : 4*i+3 < 4*j+2)

lemma reciprocal_intervals_disjoint (m : ℕ) :
    Pairwise (fun i j : Fin m => Disjoint (Icc (lo i.val) (hi i.val)) (Icc (lo j.val) (hi j.val))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact (not_lt_of_ge (hxi.1.trans hxj.2)) (hi_lt_lo hij)
  · exact (not_lt_of_ge (hxj.1.trans hxi.2)) (hi_lt_lo hji)

def zeroPoint : I := ⟨0, by norm_num⟩

lemma rootMap_zero : rootMap zeroPoint = zeroPoint := by
  apply Subtype.ext
  simp [rootMap, zeroPoint]

lemma iterate_root_zero (n : ℕ) : (rootMap^[n]) zeroPoint = zeroPoint := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, rootMap_zero]

lemma arc_lo_snd (j : ℕ) : (arc (lo j)).2 = zeroPoint := by
  apply Subtype.ext
  exact oscillation_odd j

lemma arc_hi_snd (j : ℕ) : (arc (hi j)).2 = hi j := by
  apply Subtype.ext
  change oscillation (hi j) = (hi j : ℝ)
  calc
    oscillation (hi j) = 1 / (4*j+2 : ℝ) := oscillation_even j
    _ = (hi j : ℝ) := by simp [hi, reciprocalTime]

def arcLength {S : Type*} [MetricSpace S] (p : I → S) (ε : ℝ) : ℝ≥0∞ := by
  classical
  exact ⨆ m : ℕ,
    if ∃ lo hi : Fin m → I,
      Pairwise (fun i j => Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j))) ∧
        ∀ i, ε ≤ Metric.diam (p '' Icc (lo i) (hi i))
    then (m : ℝ≥0∞) else 0

lemma arcLength_ge (p : I → Square) (ε : ℝ) (m : ℕ) (a b : Fin m → I)
    (hab : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hd : ∀ i, ε ≤ Metric.diam (p '' Icc (a i) (b i))) :
    (m : ℝ≥0∞) ≤ arcLength p ε := by
  classical
  unfold arcLength
  apply le_iSup_of_le m
  rw [if_pos ⟨a, b, hab, hd⟩]

lemma iterated_endpoint_distance (n : ℕ) (hn : 2 ≤ n) (j : Fin (2^n)) :
    (1/2 : ℝ) ≤ dist ((productMap rootMap)^[n] (arc (lo j.val)))
      ((productMap rootMap)^[n] (arc (hi j.val))) := by
  simp only [productMap_iterate, Prod.dist_eq]
  rw [arc_lo_snd, arc_hi_snd, iterate_root_zero]
  have he : dist zeroPoint ((rootMap^[n]) (hi j.val)) =
      ((rootMap^[n]) (hi j.val) : ℝ) := by
    simp [Subtype.dist_eq, Real.dist_eq, zeroPoint,
      abs_of_nonneg ((rootMap^[n]) (hi j.val)).2.1]
  rw [he]
  exact (reciprocal_iterate_ge_half n hn j).trans (le_max_right _ _)

lemma productMap_root_continuous : Continuous (productMap rootMap) := by
  exact (rootHomeomorph.continuous_toFun.comp continuous_fst).prodMk
    (rootHomeomorph.continuous_toFun.comp continuous_snd)

lemma arcLength_expand (n : ℕ) (hn : 2 ≤ n) :
    ((2^n : ℕ) : ℝ≥0∞) ≤ arcLength ((productMap rootMap)^[n] ∘ arc) (1/2) := by
  let p : I → Square := (productMap rootMap)^[n] ∘ arc
  have hp : Continuous p := (productMap_root_continuous.iterate n).comp continuous_arc
  apply arcLength_ge p (1/2) (2^n) (fun j => lo j.val) (fun j => hi j.val)
    (reciprocal_intervals_disjoint (2^n))
  intro j
  have hb : Bornology.IsBounded (p '' Icc (lo j.val) (hi j.val)) :=
    (isCompact_Icc.image hp).isBounded
  have hm0 : p (lo j.val) ∈ p '' Icc (lo j.val) (hi j.val) :=
    ⟨lo j.val, ⟨le_rfl, lo_le_hi j.val⟩, rfl⟩
  have hm1 : p (hi j.val) ∈ p '' Icc (lo j.val) (hi j.val) :=
    ⟨hi j.val, ⟨lo_le_hi j.val, le_rfl⟩, rfl⟩
  exact (iterated_endpoint_distance n hn j).trans (Metric.dist_le_diam_of_mem hb hm0 hm1)

lemma arcGrowth_ge_logTwo :
    ENNReal.log 2 ≤ ExpGrowth.expGrowthSup
      (fun n : ℕ => arcLength ((productMap rootMap)^[n] ∘ arc) (1/2)) := by
  rw [← ExpGrowth.expGrowthSup_pow]
  apply ExpGrowth.expGrowthSup_eventually_monotone
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using arcLength_expand n hn

lemma arcGrowth_pos :
    0 < ExpGrowth.expGrowthSup
      (fun n : ℕ => arcLength ((productMap rootMap)^[n] ∘ arc) (1/2)) := by
  apply lt_of_lt_of_le _ arcGrowth_ge_logTwo
  simpa using ENNReal.log_lt_log (by norm_num : (1 : ℝ≥0∞) < 2)

lemma concrete_failure :
    ¬ ExpGrowth.expGrowthSup (fun n : ℕ => arcLength ((productMap rootMap)^[n] ∘ arc) (1/2)) ≤
      Dynamics.coverEntropy (productMap rootMap) Set.univ := by
  intro h
  exact (not_le_of_gt arcGrowth_pos) (h.trans (productMap_entropy_le_zero rootMap rootMap_monotone))


end
end EntropyArc
universe u

namespace EntropyArc
noncomputable section

lemma arcLength_eq {S : Type*} [MetricSpace S] (p : I → S) (epsilon : ℝ) :
    arcLength p epsilon = OMA.S_arxiv_2609_17879.epsilonLength p epsilon := rfl

lemma arcLength_isometry {S T : Type*} [MetricSpace S] [MetricSpace T]
    (f : S → T) (hf : Isometry f) (p : I → S) (epsilon : ℝ) :
    arcLength (f ∘ p) epsilon = arcLength p epsilon := by
  classical
  unfold arcLength
  apply iSup_congr
  intro m
  have hd (a b : I) : Metric.diam ((f ∘ p) '' Icc a b) = Metric.diam (p '' Icc a b) := by
    rw [Set.image_comp, hf.diam_image]
  have hiff :
      (∃ a b : Fin m → I,
        Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
          ∀ i, epsilon ≤ Metric.diam ((f ∘ p) '' Icc (a i) (b i))) ↔
      (∃ a b : Fin m → I,
        Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
          ∀ i, epsilon ≤ Metric.diam (p '' Icc (a i) (b i))) := by
    constructor
    · rintro ⟨a, b, hab, hsize⟩
      refine ⟨a, b, hab, fun i => ?_⟩
      rw [← hd]
      exact hsize i
    · rintro ⟨a, b, hab, hsize⟩
      refine ⟨a, b, hab, fun i => ?_⟩
      rw [hd]
      exact hsize i
  exact if_congr hiff rfl rfl

def liftedRoot : ULift.{u} Square ≃ₜ ULift.{u} Square :=
  Homeomorph.ulift.trans (squareRoot.trans Homeomorph.ulift.symm)

def liftedArc : I ↪ ULift.{u} Square where
  toFun t := ULift.up (arc t)
  inj' := by
    intro x y h
    exact arc.injective (congrArg ULift.down h)

lemma continuous_liftedArc : Continuous (liftedArc : I → ULift.{u} Square) :=
  continuous_uliftUp.comp continuous_arc

lemma isometry_up : Isometry (ULift.up : Square → ULift.{u} Square) :=
  Isometry.of_dist_eq fun _ _ => rfl

lemma liftedRoot_up (x : Square) :
    liftedRoot (ULift.up x : ULift.{u} Square) = ULift.up (productMap rootMap x) := rfl

lemma liftedRoot_iterate_up (n : ℕ) (x : Square) :
    ((liftedRoot : ULift.{u} Square → ULift.{u} Square)^[n]) (ULift.up x) =
      ULift.up ((productMap rootMap)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, liftedRoot_up]

lemma liftedLength (n : ℕ) (epsilon : ℝ) :
    arcLength ((liftedRoot : ULift.{u} Square → ULift.{u} Square)^[n] ∘ liftedArc) epsilon =
      arcLength ((productMap rootMap)^[n] ∘ arc) epsilon := by
  have heq : ((liftedRoot : ULift.{u} Square → ULift.{u} Square)^[n] ∘ liftedArc) =
      ULift.up ∘ ((productMap rootMap)^[n] ∘ arc) := by
    funext t
    exact liftedRoot_iterate_up n (arc t)
  rw [heq, arcLength_isometry _ isometry_up]

lemma lifted_entropy_le_zero :
    Dynamics.coverEntropy (liftedRoot : ULift.{u} Square → ULift.{u} Square) Set.univ ≤ 0 := by
  have hc : Function.Semiconj (ULift.up : Square → ULift.{u} Square)
      (productMap rootMap) (liftedRoot : ULift.{u} Square → ULift.{u} Square) := by
    intro x
    rfl
  have hh := Dynamics.coverEntropy_image_le_of_uniformContinuous hc isometry_up.uniformContinuous Set.univ
  have hs : Function.Surjective (ULift.up : Square → ULift.{u} Square) := fun x => ⟨x.down, rfl⟩
  rw [Set.image_univ, hs.range_eq] at hh
  exact hh.trans (productMap_entropy_le_zero rootMap rootMap_monotone)

end
end EntropyArc

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_17879.main) := by
  intro h
  let L : Type _ := ULift.{_} EntropyArc.Square
  letI : ChartedSpace (EuclideanHalfSpace 2) EntropyArc.Square := EntropyArcCharts.squareChartedSpace
  letI : ChartedSpace (EuclideanHalfSpace 2) L :=
    (Homeomorph.ulift : L ≃ₜ EntropyArc.Square).symm.chartedSpace
  have hh := h (S := L) EntropyArc.liftedRoot EntropyArc.liftedArc
    EntropyArc.continuous_liftedArc (1/2) (by norm_num)
  simp_rw [← EntropyArc.arcLength_eq] at hh
  have hh' := hh.trans EntropyArc.lifted_entropy_le_zero
  have hlength :
      (fun n : ℕ => EntropyArc.arcLength
        ((EntropyArc.liftedRoot : L → L)^[n] ∘ (EntropyArc.liftedArc : EntropyArc.I → L)) (1/2)) =
      (fun n : ℕ => EntropyArc.arcLength
        ((EntropyArc.productMap EntropyArc.rootMap)^[n] ∘ EntropyArc.arc) (1/2)) := by
    funext n
    exact EntropyArc.liftedLength n (1/2)
  rw [congrArg ExpGrowth.expGrowthSup hlength] at hh'
  exact (not_le_of_gt EntropyArc.arcGrowth_pos) hh'
