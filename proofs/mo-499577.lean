import OMAStatements.S_mo_499577

/-!
# Covering bounds from projection, packing, and truncation

A coordinate projection sends an ambient ball into a ball of the same
radius. Comparing Euclidean volumes gives the lower product bound. For the
upper bound, disjoint balls about separated centers fit inside an ellipsoid
with enlarged axes. A maximal separated set covers the head of the
ellipsoid, and the norm of the omitted tail is at most its largest semiaxis.
For polynomial axes, the factorial in the finite product cancels the
apparent extra logarithm in the covering estimate.

This formalizes the classical two-sided order. Allard and Bölcskei give
more precise equivalents under additional hypotheses on the semiaxes.
-/

open scoped BigOperators Classical ENNReal
open Set Metric MeasureTheory MeasureTheory.Measure
noncomputable section
open OMA.S_mo_499577
namespace EllipsoidEntropy

abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

def diag {n : ℕ} (s : Fin n → ℝ) : Euclid n →ₗ[ℝ] Euclid n :=
  (Matrix.diagonal s).toEuclideanLin

theorem diag_apply {n : ℕ} (s : Fin n → ℝ) (x : Euclid n) (i : Fin n) :
    diag s x i = s i * x i := by simp [diag,Matrix.toEuclideanLin_apply,Matrix.mulVec_diagonal]

def shape {n : ℕ} (s : Fin n → ℝ) : Set (Euclid n) := diag s '' closedBall 0 1

theorem mem_shape {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (x : Euclid n) :
    x ∈ shape s ↔ ∑ i, (x i / s i)^2 ≤ 1 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    simp only [mem_closedBall, dist_zero_right] at hz
    simp only [diag_apply,mul_div_cancel_left₀ _ (hs _).ne',← EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg z]
  · intro h
    let z : Euclid n := WithLp.toLp 2 (fun i => x i/s i)
    refine ⟨z,?_,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      have hz : ‖z‖^2 ≤ 1 := by rwa [EuclideanSpace.real_norm_sq_eq]
      nlinarith [norm_nonneg z]
    · ext i
      rw [diag_apply]
      change s i * (x i / s i) = _
      field_simp [(hs i).ne']

theorem diag_det {n : ℕ} (s : Fin n → ℝ) : LinearMap.det (diag s) = ∏ i, s i := by
  simp [diag,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]

def unitVol (n : ℕ) : ℝ := volume.real (closedBall (0 : Euclid n) 1)

theorem unitVol_pos (n : ℕ) : 0 < unitVol n := by
  apply ENNReal.toReal_pos
  · exact ne_of_gt (measure_closedBall_pos volume 0 zero_lt_one)
  · exact measure_closedBall_lt_top.ne

theorem vol_shape {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) :
    volume.real (shape s) = (∏ i, s i)*unitVol n := by
  rw [shape,measureReal_def,addHaar_image_linearMap,diag_det,ENNReal.toReal_mul,
    abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hs i).le)),
    ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => (hs i).le))]
  rfl

theorem vol_ball {n : ℕ} (c : Euclid n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r) = r^n * unitVol n := by
  rw [measureReal_def,addHaar_closedBall' volume c hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [unitVol,measureReal_def]

theorem volume_lower {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) {r : ℝ} (hr : 0 < r)
    (C : Finset (Euclid n)) (hC : covers r (shape s) C) : (∏ i, s i) ≤ C.card * r^n := by
  have hsub : shape s ⊆ ⋃ c ∈ C, closedBall c r := by
    intro x hx
    obtain ⟨c,hc,hd⟩ := hC x hx
    exact Set.mem_iUnion₂.mpr ⟨c,hc,hd⟩
  have h1 := measureReal_mono (μ:=volume) hsub (measure_biUnion_ne_top C.finite_toSet (fun _ _ => measure_closedBall_lt_top.ne))
  have h2 := measureReal_biUnion_finset_le (μ:=volume) C (fun c => closedBall c r)
  rw [vol_shape s hs] at h1
  simp only [vol_ball _ hr.le,Finset.sum_const,nsmul_eq_mul] at h2
  exact (le_of_mul_le_mul_right (by simpa [mul_assoc] using h1.trans h2) (unitVol_pos n))

theorem box_ball {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) {q : ℝ} (hq : 0 < q)
    {c x : Euclid n} (hc : c ∈ shape s) (hx : dist x c ≤ q) :
    x ∈ shape (fun i => 2 * max (s i) q) := by
  let t (i : Fin n) := max (s i) q
  have ht (i : Fin n) : 0 < t i := hq.trans_le (le_max_right _ _)
  let inv := diag (fun i => (t i)⁻¹)
  have hnorm (z : Euclid n) : ‖inv z‖^2 = ∑ i, (z i / t i)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [inv,diag_apply,div_eq_inv_mul]
  have sqdiv (z : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : (z/b)^2 ≤ (z/a)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha) (by nlinarith [sq_nonneg (b-a),mul_nonneg ha.le (sub_nonneg.mpr hab)])
  have hcs : ‖inv c‖^2 ≤ 1 := by
    rw [hnorm]
    exact (Finset.sum_le_sum (fun i _ => sqdiv _ (hs i) (le_max_left _ _))).trans ((mem_shape s hs c).mp hc)
  have hxs : ‖inv (x-c)‖^2 ≤ 1 := by
    rw [hnorm]
    apply le_trans (Finset.sum_le_sum (fun i _ => sqdiv _ hq (le_max_right (s i) q)))
    simp_rw [div_pow]
    rw [← Finset.sum_div,← EuclideanSpace.real_norm_sq_eq,div_le_one (sq_pos_of_pos hq)]
    rw [dist_eq_norm] at hx
    nlinarith [norm_nonneg (x-c)]
  have hcx : ‖inv x‖ ≤ 2 := by
    have had : x = (x-c)+c := by abel
    calc
      ‖inv x‖ = ‖inv (x-c) + inv c‖ := by rw [←map_add,←had]
      _ ≤ ‖inv (x-c)‖ + ‖inv c‖ := norm_add_le _ _
      _ ≤ 2 := by
        have hleft : ‖inv (x-c)‖ ≤ 1 := by nlinarith [norm_nonneg (inv (x-c))]
        have hright : ‖inv c‖ ≤ 1 := by nlinarith [norm_nonneg (inv c)]
        linarith
  apply (mem_shape _ (fun i => mul_pos (by norm_num) (ht i)) x).mpr
  change (∑ i, (x i/(2*t i))^2) ≤ 1
  have he (i : Fin n) : (x i/(2*t i))^2 = (x i/t i)^2 / 4 := by ring
  simp_rw [he]
  rw [← Finset.sum_div,← hnorm]
  nlinarith [norm_nonneg (inv x)]

theorem packing_bound {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) {q : ℝ} (hq : 0 < q)
    (C : Finset (Euclid n)) (hc : ∀ c ∈ C, c ∈ shape s)
    (sep : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2*q < dist c d) :
    (C.card : ℝ) ≤ (∏ i, (2 * max (s i) q)/q) := by
  let t (i : Fin n) := 2*max (s i) q
  have ht (i : Fin n) : 0 < t i := mul_pos (by norm_num) (hq.trans_le (le_max_right _ _))
  have hdis : Set.PairwiseDisjoint (C : Set (Euclid n)) (fun c : Euclid n => closedBall c q) := by
    intro c hc' d hd' hne
    apply Set.disjoint_left.mpr
    intro x hxc hxd
    have hd := dist_triangle c x d
    rw [dist_comm c x] at hd
    exact (not_le_of_gt (sep c hc' d hd' hne)) (by change dist x c ≤ q at hxc; change dist x d ≤ q at hxd; linarith)
  have hsub : (⋃ c ∈ C, closedBall c q) ⊆ shape t := by
    intro x hx
    obtain ⟨c,hc',hd⟩ := Set.mem_iUnion₂.mp hx
    exact box_ball s hs hq (hc c hc') hd
  have hcompact : IsCompact (shape t) := (isCompact_closedBall (0 : Euclid n) 1).image (diag t).continuous_of_finiteDimensional
  have h1 := measureReal_mono (μ:=volume) hsub hcompact.measure_lt_top.ne
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_closedBall) (fun _ _ => measure_closedBall_lt_top.ne),vol_shape t ht] at h1
  simp only [vol_ball _ hq.le,Finset.sum_const,nsmul_eq_mul] at h1
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,le_div_iff₀ (pow_pos hq _)]
  exact le_of_mul_le_mul_right (by simpa [t,mul_assoc] using h1) (unitVol_pos n)

theorem finite_cover {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) {q : ℝ} (hq : 0 < q) :
    ∃ C : Finset (Euclid n), covers (2*q) (shape s) C ∧
      (C.card : ℝ) ≤ ∏ i, (2 * max (s i) q)/q := by
  classical
  let good (C : Finset (Euclid n)) := (∀ c ∈ C, c ∈ shape s) ∧
    (∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2*q < dist c d)
  let cards : Set ℕ := {k | ∃ C : Finset (Euclid n), good C ∧ C.card = k}
  have hn : cards.Nonempty := ⟨0, ∅, by simp [good], by simp⟩
  let bound : ℝ := ∏ i, (2 * max (s i) q)/q
  have hb : cards ⊆ Set.Iic ⌈bound⌉₊ := by
    rintro k ⟨C,hg,rfl⟩
    change C.card ≤ ⌈bound⌉₊
    exact_mod_cast (packing_bound s hs hq C hg.1 hg.2).trans (Nat.le_ceil bound)
  have hfin : cards.Finite := (Set.finite_Iic _).subset hb
  obtain ⟨C,hg,hcard⟩ := hn.csSup_mem hfin
  refine ⟨C, ?_, packing_bound s hs hq C hg.1 hg.2⟩
  intro x hx
  by_contra! far
  have fresh : x ∉ C := by
    intro mem
    have := far x mem
    simp at this
    linarith
  have bigger : good (insert x C) := by
    constructor
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl|hc
      · exact hx
      · exact hg.1 c hc
    · intro c hc d hd hne
      rcases Finset.mem_insert.mp hc with hcx|hcm <;> rcases Finset.mem_insert.mp hd with hdx|hdm
      · exact (hne (hcx.trans hdx.symm)).elim
      · simpa [hcx] using far d hdm
      · simpa [hdx, dist_comm] using far c hcm
      · exact hg.2 c hcm d hdm hne
  have hle := le_csSup hfin.bddAbove (show (insert x C).card ∈ cards from ⟨_,bigger,rfl⟩)
  rw [Finset.card_insert_of_notMem fresh,←hcard] at hle
  omega

def head (n : ℕ) (x : Hilb) : Euclid n := WithLp.toLp 2 (fun i : Fin n => x i.val)

def extendZero {n : ℕ} (v : Fin n → ℝ) (i : ℕ) : ℝ := if h : i<n then v ⟨i,h⟩ else 0

theorem sum_extendZero {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (F : Finset ℕ) :
    (∑ i ∈ F, extendZero v i) ≤ ∑ i, v i := by
  classical
  let A := F.filter (· < n)
  have hsub : A ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  calc
    (∑ i ∈ F, extendZero v i) = ∑ i ∈ A, extendZero v i := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hout
      have hn : ¬i<n := fun h => hout (Finset.mem_filter.mpr ⟨hi,h⟩)
      simp [extendZero,hn]
    _ ≤ ∑ i ∈ Finset.range n, extendZero v i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      simpa [extendZero,Finset.mem_range.mp hi] using hv ⟨i,Finset.mem_range.mp hi⟩
    _ = ∑ i, v i := by rw [← Fin.sum_univ_eq_sum_range]; simp [extendZero]

def pad {n : ℕ} (y : Euclid n) : Hilb :=
  ⟨extendZero (fun i => y i), memℓp_gen (summable_of_ne_finset_zero (s := Finset.range n) (by
    intro i hi
    simp only [Finset.mem_range] at hi
    simp [extendZero,hi]))⟩

theorem head_pad {n : ℕ} (y : Euclid n) : head n (pad y) = y := by
  ext i
  change extendZero _ i.val = _
  simp [extendZero]

theorem hilb_sum (x : Hilb) (F : Finset ℕ) : ∑ i ∈ F, (x i)^2 ≤ ‖x‖^2 := by
  have h := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x F
  simpa [Real.norm_eq_abs] using h

theorem hilb_norm {x : Hilb} {R : ℝ} (hR : 0 ≤ R) (h : ∀ F : Finset ℕ, ∑ i ∈ F, (x i)^2 ≤ R^2) :
    ‖x‖ ≤ R := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) hR
  intro F
  simpa [Real.norm_eq_abs] using h F

theorem head_dist (n : ℕ) (x y : Hilb) : dist (head n x) (head n y) ≤ dist x y := by
  simp only [dist_eq_norm]
  have h : ‖head n x-head n y‖^2 ≤ ‖x-y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i : Fin n, ((x-y) i.val)^2 ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun i => ((x-y) i)^2)]
    exact hilb_sum _ _
  nlinarith [norm_nonneg (head n x-head n y),norm_nonneg (x-y)]

theorem head_shape {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {x : Hilb} (hx : x ∈ ellipsoid s) (n : ℕ) :
    head n x ∈ shape (fun i : Fin n => s i.val) := by
  apply (mem_shape _ (fun i => hs i.val) _).mpr
  change ∑ i : Fin n, (x i.val / s i.val)^2 ≤ 1
  rw [Fin.sum_univ_eq_sum_range (fun i => (x i/s i)^2)]
  exact hx _

theorem pad_shape {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {n : ℕ} {y : Euclid n}
    (hy : y ∈ shape (fun i : Fin n => s i.val)) : pad y ∈ ellipsoid s := by
  intro F
  let v (i : Fin n) := (y i/s i.val)^2
  have he (i : ℕ) : (pad y i/s i)^2 = extendZero v i := by
    change (extendZero (fun j => y j) i/s i)^2 = _
    by_cases h : i<n <;> simp [extendZero,h,v]
  simp_rw [he]
  exact (sum_extendZero v (fun i => sq_nonneg _) F).trans
    ((mem_shape _ (fun i : Fin n => hs i.val) y).mp hy)

theorem pad_dist {n : ℕ} (y z : Euclid n) : dist (pad y) (pad z) ≤ dist y z := by
  simp only [dist_eq_norm]
  apply hilb_norm (norm_nonneg _)
  intro F
  rw [EuclideanSpace.real_norm_sq_eq]
  let v (i : Fin n) := (y i-z i)^2
  have he (i : ℕ) : ((pad y-pad z) i)^2 = extendZero v i := by
    change (extendZero (fun j => y j) i-extendZero (fun j => z j) i)^2 = _
    by_cases h : i<n <;> simp [extendZero,h,v]
  simp_rw [he]
  exact sum_extendZero v (fun i => sq_nonneg _) F

theorem tail_bound {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {x : Hilb} (hx : x ∈ ellipsoid s)
    {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (ht : ∀ i, n ≤ i → s i ≤ R) :
    dist x (pad (head n x)) ≤ R := by
  rw [dist_eq_norm]
  apply hilb_norm hR
  intro F
  have term (i : ℕ) : ((x-pad (head n x)) i)^2 ≤ R^2*(x i/s i)^2 := by
    change (x i-extendZero (fun j : Fin n => x j.val) i)^2 ≤ _
    by_cases h : i<n
    · simp [extendZero,h]
      positivity
    · have hsq := pow_le_pow_left₀ (hs i).le (ht i (Nat.le_of_not_lt h)) 2
      simp only [extendZero,dif_neg h,sub_zero]
      calc
        (x i)^2 = (s i)^2 * (x i / s i)^2 := by field_simp [(hs i).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ F, R^2*(x i/s i)^2 := Finset.sum_le_sum (fun i _ => term i)
    _ = R^2*(∑ i ∈ F, (x i/s i)^2) := (Finset.mul_sum ..).symm
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (hx F) (sq_nonneg R)

theorem cover_lower {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {r : ℝ} (hr : 0 < r)
    (C : Finset Hilb) (hc : covers r (ellipsoid s) C) (n : ℕ) :
    (∏ i : Fin n, s i.val) ≤ C.card * r^n := by
  classical
  have hfin : covers r (shape (fun i : Fin n => s i.val)) (C.image (head n)) := by
    intro y hy
    obtain ⟨c,hc',hd⟩ := hc (pad y) (pad_shape hs hy)
    exact ⟨_,Finset.mem_image_of_mem _ hc',by simpa [head_pad] using (head_dist n (pad y) c).trans hd⟩
  exact (volume_lower _ (fun i : Fin n => hs i.val) hr _ hfin).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le) (pow_nonneg hr.le _))

theorem cover_upper {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {q : ℝ} (hq : 0 < q)
    (n : ℕ) (ht : ∀ i, n ≤ i → s i ≤ 2*q) :
    ∃ C : Finset Hilb, covers (4*q) (ellipsoid s) C ∧
      (C.card : ℝ) ≤ ∏ i : Fin n, 2*max (s i.val) q/q := by
  classical
  obtain ⟨D,hD,hsize⟩ := finite_cover _ (fun i : Fin n => hs i.val) hq
  refine ⟨D.image pad,?_,(by exact_mod_cast Finset.card_image_le : ((D.image pad).card : ℝ) ≤ D.card) |>.trans hsize⟩
  intro x hx
  obtain ⟨c,hc,hd⟩ := hD (head n x) (head_shape hs hx n)
  refine ⟨_,Finset.mem_image_of_mem _ hc,?_⟩
  have h₁ := tail_bound hs hx (by positivity) ht
  have h₂ := (pad_dist (head n x) c).trans hd
  linarith [dist_triangle x (pad (head n x)) (pad c)]

theorem num_attained {s : ℕ → ℝ} {r : ℝ} {D : Finset Hilb} (hD : covers r (ellipsoid s) D) :
    ∃ C : Finset Hilb, covers r (ellipsoid s) C ∧ C.card = coverNumber s r :=
  Nat.sInf_mem (show ({k : ℕ | ∃ C : Finset Hilb, covers r (ellipsoid s) C ∧ C.card=k} : Set ℕ).Nonempty
    from ⟨_,D,hD,rfl⟩)

theorem num_le {s : ℕ → ℝ} {r : ℝ} {D : Finset Hilb} (hD : covers r (ellipsoid s) D) :
    coverNumber s r ≤ D.card := Nat.sInf_le ⟨D,hD,rfl⟩

theorem scaled_product (n : ℕ) {p : ℝ} (hp : 0 < p) :
    (∏ j : Fin n, (4 : ℝ) * ((n : ℝ)/((j.val:ℝ)+1))^p) ≤ 4^n * (Real.exp n)^p := by
  have hfac : (∏ j : Fin n, ((j.val : ℝ)+1)) = (n.factorial : ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => (j:ℝ)+1)]
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.finsetProd_rpow Finset.univ (fun j : Fin n => (n:ℝ)/((j.val:ℝ)+1)) (fun _ _ => by positivity) p]
  apply Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => by positivity)) _ hp.le
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hfac]
  exact Real.pow_div_factorial_le_exp (n:ℝ) (by positivity) n

theorem log_of_lower_product {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {r : ℝ} (hr : 0 < r)
    {D : Finset Hilb} (hD : covers r (ellipsoid s) D) (m : ℕ)
    (axes : ∀ j : Fin m, 2*r ≤ s j.val) :
    m * Real.log 2 ≤ Real.log (coverNumber s r) := by
  obtain ⟨C,hC,hcard⟩ := num_attained hD
  have h := cover_lower hs hr C hC m
  have hk : (2*r)^m ≤ (C.card:ℝ)*r^m := by
    have he := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin m))) (f := fun _ => 2*r)
      (g := fun j : Fin m => s j.val) (fun _ _ => (by positivity)) (fun j _ => axes j)
    exact (by simpa using he : (2*r)^m ≤ ∏ j : Fin m, s j.val) |>.trans h
  rw [mul_pow] at hk
  have hh := le_of_mul_le_mul_right hk (pow_pos hr m)
  have hh' := Real.log_le_log (show (0:ℝ)<2^m by positivity) hh
  rwa [Real.log_pow,hcard] at hh'

theorem poly_net {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {B p r t : ℝ}
    (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (hscale : 2*B = r*t^p)
    (hB : ∀ j : ℕ, s j ≤ B / ((j:ℝ)+1)^p) :
    ∃ C : Finset Hilb, covers r (ellipsoid s) C ∧
      (C.card : ℝ) ≤ 4^⌈t⌉₊ * (Real.exp ⌈t⌉₊)^p := by
  let n := ⌈t⌉₊
  have htn : t ≤ (n:ℝ) := Nat.le_ceil t
  have scaled (j : ℕ) : s j ≤ (r/2)*(t/((j:ℝ)+1))^p := by
    refine (hB j).trans_eq ?_
    rw [Real.div_rpow ht.le (by positivity)]
    have := (show B = r/2*t^p by linarith)
    rw [this]
    ring
  have htail (j : ℕ) (hj : n ≤ j) : s j ≤ 2*(r/4) := by
    have htr : t/((j:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc t ≤ (n:ℝ) := htn
           _ ≤ (j:ℝ) := by exact_mod_cast hj
           _ ≤ _ := by linarith
    have hrp := Real.rpow_le_one (div_nonneg ht.le (by positivity)) htr hp.le
    linarith [mul_le_mul_of_nonneg_left hrp (show 0 ≤ r/2 by positivity), scaled j]
  obtain ⟨C, hc, hcard⟩ := cover_upper hs (show 0 < r/4 by positivity) n htail
  refine ⟨C,by simpa [show (4:ℝ)*(r/4)=r by ring] using hc, hcard.trans ?_⟩
  refine le_trans (Finset.prod_le_prod (fun _ _ => by positivity) (g:=fun j : Fin n =>
    (4:ℝ)*((n:ℝ)/((j.val:ℝ)+1))^p) ?_) (scaled_product n hp)
  intro j _
  let z := ((n:ℝ)/((j.val:ℝ)+1))^p
  have hone : 1 ≤ z := by
    apply Real.one_le_rpow _ hp.le
    apply (one_le_div₀ (by positivity)).mpr
    exact_mod_cast j.isLt
  have hmon : (t/((j.val:ℝ)+1))^p ≤ z :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right htn (by positivity)) hp.le
  have hs' := (scaled j.val).trans (mul_le_mul_of_nonneg_left hmon (show 0 ≤ r/2 by positivity))
  have hq : r/4 ≤ r/2*z := by nlinarith [mul_le_mul_of_nonneg_left hone hr.le]
  have hmax := max_le hs' hq
  change 2*max (s j.val) (r/4)/(r/4) ≤ 4*z
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem poly_log_upper {s : ℕ → ℝ} {p r t : ℝ} (hp : 0 < p) (ht : 1 ≤ t)
    {C : Finset Hilb} (hc : covers r (ellipsoid s) C)
    (hsize : (C.card : ℝ) ≤ 4^⌈t⌉₊ * (Real.exp ⌈t⌉₊)^p)
    (hpos : 0 < coverNumber s r) :
    Real.log (coverNumber s r) ≤ 2*t*(Real.log 4+p) := by
  have hle : (coverNumber s r : ℝ) ≤ C.card := by exact_mod_cast num_le hc
  have hlog := Real.log_le_log (by exact_mod_cast hpos) (hle.trans hsize)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_rpow (Real.exp_pos _) _,Real.log_exp] at hlog
  have hc' := Nat.ceil_lt_add_one (show 0 ≤ t by linarith)
  have hsl : (⌈t⌉₊:ℝ) ≤ 2*t := by linarith
  have := mul_le_mul_of_nonneg_right hsl (show 0 ≤ Real.log 4+p by positivity)
  linarith

theorem polynomial_order {s : ℕ → ℝ} {p A B : ℝ} (hp : 0 < p) (hA : 0 < A) (hB : 0 < B)
    (lo : ∀ j : ℕ, A/((j:ℝ)+1)^p ≤ s j) (hi : ∀ j : ℕ, s j ≤ B/((j:ℝ)+1)^p) :
    ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∃ D : Finset Hilb, covers r (ellipsoid s) D ∧ D.card = coverNumber s r) ∧
      c/r^(p⁻¹) ≤ Real.log (coverNumber s r) ∧ Real.log (coverNumber s r) ≤ C/r^(p⁻¹) := by
  let c := ((A/2)^(p⁻¹)/2)*Real.log 2
  let C := 2*(2*B)^(p⁻¹)*(Real.log 4+p)
  let r₀ := min (A/(2* (2:ℝ)^p)) (2*B)
  refine ⟨c,C,r₀,by dsimp [c]; positivity,by dsimp [C]; positivity,by dsimp [r₀]; positivity,?_⟩
  intro r hr hr₀
  let L := ((A/2)/r)^(p⁻¹)
  let U := ((2*B)/r)^(p⁻¹)
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have Lp : L^p = (A/2)/r := Real.rpow_inv_rpow (by positivity) hp.ne'
  have Up : U^p = (2*B)/r := Real.rpow_inv_rpow (by positivity) hp.ne'
  have hLs : 2 ≤ L := by
    apply (Real.rpow_le_rpow_iff (by norm_num) hL.le hp).mp
    rw [Lp,le_div_iff₀ hr]
    have h₀ := (le_div_iff₀ (by positivity : 0 < 2*(2:ℝ)^p)).mp (hr₀.trans (min_le_left _ _))
    linarith
  have hUs : 1 ≤ U := by
    apply Real.one_le_rpow _ (inv_nonneg.mpr hp.le)
    exact (one_le_div₀ hr).mpr (hr₀.trans (min_le_right _ _))
  have hs (i : ℕ) : 0 < s i := lt_of_lt_of_le (by positivity) (lo i)
  have hscale : 2*B = r*U^p := by rw [Up]; field_simp
  obtain ⟨D,hD,hd⟩ := poly_net hs hp hr hU hscale hi
  obtain ⟨D',hD',hmin⟩ := num_attained hD
  refine ⟨⟨D',hD',hmin⟩,?_,?_⟩
  · have hax (j : Fin ⌊L⌋₊) : 2*r ≤ s j.val := by
      have hj : (j.val:ℝ)+1 ≤ L := (by exact_mod_cast j.isLt : (j.val:ℝ)+1 ≤ (⌊L⌋₊:ℝ)) |>.trans (Nat.floor_le hL.le)
      apply le_trans _ (lo j.val)
      rw [le_div_iff₀ (by positivity)]
      have hpow := Real.rpow_le_rpow (show 0 ≤ (j.val:ℝ)+1 by positivity) hj hp.le
      rw [Lp] at hpow
      have he : 2*r*((A/2)/r) = A := by field_simp
      exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq he
    have hl := log_of_lower_product hs hr hD ⌊L⌋₊ hax
    have hf := Nat.lt_floor_add_one L
    have hal : L/2 ≤ (⌊L⌋₊:ℝ) := by linarith
    have hterm := (mul_le_mul_of_nonneg_right hal (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans hl
    have he : c/r^(p⁻¹) = L/2*Real.log 2 := by
      dsimp [c,L]
      rw [Real.div_rpow (by positivity) hr.le]
      ring
    rwa [he]
  · have hcard : 0 < coverNumber s r := by
      have h0 : (0:Hilb) ∈ ellipsoid s := by intro F; simp
      obtain ⟨d, hd',_⟩ := hD' 0 h0
      rw [←hmin]
      exact Finset.card_pos.mpr ⟨d,hd'⟩
    have hlu := poly_log_upper hp hUs hD hd hcard
    have he : C/r^(p⁻¹) = 2*U*(Real.log 4+p) := by
      dsimp [C,U]
      rw [Real.div_rpow (by positivity) hr.le]
      ring
    rwa [he]

theorem compact_ellipsoid {s : ℕ → ℝ} (hs : ∀ i, 0 < s i)
    (ht : ∀ q : ℝ, 0 < q → ∃ n : ℕ, ∀ i, n ≤ i → s i ≤ q) : IsCompact (ellipsoid s) := by
  have closed : IsClosed (ellipsoid s) := by
    have he : ellipsoid s = ⋂ F : Finset ℕ, {x : Hilb | (∑ i ∈ F, (x i/s i)^2) ≤ 1} := by
      ext x
      simp [ellipsoid]
    rw [he]
    apply isClosed_iInter
    intro F
    apply isClosed_le _ continuous_const
    apply continuous_finsetSum
    intro i _
    have hev : Continuous (fun x : Hilb => x i) := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous
    exact (hev.div_const _).pow 2
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨Metric.totallyBounded_iff.mpr ?_,closed.isComplete⟩
  intro e he
  obtain ⟨n,hn⟩ := ht (2*(e/8)) (by positivity)
  obtain ⟨D,hD,_⟩ := cover_upper hs (show 0 < e/8 by positivity) n hn
  refine ⟨D,D.finite_toSet,?_⟩
  intro x hx
  obtain ⟨d,hd,h⟩ := hD x hx
  exact Set.mem_iUnion₂.mpr ⟨d,hd,show dist x d < e by linarith⟩

end EllipsoidEntropy

open EllipsoidEntropy

theorem OMA.solution : type_of% @OMA.S_mo_499577.main := by
  refine ⟨?_,fun _ hs ht => compact_ellipsoid hs ht,?_,fun _ _ _ _ hp hA hB lo hi => polynomial_order hp hA hB lo hi⟩
  · intro s x
    constructor
    · intro hx
      have h := summable_of_sum_le (fun j => sq_nonneg (x j/s j)) hx
      exact ⟨h,h.tsum_le_of_sum_le hx⟩
    · rintro ⟨h,h'⟩ F
      exact (h.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans h'
  · intro s hs r hr n hn
    obtain ⟨D,hD,hd⟩ := cover_upper hs (show 0 < r/4 by positivity) n (fun i hi => (hn i hi).trans_eq (by ring))
    have hc : covers r (ellipsoid s) D := by simpa [show 4*(r/4)=r by ring] using hD
    obtain ⟨D',hD',hcard⟩ := num_attained hc
    refine ⟨⟨D',hD',hcard⟩,fun m => ?_,(by exact_mod_cast num_le hc : (coverNumber s r:ℝ) ≤ D.card) |>.trans hd⟩
    simpa [hcard] using cover_lower hs hr D' hD' m
