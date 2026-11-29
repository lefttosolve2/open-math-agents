import InfoTheory.Problems.HypercontractivityRibbonDiscrete

open scoped BigOperators

namespace InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport

open InfoTheory.Problems.HypercontractivityRibbonDiscrete

variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]

/-- The finite Gibbs bound, allowing a zero weight outside the support of the test law. -/
theorem gibbs_bound (P Q : ProbDist A) (hQP : AbsCont Q P) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 < Q.pmf i → 0 < w i)
    (Z : ℝ) (hZ : Z = ∑ i, P.pmf i * w i) (hZpos : 0 < Z) :
    (∑ i, Q.pmf i * Real.log (w i)) - Real.log Z ≤
      Real.log 2 * klDivergence Q P := by
  have hpoint (i : A) :
      Q.pmf i * Real.log (w i) - Q.pmf i * Real.log Z -
        Real.log 2 * (if Q.pmf i ≤ 0 then 0 else Q.pmf i * log2 (Q.pmf i / P.pmf i)) ≤
        P.pmf i * w i / Z - Q.pmf i := by
    by_cases hz : Q.pmf i = 0
    · simpa [hz] using div_nonneg (mul_nonneg (P.nonneg i) (hw i)) hZpos.le
    · have hQi : 0 < Q.pmf i := lt_of_le_of_ne (Q.nonneg i) (Ne.symm hz)
      have hPi : 0 < P.pmf i := lt_of_le_of_ne (P.nonneg i)
        (Ne.symm (fun hi => hz (hQP i hi)))
      have hwi := hs i hQi
      have hratio : 0 < P.pmf i * w i / (Z * Q.pmf i) :=
        div_pos (mul_pos hPi hwi) (mul_pos hZpos hQi)
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hratio) hQi.le
      rw [Real.log_div (mul_pos hPi hwi).ne' (mul_pos hZpos hQi).ne',
          Real.log_mul hPi.ne' hwi.ne', Real.log_mul hZpos.ne' hQi.ne'] at hlog
      have hright :
          Q.pmf i * (P.pmf i * w i / (Z * Q.pmf i) - 1) =
            P.pmf i * w i / Z - Q.pmf i := by
        field_simp
      rw [hright] at hlog
      rw [ite_eq_right (not_le.mpr hQi), log2, Real.log_div hQi.ne' hPi.ne']
      have hbase : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hleft :
          Real.log 2 * (Q.pmf i * ((Real.log (Q.pmf i) - Real.log (P.pmf i)) / Real.log 2)) =
            Q.pmf i * (Real.log (Q.pmf i) - Real.log (P.pmf i)) := by
        field_simp
      rw [hleft]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_one,
      one_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← hZ, div_self hZpos.ne', Q.sum_one, sub_self] at hsum
  unfold klDivergence
  linarith

private theorem absCont_fst {P Q : ProbDist (X × Y)} (hQP : AbsCont Q P) :
    AbsCont Q.fst P.fst := by
  intro x hx
  change (∑ y, P.pmf (x, y)) = 0 at hx
  change (∑ y, Q.pmf (x, y)) = 0
  apply Finset.sum_eq_zero
  intro y _
  apply hQP
  apply le_antisymm _ (P.nonneg (x, y))
  calc
    P.pmf (x, y) ≤ ∑ y, P.pmf (x, y) :=
      Finset.single_le_sum (fun y _ => P.nonneg (x, y)) (Finset.mem_univ y)
    _ = 0 := hx

private theorem absCont_snd {P Q : ProbDist (X × Y)} (hQP : AbsCont Q P) :
    AbsCont Q.snd P.snd := by
  intro y hy
  change (∑ x, P.pmf (x, y)) = 0 at hy
  change (∑ x, Q.pmf (x, y)) = 0
  apply Finset.sum_eq_zero
  intro x _
  apply hQP
  apply le_antisymm _ (P.nonneg (x, y))
  calc
    P.pmf (x, y) ≤ ∑ x, P.pmf (x, y) :=
      Finset.single_le_sum (fun x _ => P.nonneg (x, y)) (Finset.mem_univ x)
    _ = 0 := hy

private theorem fst_pos_of_pos (Q : ProbDist (X × Y)) (xy : X × Y) (h : 0 < Q.pmf xy) :
    0 < Q.fst.pmf xy.1 := by
  apply lt_of_lt_of_le h
  change Q.pmf (xy.1, xy.2) ≤ ∑ y, Q.pmf (xy.1, y)
  exact Finset.single_le_sum (fun y _ => Q.nonneg (xy.1, y)) (Finset.mem_univ xy.2)

private theorem snd_pos_of_pos (Q : ProbDist (X × Y)) (xy : X × Y) (h : 0 < Q.pmf xy) :
    0 < Q.snd.pmf xy.2 := by
  apply lt_of_lt_of_le h
  change Q.pmf (xy.1, xy.2) ≤ ∑ x, Q.pmf (x, xy.2)
  exact Finset.single_le_sum (fun x _ => Q.nonneg (x, xy.2)) (Finset.mem_univ xy.1)

private noncomputable def densityTest (R S : ProbDist A) (r : ℝ) (i : A) : ℝ :=
  (R.pmf i / S.pmf i) ^ (1 / r)

private theorem densityTest_nonneg (R S : ProbDist A) (r : ℝ) (i : A) :
    0 ≤ densityTest R S r i := Real.rpow_nonneg (div_nonneg (R.nonneg i) (S.nonneg i)) _

private theorem densityTest_pos {R S : ProbDist A} (hRS : AbsCont R S) (r : ℝ) {i : A}
    (hi : 0 < R.pmf i) : 0 < densityTest R S r i :=
  Real.rpow_pos_of_pos (div_pos hi (lt_of_le_of_ne (S.nonneg i)
    (Ne.symm (fun h => hi.ne' (hRS i h))))) _

private theorem densityTest_normalized {R S : ProbDist A} (hRS : AbsCont R S) {r : ℝ}
    (hr : r ≠ 0) : (∑ i, S.pmf i * (densityTest R S r i) ^ r) = 1 := by
  rw [← R.sum_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [densityTest, ← Real.rpow_mul (div_nonneg (R.nonneg i) (S.nonneg i)),
    one_div_mul_cancel hr, Real.rpow_one]
  by_cases h : S.pmf i = 0
  · rw [h, zero_mul, hRS i h]
  · field_simp

private theorem densityTest_log {R S : ProbDist A} (hRS : AbsCont R S) (r : ℝ) :
    (∑ i, R.pmf i * Real.log (densityTest R S r i)) =
      Real.log 2 * ((1 / r) * klDivergence R S) := by
  unfold klDivergence
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : R.pmf i = 0
  · simp [hi]
  · have hRi : 0 < R.pmf i := lt_of_le_of_ne (R.nonneg i) (Ne.symm hi)
    have hSi : 0 < S.pmf i := lt_of_le_of_ne (S.nonneg i) (Ne.symm (fun h => hi (hRS i h)))
    rw [densityTest, Real.log_rpow (div_pos hRi hSi), ite_eq_right (not_le.mpr hRi), log2]
    have hbase : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp

private theorem sum_log_prod (Q : ProbDist (X × Y)) (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ xy : X × Y, 0 < Q.pmf xy → 0 < f xy.1)
    (hg : ∀ xy : X × Y, 0 < Q.pmf xy → 0 < g xy.2) :
    (∑ xy : X × Y, Q.pmf xy * Real.log (f xy.1 * g xy.2)) =
      (∑ x, Q.fst.pmf x * Real.log (f x)) + (∑ y, Q.snd.pmf y * Real.log (g y)) := by
  calc
    _ = ∑ xy : X × Y, (Q.pmf xy * Real.log (f xy.1) + Q.pmf xy * Real.log (g xy.2)) := by
      apply Finset.sum_congr rfl
      intro xy _
      by_cases hi : Q.pmf xy = 0
      · simp [hi]
      · have hp : 0 < Q.pmf xy := lt_of_le_of_ne (Q.nonneg xy) (Ne.symm hi)
        rw [Real.log_mul (hf xy hp).ne' (hg xy hp).ne', mul_add]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type]
        simp only [ProbDist.fst, Finset.sum_mul]
      · rw [Fintype.sum_prod_type_right]
        simp only [ProbDist.snd, Finset.sum_mul]

/-- The full nonnegative bilinear test implies the catalogue's KL ribbon, including
when the joint law or either marginal vanishes on some atoms. -/
theorem full_test_implies_ribbon (P : ProbDist (X × Y)) (p q : ℝ)
    (hp : 1 < p) (hpq : p ≤ q)
    (hfull : let q' := q / (q - 1)
      ∀ (f : X → ℝ) (g : Y → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
        ∑ xy : X × Y, P.pmf xy * f xy.1 * g xy.2 ≤
          (∑ x, P.fst.pmf x * (f x) ^ p) ^ (1 / p) *
          (∑ y, P.snd.pmf y * (g y) ^ q') ^ (1 / q')) :
    inFullHypercontractivityRibbon P p q := by
  refine ⟨hp, hpq, ?_⟩
  intro Q hQP
  let r := q / (q - 1)
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  let f := densityTest Q.fst P.fst p
  let g := densityTest Q.snd P.snd r
  let w (xy : X × Y) := f xy.1 * g xy.2
  let Z := ∑ xy : X × Y, P.pmf xy * w xy
  have hfst := absCont_fst hQP
  have hsnd := absCont_snd hQP
  have hf : ∀ x, 0 ≤ f x := densityTest_nonneg _ _ _
  have hg : ∀ y, 0 ≤ g y := densityTest_nonneg _ _ _
  have hw : ∀ xy, 0 ≤ w xy := fun xy => mul_nonneg (hf xy.1) (hg xy.2)
  have hws : ∀ xy, 0 < Q.pmf xy → 0 < w xy := fun xy h =>
    mul_pos (densityTest_pos hfst p (fst_pos_of_pos Q xy h))
      (densityTest_pos hsnd r (snd_pos_of_pos Q xy h))
  have hZpos : 0 < Z := by
    obtain ⟨xy, hxy⟩ : ∃ xy, 0 < Q.pmf xy := by
      by_contra! h
      have hz : (∑ xy, Q.pmf xy) = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (Q.nonneg i))
      rw [Q.sum_one] at hz
      norm_num at hz
    have hPxy : 0 < P.pmf xy := lt_of_le_of_ne (P.nonneg xy)
      (Ne.symm (fun h => hxy.ne' (hQP xy h)))
    calc
      0 < P.pmf xy * w xy := mul_pos hPxy (hws xy hxy)
      _ ≤ Z := Finset.single_le_sum (fun i _ => mul_nonneg (P.nonneg i) (hw i))
        (Finset.mem_univ xy)
  have hZone : Z ≤ 1 := by
    have h := hfull f g hf hg
    change _ ≤ (∑ x, P.fst.pmf x * (f x) ^ p) ^ (1 / p) *
      (∑ y, P.snd.pmf y * (g y) ^ r) ^ (1 / r) at h
    change Z ≤ 1
    simpa only [Z, w, mul_assoc, f, g, densityTest_normalized hfst (by linarith : p ≠ 0),
        densityTest_normalized hsnd hr.ne', Real.one_rpow, mul_one] using h
  have hgibbs := gibbs_bound P Q hQP w hw hws Z rfl hZpos
  have hlog := sum_log_prod Q f g (fun xy hi =>
    densityTest_pos hfst p (fst_pos_of_pos Q xy hi)) (fun xy hi =>
    densityTest_pos hsnd r (snd_pos_of_pos Q xy hi))
  rw [hlog, show f = densityTest Q.fst P.fst p from rfl,
    show g = densityTest Q.snd P.snd r from rfl,
    densityTest_log hfst, densityTest_log hsnd] at hgibbs
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZlog := Real.log_nonpos hZpos.le hZone
  have hcoeff : 1 / r = 1 - 1 / q := by
    dsimp [r]
    have hq' : q ≠ 0 := by linarith
    have hqm : q - 1 ≠ 0 := by linarith
    field_simp
  rw [← hcoeff]
  apply le_of_mul_le_mul_left _ hbase
  linarith

private noncomputable def tilt (P : ProbDist A) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, P.pmf i * w i) : ProbDist A where
  pmf i := P.pmf i * w i / (∑ j, P.pmf j * w j)
  nonneg i := div_nonneg (mul_nonneg (P.nonneg i) (hw i)) hZ.le
  sum_one := by rw [← Finset.sum_div, div_self hZ.ne']

private theorem tilt_absCont (P : ProbDist A) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, P.pmf i * w i) : AbsCont (tilt P w hw hZ) P := by
  intro i hi
  simp [tilt, hi]

private theorem tilt_pos (P : ProbDist A) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, P.pmf i * w i)
    {i : A} (hi : 0 < (tilt P w hw hZ).pmf i) : 0 < w i := by
  by_contra! h
  have hz : w i = 0 := le_antisymm h (hw i)
  simp [tilt, hz] at hi

private theorem tilt_log (P : ProbDist A) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, P.pmf i * w i) :
    let Q := tilt P w hw hZ
    Real.log 2 * klDivergence Q P =
      (∑ i, Q.pmf i * Real.log (w i)) - Real.log (∑ i, P.pmf i * w i) := by
  let Q := tilt P w hw hZ
  let Z := ∑ i, P.pmf i * w i
  change Real.log 2 * klDivergence Q P = (∑ i, Q.pmf i * Real.log (w i)) - Real.log Z
  unfold klDivergence
  rw [Finset.mul_sum, ← one_mul (Real.log Z), ← Q.sum_one, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Q.pmf i = 0
  · simp [hi]
  · have hQi : 0 < Q.pmf i := lt_of_le_of_ne (Q.nonneg i) (Ne.symm hi)
    have hPi : 0 < P.pmf i := lt_of_le_of_ne (P.nonneg i)
      (Ne.symm (fun h => hi (tilt_absCont P w hw hZ i h)))
    have hwi : 0 < w i := tilt_pos P w hw hZ hQi
    have hr : Q.pmf i / P.pmf i = w i / Z := by
      change P.pmf i * w i / Z / P.pmf i = w i / Z
      field_simp
    rw [ite_eq_right (not_le.mpr hQi), hr, log2, Real.log_div hwi.ne' hZ.ne']
    have hbase : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
    rfl

private theorem exists_positive_mass (P : ProbDist A) : ∃ i, 0 < P.pmf i := by
  by_contra! h
  have hz : (∑ i, P.pmf i) = 0 :=
    Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (P.nonneg i))
  rw [P.sum_one] at hz
  norm_num at hz

private theorem power_gibbs_bound (P Q : ProbDist A) (hQP : AbsCont Q P)
    (f : A → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∀ i, 0 < Q.pmf i → 0 < f i)
    (r : ℝ) (hr : 0 < r) :
    let Z := ∑ i, P.pmf i * (f i) ^ r
    0 < Z ∧ (∑ i, Q.pmf i * Real.log (f i)) - (1 / r) * Real.log Z ≤
      (1 / r) * (Real.log 2 * klDivergence Q P) := by
  let w (i : A) := (f i) ^ r
  let Z := ∑ i, P.pmf i * w i
  have hw : ∀ i, 0 ≤ w i := fun i => Real.rpow_nonneg (hf i) r
  have hws : ∀ i, 0 < Q.pmf i → 0 < w i :=
    fun i hi => Real.rpow_pos_of_pos (hs i hi) r
  have hZ : 0 < Z := by
    obtain ⟨i, hi⟩ := exists_positive_mass Q
    have hPi : 0 < P.pmf i := lt_of_le_of_ne (P.nonneg i)
      (Ne.symm (fun h => hi.ne' (hQP i h)))
    calc
      0 < P.pmf i * w i := mul_pos hPi (hws i hi)
      _ ≤ Z := Finset.single_le_sum (fun j _ => mul_nonneg (P.nonneg j) (hw j))
        (Finset.mem_univ i)
  change 0 < Z ∧ _
  refine ⟨hZ, ?_⟩
  have hlog : (∑ i, Q.pmf i * Real.log (w i)) = r * ∑ i, Q.pmf i * Real.log (f i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Q.pmf i = 0
    · simp [hi]
    · have hQi : 0 < Q.pmf i := lt_of_le_of_ne (Q.nonneg i) (Ne.symm hi)
      change Q.pmf i * Real.log ((f i) ^ r) = _
      rw [Real.log_rpow (hs i hQi)]
      ring
  have hb := gibbs_bound P Q hQP w hw hws Z rfl hZ
  rw [hlog] at hb
  apply le_of_mul_le_mul_left _ hr
  convert hb using 1
  · field_simp
    rfl
  · field_simp

/-- The catalogue's KL ribbon implies the full nonnegative bilinear test. -/
theorem ribbon_implies_full_test (P : ProbDist (X × Y)) (p q : ℝ)
    (hR : inFullHypercontractivityRibbon P p q) :
    let q' := q / (q - 1)
    ∀ (f : X → ℝ) (g : Y → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      ∑ xy : X × Y, P.pmf xy * f xy.1 * g xy.2 ≤
        (∑ x, P.fst.pmf x * (f x) ^ p) ^ (1 / p) *
        (∑ y, P.snd.pmf y * (g y) ^ q') ^ (1 / q') := by
  rcases hR with ⟨hp, hpq, hR⟩
  let r := q / (q - 1)
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hcoeff : 1 / r = 1 - 1 / q := by
    dsimp [r]
    have hq' : q ≠ 0 := by linarith
    have hqm : q - 1 ≠ 0 := by linarith
    field_simp
  dsimp only
  intro f g hf hg
  let w (xy : X × Y) := f xy.1 * g xy.2
  let Z := ∑ xy : X × Y, P.pmf xy * w xy
  let Zx := ∑ x, P.fst.pmf x * (f x) ^ p
  let Zy := ∑ y, P.snd.pmf y * (g y) ^ r
  have hw (xy : X × Y) : 0 ≤ w xy := mul_nonneg (hf xy.1) (hg xy.2)
  simp only [mul_assoc]
  change Z ≤ Zx ^ (1 / p) * Zy ^ (1 / r)
  by_cases hZ : 0 < Z
  · let Q := tilt P w hw hZ
    have hQP : AbsCont Q P := tilt_absCont P w hw hZ
    have hxy (xy : X × Y) (hi : 0 < Q.pmf xy) : 0 < f xy.1 ∧ 0 < g xy.2 :=
      ⟨pos_of_mul_pos_left (tilt_pos P w hw hZ hi) (hg xy.2),
        pos_of_mul_pos_right (tilt_pos P w hw hZ hi) (hf xy.1)⟩
    have hx (x : X) (hi : 0 < Q.fst.pmf x) : 0 < f x := by
      by_contra! h
      have hzero : ∀ y : Y, Q.pmf (x, y) = 0 := by
        intro y
        by_contra hn
        exact (not_lt_of_ge h) (hxy (x, y)
          (lt_of_le_of_ne (Q.nonneg (x, y)) (Ne.symm hn))).1
      apply hi.ne'
      change (∑ y, Q.pmf (x, y)) = 0
      simp [hzero]
    have hy (y : Y) (hi : 0 < Q.snd.pmf y) : 0 < g y := by
      by_contra! h
      have hzero : ∀ x : X, Q.pmf (x, y) = 0 := by
        intro x
        by_contra hn
        exact (not_lt_of_ge h) (hxy (x, y)
          (lt_of_le_of_ne (Q.nonneg (x, y)) (Ne.symm hn))).2
      apply hi.ne'
      change (∑ x, Q.pmf (x, y)) = 0
      simp [hzero]
    obtain ⟨hZx, hGx⟩ := power_gibbs_bound P.fst Q.fst (absCont_fst hQP) f hf hx p (by linarith)
    obtain ⟨hZy, hGy⟩ := power_gibbs_bound P.snd Q.snd (absCont_snd hQP) g hg hy r hr
    have ht := tilt_log P w hw hZ
    dsimp only at ht
    change Real.log 2 * klDivergence Q P =
      (∑ xy : X × Y, Q.pmf xy * Real.log (f xy.1 * g xy.2)) - Real.log Z at ht
    rw [sum_log_prod Q f g (fun xy hi => (hxy xy hi).1) (fun xy hi => (hxy xy hi).2)] at ht
    have hK := hR Q hQP
    rw [← hcoeff] at hK
    have hKbits := mul_le_mul_of_nonneg_left hK (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    apply (Real.log_le_log_iff hZ
      (mul_pos (Real.rpow_pos_of_pos hZx _) (Real.rpow_pos_of_pos hZy _))).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos hZx _).ne' (Real.rpow_pos_of_pos hZy _).ne',
      Real.log_rpow hZx, Real.log_rpow hZy]
    change (∑ x, Q.fst.pmf x * Real.log (f x)) - (1 / p) * Real.log Zx ≤ _ at hGx
    change (∑ y, Q.snd.pmf y * Real.log (g y)) - (1 / r) * Real.log Zy ≤ _ at hGy
    nlinarith only [ht, hKbits, hGx, hGy]
  · apply le_trans (le_of_not_gt hZ)
    exact mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (P.fst.nonneg x) (Real.rpow_nonneg (hf x) p)) _) (Real.rpow_nonneg
        (Finset.sum_nonneg fun y _ => mul_nonneg (P.snd.nonneg y) (Real.rpow_nonneg (hg y) r)) _)

end InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport
