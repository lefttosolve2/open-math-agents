import InfoTheory.Solutions.PoissonCapacityProof.ConditionalEntropy
import InfoTheory.Solutions.PoissonCapacityProof.CountableInformation

open scoped BigOperators

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity

/-- The frozen zero-dark-current row, equipped with the countable-law hypotheses. -/
noncomputable def poissonLaw (x : ℝ) (hx : 0 ≤ x) : CountableLaw where
  pmf := poissonTrans 0 x
  nonneg := poisson_nonneg hx
  hasSum := poisson_hasSum_one hx
  firstMoment := by simpa only [mul_comm] using (poisson_hasSum_mean hx).summable

noncomputable def poissonRows {k : ℕ} (pts : Fin k → ℝ) (h : ∀ i, 0 ≤ pts i) :
    Fin k → CountableLaw := fun i => poissonLaw (pts i) (h i)

theorem countableMI_eq_frozen {k : ℕ} (pts : Fin k → ℝ) (h : ∀ i, 0 ≤ pts i)
    (w : ProbDist (Fin k)) :
    countableMI w (poissonRows pts h) = Real.log 2 * dtpcDiscreteMI 0 k pts w := by
  have hb : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  let p := poissonRows pts h
  let q := mixLaw w p
  change countableMI w p = Real.log 2 *
    ((∑' y, negPLogP (q.pmf y)) - ∑ i, w.pmf i * ∑' y, negPLogP ((p i).pmf y))
  simp_rw [fun y => negPLogP_eq_entropyTerm_div (q.nonneg y),
    fun (i : Fin k) y => negPLogP_eq_entropyTerm_div ((p i).nonneg y), tsum_div_const,
    ← mul_div_assoc, ← Finset.sum_div]
  unfold countableMI countableEntropy
  field_simp
  rfl

theorem poissonRows_mean_le {k : ℕ} (pts : Fin k → ℝ)
    (h : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k)) {A : ℝ} (hA : ∀ i, pts i ≤ A) :
    (∑' y : ℕ, (y : ℝ) * (mixLaw w (poissonRows pts h)).pmf y) ≤ A := by
  have hmean (i : Fin k) := (poisson_hasSum_mean (h i)).mul_left (w.pmf i)
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hmean i)
  have hm (y : ℕ) : (y : ℝ) * (mixLaw w (poissonRows pts h)).pmf y =
      ∑ i, w.pmf i * (poissonTrans 0 (pts i) y * (y : ℝ)) := by
    simp only [mixLaw, poissonRows, poissonLaw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hm]
  rw [hsum.tsum_eq]
  calc
    _ ≤ ∑ i, w.pmf i * A :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hA i) (w.nonneg i))
    _ = A := by rw [← Finset.sum_mul, w.sum_one, one_mul]

theorem poissonRows_peak_mean {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    {A : ℝ} (hA : ∀ i, pts i ≤ A) : (∑ i, w.pmf i * pts i) ≤ A := by
  calc
    _ ≤ ∑ i, w.pmf i * A :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hA i) (w.nonneg i))
    _ = A := by rw [← Finset.sum_mul, w.sum_one, one_mul]

theorem frozenMI_le_bound {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    {A : ℝ} (h : ∀ i, 0 ≤ pts i ∧ pts i ≤ A) :
    dtpcDiscreteMI 0 k pts w ≤ (2 + Real.log 2 * A) / Real.log 2 := by
  have hb := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let hn : ∀ i, 0 ≤ pts i := fun i => (h i).1
  apply (le_div_iff₀ hb).2
  rw [mul_comm, ← countableMI_eq_frozen pts hn w]
  exact (countableMI_le_entropy _ _).trans <|
    (countableEntropy_le_geometric _).trans <|
      add_le_add_right (mul_le_mul_of_nonneg_left
        (poissonRows_mean_le pts hn w (fun i => (h i).2)) hb.le) 2

theorem frozen_feasible_le_capacity {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    {A : ℝ} (h : ∀ i, 0 ≤ pts i ∧ pts i ≤ A) :
    dtpcDiscreteMI 0 k pts w ≤ dtpcCapacity 0 A A := by
  unfold dtpcCapacity
  apply le_csSup
  · refine ⟨(2 + Real.log 2 * A) / Real.log 2, ?_⟩
    rintro _ ⟨j, ps, v, hp, _, rfl⟩
    exact frozenMI_le_bound ps v hp
  · exact ⟨k, pts, w, h, poissonRows_peak_mean pts w (fun i => (h i).2), rfl⟩

/-- Conjectural optimizers specialize to positive square peaks with zero dark current. -/
theorem squareOptimizers_of_statement (h : Statement) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 0 < m →
      ∃ k : ℕ, ∃ pts : Fin k → ℝ, ∃ w : ProbDist (Fin k),
        (k : ℝ) ≤ B * (2 * m) ∧
        (∀ i, 0 ≤ pts i ∧ pts i ≤ (m : ℝ) ^ 2) ∧
        dtpcDiscreteMI 0 k pts w = dtpcCapacity 0 ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) := by
  obtain ⟨K, hK, hK'⟩ := h 0 le_rfl
  refine ⟨K + 1, by positivity, ?_⟩
  intro m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  obtain ⟨k, pts, w, hk, hpts, _, hopt⟩ := hK' _ _ hA (by positivity) le_rfl
  refine ⟨k, pts, w, ?_, hpts, hopt⟩
  rw [Real.sqrt_sq (show 0 ≤ (m : ℝ) by positivity)] at hk
  nlinarith

theorem poissonOutput_pos {k : ℕ} (pts : Fin k → ℝ) (h : ∀ i, 0 ≤ pts i)
    (w : ProbDist (Fin k)) (j : Fin k) (hw : 0 < w.pmf j) (hx : 0 < pts j) :
    ∀ y, 0 < (mixLaw w (poissonRows pts h)).pmf y := by
  intro y
  change 0 < ∑ i, w.pmf i * poissonTrans 0 (pts i) y
  exact (mul_pos hw (poisson_pos hx y)).trans_le
    (Finset.single_le_sum (fun i _ => mul_nonneg (w.nonneg i) (poisson_nonneg (h i) y))
      (Finset.mem_univ j))

theorem poissonLog_factorial_le_sq (y : ℕ) : Real.log (y.factorial : ℝ) ≤ (y : ℝ)^2 := by
  rcases y.eq_zero_or_pos with rfl | hy
  · norm_num
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  calc
    _ ≤ Real.log ((y : ℝ)^y) := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.factorial_le_pow y)
    _ = (y : ℝ) * Real.log y := Real.log_pow _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy') hy'.le]

theorem poisson_crossEntropy_summable_of_log_bound {x C : ℝ} (hx : 0 ≤ x) {q : ℕ → ℝ}
    (hq : ∀ y : ℕ, |Real.log (q y)| ≤ C * (1 + (y : ℝ) + (y : ℝ)^2)) :
    Summable (fun y => poissonTrans 0 x y * Real.log (q y)) := by
  have h₀ := (poisson_hasSum_one hx).summable
  have h₁ := (poisson_hasSum_mean hx).summable
  have h₂ := (poisson_hasSum_second hx).summable
  refine (((h₀.add h₁).add h₂).mul_left C).of_norm_bounded ?_
  intro y
  have hp := poisson_nonneg hx y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  have hh := mul_le_mul_of_nonneg_left (hq y) hp
  convert hh using 1
  ring

theorem poissonOutput_crossEntropy_summable {k : ℕ} (pts : Fin k → ℝ)
    (h : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k))
    (j : Fin k) (hw : 0 < w.pmf j) (hx : 0 < pts j) {x : ℝ} (hx' : 0 ≤ x) :
    Summable (fun y => poissonTrans 0 x y *
      Real.log ((mixLaw w (poissonRows pts h)).pmf y)) := by
  let q := mixLaw w (poissonRows pts h)
  have hq := poissonOutput_pos pts h w j hw hx
  apply poisson_crossEntropy_summable_of_log_bound
    (C := |pts j - Real.log (w.pmf j)| + |Real.log (pts j)| + 1) hx'
  intro y
  have hdom : w.pmf j * poissonTrans 0 (pts j) y ≤ q.pmf y :=
    Finset.single_le_sum (fun i _ => mul_nonneg (w.nonneg i) (poisson_nonneg (h i) y))
      (Finset.mem_univ j)
  have hlog := Real.log_le_log (mul_pos hw (poisson_pos hx y)) hdom
  rw [Real.log_mul hw.ne' (poisson_pos hx y).ne', poisson_log hx] at hlog
  rw [abs_of_nonpos (Real.log_nonpos (hq y).le (q.le_one y))]
  have hy : 0 ≤ (y : ℝ) := by positivity
  have ha : 0 ≤ |pts j - Real.log (w.pmf j)| := abs_nonneg _
  have hb : 0 ≤ |Real.log (pts j)| := abs_nonneg _
  nlinarith [poissonLog_factorial_le_sq y, le_abs_self (pts j - Real.log (w.pmf j)),
    mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (pts j))) hy,
    mul_nonneg ha hy, mul_nonneg ha (sq_nonneg (y : ℝ)),
    mul_nonneg hb (sq_nonneg (y : ℝ))]

theorem exists_positive_atom_of_MI_pos {k : ℕ} (pts : Fin k → ℝ)
    (h : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k))
    (hMI : 0 < countableMI w (poissonRows pts h)) :
    ∃ i, 0 < w.pmf i ∧ 0 < pts i := by
  by_contra! hn
  have hzero (i : Fin k) (hi : w.pmf i ≠ 0) : pts i = 0 :=
    le_antisymm (hn i ((w.nonneg i).lt_of_ne' hi)) (h i)
  have hp (i : Fin k) (hi : w.pmf i ≠ 0) : poissonRows pts h i = poissonLaw 0 le_rfl := by
    unfold poissonRows
    congr 1
    exact hzero i hi
  have hmix : mixLaw w (poissonRows pts h) = poissonLaw 0 le_rfl := by
    have he : (mixLaw w (poissonRows pts h)).pmf = (poissonLaw 0 le_rfl).pmf := by
      funext y
      change (∑ i, w.pmf i * (poissonRows pts h i).pmf y) = _
      rw [show (∑ i, w.pmf i * (poissonRows pts h i).pmf y) =
          ∑ i, w.pmf i * (poissonLaw 0 le_rfl).pmf y from
        Finset.sum_congr rfl (fun i _ => by by_cases hi : w.pmf i = 0 <;> simp [hi, hp])]
      rw [← Finset.sum_mul, w.sum_one, one_mul]
    have law_ext (p q : CountableLaw) (hp : p.pmf = q.pmf) : p = q := by
      cases p
      cases q
      cases hp
      rfl
    exact law_ext _ _ he
  have he : (∑ i, w.pmf i * countableEntropy (poissonRows pts h i)) =
      countableEntropy (poissonLaw 0 le_rfl) := by
    rw [show (∑ i, w.pmf i * countableEntropy (poissonRows pts h i)) =
        ∑ i, w.pmf i * countableEntropy (poissonLaw 0 le_rfl) from
      Finset.sum_congr rfl (fun i _ => by by_cases hi : w.pmf i = 0 <;> simp [hi, hp])]
    rw [← Finset.sum_mul, w.sum_one, one_mul]
  simp only [countableMI, hmix, he, sub_self, lt_irrefl] at hMI

/-- Every peak-feasible row satisfies the information-radius inequality at an optimizer. -/
theorem poisson_relative_le_capacity_of_optimal {k : ℕ} (pts : Fin k → ℝ)
    (w : ProbDist (Fin k)) {A : ℝ} (h : ∀ i, 0 ≤ pts i ∧ pts i ≤ A)
    (hopt : dtpcDiscreteMI 0 k pts w = dtpcCapacity 0 A A)
    (hpos : 0 < dtpcCapacity 0 A A) {x : ℝ} (hx : 0 ≤ x) (hxA : x ≤ A) :
    countableRelativeEntropy (poissonTrans 0 x)
      (mixLaw w (poissonRows pts (fun i => (h i).1))).pmf ≤
      Real.log 2 * dtpcCapacity 0 A A := by
  let hp : ∀ i, 0 ≤ pts i := fun i => (h i).1
  have he : countableMI w (poissonRows pts hp) = Real.log 2 * dtpcCapacity 0 A A := by
    rw [countableMI_eq_frozen, hopt]
  obtain ⟨j, hw, hj⟩ := exists_positive_atom_of_MI_pos pts hp w
    (by rw [he]; exact mul_pos (Real.log_pos (by norm_num)) hpos)
  rw [← he]
  refine relativeEntropy_le_of_optimal w (poissonRows pts hp) (poissonLaw x hx)
    (poissonOutput_pos pts hp w j hw hj) (fun i => ?_) (?_) ?_
  · exact poissonOutput_crossEntropy_summable pts hp w j hw hj (hp i)
  · exact poissonOutput_crossEntropy_summable pts hp w j hw hj hx
  · intro t ht ht'
    let ps : Fin (k+1) → ℝ := Fin.lastCases x pts
    have hs (i : Fin (k+1)) : 0 ≤ ps i ∧ ps i ≤ A := by
      refine Fin.lastCases (motive := fun i => 0 ≤ ps i ∧ ps i ≤ A) ?_ (fun j => ?_) i
      · simpa [ps] using And.intro hx hxA
      · simpa [ps] using h j
    have hr : Fin.lastCases (poissonLaw x hx) (poissonRows pts hp) =
        poissonRows ps (fun i => (hs i).1) := by
      funext i
      refine Fin.lastCases (motive := fun i => Fin.lastCases
        (motive := fun _ => CountableLaw) (poissonLaw x hx) (poissonRows pts hp) i =
        poissonRows ps (fun i => (hs i).1) i) ?_ (fun j => ?_) i
      · simp [ps, poissonRows]
      · simp [ps, poissonRows]
    rw [hr, countableMI_eq_frozen, he]
    exact mul_le_mul_of_nonneg_left (frozen_feasible_le_capacity ps _ hs)
      (Real.log_pos (by norm_num)).le

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
