import OMAStatements.S_mo_186260
namespace OMA.S_mo_186260

open MeasureTheory UnitAddTorus
open scoped ENNReal ComplexConjugate

variable {d : ℕ}

private lemma q0 {r : ℕ} {k : Frequency d} : k ∈ cube d r ↔ ‖k‖ ≤ (r : ℝ) := by
  rw [cube, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)]
  simp only [Finset.mem_Icc, Int.norm_eq_abs, abs_le]
  exact forall_congr' (fun i => by exact_mod_cast (Iff.rfl :
    (-(r : ℤ) ≤ k i ∧ k i ≤ (r : ℤ)) ↔ (-(r : ℤ) ≤ k i ∧ k i ≤ (r : ℤ))))

private lemma q1 (r : ℕ) : (cube d r).card = (2 * r + 1) ^ d := by
  rw [cube, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

private lemma q2 (S : Finset (Frequency d)) (f : Frequency d → ℂ) (k) :
    (frequencyPoly S f).coeff k = if k ∈ S then f k else 0 := by
  classical
  simp only [frequencyPoly, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']

private lemma q3 (m : ℕ) (k : Frequency d) : 0 ≤ bump m k := by
  exact Finset.prod_nonneg (fun i _ => Real.smoothTransition.nonneg _)

private lemma q4 (m : ℕ) (k : Frequency d) : bump m k ≤ 1 := by
  exact Finset.prod_le_one (fun i _ => Real.smoothTransition.nonneg _)
    (fun i _ => Real.smoothTransition.le_one _)

private lemma q5 (m : ℕ) (hm : 0 < m) (k : Frequency d) (hk : k ∈ cube d m) :
    bump m k = 1 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [cube, Fintype.mem_piFinset] at hk
  apply Finset.prod_eq_one
  intro i _
  have hi := Finset.mem_Icc.mp (hk i)
  have hi1 : -(m : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hi.1
  have hi2 : (k i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.2
  have h1 : -1 ≤ (k i : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmR, neg_one_mul]
    exact hi1
  have h2 : (k i : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hmR, one_mul]
    exact hi2
  apply Real.smoothTransition.one_of_one_le
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ (k i : ℝ) / (m : ℝ) + 1 by linarith)]

private lemma q6 (m : ℕ) (hm : 0 < m) :
    ((2 * m + 1) ^ d : ℕ) ≤ bumpMass d m := by
  classical
  rw [← q1 (d := d) m, bumpMass]
  calc
    ((cube d m).card : ℝ) = ∑ k ∈ cube d m, bump m k := by
      simp [Finset.sum_congr rfl (fun k hk => q5 m hm k hk)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => q0.mpr (by
        have := q0.mp hk
        push_cast
        linarith)) (fun k _ _ => q3 m k)

private lemma q7 (m : ℕ) (hm : 0 < m) : 0 < bumpMass d m := by
  exact lt_of_lt_of_le (by positivity) (q6 (d := d) m hm)

private noncomputable def character (d : ℕ) : Multiplicative (Frequency d) →* C(UnitAddTorus (Fin d), ℂ) where
  toFun k := mFourier k.toAdd
  map_one' := mFourier_zero
  map_mul' _ _ := ContinuousMap.ext fun _ => mFourier_add

private noncomputable def q8 (d : ℕ) :
    TrigPoly d →ₐ[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  AddMonoidAlgebra.lift ℂ _ _ (character d)

private lemma q9 (S : Finset (Frequency d)) (f : Frequency d → ℂ) :
    (frequencyPoly S f).coeff.support ⊆ S := by
  classical
  intro k hk
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hk) (by simp [q2, hn])

private noncomputable def qa (m : ℕ) (k : Frequency d) : ℝ :=
  ∑ l ∈ cube d (2 * m), if k - l ∈ cube d (6 * m) then bump m l else 0

private lemma qb (m : ℕ) (k : Frequency d) :
    (cutoff m).coeff k = ((qa m k / bumpMass d m : ℝ) : ℂ) := by
  classical
  rw [cutoff, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_mul_apply_right,
    Finsupp.sum_of_support_subset _ (q9 _ _)]
  · simp only [q2, smul_eq_mul, ← sub_eq_add_neg]
    have hsum :
        (∑ l ∈ cube d (2 * m), (if k - l ∈ cube d (6 * m) then (1 : ℂ) else 0) *
          (if l ∈ cube d (2 * m) then (bump m l : ℂ) else 0)) =
            (qa m k : ℂ) := by
      simp only [qa, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [if_pos hl]
      split_ifs <;> simp
    rw [hsum, Complex.ofReal_div, div_eq_mul_inv, mul_comm]
  · intro i hi
    simp

private lemma qc (m : ℕ) (k : Frequency d) :
    0 ≤ qa m k ∧ qa m k ≤ bumpMass d m := by
  classical
  constructor
  · apply Finset.sum_nonneg
    intro l hl
    split_ifs
    · exact q3 m l
    · exact le_rfl
  · apply Finset.sum_le_sum
    intro l hl
    split_ifs
    · exact le_rfl
    · exact q3 m l

private lemma qd (m : ℕ) (hm : 0 < m) (k : Frequency d) (hk : ‖k‖ ≤ 4 * (m : ℝ)) :
    (cutoff m).coeff k = 1 := by
  have hh (l : Frequency d) (hl : l ∈ cube d (2 * m)) : k - l ∈ cube d (6 * m) := by
    have hb := q0.mp hl
    apply q0.mpr
    push_cast at hb ⊢
    linarith [norm_sub_le k l]
  have he : qa m k = bumpMass d m :=
    Finset.sum_congr rfl (fun l hl => if_pos (hh l hl))
  rw [qb, he, div_self (q7 (d := d) m hm).ne', Complex.ofReal_one]

private lemma qe (m : ℕ) (k : Frequency d) (hk : (8 * (m : ℝ)) < ‖k‖) :
    (cutoff m).coeff k = 0 := by
  rw [qb, qa]
  have hh (l : Frequency d) (hl : l ∈ cube d (2 * m)) : k - l ∉ cube d (6 * m) := by
    intro hl'
    have ha := q0.mp hl
    have hb := q0.mp hl'
    have harr := norm_add_le (k - l) l
    rw [sub_add_cancel] at harr
    push_cast at ha hb
    linarith
  simp [Finset.sum_congr rfl (fun l hl => if_neg (hh l hl))]

private lemma qf (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (k : Frequency d) :
    ‖(cutoff m).coeff k - (cutoff n).coeff k‖ ≤ 1 := by
  have hr (r : ℕ) (hr : 0 < r) :
      0 ≤ qa r k / bumpMass d r ∧ qa r k / bumpMass d r ≤ 1 :=
    ⟨div_nonneg (qc r k).1 (q7 r hr).le,
     (div_le_one (q7 r hr)).mpr (qc r k).2⟩
  rw [qb, qb, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_le]
  have h₁ := hr m hm
  have h₂ := hr n hn
  constructor <;> linarith

private lemma qg (S : Finset (Frequency d)) (f : Frequency d → ℂ)
    (x : UnitAddTorus (Fin d)) :
    q8 d (frequencyPoly S f) x = ∑ k ∈ S, f k * mFourier k x := by
  simp [frequencyPoly, q8, character, smul_eq_mul]

private lemma qh (P : TrigPoly d) :
    (q8 d P).toLp 2 (torusMeasure d) ℂ =
      Finsupp.linearCombination ℂ (mFourierLp 2) P.coeff := by
  rw [q8, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul]
  rfl

private lemma qi (P : TrigPoly d) (k : Frequency d) :
    mFourierCoeff (q8 d P) k = P.coeff k := by
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, mFourierBasis.repr_apply_apply,
    coe_mFourierBasis]
  change inner ℂ (mFourierLp 2 k) ((q8 d P).toLp 2 (torusMeasure d) ℂ) = _
  rw [qh P]
  exact orthonormal_mFourier.inner_right_finsupp _ _

private lemma qj (P : TrigPoly d) :
    (∫ x, ‖q8 d P x‖ ^ 2 ∂torusMeasure d) =
      ∑ k ∈ P.coeff.support, ‖P.coeff k‖ ^ 2 := by
  let L := (q8 d P).toLp 2 (torusMeasure d) ℂ
  have h := hasSum_sq_mFourierCoeff (d := Fin d) L
  have hc (k : Frequency d) : mFourierCoeff L k = P.coeff k :=
    (mFourierCoeff_toLp (q8 d P) k).trans (qi P k)
  have hf := (h.congr_fun (fun k => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hc k).symm)).tsum_eq
  rw [tsum_eq_sum (s := P.coeff.support)] at hf
  · rw [hf]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (torusMeasure d) (q8 d P)] with x hx
    change ‖q8 d P x‖ ^ 2 = ‖L x‖ ^ 2
    rw [show L x = q8 d P x from hx]
  · intro k hk
    simp [Finsupp.notMem_support_iff.mp hk]

private lemma qk (S : Finset (Frequency d)) (f : Frequency d → ℂ) :
    (∫ x, ‖q8 d (frequencyPoly S f) x‖ ^ 2 ∂torusMeasure d) =
      ∑ k ∈ S, ‖f k‖ ^ 2 := by
  rw [qj]
  rw [Finset.sum_subset (q9 S f)]
  · exact Finset.sum_congr rfl fun k hk => by rw [q2, if_pos hk]
  · intro k hk hn
    simp [Finsupp.notMem_support_iff.mp hn]

private lemma ql {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin d) → E} (h : Continuous f) : Integrable f (torusMeasure d) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma qm (m : ℕ) (hm : 0 < m) :
    (∫ x, ‖q8 d (cutoff m) x‖ ∂torusMeasure d) ≤ (6 : ℝ) ^ d := by
  let D : C(UnitAddTorus (Fin d), ℂ) :=
    q8 d (frequencyPoly (cube d (6 * m)) (fun _ => 1))
  let B : C(UnitAddTorus (Fin d), ℂ) :=
    q8 d (frequencyPoly (cube d (2 * m)) (fun k => (bump m k : ℂ)))
  let M := bumpMass d m
  have hM : 0 < M := q7 m hm
  have hD : (∫ x, ‖D x‖ ^ 2 ∂torusMeasure d) = ((cube d (6 * m)).card : ℝ) := by
    dsimp [D]
    simp [qk]
  have hB : (∫ x, ‖B x‖ ^ 2 ∂torusMeasure d) ≤ M := by
    dsimp [B, M]
    rw [qk, bumpMass]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (q3 m k)]
    nlinarith [mul_nonneg (q3 m k) (sub_nonneg.mpr (q4 m k))]
  have hC : ((cube d (6 * m)).card : ℝ) ≤ (6 : ℝ) ^ d * M := by
    rw [q1]
    have hBase : (2 * (6 * (m : ℝ)) + 1) ≤ 6 * (2 * (m : ℝ) + 1) := by linarith
    have hPow : (2 * (6 * (m : ℝ)) + 1) ^ d ≤ (6 * (2 * (m : ℝ) + 1)) ^ d :=
      pow_le_pow_left₀ (by positivity) hBase _
    rw [mul_pow] at hPow
    push_cast
    apply hPow.trans
    gcongr
    exact_mod_cast q6 (d := d) m hm
  have hEval (x : UnitAddTorus (Fin d)) :
      ‖q8 d (cutoff m) x‖ = ‖D x‖ * ‖B x‖ / M := by
    rw [cutoff, map_smul, map_mul, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM.le]
    change M⁻¹ * ‖D x * B x‖ = _
    rw [norm_mul, div_eq_mul_inv, mul_comm]
  have hMono :
      (∫ x, ‖q8 d (cutoff m) x‖ ∂torusMeasure d) ≤
        ∫ x, (‖D x‖ ^ 2 + ‖B x‖ ^ 2) / (2 * M) ∂torusMeasure d := by
    refine integral_mono (ql (by fun_prop))
      (ql (by fun_prop)) ?_
    intro x
    change ‖q8 d (cutoff m) x‖ ≤ _
    rw [hEval x]
    calc
      _ ≤ ((‖D x‖ ^ 2 + ‖B x‖ ^ 2) / 2) / M :=
        (div_le_div_iff_of_pos_right hM).mpr (by nlinarith [sq_nonneg (‖D x‖ - ‖B x‖)])
      _ = _ := by ring
  apply hMono.trans
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_add (ql (by fun_prop))
    (ql (by fun_prop)), hD]
  rw [← div_eq_mul_inv]
  have h6 : 1 ≤ (6 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  apply (div_le_iff₀ (by positivity : 0 < 2 * M)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h6) hM.le]

private lemma qn (k : Frequency d) (x : UnitAddTorus (Fin d)) :
    ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

private lemma qo (k : Frequency d) (x y : UnitAddTorus (Fin d)) :
    mFourier k (x - y) = mFourier k x * mFourier (-k) y := by
  simp only [mFourier, ContinuousMap.coe_mk, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply,
    fourier_apply, smul_add, smul_neg, neg_smul, AddCircle.toCircle_add, Circle.coe_mul,
    Finset.prod_mul_distrib]

private lemma qp (m : ℕ) (a : Lp ℂ ∞ (torusMeasure d))
    (x : UnitAddTorus (Fin d)) :
    q8 d (low m a) x =
      ∫ y, q8 d (cutoff m) (x - y) * a y ∂torusMeasure d := by
  classical
  have hCut : frequencyPoly (cube d (8 * m)) (cutoff m).coeff = cutoff m := by
    ext k
    rw [q2]
    split_ifs with hk
    · rfl
    · symm
      apply qe
      have := lt_of_not_ge (q0.not.mp hk)
      exact_mod_cast this
  have hInt : Integrable (a : UnitAddTorus (Fin d) → ℂ) (torusMeasure d) :=
    (Lp.memLp a).integrable (by simp)
  have hMon (k : Frequency d) :
      Integrable (fun y => mFourier (-k) y * a y) (torusMeasure d) :=
    hInt.bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => (qn (-k) y).le))
  rw [← hCut, low, qg]
  simp only [qg, Finset.sum_mul, qo, mFourierCoeff, smul_eq_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    change (cutoff m).coeff k * (∫ y, mFourier (-k) y * a y ∂torusMeasure d) * mFourier k x = _
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by ring
  · intro k hk
    apply ((hMon k).const_mul ((cutoff m).coeff k * mFourier k x)).congr
    exact Filter.Eventually.of_forall fun y => by ring

private lemma qq (m : ℕ) (hm : 0 < m)
    (a : Lp ℂ ∞ (torusMeasure d)) (x : UnitAddTorus (Fin d)) :
    ‖q8 d (low m a) x‖ ≤ (6 : ℝ) ^ d * ‖a‖ := by
  let K := q8 d (cutoff m)
  have hA : ∀ᵐ y ∂torusMeasure d, ‖a y‖ ≤ ‖a‖ := by
    simpa only [Lp.norm_def, lpNorm, if_pos (Lp.memLp a).1] using ae_le_lpNorm_exponent_top (Lp.memLp a)
  have hInt :
      Integrable (fun y => ‖K (x - y) * a y‖) (torusMeasure d) :=
    ((ql (show Continuous (fun y => K (x - y)) by fun_prop)).mul_of_top_left
      (Lp.memLp a)).norm
  rw [qp]
  calc
    _ ≤ ∫ y, ‖K (x - y) * a y‖ ∂torusMeasure d := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖K (x - y)‖ * ‖a‖ ∂torusMeasure d := by
      apply integral_mono_ae hInt (ql (by fun_prop))
      filter_upwards [hA] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = (∫ y, ‖K y‖ ∂torusMeasure d) * ‖a‖ := by
      rw [integral_mul_const]
      have : ∀ _ : Fin d, (AddCircle.haarAddCircle : Measure UnitAddCircle).IsNegInvariant :=
        fun _ => inferInstance
      rw [integral_sub_left_eq_self (fun y => ‖K y‖) (torusMeasure d) x]
    _ ≤ _ := mul_le_mul_of_nonneg_right (qm m hm) (norm_nonneg _)

private lemma qr (j : ℕ) : 0 < scale j := by unfold scale; positivity

private lemma qs (a : Lp ℂ ∞ (torusMeasure d))
    (u : Frequency d → ℂ) (j : ℕ) :
    (∑ k ∈ (block a u j).coeff.support, ‖(block a u j).coeff k‖ ^ 2) ≤
      ((6 : ℝ) ^ d * ‖a‖) ^ 2 * ∑ k ∈ (high j u).coeff.support, ‖(high j u).coeff k‖ ^ 2 := by
  rw [← qj, ← qj]
  calc
    _ ≤ ∫ x, ((6 : ℝ) ^ d * ‖a‖) ^ 2 * ‖q8 d (high j u) x‖ ^ 2
        ∂torusMeasure d := by
      refine integral_mono (ql (by fun_prop))
        (ql (by fun_prop)) ?_
      intro x
      change ‖q8 d (block a u j) x‖ ^ 2 ≤
        ((6 : ℝ) ^ d * ‖a‖) ^ 2 * ‖q8 d (high j u) x‖ ^ 2
      rw [block, map_mul, ContinuousMap.mul_apply, norm_mul, mul_pow]
      gcongr
      exact qq (scale j) (qr j) a x
    _ = _ := integral_const_mul _ _

private lemma qt (d j : ℕ) : 0 < frequencyScale d j := by
  exact Nat.mul_pos (Nat.succ_pos _) (qr j)

private lemma qu (d j : ℕ) : (1 : ℝ) ≤ (frequencyScale d j : ℝ) := by
  exact_mod_cast qt d j

private lemma qv (d j : ℕ) : (scale j : ℝ) ≤ (frequencyScale d j : ℝ) := by
  rw [frequencyScale]
  push_cast
  exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d])

private def qw (j : ℕ) (k : Frequency d) : Prop :=
  (frequencyScale d j : ℝ) ≤ ‖k‖ ∧ ‖k‖ ≤ 256 * (frequencyScale d j : ℝ)

private lemma qx (m : ℕ) (a : Lp ℂ ∞ (torusMeasure d)) {k : Frequency d}
    (hk : k ∈ (low m a).coeff.support) : ‖k‖ ≤ 8 * (m : ℝ) := by
  have h := q0.mp (q9 _ _ hk)
  exact_mod_cast h

private lemma qy (j : ℕ) (u : Frequency d → ℂ) {k : Frequency d}
    (hk : k ∈ (high j u).coeff.support) :
    32 * (frequencyScale d j : ℝ) < ‖k‖ ∧ ‖k‖ ≤ 128 * (frequencyScale d j : ℝ) := by
  have hu := q0.mp (q9 _ _ hk)
  constructor
  · by_contra! h
    have hLarge : ‖k‖ ≤ 4 * ((16 * frequencyScale d j : ℕ) : ℝ) := by
      push_cast
      linarith [qu d j]
    have hSmall : ‖k‖ ≤ 4 * ((8 * frequencyScale d j : ℕ) : ℝ) := by
      push_cast
      linarith only [h]
    apply (Finsupp.mem_support_iff.mp hk)
    unfold high
    rw [q2]
    split_ifs
    · rw [qd _ (by have := qt d j; positivity) k hLarge,
        qd _ (by have := qt d j; positivity) k hSmall,
        sub_self, zero_mul]
    · rfl
  · exact_mod_cast hu

private lemma qz (j : ℕ) (u : Frequency d → ℂ) {k : Frequency d}
    (hk : k ∈ (high j u).coeff.support) : qw j k := by
  obtain ⟨hl, hu⟩ := qy j u hk
  have := qu d j
  exact ⟨by linarith, by linarith⟩

private lemma qA (j : ℕ) (u : Frequency d → ℂ) (k : Frequency d) :
    ‖(high j u).coeff k‖ ≤ ‖u k‖ := by
  unfold high
  rw [q2]
  split_ifs
  · rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    exact qf _ _ (by have := qt d j; positivity)
      (by have := qt d j; positivity) _
  · simp

private lemma qB (a : Lp ℂ ∞ (torusMeasure d)) (u : Frequency d → ℂ)
    (j : ℕ) {k : Frequency d} (hk : k ∈ (block a u j).coeff.support) : qw j k := by
  classical
  by_contra h
  apply (Finsupp.mem_support_iff.mp hk)
  rw [block, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro l hl
  rw [← sub_eq_neg_add]
  by_cases hkl : k - l ∈ (high j u).coeff.support
  · obtain ⟨hlo, hhi⟩ := qy j u hkl
    have hL := qx (scale j) a hl
    have hSep := qv d j
    have hSub := norm_sub_le k l
    have hAdd := norm_add_le (k - l) l
    rw [sub_add_cancel] at hAdd
    have := qu d j
    exact (h ⟨by linarith, by linarith⟩).elim
  · rw [Finsupp.notMem_support_iff.mp hkl, mul_zero]

open Classical in
private noncomputable def qC (k : Frequency d) : Finset ℕ :=
  (Finset.range (⌈‖k‖⌉₊ + 1)).filter (fun j => qw j k)

private lemma qD {k : Frequency d} {j : ℕ} : j ∈ qC k ↔ qw j k := by
  classical
  rw [qC, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply Nat.lt_succ_of_le
  have hj : (j : ℝ) ≤ (scale j : ℝ) := by exact_mod_cast j.lt_two_pow_self.le
  exact_mod_cast hj.trans ((qv d j).trans (h.1.trans (Nat.le_ceil ‖k‖)))

private lemma qE (k : Frequency d) : (qC k).card ≤ 9 := by
  classical
  by_cases h : (qC k).Nonempty
  · let j₀ := (qC k).min' h
    have h₀ : qw j₀ k := qD.mp (Finset.min'_mem _ _)
    have hs : qC k ⊆ Finset.Ico j₀ (j₀ + 9) := by
      intro j hj
      apply Finset.mem_Ico.mpr
      refine ⟨Finset.min'_le _ _ hj, ?_⟩
      by_contra! hle
      have hp : scale (j₀ + 9) ≤ scale j :=
        pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) hle
      have hp' : 512 * scale j₀ ≤ scale j := by
        simpa [scale, pow_add, Nat.mul_comm] using hp
      have hpow : (512 : ℝ) * (frequencyScale d j₀ : ℝ) ≤ (frequencyScale d j : ℝ) := by
        have hh : 512 * frequencyScale d j₀ ≤ frequencyScale d j := by
          unfold frequencyScale
          calc
            _ = (d + 1) * (512 * scale j₀) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hp'
        exact_mod_cast hh
      have h₁ := (qD.mp hj).1
      have := qu d j₀
      linarith [h₀.2]
    exact (Finset.card_le_card hs).trans (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private noncomputable def qF (s : ℝ) : ℝ := (257 : ℝ) ^ |2 * s|

private lemma qG (s : ℝ) : 0 < qF s := by
  unfold qF
  positivity

private lemma qH {x q : ℝ} (hx : 1 ≤ x) (hX : x ≤ 257) :
    x ^ q ≤ (257 : ℝ) ^ |q| := by
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    exact Real.rpow_le_rpow (by linarith) hX hq
  · calc
      _ ≤ (1 : ℝ) ^ q := Real.rpow_le_rpow_of_nonpos zero_lt_one hx hq
      _ ≤ _ := by rw [Real.one_rpow]; exact Real.one_le_rpow (by norm_num) (abs_nonneg _)

private lemma qI (s : ℝ) {j : ℕ} {k : Frequency d} (h : qw j k) :
    (1 + ‖k‖) ^ (2 * s) ≤ qF s * (frequencyScale d j : ℝ) ^ (2 * s) ∧
    (frequencyScale d j : ℝ) ^ (2 * s) ≤ qF s * (1 + ‖k‖) ^ (2 * s) := by
  let R : ℝ := frequencyScale d j
  let x : ℝ := (1 + ‖k‖) / R
  have hRone : 1 ≤ R := qu d j
  have hR : 0 < R := zero_lt_one.trans_le hRone
  have hLower : R ≤ ‖k‖ := h.1
  have hUpper : ‖k‖ ≤ 256 * R := h.2
  have hx : 1 ≤ x := by
    change 1 ≤ (1 + ‖k‖) / R
    apply (le_div_iff₀ hR).mpr
    rw [one_mul]
    exact hLower.trans (by linarith)
  have hX : x ≤ 257 := by
    change (1 + ‖k‖) / R ≤ 257
    apply (div_le_iff₀ hR).mpr
    linarith [hUpper]
  have heq : (1 + ‖k‖) ^ (2 * s) = R ^ (2 * s) * x ^ (2 * s) := by
    rw [← Real.mul_rpow hR.le (by linarith : 0 ≤ x)]
    have hxx : R * x = 1 + ‖k‖ := by dsimp [x]; field_simp
    rw [hxx]
  have hu : x ^ (2 * s) ≤ qF s := qH hx hX
  have hl : (x ^ (2 * s))⁻¹ ≤ qF s := by
    simpa only [Real.rpow_neg (by linarith : 0 ≤ x), abs_neg, qF] using
      (qH (q := -(2 * s)) hx hX)
  have hxpos : 0 < x ^ (2 * s) := Real.rpow_pos_of_pos (by linarith) _
  have hlow : 1 ≤ qF s * x ^ (2 * s) := by
    calc
      1 = (x ^ (2 * s))⁻¹ * x ^ (2 * s) := (inv_mul_cancel₀ hxpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hxpos.le
  rw [heq, mul_comm (qF s) (R ^ (2 * s)), ← mul_assoc,
    mul_comm (qF s) (R ^ (2 * s)), mul_assoc]
  constructor
  · exact mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hR.le _)
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hR.le _)

private lemma qJ (s : ℝ) (u : Frequency d → ℂ) (k : Frequency d) :
    0 ≤ energy s u k := by unfold energy; positivity

private lemma qK (s : ℝ) (a : Lp ℂ ∞ (torusMeasure d))
    (u : Frequency d → ℂ) (j : ℕ) :
    (∑ k ∈ (block a u j).coeff.support, energy s (block a u j).coeff k) ≤
      (qF s * ((6 : ℝ) ^ d * ‖a‖)) ^ 2 *
        ∑ k ∈ (high j u).coeff.support, energy s u k := by
  let Rq := (frequencyScale d j : ℝ) ^ (2 * s)
  let M := qF s
  let A := (6 : ℝ) ^ d * ‖a‖
  have hR : 0 ≤ Rq := by dsimp [Rq]; positivity
  have hM : 0 ≤ M := (qG s).le
  have hA : 0 ≤ A := by positivity
  have hpoint :
      Rq * (∑ k ∈ (high j u).coeff.support, ‖(high j u).coeff k‖ ^ 2) ≤
        M * ∑ k ∈ (high j u).coeff.support, energy s u k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hw : Rq ≤ M * (1 + ‖k‖) ^ (2 * s) := (qI s (qz j u hk)).2
    rw [energy, ← mul_assoc]
    exact mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) (qA j u k) 2)
      (by positivity) (mul_nonneg hM (by positivity))
  calc
    _ ≤ (M * Rq) * ∑ k ∈ (block a u j).coeff.support, ‖(block a u j).coeff k‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (qI s (qB a u j hk)).1 (sq_nonneg _)
    _ ≤ (M * Rq) * (A ^ 2 * ∑ k ∈ (high j u).coeff.support, ‖(high j u).coeff k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (qs a u j) (mul_nonneg hM hR)
    _ = (M * A ^ 2) * (Rq * ∑ k ∈ (high j u).coeff.support, ‖(high j u).coeff k‖ ^ 2) := by ring
    _ ≤ (M * A ^ 2) * (M * ∑ k ∈ (high j u).coeff.support, energy s u k) :=
      mul_le_mul_of_nonneg_left hpoint (by positivity)
    _ = _ := by change _ = (M * A) ^ 2 * _; ring

private lemma qL {α : Type*} (S T : Finset α) (f : α → ℝ)
    (hn : ∀ k, 0 ≤ f k) (hz : ∀ k, k ∉ T → f k = 0) :
    (∑ k ∈ S, f k) ≤ ∑ k ∈ T, f k := by
  classical
  calc
    _ = ∑ k ∈ S ∩ T, f k := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro k hk hnot
      exact hz k (fun ht => hnot (Finset.mem_inter.mpr ⟨hk, ht⟩))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun k _ _ => hn k)

private lemma qM (a : Lp ℂ ∞ (torusMeasure d))
    (u : Frequency d → ℂ) (k : Frequency d) :
    paraproduct a u k = ∑ j ∈ qC k, (block a u j).coeff k := by
  unfold paraproduct
  apply tsum_eq_sum
  intro j hj
  exact Finsupp.notMem_support_iff.mp (fun hk => hj (qD.mpr (qB a u j hk)))

private lemma qN (s : ℝ) (a : Lp ℂ ∞ (torusMeasure d))
    (u : Frequency d → ℂ) (k : Frequency d) :
    energy s (paraproduct a u) k ≤
      9 * ∑ j ∈ qC k, energy s (block a u j).coeff k := by
  have hc : ((qC k).card : ℝ) ≤ 9 := by exact_mod_cast qE k
  have hn :
      ‖paraproduct a u k‖ ^ 2 ≤
        9 * ∑ j ∈ qC k, ‖(block a u j).coeff k‖ ^ 2 := by
    rw [qM]
    calc
      _ ≤ (∑ j ∈ qC k, ‖(block a u j).coeff k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((qC k).card : ℝ) * ∑ j ∈ qC k, ‖(block a u j).coeff k‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  unfold energy
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

private lemma qO (s : ℝ) (u : Frequency d → ℂ) (hu : MemHs s u)
    (J : Finset ℕ) :
    (∑ j ∈ J, ∑ k ∈ (high j u).coeff.support, energy s u k) ≤ 9 * ∑' k, energy s u k := by
  classical
  let Q := J.biUnion (fun j => (high j u).coeff.support)
  have hSwap :
      (∑ j ∈ J, ∑ k ∈ (high j u).coeff.support, energy s u k) =
        ∑ k ∈ Q, ∑ j ∈ J, if k ∈ (high j u).coeff.support then energy s u k else 0 := by
    rw [Finset.sum_comm (s := Q)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter]
    refine ⟨fun hk => ⟨?_, hk⟩, And.right⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, hk⟩
  rw [hSwap]
  calc
    _ ≤ ∑ k ∈ Q, 9 * energy s u k := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (qJ s u k)
      exact_mod_cast (Finset.card_le_card (show
        J.filter (fun j => k ∈ (high j u).coeff.support) ⊆ qC k from fun j hj =>
          qD.mpr (qz j u (Finset.mem_filter.mp hj).2))).trans (qE k)
    _ = 9 * ∑ k ∈ Q, energy s u k := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hu.sum_le_tsum Q (fun k _ => qJ s u k)) (by norm_num)

private lemma qP (s : ℝ) (a : Lp ℂ ∞ (torusMeasure d))
    (u : Frequency d → ℂ) (hu : MemHs s u) (S : Finset (Frequency d)) :
    (∑ k ∈ S, energy s (paraproduct a u) k) ≤
      (9 * qF s * (6 : ℝ) ^ d * ‖a‖) ^ 2 * ∑' k, energy s u k := by
  classical
  let J := S.biUnion (fun k => qC k)
  let A := (qF s * ((6 : ℝ) ^ d * ‖a‖)) ^ 2
  calc
    _ ≤ ∑ k ∈ S, 9 * ∑ j ∈ J, energy s (block a u j).coeff k := by
      apply Finset.sum_le_sum
      intro k hk
      apply (qN s a u k).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_biUnion.mpr ⟨k, hk, hj⟩)
        (fun j _ _ => qJ s (block a u j).coeff k)
    _ = 9 * ∑ j ∈ J, ∑ k ∈ S, energy s (block a u j).coeff k := by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm (s := S)]
    _ ≤ 9 * ∑ j ∈ J, A * ∑ k ∈ (high j u).coeff.support, energy s u k := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j hj
      exact (qL S _ _ (qJ s _) (fun k hk => by
        simp [energy, Finsupp.notMem_support_iff.mp hk])).trans (qK s a u j)
    _ = (9 * A) * ∑ j ∈ J, ∑ k ∈ (high j u).coeff.support, energy s u k := by
      rw [← Finset.mul_sum, mul_assoc]
    _ ≤ (9 * A) * (9 * ∑' k, energy s u k) :=
      mul_le_mul_of_nonneg_left (qO s u hu J) (by dsimp [A]; positivity)
    _ = _ := by dsimp [A]; ring

end OMA.S_mo_186260

open MeasureTheory OMA.S_mo_186260

theorem OMA.solution : type_of% @OMA.S_mo_186260.main := by
  intro d s hd
  let C := 9 * qF s * (6 : ℝ) ^ d
  have hC : 0 < C := by
    dsimp [C]
    have := qG s
    positivity
  refine ⟨C, hC, ?_⟩
  intro a u hu
  have hn := qJ s (paraproduct a u)
  refine ⟨summable_of_sum_le hn (qP s a u hu), ?_⟩
  have h := Real.tsum_le_of_sum_le hn (qP s a u hu)
  have hIn : 0 ≤ ∑' k, energy s u k := tsum_nonneg (qJ s u)
  have hOut : 0 ≤ ∑' k, energy s (paraproduct a u) k := tsum_nonneg hn
  have hHom : hsNorm s (paraproduct a u) ≤ C * ‖a‖ * hsNorm s u := by
    apply le_of_sq_le_sq _ (by unfold hsNorm; positivity)
    rw [hsNorm, mul_pow, hsNorm, Real.sq_sqrt hOut, Real.sq_sqrt hIn]
    exact h
  exact hHom.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
