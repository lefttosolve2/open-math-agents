import OMAStatements.S_mo_509842

namespace BilinearEstimate
open OMA.S_mo_509842
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

private noncomputable def fourier (b : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  ∑ y, b y * ZMod.stdAddChar (x*y)

private theorem transpose (a b : ZMod q → ℂ) :
    (∑ x, a x * fourier b x) = ∑ y, b y * fourier a y := by
  unfold fourier
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm y x]
  ring

private theorem orthog (y : ZMod q) :
    ∑ x, ZMod.stdAddChar (y*x) = if y = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [h, AddChar.map_zero_eq_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

private theorem conj_char (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

private theorem parseval (b : ZMod q → ℝ) :
    (∑ x, ‖fourier (fun y => (b y : ℂ)) x‖^2) = q * ∑ y, (b y)^2 := by
  let c := fun y => (b y : ℂ)
  have hconj (x) : conj (fourier c x) = ZMod.dft c x := by
    simp [fourier, ZMod.dft_apply, c, conj_char, mul_comm]
  have hinv (y) : fourier (ZMod.dft c) y = q * c y := by
    have eqn := congrFun (ZMod.dft_dft c) (-y)
    rw [ZMod.dft_apply] at eqn
    simpa [fourier, smul_eq_mul, mul_comm] using eqn
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ x, ZMod.dft c x * fourier c x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← hconj, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      norm_cast
    _ = ∑ y, c y * fourier (ZMod.dft c) y := transpose _ _
    _ = _ := by simp_rw [hinv, Finset.mul_sum, c]; apply Finset.sum_congr rfl; intros; ring

private noncomputable def form (a b : ZMod q → ℝ) : ℂ :=
  ∑ x, (a x : ℂ) * fourier (fun y => (b y : ℂ)) x

private theorem bound (a b : ZMod q → ℝ) :
    ‖form a b‖^2 ≤ q * (∑ x, (a x)^2) * ∑ y, (b y)^2 := by
  let t x := ‖fourier (fun y => (b y : ℂ)) x‖
  have h : ‖form a b‖ ≤ ∑ x, |a x| * t x := by
    apply (norm_sum_le _ _).trans_eq
    simp [t, Real.norm_eq_abs]
  calc
    _ ≤ (∑ x, |a x| * t x)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ (∑ x, |a x|^2) * ∑ x, t x ^2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp [t, sq_abs, parseval]; ring

private theorem grouped {M N : ℕ} (u : Fin M → ZMod q) (v : Fin N → ZMod q) :
    bilinearSum u v = form (frequencies u) (frequencies v) := by
  have regroup {L : ℕ} (w : Fin L → ZMod q) (f : ZMod q → ℂ) :
      (∑ x, (frequencies w x : ℂ) * f x) = ∑ i, f (w i) := by
    unfold frequencies
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul, apply_ite]
  unfold form bilinearSum
  rw [regroup]
  simp only [fourier, regroup v]

private noncomputable def baseline (a : ZMod q → ℝ) (x : ZMod q) : ℝ :=
  (meanAway a) + (if x = 0 then a 0 - meanAway a else 0)

private theorem split_center (a : ZMod q → ℝ) (x : ZMod q) :
    centered a x = a x - baseline a x := by
  by_cases hx : x = 0 <;> simp [centered, baseline, hx]

private theorem zero_sum (hq : 1 < q) (a : ZMod q → ℝ) : ∑ x, centered a x = 0 := by
  simp_rw [split_center, baseline, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [meanAway]
  field_simp [show (q : ℝ) - 1 ≠ 0 by exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hq))]
  ring

private theorem baseline_eval (a b : ZMod q → ℝ) :
    form (baseline a) b = (mainTerm a b : ℂ) := by
  rw [form, transpose]
  have fb (y : ZMod q) :
      fourier (fun x => (baseline a x : ℂ)) y =
      (meanAway a : ℂ) * (if y = 0 then (q : ℂ) else 0) + ((a 0 : ℂ) - meanAway a) := by
    simp only [fourier, baseline, Complex.ofReal_add, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, orthog]
    simp [apply_ite, ite_mul, AddChar.map_zero_eq_one]
  simp_rw [fb, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold mainTerm
  push_cast
  simp [mul_ite]
  ring

private theorem subtract_left (a b c : ZMod q → ℝ) :
    form (fun x => a x - b x) c = form a c - form b c := by
  simp [form, sub_mul, Finset.sum_sub_distrib]

private theorem symmetric (a b : ZMod q → ℝ) : form a b = form b a := transpose _ _

private theorem remainder (hq : 1 < q) (a b : ZMod q → ℝ) :
    form a b - (mainTerm a b : ℂ) = form (centered a) (centered b) := by
  have za : form (baseline b) (centered a) = 0 := by
    rw [baseline_eval]
    rw [mainTerm, zero_sum hq]
    simp [centered]
  have h1 : form (centered a) b = form a b - (mainTerm a b : ℂ) := by
    rw [show centered a = fun x => a x - baseline a x from funext (split_center a),
      subtract_left, baseline_eval]
  rw [← h1, symmetric (centered a) (centered b),
    show centered b = fun x => b x - baseline b x from funext (split_center b),
    subtract_left, za, sub_zero, symmetric]

omit [NeZero q] in
private theorem interval_inj {L : ℕ} (hL : L ≤ q) (s : ZMod q) :
    Function.Injective (fun i : Fin L => s + (i.val : ZMod q)) := by
  intro i j h
  have e := congrArg ZMod.val (add_left_cancel h)
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hL),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hL)] using e

private theorem collision_bound {L : ℕ} (v : Fin L → ZMod q) (d : ℕ)
    (h : ∀ y, (Finset.univ.filter (fun j => v j = y)).card ≤ d) :
    (∑ y, (frequencies v y)^2) ≤ (d : ℝ) * L := by
  have cardeq y : frequencies v y = ((Finset.univ.filter (fun j => v j = y)).card : ℝ) := by
    simp [frequencies]
  have htotal : ∑ y, frequencies v y = L := by
    unfold frequencies
    rw [Finset.sum_comm]
    simp
  calc
    _ ≤ ∑ y, (d : ℝ) * frequencies v y := by
      apply Finset.sum_le_sum
      intro y _
      rw [sq, cardeq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h y) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, htotal]

theorem result : type_of% @OMA.S_mo_509842.main := by
  intro q _ hq M N m n P
  dsimp only
  rw [grouped]
  refine ⟨by rw [remainder hq]; exact bound _ _, bound _ _, ?_⟩
  intro hprime hM hN hd
  let : Fact q.Prime := ⟨hprime⟩
  let u (i : Fin M) := m + (i.val : ZMod q)
  let w (j : Fin N) := n + (j.val : ZMod q)
  let v (j : Fin N) := P.eval (w j)
  have h1 := collision_bound u 1 (fun x => by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact interval_inj hM m ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  have h2 := collision_bound v P.natDegree (fun y => by
    have ne : P - Polynomial.C y ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h] at hd
      simp at hd
    calc
      _ ≤ (P - Polynomial.C y).roots.toFinset.card := by
        apply Finset.card_le_card_of_injOn w _ (interval_inj hN n).injOn
        intro j hj
        have he : P.eval (w j) = y := (Finset.mem_filter.mp hj).2
        simp [Polynomial.mem_roots ne, Polynomial.IsRoot, he]
      _ ≤ _ := (Multiset.toFinset_card_le _).trans
        (Polynomial.natDegree_sub_C (p := P) (a := y) ▸ (P - Polynomial.C y).card_roots'))
  have hb := bound (frequencies u) (frequencies v)
  simp only [Nat.cast_one, one_mul] at h1
  calc
    _ ≤ _ := hb
    _ ≤ (q : ℝ) * M * ((P.natDegree : ℝ) * N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

end BilinearEstimate

theorem OMA.solution : type_of% @OMA.S_mo_509842.main := BilinearEstimate.result
