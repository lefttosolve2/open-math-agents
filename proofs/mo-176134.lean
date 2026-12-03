import OMAStatements.S_mo_176134
import Mathlib

namespace OMA.X_mo_176134

open OMA.S_mo_176134

lemma ptw (x : ℝ) : 1 + Real.cos (Real.pi * x) ≤ 5 * |x ^ 2 - 1| := by
  have key : ∀ y : ℝ, 0 ≤ y → 1 + Real.cos (Real.pi * y) ≤ 5 * |y ^ 2 - 1| := by
    intro y hy
    have h1 : Real.cos (Real.pi * y) = - Real.cos (Real.pi * (1 - y)) := by
      rw [show Real.pi * y = Real.pi - Real.pi * (1 - y) by ring, Real.cos_pi_sub]
    have h2 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * (1 - y))
    have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h3 : (1 - y) ^ 2 ≤ |y ^ 2 - 1| := by
      rcases le_total y 1 with h | h
      · rw [abs_of_nonpos (by nlinarith)]
        nlinarith
      · rw [abs_of_nonneg (by nlinarith)]
        nlinarith
    have h4 : 0 ≤ (1 - y) ^ 2 := sq_nonneg _
    have h5 : Real.pi ^ 2 * (1 - y) ^ 2 ≤ 10 * (1 - y) ^ 2 := mul_le_mul_of_nonneg_right hpi h4
    have h6 : (Real.pi * (1 - y)) ^ 2 = Real.pi ^ 2 * (1 - y) ^ 2 := by ring
    linarith
  rcases le_total 0 x with hx | hx
  · exact key x hx
  · have := key (-x) (by linarith)
    rwa [mul_neg, Real.cos_neg, neg_sq] at this

lemma Xsq (b : Bool) : X b ^ 2 = 1 := by cases b <;> simp [X]

lemma Xnot (b : Bool) : X (!b) = - X b := by cases b <;> simp [X]

lemma SN (N : ℕ) (ω : Fin N → Bool) : S N ω N = ∑ i, X (ω i) := by simp [S]

lemma cross (N : ℕ) (i j : Fin N) (hij : i ≠ j) :
    ∑ ω : Fin N → Bool, X (ω i) * X (ω j) = 0 := by
  let fl : (Fin N → Bool) → (Fin N → Bool) := fun ω => Function.update ω i (!ω i)
  have hinv : Function.Involutive fl := by
    intro ω
    simp [fl]
  have := Equiv.sum_comp hinv.toPerm (fun ω => X (ω i) * X (ω j))
  have hneg : ∀ ω, X (fl ω i) * X (fl ω j) = - (X (ω i) * X (ω j)) := by
    intro ω
    simp [fl, Function.update_of_ne hij.symm, Xnot]
  simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at this
  linarith

lemma sumsq (N : ℕ) : ∑ ω : Fin N → Bool, (∑ i, X (ω i)) ^ 2 = N * 2 ^ N := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ i : Fin N, ∑ ω : Fin N → Bool, ∑ j, X (ω i) * X (ω j) = 2 ^ N := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i (fun j _ hj => cross N i j (Ne.symm hj))
      (by simp)]
    simp [← sq, Xsq]
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp

lemma charf (N : ℕ) (t : ℝ) :
    ∑ ω : Fin N → Bool, Real.cos (t * ∑ i, X (ω i)) = (2 * Real.cos t) ^ N := by
  have hc : ∑ ω : Fin N → Bool, Complex.exp (((t * ∑ i, X (ω i) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.cos t) ^ N : ℝ) : ℂ) := by
    have e1 : ∀ ω : Fin N → Bool, Complex.exp (((t * ∑ i, X (ω i) : ℝ) : ℂ) * Complex.I) =
        ∏ i, Complex.exp (((t * X (ω i) : ℝ) : ℂ) * Complex.I) := by
      intro ω
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [e1]
    have := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
      (fun (_ : Fin N) b => Complex.exp (((t * X b : ℝ) : ℂ) * Complex.I))
    rw [Fintype.piFinset_univ] at this
    rw [this]
    have hb : ∑ b : Bool, Complex.exp (((t * X b : ℝ) : ℂ) * Complex.I) = 2 * Complex.cos t := by
      rw [Complex.two_cos]
      simp [X, Fintype.sum_bool, add_comm]
    rw [hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  have := congrArg Complex.re hc
  rw [Complex.re_sum] at this
  simp only [Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] at this
  exact this

end OMA.X_mo_176134

open OMA.X_mo_176134 OMA.S_mo_176134 in
theorem OMA.solution : type_of% @OMA.S_mo_176134.main := by
  have lower : ∀ N : ℕ, 4 ≤ N → (N : ℝ) / 5 ≤ M N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by
      have : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    have hES : E N (fun ω' => S N ω' N ^ 2) = N := by
      simp only [E, SN, sumsq]
      field_simp
    have hM : E N (fun ω => |S N ω N ^ 2 - N|) ≤ M N := by
      unfold M
      unfold E
      apply div_le_div_of_nonneg_right _ h2N.le
      apply Finset.sum_le_sum
      intro ω _
      have := Finset.le_sup' (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|)
        (Finset.mem_range.2 (Nat.lt_succ_self N))
      rw [hES] at this
      exact this
    set s := Real.sqrt N with hsdef
    have hs : 2 ≤ s := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
    have hs0 : 0 < s := by linarith
    have hss : s ^ 2 = N := Real.sq_sqrt hNpos.le
    have hpt : ∀ ω : Fin N → Bool, 1 + Real.cos ((Real.pi / s) * ∑ i, X (ω i)) ≤
        5 / N * |(∑ i, X (ω i)) ^ 2 - N| := by
      intro ω
      have := ptw ((∑ i, X (ω i)) / s)
      have e1 : Real.pi * ((∑ i, X (ω i)) / s) = (Real.pi / s) * ∑ i, X (ω i) := by ring
      have e2 : ((∑ i, X (ω i)) / s) ^ 2 - 1 = ((∑ i, X (ω i)) ^ 2 - N) / N := by
        rw [div_pow, hss]
        field_simp
      rw [e1, e2, abs_div, abs_of_pos hNpos] at this
      calc _ ≤ 5 * (|(∑ i, X (ω i)) ^ 2 - N| / N) := this
        _ = 5 / N * |(∑ i, X (ω i)) ^ 2 - N| := by ring
    have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ (Finset.univ : Finset (Fin N → Bool))) =>
      hpt ω)
    rw [Finset.sum_add_distrib, charf, ← Finset.mul_sum] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hcos : 0 ≤ Real.cos (Real.pi / s) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have : 0 ≤ Real.pi / s := div_nonneg Real.pi_pos.le hs0.le
        linarith [Real.pi_pos]
      · rw [div_le_div_iff₀ hs0 (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]
    have hpow : 0 ≤ (2 * Real.cos (Real.pi / s)) ^ N := pow_nonneg (by linarith) N
    refine le_trans ?_ hM
    unfold E
    simp only [SN]
    rw [le_div_iff₀ h2N]
    have hk : (2 : ℝ) ^ N ≤ 5 / N * ∑ ω : Fin N → Bool, |(∑ i, X (ω i)) ^ 2 - N| := by
      push_cast at hsum
      linarith
    calc (N : ℝ) / 5 * 2 ^ N ≤ N / 5 * (5 / N * ∑ ω : Fin N → Bool, |(∑ i, X (ω i)) ^ 2 - N|) := by
          gcongr
      _ = ∑ ω : Fin N → Bool, |(∑ i, X (ω i)) ^ 2 - N| := by
          field_simp
  refine ⟨lower, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (25 * C ^ 2 + 4)
  have hk4 : 4 ≤ k := by
    have : (4 : ℝ) < k := by nlinarith [sq_nonneg C]
    exact_mod_cast this.le
  have h1 := lower k hk4
  have h2 := hC k
  have hkpos : (0 : ℝ) < k := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hr : Real.sqrt k ^ 2 = k := Real.sq_sqrt hkpos.le
  have hr0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hkpos
  have h3 : Real.sqrt k ≤ 5 * C := by nlinarith
  nlinarith [mul_self_le_mul_self hr0.le h3]
