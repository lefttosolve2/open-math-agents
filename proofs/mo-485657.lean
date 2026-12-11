import OMAStatements.S_mo_485657
import Mathlib

-- Problem: mo-485657
-- Upstream: https://mathoverflow.net/questions/485657
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_485657

open OMA.S_mo_485657
open Filter
open scoped BigOperators Topology

lemma field_point_bot {D : Type*} [Field D] (P : ClosedPoint D) :
    P.val = ⊥ :=
  (Ideal.eq_bot_or_top P.val).resolve_right P.property.ne_top

lemma field_residue {D : Type*} [Field D] (P : ClosedPoint D) :
    residueSize P = Nat.card D := by
  unfold residueSize
  rw [field_point_bot P]
  exact Nat.card_congr (RingEquiv.quotientBot D).toEquiv

lemma field_factorial {D : Type*} [Field D] (n : ℕ) :
    bhargavaFactorial D n = 1 := by
  have hf : factorialIdeal D n = ⊤ := by
    simp only [factorialIdeal, field_point_bot, if_true, finprod_one]
    exact Ideal.one_eq_top
  unfold bhargavaFactorial
  rw [hf]
  let _ : Subsingleton (D ⧸ (⊤ : Ideal D)) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_unique

lemma field_coeff_nonneg {D : Type*} [Field D] (hD : Nat.card D = 2) (n : ℕ) :
    0 ≤ dirichletCoefficient D n := by
  unfold dirichletCoefficient
  apply finsum_nonneg
  intro P
  apply Finset.sum_nonneg
  intro k hk
  split_ifs
  · rw [field_residue P, hD]
    exact Real.log_nonneg (by norm_num)
  · rfl

lemma field_zeta {D : Type*} [Field D] (hD : Nat.card D = 2)
    {Z : ℂ → ℂ} (hZ : IsArithmeticZeta D Z) (s : ℂ) (hs : 1 < s.re) :
    Z s = (1 - (2 : ℂ) ^ (-s))⁻¹ := by
  classical
  let P : ClosedPoint D := ⟨⊥, Ideal.bot_isMaximal⟩
  have hP (Q : ClosedPoint D) : Q = P := Subtype.ext (field_point_bot Q)
  have hp := hasProd_single
    (f := fun Q : ClosedPoint D => (1 - (residueSize Q : ℂ) ^ (-s))⁻¹)
    P (fun Q hQ => (hQ (hP Q)).elim)
  simpa [field_residue, hD] using (hZ.2 s hs).unique hp

lemma zeta_order_nonpos {D : Type*} [Field D] (hD : Nat.card D = 2)
    {Z : ℂ → ℂ} (hZ : IsArithmeticZeta D Z) (s : ℂ) :
    (meromorphicOrderAt Z s).untopD 0 ≤ 0 := by
  let F : ℂ → ℂ := fun z => 1 - (2 : ℂ) ^ (-z)
  have hFa (z : ℂ) : AnalyticAt ℂ F z := by
    unfold F
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  have hFm : Meromorphic F := fun z => (hFa z).meromorphicAt
  have hFne (z : ℂ) (hz : 0 < z.re) : F z ≠ 0 := by
    intro h
    have hh : (2 : ℂ) ^ (-z) = 1 := by
      exact (sub_eq_zero.mp (show 1 - (2 : ℂ) ^ (-z) = 0 from h)).symm
    have hn : ‖(2 : ℂ) ^ (-z)‖ < 1 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simpa using hz)
    simp [hh] at hn
  let G : ℂ → ℂ := Z * F - (fun _ => 1)
  have hGm : Meromorphic G := (hZ.1.mul hFm).sub (Meromorphic.const 1)
  have hGzero (z : ℂ) (hz : 1 < z.re) : G z = 0 := by
    change Z z * F z - 1 = 0
    rw [field_zeta hD hZ z hz]
    change (F z)⁻¹ * F z - 1 = 0
    rw [inv_mul_cancel₀ (hFne z (by linarith)), sub_self]
  have hGtwo : meromorphicOrderAt G (2 : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    exact hGzero z hz
  have hGs : meromorphicOrderAt G s = ⊤ := by
    by_contra hn
    exact (hGm.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨s, hn⟩ 2) hGtwo
  have hprod : Z * F =ᶠ[𝓝[≠] s] (fun _ => (1 : ℂ)) := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hGs] with z hz
    exact sub_eq_zero.mp hz
  have horder := meromorphicOrderAt_congr hprod
  rw [meromorphicOrderAt_mul (hZ.1 s) (hFm s)] at horder
  simp only [meromorphicOrderAt_const, one_ne_zero, if_false] at horder
  have hnonneg := (hFa s).meromorphicOrderAt_nonneg
  have hzle : meromorphicOrderAt Z s ≤ 0 := by
    calc
      meromorphicOrderAt Z s = meromorphicOrderAt Z s + 0 := (add_zero _).symm
      _ ≤ meromorphicOrderAt Z s + meromorphicOrderAt F s := add_le_add_right hnonneg _
      _ = 0 := horder
  exact WithTop.untopD_le (a := 0) (by simpa using hzle)

lemma zeros_eq_zero {D : Type*} [Field D] (hD : Nat.card D = 2)
    {Z : ℂ → ℂ} (hZ : IsArithmeticZeta D Z) (n : ℕ) (T : ℝ) :
    zerosUpTo Z n T = 0 := by
  unfold zerosUpTo
  apply finsum_eq_zero_of_forall_eq_zero
  intro s
  simp [not_lt.mpr (zeta_order_nonpos hD hZ s)]

lemma formula_impossible {D : Type*} [Field D] [Subsingleton Dˣ] (hD : Nat.card D = 2)
    (Z : ℂ → ℂ) (S : ℕ → ℂ) (γD CD : ℝ)
    (hZ : IsArithmeticZeta D Z)
    (hS : ∀ n : ℕ, 0 < n → Tendsto (zerosUpTo Z n) atTop (𝓝 (S n))) :
    ¬ Tendsto (fun n : ℕ => (bhargavaFactorial D n : ℂ) /
        ((↑(Real.sqrt (2 * Real.pi * n) ^ rankDifference D) : ℂ) * (n : ℂ) ^ n *
          Complex.exp (↑(-(1 + γD - Real.eulerMascheroniConstant) * n +
            (dirichletCoefficient D n + CD) / 2) - S n))) atTop (𝓝 1) := by
  intro hlim
  have hrank : rankDifference D = 0 := by
    simp [rankDifference]
  have hS0 (n : ℕ) (hn : 0 < n) : S n = 0 := by
    refine tendsto_nhds_unique (hS n hn) ?_
    convert (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0)) using 1
    funext T
    exact zeros_eq_zero hD hZ n T
  let A : ℝ := 1 + γD - Real.eulerMascheroniConstant
  let R : ℕ → ℂ := fun n => (bhargavaFactorial D n : ℂ) /
        ((↑(Real.sqrt (2 * Real.pi * n) ^ rankDifference D) : ℂ) * (n : ℂ) ^ n *
          Complex.exp (↑(-A * n + (dirichletCoefficient D n + CD) / 2) - S n))
  have ht : Tendsto (fun n => ‖R n‖) atTop (𝓝 (1 : ℝ)) := by
    simpa only [R, A, norm_one] using hlim.norm
  have hnear : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ‖R n‖ :=
    ht.eventually_const_lt (by norm_num)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : ∀ᶠ n : ℕ in atTop, A + 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop _
  have hb : ∀ᶠ n : ℕ in atTop, Real.log 3 - CD / 2 ≤ (n : ℝ) :=
    hn.eventually_ge_atTop _
  have hp : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n, hnear', hl', hb', hp'⟩ :
      ∃ n : ℕ, (1 / 2 : ℝ) < ‖R n‖ ∧ A + 1 ≤ Real.log (n : ℝ) ∧
        Real.log 3 - CD / 2 ≤ (n : ℝ) ∧ 1 ≤ n :=
    (hnear.and (hl.and (hb.and hp))).exists
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : Real.log 3 ≤ (n : ℝ) * Real.log (n : ℝ) +
      (-A * n + (dirichletCoefficient D n + CD) / 2) := by
    have hh := mul_le_mul_of_nonneg_left hl' hnp.le
    have hc := field_coeff_nonneg hD n
    linarith
  have hd : (3 : ℝ) ≤ (n : ℝ) ^ n *
      Real.exp (-A * n + (dirichletCoefficient D n + CD) / 2) := by
    calc
      3 = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ) +
          (-A * n + (dirichletCoefficient D n + CD) / 2)) :=
        Real.exp_le_exp.mpr he
      _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hnp]
  have hRnorm : ‖R n‖ = 1 / ((n : ℝ) ^ n *
      Real.exp (-A * n + (dirichletCoefficient D n + CD) / 2)) := by
    simp [R, field_factorial, hrank, hS0 n (by omega : 0 < n),
      norm_pow, Complex.norm_exp]
  rw [hRnorm] at hnear'
  have hpos : 0 < (n : ℝ) ^ n * Real.exp (-A * n + (dirichletCoefficient D n + CD) / 2) :=
    lt_of_lt_of_le (by norm_num) hd
  have hh := (lt_div_iff₀ hpos).mp hnear'
  linarith

end OMA.Aux_mo_485657

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485657.main) := by
  intro h
  let D := ULift (ZMod 2)
  let _ : Field D := inferInstanceAs (Field (ULift (ZMod 2)))
  let _ : Algebra.FiniteType ℤ D := by
    apply Algebra.FiniteType.of_surjective (Algebra.ofId ℤ D)
    intro x
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (n := 2) x.down
    exact ⟨a, ULift.down_injective ha⟩
  let _ : Subsingleton Dˣ :=
    (Units.map_injective (f := (ULift.ringEquiv (R := ZMod 2)).toMonoidHom)
      ULift.ringEquiv.injective).subsingleton
  have hD : Nat.card D = 2 :=
    (Nat.card_congr (Equiv.ulift : D ≃ ZMod 2)).trans (Nat.card_zmod 2)
  obtain ⟨Z, S, γD, CD, hZ, hS, hlim⟩ := h D
  exact OMA.Aux_mo_485657.formula_impossible hD Z S γD CD hZ hS hlim
