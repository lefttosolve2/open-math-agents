import OMAStatements.S_mo_484256

namespace OMA.S_mo_484256
open Real Filter Finset
noncomputable section

private lemma g_nonneg (n : ℤ) : 0 ≤ gauss n := (Real.exp_pos _).le

private lemma g_natBound (n : ℕ) : gauss n ≤ (1/4 : ℝ)^n := by
  have hn : (n : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  have he : Real.exp (-π) ≤ 1/4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.pi_gt_three, Real.add_one_le_exp π])
  calc
    _ ≤ Real.exp ((n : ℝ)*(-π)) := by
      rw [gauss, Int.cast_natCast, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hn Real.pi_pos.le]
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he n

private lemma g_sum : HasSum gauss theta := by
  have h : Summable (fun n : ℕ => gauss n) :=
    Summable.of_nonneg_of_le (fun _ => g_nonneg _) g_natBound
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  apply Summable.hasSum
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨h, by simpa [gauss] using h⟩

private lemma lattice_sum (d : ℕ) :
    HasSum (fun v : Fin d → ℤ => Real.exp (-π * (squareNorm v : ℝ))) (theta^d) := by
  induction d with
  | zero =>
    classical
    simp [squareNorm]
  | succ d ih =>
    rw [pow_succ']
    apply (Equiv.hasSum_iff (Fin.consEquiv (fun _ : Fin (d+1) => ℤ))).mp
    have hs := g_sum.mul ih (g_sum.summable.mul_of_nonneg ih.summable g_nonneg
      (fun _ => (Real.exp_pos _).le))
    apply hs.congr_fun
    rintro ⟨a,v⟩
    symm
    change gauss a * Real.exp (-π * (squareNorm v : ℝ)) =
      Real.exp (-π * (squareNorm (Fin.cons a v : Fin (d+1) → ℤ) : ℝ))
    have ha : ((a.natAbs : ℝ)^2) = (a:ℝ)^2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [show squareNorm (Fin.cons a v : Fin (d+1) → ℤ) = a.natAbs^2+squareNorm v by
      simp [squareNorm, Fin.sum_univ_succ], Nat.cast_add, Nat.cast_pow, ha,
      mul_add, Real.exp_add]
    rfl

private lemma rep_sum (d : ℕ) : HasSum (series d) (theta^d) := by
  apply ((lattice_sum d).tsum_fiberwise squareNorm).congr_fun
  intro n
  change ↑(Nat.card {v : Fin d → ℤ // squareNorm v = n}) * Real.exp (-π * n) =
    ∑' v : {v : Fin d → ℤ // squareNorm v = n}, Real.exp (-π * (squareNorm v.val : ℝ))
  rw [← nsmul_eq_mul, ← tsum_const]
  apply tsum_congr
  intro v
  rw [v.property]

private lemma rep_finite (d n : ℕ) : Finite {v : Fin d → ℤ // squareNorm v = n} := by
  by_contra hi
  let _ : Infinite {v : Fin d → ℤ // squareNorm v = n} := ⟨hi⟩
  have hs := (lattice_sum d).summable.subtype (fun v => squareNorm v = n)
  have hc : Summable (fun _ : {v : Fin d → ℤ // squareNorm v = n} =>
      Real.exp (-π * n)) := by
    apply hs.congr
    intro v
    simp only [Function.comp_apply, v.property]
  exact (Real.exp_pos _).ne' ((summable_const_iff _).mp hc)

private lemma arith_form {theta : ℝ} (h : theta = Real.Gamma (1/4)/(Real.sqrt 2*π^(3/4 : ℝ))) :
    A = π^3 / 16 * theta^9 - (3*π/8)*theta ∧ B = π * (1-theta/2) := by
  let u := π^(3/4 : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have hs : 0 < Real.sqrt 2 := by positivity
  have hf : Real.Gamma (1/4) = theta * (Real.sqrt 2*u) :=
    ((eq_div_iff (mul_pos hs hu).ne').mp h).symm
  have hp : π^(15/4 : ℝ) = u * π^3 := by
    unfold u
    rw [show (15/4 : ℝ) = 3/4+(3:ℕ) by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_natCast]
  have hu8 : u^8 = π^6 := by
    unfold u
    rw [← Real.rpow_mul_natCast Real.pi_pos.le]
    norm_num
  have hs8 : Real.sqrt 2 ^ 8 = 16 := by
    rw [show 8 = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · rw [A, hp, hf, mul_pow, mul_pow, hs8, hu8]
    field_simp
    ring
  · rw [B, hf]
    change π * (1 - theta*(Real.sqrt 2*u)/(2*Real.sqrt 2*u)) = _
    field_simp


private lemma Gamma_aux {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    s * Real.Gamma s ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Set.Ioi 0 from by norm_num)
    (show (2:ℝ) ∈ Set.Ioi 0 from by norm_num) (sub_nonneg.mpr hu.le) hs.le (sub_add_cancel _ _)
  have h₂ : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  simp only [smul_eq_mul, h₂, Real.Gamma_one, mul_one, sub_add_cancel] at h
  rw [show 1-s+s*2=s+1 by ring, Real.Gamma_add_one hs.ne'] at h
  exact h

private lemma gamma_bounds :
    3/4 * Real.sqrt 2 * π ≤ Real.Gamma (1/4) ∧ Real.Gamma (1/4) ≤ 4 := by
  have h₁ := Gamma_aux (s := 1/4) (by norm_num) (by norm_num)
  have h₂ := Gamma_aux (s := 3/4) (by norm_num) (by norm_num)
  have hp := Real.Gamma_pos_of_pos (s := 1/4) (by norm_num)
  have he : Real.Gamma (1/4) * Real.Gamma (3/4) = Real.sqrt 2 * π := by
    have hr := Real.Gamma_mul_Gamma_one_sub (1/4)
    rw [show (1:ℝ)-1/4 = 3/4 by norm_num, show π*(1/4) = π/4 by ring,
      Real.sin_pi_div_four] at hr
    rw [hr]
    apply (div_eq_iff (by positivity)).mpr
    nlinarith [congrArg (fun u : ℝ => u*π) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₂ hp.le]
  · linarith

private lemma pos : 0 < A ∧ 0 < B ∧ B < π := by
  obtain ⟨hL,hU⟩ := gamma_bounds
  have hp := Real.pi_gt_three
  have hp4 : 81 < π^4 := by
    rw [show (81 : ℝ) = 3^4 by norm_num]
    exact pow_lt_pow_left₀ hp (by norm_num) (by decide : 4 ≠ 0)
  have hg := Real.Gamma_pos_of_pos (s := 1/4) (by norm_num)
  have h₁ : 96 * π^4 < Real.Gamma (1/4)^8 := by
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by positivity) hL 8)
    have he : Real.sqrt 2 ^ 8 = 16 := by
      rw [show 8 = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [mul_pow, mul_pow, he]
    nlinarith [mul_lt_mul_of_pos_right hp4 (by positivity : 0 < π^4)]
  have hw : 4 < 2*Real.sqrt 2*π^(3/4 : ℝ) := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by positivity) h 4
    rw [mul_pow, mul_pow, show Real.sqrt 2 ^ 4 = 4 by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num, ← Real.rpow_mul_natCast Real.pi_pos.le] at hh
    norm_num at hh
    nlinarith [pow_lt_pow_left₀ hp (by norm_num) (by decide : 3 ≠ 0)]
  have h₂ : Real.Gamma (1/4)/(2*Real.sqrt 2*π^(3/4 : ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (hU.trans_lt hw)
  refine ⟨div_pos (mul_pos hg (sub_pos.mpr h₁)) (by positivity),
    mul_pos Real.pi_pos (sub_pos.mpr h₂), ?_⟩
  rw [B]
  exact mul_lt_of_lt_one_right Real.pi_pos (sub_lt_self _ (by positivity))

private lemma recovery_at_pi :
    128 * (π - B)^9 = (4*A + 3*(π - B)) * π^6 := by
  let theta := Real.Gamma (1/4)/(Real.sqrt 2*π^(3/4 : ℝ))
  obtain ⟨ha,hb⟩ := arith_form (theta := theta) rfl
  rw [ha, show π-B = π*theta/2 by rw [hb]; ring]
  ring

private lemma reduced {x a b : ℝ} (hb : 0 < b) (hx : b < x)
    (he : 128*(x-b)^9 = (4*a+3*(x-b))*x^6) :
    128 * (x-b)^2 * ((x-b)/x)^6 = 3 + 4*a/(x-b) := by
  have h₁ : 0 < x := hb.trans hx
  have h₂ : 0 < x-b := sub_pos.mpr hx
  rw [div_pow]
  field_simp
  linarith only [he]

private lemma no_two {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : b < x)
    (hy : b < y) (he : 128*(x-b)^9 = (4*a+3*(x-b))*x^6)
    (hf : 128*(y-b)^9 = (4*a+3*(y-b))*y^6) : ¬ x < y := by
  intro hxy
  have hx₀ := hb.trans hx
  have hy₀ := hb.trans hy
  have hx' := sub_pos.mpr hx
  have hy' := sub_pos.mpr hy
  have h₁ : (x-b)/x ≤ (y-b)/y := by
    rw [div_le_div_iff₀ hx₀ hy₀]
    nlinarith
  have h₂ : 128 * (x-b)^2 * ((x-b)/x)^6 ≤ 128 * (y-b)^2 * ((y-b)/y)^6 := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.le
        (sub_le_sub_right hxy.le b) 2) (by norm_num))
      (pow_le_pow_left₀ (by positivity) h₁ 6) (by positivity) (by positivity)
  rw [reduced hb hx he, reduced hb hy hf] at h₂
  exact (not_le.mpr (add_lt_add_right (div_lt_div_of_pos_left (by positivity : 0 < 4*a)
    hx' (sub_lt_sub_right hxy b)) 3)) h₂

open Polynomial in
private lemma alg_root (K : Subfield ℝ)
    (ha : IsAlgebraic K A) (hb : IsAlgebraic K B) : IsAlgebraic K π := by
  let L := algebraicClosure K ℝ
  let a : L := ⟨A, mem_algebraicClosure_iff.mpr ha⟩
  let b : L := ⟨B, mem_algebraicClosure_iff.mpr hb⟩
  let p : L[X] := 128 * (X - C b)^9 - (4 * C a + 3*(X-C b))*X^6
  have hx : algebraMap L ℝ a = A := rfl
  have hy : algebraMap L ℝ b = B := rfl
  have ev (x : ℝ) : aeval x p = 128*(x-B)^9 - (4*A+3*(x-B))*x^6 := by
    unfold p
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, aeval_C, aeval_X, hx, hy]
  have hn : p ≠ 0 := by
    intro he
    have hh := ev 0
    have hb' := pos.2.1.ne'
    rw [he, map_zero] at hh
    simp [hb'] at hh
  have hl : IsAlgebraic L π := ⟨p, hn, by rw [ev, recovery_at_pi, sub_self]⟩
  exact hl.restrictScalars K

private lemma div_alg {K : Subfield ℝ} {x y : ℝ}
    (hx : IsAlgebraic K x) (hy : IsAlgebraic K y) : IsAlgebraic K (x/y) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure K ℝ).div_mem
    (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr hy))

private lemma alg_pair (K : Subfield ℝ) :
    (IsAlgebraic K A ∧ IsAlgebraic K B) ↔
      (IsAlgebraic K π ∧ IsAlgebraic K (Real.Gamma (1/4))) := by
  have h2 : IsAlgebraic K (2 : ℝ) := by simpa using (isAlgebraic_natCast (R := K) (A := ℝ) 2)
  have hr : IsAlgebraic K (Real.sqrt 2) := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [Real.sq_sqrt (by norm_num)]
    exact h2
  have hu (hp : IsAlgebraic K π) : IsAlgebraic K (π^(3/4 : ℝ)) := by
    apply IsAlgebraic.of_pow (by decide : 0 < 4)
    rw [← Real.rpow_mul_natCast Real.pi_pos.le]
    norm_num
    exact hp.pow 3
  have h1 : IsAlgebraic K (1 : ℝ) := isAlgebraic_one
  constructor
  · rintro ⟨ha,hb⟩
    have hp := alg_root K ha hb
    have he : Real.Gamma (1/4) = (1 - B / π) * (2*Real.sqrt 2*π^(3/4 : ℝ)) := by
      rw [B]
      field_simp
      ring
    refine ⟨hp, ?_⟩
    rw [he]
    exact (h1.sub (div_alg hb hp)).mul ((h2.mul hr).mul (hu hp))
  · rintro ⟨hp,hg⟩
    have h96 : IsAlgebraic K (96 : ℝ) := by
      simpa using (isAlgebraic_natCast (R := K) (A := ℝ) 96)
    have h256 : IsAlgebraic K (256 : ℝ) := by
      simpa using (isAlgebraic_natCast (R := K) (A := ℝ) 256)
    have h15 : IsAlgebraic K (π^(15/4 : ℝ)) := by
      rw [show (15/4 : ℝ) = 3/4+(3:ℕ) by norm_num, Real.rpow_add Real.pi_pos,
        Real.rpow_natCast]
      exact (hu hp).mul (hp.pow 3)
    exact ⟨div_alg (hg.mul ((hg.pow 8).sub (h96.mul (hp.pow 4)))) ((h256.mul hr).mul h15),
      hp.mul (h1.sub (div_alg hg ((h2.mul hr).mul (hu hp))))⟩

end
end OMA.S_mo_484256

open OMA.S_mo_484256 Real in
theorem OMA.solution : type_of% @OMA.S_mo_484256.main := by
  obtain ⟨ha,hb,hπ⟩ := pos
  refine ⟨rep_finite, rep_sum, ?_, ha, hb, hπ, ?_, alg_pair⟩
  · intro h
    have eqt (d : ℕ) : thetaSeries d = theta^d := (rep_sum d).tsum_eq
    rw [eqt, eqt, pow_one]
    exact arith_form (theta := theta) h
  · intro x hx
    constructor
    · intro he
      exact le_antisymm (le_of_not_gt (no_two ha hb hπ hx recovery_at_pi he))
        (le_of_not_gt (no_two ha hb hx hπ he recovery_at_pi))
    · rintro rfl
      exact recovery_at_pi
