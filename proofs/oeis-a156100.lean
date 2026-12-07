import OMAStatements.S_oeis_a156100
import Mathlib.Tactic

open OMA.S_oeis_a156100 Filter Topology Finset

private abbrev area (n : ℕ) := n^2/4

private lemma areaAdd (a b : ℕ) : area a + area b ≤ area (a+b) := by
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  nlinarith only [Nat.div_mul_le_self (a^2) 4, Nat.div_mul_le_self (b^2) 4, Nat.zero_le (a*b)]

private lemma blocksBound (L : List ℕ) :
    (L.map partWeight).prod * 2^L.length ≤ 2^L.sum := by
  induction L with
  | nil => decide
  | cons k L ih =>
    have h : partWeight k*2 ≤ 2^k := by
      simp only [partWeight]; split_ifs with h h <;> first | subst k; decide | simp
    simpa [pow_add, pow_succ, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul h ih

private lemma weightBound {n} (c : Composition n) : weight c ≤ 2^area n := by
  have le := c.length_le
  have h : (c.blocks.map partWeight).prod ≤ 2^(n-c.length) := by
    apply Nat.le_of_mul_le_mul_right (c:=2^c.length) _ (by positivity)
    simpa [←pow_add,Nat.sub_add_cancel le] using blocksBound c.blocks
  unfold weight
  calc
    _ ≤ (2^(n-c.length))^c.length := Nat.pow_le_pow_left h _
    _ = _ := (pow_mul _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      have e := Nat.sub_add_cancel le
      have q : ∀ a b : ℕ, a*b*4 ≤ (a+b)^2 := by
        intro a b
        exact_mod_cast (show (a:ℤ)*b*4 ≤ ((a:ℤ)+b)^2 by nlinarith [sq_nonneg ((a:ℤ)-b)])
      simpa [e] using q (n-c.length) c.length

private lemma witness (n : ℕ) : ∃ c : Composition n, weight c = 2^area n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨⟨List.replicate k 2,by simp,by simp [mul_comm]⟩,?_⟩
    simp [weight,partWeight,Composition.length,area,←pow_mul,show (2*k)^2=4*(k*k) by ring]
  · refine ⟨⟨1::List.replicate k 2,by simp,by simp [mul_comm,add_comm]⟩,?_⟩
    simp [weight,partWeight,Composition.length,area,←pow_mul,show (2*k+1)^2=k*(k+1)*4+1 by ring]; omega

private lemma logNonneg (n : ℕ) : 0 ≤ logCoeff n :=
  sum_nonneg (fun _ _ => by positivity)

private lemma prodNonneg (L : List ℕ) : 0 ≤ (L.map logCoeff).prod :=
  List.prod_nonneg (by simpa using fun i (_ : i ∈ L) => logNonneg i)

private lemma sumBound {n} {f : Composition n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c, f c ≤ B) : ∑ c, f c ≤ 2^n * B := by
  calc
    _ ≤ ∑ _c : Composition n, B := sum_le_sum (fun c _ => h c)
    _ = 2^(n-1)*B := by simp [composition_card]
    _ ≤ _ := by gcongr <;> norm_num

private lemma logUpper (n : ℕ) : logCoeff n ≤ (2:ℝ)^n*2^area n := by
  apply sumBound (by positivity)
  intro c
  by_cases h : c.length = 0
  · simp [h]
  · exact (div_le_self (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero h)).trans
      (by exact_mod_cast weightBound c)

private lemma outerBound (L : List ℕ) : (L.map logCoeff).prod ≤ (2:ℝ)^L.sum*2^area L.sum := by
  induction L with
  | nil => norm_num [area]
  | cons k L ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    calc
      _ ≤ _ := mul_le_mul (logUpper k) ih (prodNonneg L) (by positivity)
      _ = (2:ℝ)^(k+L.sum)*2^(area k+area L.sum) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := by gcongr <;> first | apply areaAdd | norm_num

private lemma bounds (n : ℕ) (hn : 0<n) :
    (2:ℝ)^area n ≤ (2:ℝ)^n*term n ∧ term n ≤ (4:ℝ)^n*2^area n ∧ 0 ≤ term n := by
  classical
  let d : Composition n := ⟨[n],by simpa using hn,by simp⟩
  have one : logCoeff n ≤ term n := by
    have h := single_le_sum (f:=fun c : Composition n =>
      (c.blocks.map logCoeff).prod/(c.length.factorial:ℝ))
      (fun c _ => div_nonneg (prodNonneg _) (by positivity)) (mem_univ d)
    simpa [d,Composition.length,term] using h
  refine ⟨?_,?_,(logNonneg n).trans one⟩
  · obtain ⟨c,hc⟩ := witness n
    have p : (0:ℝ)<c.length := by exact_mod_cast c.length_pos_of_pos hn
    have s : (weight c:ℝ)/c.length ≤ logCoeff n :=
      single_le_sum (f:=fun d : Composition n => (weight d:ℝ)/d.length)
        (fun _ _ => by positivity) (mem_univ c)
    have w : (2:ℝ)^area n = weight c := by exact_mod_cast hc.symm
    rw [w]
    calc
      _ ≤ term n * c.length := (div_le_iff₀ p).mp (s.trans one)
      _ ≤ term n * 2^n := by
        gcongr
        · exact (logNonneg n).trans one
        · exact_mod_cast c.length_le.trans Nat.lt_two_pow_self.le
      _ = _ := mul_comm _ _
  · calc
      _ ≤ (2:ℝ)^n*(2^n*2^area n) := by
        apply sumBound (by positivity)
        intro c
        exact (div_le_self (prodNonneg _) (by exact_mod_cast Nat.factorial_pos c.length)).trans
          (by simpa using outerBound c.blocks)
      _ = _ := by rw [←mul_assoc,←mul_pow]; norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a156100.main := by
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have low := ((Real.continuous_const_rpow (by norm_num : (2:ℝ)≠0)).continuousAt.tendsto.comp
    (((tendsto_const_nhds (x:=(1:ℝ)/4)).sub (inv.pow 2)).sub inv))
  have high := ((Real.continuous_const_rpow (by norm_num : (4:ℝ)≠0)).continuousAt.tendsto.comp inv).mul_const
    ((2:ℝ)^((1:ℝ)/4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [zero_pow (by decide : 2 ≠ 0),sub_zero,Function.comp_def] using low)
    (by simpa only [Function.comp_def,Real.rpow_zero,one_mul] using high)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨lo,_,_⟩ := bounds n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have base : (2:ℝ)^((area n:ℝ)-n) ≤ term n := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, div_le_iff₀ (by positivity)]
      simpa [mul_comm] using lo
    have h := Real.rpow_le_rpow (by positivity) base (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at h
    apply le_trans _ h
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have rem : n^2 < (area n+1)*4 := by unfold area; omega
    have r : (n:ℝ)^2 < ((area n:ℝ)+1)*4 := by exact_mod_cast rem
    change 1/4-(1/(n:ℝ))^2-1/n ≤ _
    field_simp [hp.ne']
    nlinarith only [r]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_,hi,nonneg⟩ := bounds n hn
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have h := Real.rpow_le_rpow nonneg hi (by positivity : (0:ℝ)≤1/(n:ℝ)^2)
    rw [Real.mul_rpow (by positivity) (by positivity),
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4),
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at h
    rw [show (n:ℝ)*(1/(n:ℝ)^2)=1/n by field_simp] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have rem : area n*4 ≤ n^2 := Nat.div_mul_le_self _ _
    have r : (area n:ℝ)*4 ≤ (n:ℝ)^2 := by exact_mod_cast rem
    field_simp [hp.ne']
    linarith
