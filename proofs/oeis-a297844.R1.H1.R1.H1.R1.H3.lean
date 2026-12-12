import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1

-- Credit: @para1lel. Parent reduction by @EN1AK.
/-
For s^5 = 33/32 interpolate s^x on the nodes 5i and 5i+1. The leading coefficient
gives a signed linear form Q*s-P. After multiplying by the common denominator,
0 < Q*s-P ≤ 1/(80*15^n) and Q ≤ 4*1056^n. Taking n = floor(log_15 p)
forces 0 < r*Q-2*p*P < 1 for any solution with p ≥ 15.
-/
namespace FifthApprox
noncomputable section
open Finset

def nodes (n : ℕ) : Finset ℕ :=
  (range (n+1)).image (fun i => 5*i) ∪ (range (n+1)).image (fun i => 5*i+1)

def den (S : Finset ℕ) (i : ℕ) : ℝ := ∏ j ∈ S.erase i, ((i : ℝ) - j)

def w (n : ℕ) : ℝ := ∏ j ∈ range n, ((5*((j:ℝ)+1)-1)*(5*((j:ℝ)+1)+1))

def fac (n k : ℕ) (a : ℝ) : ℝ :=
  (∏ j ∈ range k, (5*((n:ℝ)-j)+a)) / (5^k * k.factorial)

def b (n i : ℕ) (a : ℝ) : ℝ := fac n i a * fac n (n-i) (-a)

def scale (n : ℕ) : ℕ := 5^(n+n/4)

end
end FifthApprox

namespace FifthApprox
open Finset

private theorem rolle_exp_poly (m : ℕ) (p : Polynomial ℝ) (a b N : ℝ)
    (z : Fin (m+1) → ℝ) (hz : StrictMono z) (hN : ∀ i, z i ≤ N)
    (he : ∀ i, p.eval (z i) = Real.exp (z i * b) * a) :
    ∃ x ≤ N, ((Polynomial.derivative^[m]) p).eval x = Real.exp (x * b) * (b^m * a) := by
  induction m generalizing p a with
  | zero => exact ⟨z 0, hN 0, by simpa using he 0⟩
  | succ m ih =>
    let f := fun x : ℝ => p.eval x - Real.exp (x * b) * a
    let g := fun x : ℝ => (Polynomial.derivative p).eval x - Real.exp (x * b) * (b * a)
    have hd (x : ℝ) : HasDerivAt f (g x) x := by
      simpa only [f, g, id_eq, one_mul, mul_assoc, Pi.sub_def] using
        (p.hasDerivAt x).sub (((hasDerivAt_id x).mul_const b).exp.mul_const a)
    have hf (i) : f (z i) = 0 := sub_eq_zero.mpr (he i)
    have step (i : Fin (m+1)) : ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), g c = 0 :=
      exists_hasDerivAt_eq_zero (hz Fin.castSucc_lt_succ)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        ((hf _).trans (hf _).symm) (fun x _ => hd x)
    choose y hy hy' using step
    have hmono : StrictMono y := by
      intro i j hij
      exact (hy i).2.trans_le ((hz.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans
        (hy j).1.le)
    obtain ⟨x, hx, h⟩ := ih (Polynomial.derivative p) (b * a) y hmono
      (fun i => (hy i).2.le.trans (hN _)) (fun i => sub_eq_zero.mp (hy' i))
    exact ⟨x, hx, by rw [Function.iterate_succ_apply, h, pow_succ, mul_assoc (b^m)]⟩

theorem divided_exp (S : Finset ℕ) (m N : ℕ) (hcard : S.card = m+1)
    (hN : ∀ j ∈ S, j ≤ N) (s : ℝ) (hs : 1 < s) :
    0 < (∑ i ∈ S, s^i / den S i) ∧
    (∑ i ∈ S, s^i / den S i) * (m.factorial : ℝ) ≤ (Real.log s)^m * s^N := by
  let v := fun i : ℕ => (i : ℝ)
  let r := fun i : ℕ => s^i
  let p := Lagrange.interpolate S v r
  have hv : Set.InjOn v ↑S := Nat.cast_injective.injOn
  have hp : p.degree < ↑S.card := Lagrange.degree_interpolate_lt r hv
  have he (i : ℕ) (hi : i ∈ S) : p.eval (v i) = s^i :=
    Lagrange.eval_interpolate_at_node r hv hi
  let z := fun i => v (S.orderEmbOfFin hcard i)
  have hz : StrictMono z := fun _ _ h => Nat.cast_lt.mpr ((S.orderEmbOfFin hcard).strictMono h)
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨x, hx, h⟩ := rolle_exp_poly m p 1 (Real.log s) N z hz
    (fun i => Nat.cast_le.mpr (hN _ (S.orderEmbOfFin_mem hcard i))) (by
      intro i
      dsimp only [z]
      rw [he _ (S.orderEmbOfFin_mem hcard i)]
      simp only [v, Real.exp_nat_mul, Real.exp_log hs0, mul_one])
  have hm : m < S.card := by omega
  rw [Lagrange.eval_iterate_derivative_eq_sum hv hp hm x] at h
  simp only [hcard, tsub_self, powersetCard_zero, sum_singleton, prod_empty, mul_one] at h
  have heq : (∑ i ∈ S, s^i / den S i) * (m.factorial : ℝ) =
      (Real.log s)^m * Real.exp (x * Real.log s) := by
    rw [mul_comm, mul_comm ((Real.log s)^m), ← h]
    refine congrArg ((m.factorial : ℝ) * ·) (sum_congr rfl ?_)
    intro i hi
    rw [he i hi]
    rfl
  have hl := Real.log_pos hs
  constructor
  · apply pos_of_mul_pos_left _ (Nat.cast_nonneg (α := ℝ) m.factorial)
    rw [heq]
    exact mul_pos (pow_pos hl _) (Real.exp_pos _)
  · rw [heq]
    apply mul_le_mul_of_nonneg_left _ (pow_pos hl _).le
    simpa only [Real.exp_nat_mul, Real.exp_log hs0] using
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx hl.le)

end FifthApprox

namespace FifthApprox
open Finset

private def nodeProd (k : ℕ) (a : ℝ) : ℝ :=
  ∏ j ∈ range k, (5 * ((j : ℝ) + 1) + a)

private theorem fac_nodeProd (n k : ℕ) (a : ℝ) (hk : k ≤ n) :
    fac n k a * (nodeProd k 0 * nodeProd (n-k) a) = nodeProd n a := by
  have hzero : nodeProd k 0 = 5^k * k.factorial := by
    simp only [nodeProd, add_zero, prod_mul_distrib, prod_const, card_range,
      Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, hzero, fac, div_mul_cancel₀ _ (by positivity)]
  have hsplit := prod_range_add (fun j => 5 * ((j : ℝ) + 1) + a) (n-k) k
  rw [Nat.sub_add_cancel hk] at hsplit
  unfold nodeProd
  rw [hsplit, mul_comm, ← prod_range_reflect (fun j => 5 * ((n : ℝ) - j) + a) k]
  refine congrArg (_ * ·) (prod_congr rfl ?_)
  intro j hj
  replace hj := mem_range.mp hj
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hk]
  push_cast
  ring

private theorem den_nodeProd (n i d : ℕ) (s : ℝ) (hi : i ≤ n)
    (hd : (d = 0 ∧ s = -1) ∨ (d = 1 ∧ s = 1)) :
    den (nodes n) (5*i+d) =
      (nodeProd i 0 * nodeProd i s) * ((nodeProd (n-i) 0 * nodeProd (n-i) (-s)) * s) := by
  let diff := fun j : ℕ => if j ≠ 5*i+d then ((5*i+d : ℕ) : ℝ) - j else 1
  let F := fun j : ℕ => diff (5*j) * diff (5*j+1)
  have hmid : F i = s := by
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [F, diff]
  have hpair (j : ℕ) (hj : j ≠ i) :
      F j = (5 * ((i : ℝ) - j)) * (5 * ((i : ℝ) - j) + s) := by
    simp only [F, diff, if_pos (show 5*j ≠ 5*i+d by omega),
      if_pos (show 5*j+1 ≠ 5*i+d by omega)]
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> ring
  have hdisj : Disjoint ((range (n+1)).image (fun j => 5*j))
      ((range (n+1)).image (fun j => 5*j+1)) := by
    simp only [disjoint_left, mem_image]
    rintro _ ⟨j, _, rfl⟩ ⟨k, _, hk⟩
    omega
  rw [den, ← filter_ne', prod_filter]
  change ∏ j ∈ nodes n, diff j = _
  rw [nodes, prod_union hdisj, prod_image (by intro j _ k _ h; dsimp only at h; omega),
    prod_image (by intro j _ k _ h; dsimp only at h; omega), ← prod_mul_distrib]
  change ∏ j ∈ range (n+1), F j = _
  rw [show n+1 = i+(n-i+1) by omega, prod_range_add, prod_range_succ', add_zero,
    hmid, ← prod_range_reflect F i]
  congr 1
  · unfold nodeProd
    rw [← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro j hj
    replace hj := mem_range.mp hj
    rw [hpair _ (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · congr 1
    unfold nodeProd
    rw [← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro j _
    rw [hpair _ (by omega)]
    push_cast
    ring

private theorem den_node_ne_zero (S : Finset ℕ) (i : ℕ) : den S i ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
    (mem_erase.mp hj).1 (Nat.cast_injective h.symm)

theorem weights (n i : ℕ) (hi : i ≤ n) :
    w n / den (nodes n) (5*i) = -b n i 1 ∧ w n / den (nodes n) (5*i+1) = b n i (-1) := by
  have hw : w n = nodeProd n (-1) * nodeProd n 1 := by
    simp only [w, nodeProd, sub_eq_add_neg, prod_mul_distrib]
  constructor
  · have hd := den_nodeProd n i 0 (-1) hi (.inl ⟨rfl, rfl⟩)
    simp only [Nat.add_zero, neg_neg] at hd
    rw [div_eq_iff (den_node_ne_zero _ _), hd, hw, ← fac_nodeProd n i 1 hi,
      ← fac_nodeProd n (n-i) (-1) (Nat.sub_le ..), Nat.sub_sub_self hi, b]
    ring
  · rw [div_eq_iff (den_node_ne_zero _ _), den_nodeProd n i 1 1 hi (.inr ⟨rfl, rfl⟩),
      hw, ← fac_nodeProd n i (-1) hi, ← fac_nodeProd n (n-i) 1 (Nat.sub_le ..),
      Nat.sub_sub_self hi, b, neg_neg]
    ring

end FifthApprox

namespace FifthApprox
open Finset

private theorem fifth_prod_dvd (m k : ℕ) :
    k.factorial ∣ 5 ^ (k / 4) * ∏ j ∈ range k, (m + 5 * j) := by
  have h5 : Nat.Prime 5 := by decide
  let d := k.factorial.divMaxPow 5
  have h5d : ¬ 5 ∣ d := Nat.not_dvd_divMaxPow (by decide) k.factorial_ne_zero
  have : NeZero d := ⟨fun h => h5d (by rw [h]; exact dvd_zero _)⟩
  let r := ((5 : ZMod d)⁻¹ * m).val
  have hr : 5 * r ≡ m [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hu := ZMod.coe_mul_inv_eq_one 5 (h5.coprime_iff_not_dvd.mpr h5d)
    norm_num only [Nat.cast_ofNat] at hu
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ← mul_assoc, hu, one_mul]
  have hd : d ∣ k.factorial := ⟨_, (Nat.divMaxPow_mul_pow_padicValNat 5 k.factorial).symm⟩
  have hprod : d ∣ ∏ j ∈ range k, (m + 5 * j) := by
    have he : (∏ j ∈ range k, 5 * (r + j)) ≡ (∏ j ∈ range k, (m + 5 * j)) [MOD d] := by
      apply Nat.ModEq.prod
      intro j _
      rw [Nat.mul_add]
      exact hr.add (Nat.ModEq.refl _)
    apply (he.dvd_iff (dvd_refl d)).mp
    rw [prod_mul_distrib, ← Nat.ascFactorial_eq_prod_range]
    exact dvd_mul_of_dvd_right (hd.trans (Nat.factorial_dvd_ascFactorial r k)) _
  have hpad : padicValNat 5 k.factorial ≤ k / 4 := by
    rw [← Nat.factorization_def _ h5]
    exact Nat.factorization_factorial_le_div_pred h5 k
  calc
    k.factorial = 5 ^ padicValNat 5 k.factorial * d := by
      rw [mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat 5 k.factorial).symm
    _ ∣ _ := Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 hpad) hprod

private theorem fac_integral (n k : ℕ) (hk : k ≤ n) (a : ℝ) (ha : a = 1 ∨ a = -1) :
    ∃ z : ℕ, (z : ℝ) = 5 ^ (k + k / 4) * fac n k a := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℝ) = 5 + a := by
    rcases ha with rfl | rfl
    · exact ⟨6, by norm_num⟩
    · exact ⟨4, by norm_num⟩
  let m := 5 * (n - k) + t
  have he : (∏ j ∈ range k, (5 * ((n : ℝ) - j) + a)) =
      ((∏ j ∈ range k, (m + 5 * j) : ℕ) : ℝ) := by
    rw [← prod_range_reflect (fun j : ℕ => 5 * ((n : ℝ) - j) + a) k, Nat.cast_prod]
    apply prod_congr rfl
    intro j hj
    have hjk := mem_range.mp hj
    dsimp [m]
    rw [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, ht]
    push_cast
    ring
  obtain ⟨z, hz⟩ := fifth_prod_dvd m k
  refine ⟨z, ?_⟩
  have hz' := congrArg (Nat.cast : ℕ → ℝ) hz
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hz'
  rw [fac, he, ← mul_div_assoc, eq_div_iff (by positivity), pow_add,
    mul_assoc (5 ^ k : ℝ), hz']
  ring

theorem b_integral (n i : ℕ) (hi : i ≤ n) (a : ℝ) (ha : a = 1 ∨ a = -1) :
    ∃ z : ℕ, (z : ℝ) = (scale n : ℝ) * b n i a := by
  obtain ⟨u, hu⟩ := fac_integral n i hi a ha
  have ha' : -a = 1 ∨ -a = -1 := by rcases ha with rfl | rfl <;> simp
  obtain ⟨v, hv⟩ := fac_integral n (n - i) (Nat.sub_le _ _) (-a) ha'
  let r := n / 4 - (i / 4 + (n - i) / 4)
  have he : n + n / 4 = r + ((i + i / 4) + (n - i + (n - i) / 4)) := by
    dsimp [r]
    omega
  refine ⟨5 ^ r * (u * v), ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hu, hv, scale, Nat.cast_pow,
    Nat.cast_ofNat, b, he, pow_add _ r, pow_add _ (i + i / 4)]
  ring

end FifthApprox

namespace FifthApprox
open Finset

private theorem scale_bound (n : ℕ) : (scale n : ℝ) ≤ 8^n := by
  suffices h : scale n ≤ 8^n by exact_mod_cast h
  apply (Nat.pow_le_pow_iff_left (show 4 ≠ 0 by decide)).mp
  unfold scale
  rw [← pow_mul, ← pow_mul, mul_comm n 4, pow_mul (8 : ℕ)]
  calc
    _ ≤ 5 ^ (5*n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _

private theorem fac_range (n k : ℕ) (hk : k ≤ n) (a : ℝ) (ha : -1 ≤ a) (hu : a ≤ 1) :
    0 < fac n k a ∧ fac n k a ≤ ((n+1).choose k : ℝ) := by
  have hd : 0 < (5:ℝ)^k * k.factorial := by positivity
  have hpos : ∀ j ∈ range k, 0 < 5*((n:ℝ)-j)+a := by
    intro j hj
    have : (j : ℝ)+1 ≤ n := by exact_mod_cast (mem_range.mp hj).trans_le hk
    linarith
  refine ⟨div_pos (prod_pos hpos) hd, (div_le_iff₀ hd).mpr ?_⟩
  calc
    _ ≤ ∏ j ∈ range k, (5:ℝ) * ((↑(n+1-j) : ℝ)) := by
      apply prod_le_prod (fun i hi => (hpos i hi).le)
      intro j hj
      have hj' := (mem_range.mp hj).trans_le hk
      rw [Nat.cast_sub (by omega : j ≤ n+1), Nat.cast_add, Nat.cast_one]
      linarith
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, ← Nat.cast_prod,
        ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul]
      ring

noncomputable def approx (n : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), (scale n:ℝ) * b n i a * (33^i * 32^(n-i))

private theorem q_range (n : ℕ) : 0 < approx n (-1) ∧ approx n (-1) ≤ 4*1056^n := by
  have hs : 0 < (scale n : ℝ) := by unfold scale; positivity
  constructor
  · apply sum_pos _ (nonempty_range_iff.mpr (by omega))
    intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    have ha := (fac_range n i h (-1) (by norm_num) (by norm_num)).1
    have hb := (fac_range n (n-i) (by omega) (-(-1)) (by norm_num) (by norm_num)).1
    unfold b
    positivity
  · calc
      _ ≤ ∑ i ∈ range (n+1), (8^n * 2^(n+1) * 33^n : ℝ) * ((n+1).choose i : ℝ) := by
        apply sum_le_sum
        intro i hi
        have h := Nat.le_of_lt_succ (mem_range.mp hi)
        have ha := fac_range n i h (-1) (by norm_num) (by norm_num)
        have hb := fac_range n (n-i) (by omega) (-(-1)) (by norm_num) (by norm_num)
        have hp : (33:ℝ)^i * 32^(n-i) ≤ 33^n := by
          calc
            _ ≤ (33:ℝ)^i * 33^(n-i) := by gcongr; norm_num
            _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]
        have he : fac n (n-i) (-(-1)) ≤ 2^(n+1) :=
          hb.2.trans (by exact_mod_cast Nat.choose_le_two_pow (n+1) (n-i))
        have ha' := ha.1
        have hb' := hb.1
        unfold b
        rw [show (8:ℝ)^n * 2^(n+1) * 33^n * ((n+1).choose i : ℝ) =
            8^n * (((n+1).choose i : ℝ) * 2^(n+1)) * 33^n by ring]
        gcongr
        · exact scale_bound n
        · exact ha.2
      _ ≤ (8^n * 2^(n+1) * 33^n : ℝ) * 2^(n+1) := by
        rw [← mul_sum, ← Nat.cast_sum]
        gcongr
        have h : ∑ i ∈ range (n+1), (n+1).choose i ≤ 2^(n+1) := by
          rw [← Nat.sum_range_choose, sum_range_succ (n := n+1)]
          omega
        exact_mod_cast h
      _ = _ := by rw [pow_succ, show (1056:ℝ) = 8*2*33*2 by norm_num, mul_pow, mul_pow, mul_pow]; ring

private theorem w_range (n : ℕ) : 0 < w n ∧ w n ≤ (25/4)^n * (2*n+1).factorial := by
  induction n with
  | zero => norm_num [w]
  | succ n ih =>
    rw [show w (n+1) = w n * ((5*((n:ℝ)+1)-1)*(5*((n:ℝ)+1)+1)) by
          unfold w; rw [prod_range_succ]]
    have h₁ : 0 < (5*((n:ℝ)+1)-1)*(5*((n:ℝ)+1)+1) := by
      apply mul_pos _ (by positivity); linarith
    refine ⟨mul_pos ih.1 h₁, ?_⟩
    calc
      _ ≤ (25/4:ℝ)^n * (2*n+1).factorial *
          ((25/4:ℝ) * ((2*n:ℝ)+3) * (2*n+2)) := by
        exact mul_le_mul ih.2 (by nlinarith) h₁.le (by positivity)
      _ = _ := by
        rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, Nat.factorial_succ (2*n+1+1),
          Nat.factorial_succ (2*n+1), pow_succ]
        push_cast
        ring

private theorem error_bound (n : ℕ) (s D : ℝ) (hs : 1 < s) (h5 : s^5 = 33/32)
    (hD : D * (2*n+1).factorial ≤ (Real.log s)^(2*n+1) * s^(5*n+1)) :
    (scale n : ℝ) * 32^n * w n * D * 15^n ≤ 1/80 := by
  have hs0 : 0 < s := by linarith
  have hlog : Real.log s ≤ 1/160 := by
    have h := Real.log_le_sub_one_of_pos (pow_pos hs0 5)
    rw [Real.log_pow, h5] at h
    norm_num at h
    linarith
  have hs2 : s ≤ 2 := by
    by_contra! h
    have : (2:ℝ)^5 ≤ s^5 := by gcongr
    linarith
  have hD' : D ≤ (1/160:ℝ)^(2*n+1) * ((33/32)^n * 2) / (2*n+1).factorial := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (2*n+1).factorial)).mpr
    apply hD.trans
    rw [pow_succ s, pow_mul s, h5]
    have := Real.log_pos hs
    gcongr
  calc
    _ ≤ (scale n : ℝ) * 32^n * w n *
        ((1/160:ℝ)^(2*n+1) * ((33/32)^n * 2) / (2*n+1).factorial) * 15^n := by
      have := (w_range n).1
      gcongr
    _ ≤ 8^n * 32^n * ((25/4)^n * ((2*n+1).factorial : ℝ)) *
        ((1/160:ℝ)^(2*n+1) * ((33/32)^n * 2) / (2*n+1).factorial) * 15^n := by
      have := (w_range n).1
      gcongr
      · exact scale_bound n
      · exact (w_range n).2
    _ = (8*32*(25/4)*(1/160:ℝ)^2*(33/32)*15)^n * (1/80) := by
      rw [pow_succ (1/160:ℝ), pow_mul, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      have hf : (0:ℝ) < (2*n+1).factorial := by positivity
      field_simp
      norm_num
    _ ≤ _ := mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

end FifthApprox

namespace FifthApprox
open Finset

private theorem natural_approx (n : ℕ) (a : ℝ) (ha : a = 1 ∨ a = -1) :
    ∃ z : ℕ, (z : ℝ) = approx n a := by
  choose! f hf using fun i (hi : i ≤ n) => b_integral n i hi a ha
  refine ⟨∑ i ∈ range (n+1), f i * (33^i * 32^(n-i)), ?_⟩
  unfold approx
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_mul, hf i (Nat.le_of_lt_succ (mem_range.mp hi))]
  push_cast
  rfl

private theorem approx_error (n : ℕ) (s : ℝ) (hs : 1 < s) (h5 : s^5 = 33/32) :
    0 < s * approx n (-1) - approx n 1 ∧
      (s * approx n (-1) - approx n 1) * 15^n ≤ 1/80 := by
  have hd : Disjoint ((range (n+1)).image (fun i => 5*i))
      ((range (n+1)).image (fun i => 5*i+1)) := by
    simp only [disjoint_left, mem_image]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
    omega
  have h₀ : Set.InjOn (fun i : ℕ => 5*i) ↑(range (n+1)) := by
    intro i _ j _ h; dsimp only at h; omega
  have h₁ : Set.InjOn (fun i : ℕ => 5*i+1) ↑(range (n+1)) := by
    intro i _ j _ h; dsimp only at h; omega
  have hc : (nodes n).card = 2*n+1+1 := by
    rw [nodes, card_union_of_disjoint hd, card_image_of_injOn h₀, card_image_of_injOn h₁,
      card_range]
    omega
  have hN : ∀ i ∈ nodes n, i ≤ 5*n+1 := by
    simp only [nodes, mem_union, mem_image, mem_range]
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega
  have h := divided_exp (nodes n) (2*n+1) (5*n+1) hc hN s hs
  let D := ∑ i ∈ nodes n, s^i / den (nodes n) i
  have hlin : s * approx n (-1) - approx n 1 = (scale n:ℝ) * 32^n * w n * D := by
    have hp (i : ℕ) (hi : i ≤ n) : (32:ℝ)^n * s^(5*i) = 33^i * 32^(n-i) := by
      rw [pow_mul, h5, div_pow, ← Nat.add_sub_of_le hi, pow_add, Nat.add_sub_cancel_left]
      field_simp
    dsimp only [D]
    rw [show (∑ i ∈ nodes n, s^i / den (nodes n) i) =
        (∑ i ∈ range (n+1), s^(5*i) / den (nodes n) (5*i)) +
        ∑ i ∈ range (n+1), s^(5*i+1) / den (nodes n) (5*i+1) by
          conv => lhs; arg 1; unfold nodes
          rw [sum_union hd, sum_image h₀, sum_image h₁],
      ← sum_add_distrib, mul_sum, approx, approx, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hil := Nat.le_of_lt_succ (mem_range.mp hi)
    have hw := weights n i hil
    rw [← hp i hil, pow_succ, ← hw.2, ← neg_eq_iff_eq_neg.mpr hw.1]
    ring
  rw [hlin]
  have hscale : 0 < (scale n:ℝ) := by unfold scale; positivity
  exact ⟨mul_pos (mul_pos (mul_pos hscale (by positivity)) (w_range n).1) h.1,
    error_bound n s D hs h5 h.2⟩

end FifthApprox

namespace FifthApprox

private theorem real_gap (r p s : ℝ) (hp : 0 < p) (hr : 0 ≤ r) (hs : 1 < s)
    (h5 : s^5 = 33/32) (he : 33*(1+p^5) = r^5) :
    0 < r-2*p*s ∧ (r-2*p*s)*(2*p)^4 ≤ 33 := by
  have hs0 : 0 < s := by linarith
  have hp' : 0 < 2*p*s := by positivity
  have he' : r^5 = (2*p*s)^5 + 33 := by
    rw [mul_pow, h5, ← he]
    ring
  have hgt : 2*p*s < r := by
    apply (pow_lt_pow_iff_left₀ hp'.le hr (by decide : 5 ≠ 0)).mp
    linarith only [he']
  refine ⟨sub_pos.mpr hgt, ?_⟩
  have hle : 2*p ≤ 2*p*s := le_mul_of_one_le_right (by positivity) hs.le
  calc
    _ ≤ (r-2*p*s)*r^4 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hle.trans hgt.le) _) (sub_nonneg.mpr hgt.le)
    _ ≤ 33 := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le hgt.le 4) hp'.le
      linarith only [he', hh]

/-- A Padé approximant from below suffices because a putative solution is on the other side. -/
theorem no_fifth (p r : ℕ) (hp : 15 ≤ p) : 33 * (1 + p^5) ≠ r^5 := by
  intro he
  let n := Nat.log 15 p
  have hn : 1 ≤ n := Nat.log_pos (by decide) hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hl : (15:ℝ)^n ≤ p := by exact_mod_cast Nat.pow_log_le_self 15 (by omega : p ≠ 0)
  have hu : (p:ℝ) < 15^n * 15 := by
    rw [← pow_succ]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 15) p
  let s := (33/32:ℝ) ^ ((5:ℝ)⁻¹)
  have h5 : s^5 = 33/32 := by
    simpa only [Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (show (0:ℝ) ≤ 33/32 by norm_num) (by decide : (5:ℕ) ≠ 0)
  have hs : 1 < s := by
    have hsp : 0 ≤ s := by unfold s; positivity
    by_contra! h
    have := pow_le_pow_left₀ hsp h 5
    rw [h5] at this
    norm_num at this
  have hgap := real_gap r p s hp0 (by positivity) hs h5 (by exact_mod_cast he)
  obtain ⟨P,hP⟩ := natural_approx n 1 (.inl rfl)
  obtain ⟨Q,hQ⟩ := natural_approx n (-1) (.inr rfl)
  have hq := q_range n
  have herr := approx_error n s hs h5
  rw [← hQ] at hq herr
  rw [← hP] at herr
  have hsmall : 33*(Q:ℝ) ≤ 4*(p:ℝ)^4 := by
    have h33 : (33:ℝ) ≤ 33^n := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 33) hn
    calc
      _ ≤ 33^n * (4*1056^n : ℝ) := mul_le_mul h33 hq.2 hq.1.le (by positivity)
      _ = 4 * (33*1056:ℝ)^n := by rw [mul_pow]; ring
      _ ≤ 4 * ((15:ℝ)^4)^n := by gcongr; norm_num
      _ = 4 * ((15:ℝ)^n)^4 := by rw [← pow_mul, mul_comm 4 n, pow_mul]
      _ ≤ _ := by gcongr
  have ha : ((r:ℝ)-2*p*s)*Q ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left hsmall hgap.1.le
    linarith only [h, hgap.2]
  have hb : 2*(p:ℝ)*(s*Q-P) ≤ 3/8 := by
    have h := mul_le_mul_of_nonneg_right hu.le herr.1.le
    linarith only [h, herr.2]
  have hpos : 2*(p:ℝ)*P < (r:ℝ)*Q := by
    linarith only [mul_pos hgap.1 hq.1, mul_pos hp0 herr.1]
  have hnat : 2*p*P < r*Q := by exact_mod_cast hpos
  have hlow : 2*(p:ℝ)*P + 1 ≤ (r:ℝ)*Q := by exact_mod_cast (Nat.succ_le_of_lt hnat)
  linarith only [ha, hb, hlow]

end FifthApprox

theorem OMA.solution : OMA.R_oeis_a297844_R1_H1_R1_H1_R1.H3 := by
  intro p r _ _ hp
  exact FifthApprox.no_fifth p r (by omega)
