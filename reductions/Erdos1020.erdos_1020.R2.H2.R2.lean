import OMAReductions.R_Erdos1020_erdos_1020_R2

-- Reduction Erdos1020.erdos_1020.R2.H2.R2 of step Erdos1020.erdos_1020.R2.H2
-- Credit: @jaredsaintaubin
/-!
# Stability and restrictions at the first star point

Write s = k-1 and d = n-rk. The first positive star point has 4d ≥ s.
Deleting matched edges keeps d constant and preserves star dominance.
These facts follow from elementary comparisons of normalized binomial products.

Take a strict violation with the least possible matching parameter, and
maximize cardinality and shift. Every matching of t edges leaves at most
the smaller star bound on its complement. In the other direction, deleting
any t vertices must leave at least s-t+1 disjoint edges, for 0 < t < s.

H1 is a uniform stability bound for all ranks and matching parameters in a
fixed interval of host sizes. H2 asks for approximate centers in the
remaining inverse problem, under both sets of simultaneous constraints.
The R2 rank argument by @aptimass extends the first point along the star side.
-/

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

lemma power_upper (r : ℕ) (x : ℚ) (hx : 0 ≤ x) (hr : r*x ≤ 2/5) :
    (2-r*x)*(1+x)^r ≤ 2+r*x := by
  induction r with
  | zero => norm_num
  | succ n ih =>
    push_cast at hr ⊢
    have hnx : (n:ℚ)*x ≤ 2/5 := by nlinarith
    have h0 : (0:ℚ) < 2-n*x := by linarith
    have hc : 0 ≤ (2-((n:ℚ)+1)*x)*(1+x) :=
      mul_nonneg (by linarith) (by positivity)
    rw [pow_succ]
    apply le_of_mul_le_mul_left _ h0
    calc
      _ = (2-((n:ℚ)+1)*x)*(1+x) * ((2-n*x)*(1+x)^n) := by ring
      _ ≤ (2-((n:ℚ)+1)*x)*(1+x)*(2+n*x) := mul_le_mul_of_nonneg_left (ih hnx) hc
      _ ≤ (2-(n:ℚ)*x)*(2+(n+1)*x) := by
        have h : (0:ℚ) ≤ 2*x^2+n*((n:ℚ)+1)*x^3 := by positivity
        linarith only [h]

lemma power_lower_step (r : ℕ) (hr : 3 ≤ r) (x : ℚ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    (1-x/r)^r ≤ (1-x/((r:ℚ)+1))^(r+1) := by
  have h : (3:ℚ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < (r:ℚ) := by linarith
  have hu : 0 < (r:ℚ)-x := by linarith
  have hv : 0 < 1-x/r := sub_pos.mpr ((div_lt_one hpos).mpr (by linarith))
  let y : ℚ := x/(((r:ℚ)+1)*(r-x))
  have hy : 0 ≤ y := by unfold y; positivity
  have hid : 1-x/((r:ℚ)+1) = (1-x/r)*(1+y) := by
    unfold y
    field_simp
    ring
  have hh : 1 ≤ (1+r*y)*(1-x/((r:ℚ)+1)) := by
    unfold y
    field_simp
    nlinarith [sq_nonneg x]
  have he : 0 < 1-x/((r:ℚ)+1) := by rw [hid]; positivity
  rw [pow_succ, show (1-x/((r:ℚ)+1))^r = (1-x/r)^r*(1+y)^r by rw [hid,mul_pow]]
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    (hh.trans (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith : -2 ≤ y) r) he.le))

lemma power_lower (r : ℕ) (hr : 3 ≤ r) (v : ℚ) (hv : 0 ≤ v) (hu : v ≤ 2/5) :
    5*v/4 < (1-(1-v)/r)^r := by
  induction r, hr using Nat.le_induction with
  | base =>
    norm_num
    have h : 0 ≤ (v-2/5)^2*(v+34/5) := by positivity
    linarith only [h,hu]
  | succ r hr ih =>
    apply ih.trans_le
    push_cast
    exact power_lower_step r hr (1-v) (by linarith) (by linarith)

lemma choose_product (m r : ℕ) (hm : 0 < m) :
    (∏ i ∈ range r, ((m:ℚ)+i)) = (r.factorial:ℚ)*((m+r-1).choose r:ℚ) := by
  have h : (∏ i ∈ range r, (m+i)) = r.factorial*(m+r-1).choose r := by
    rw [← Nat.ascFactorial_eq_prod_range]
    conv => lhs; arg 1; rw [show m = (m-1)+1 by omega]
    rw [Nat.ascFactorial_eq_factorial_mul_choose, show m-1+r = m+r-1 by omega]
  exact_mod_cast h

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

lemma shift_product (a b r : ℕ) (ha : 0 < a) (hb : 0 < b)
    (x : ℚ) (hx : (a:ℚ)+x = b) :
    (∏ i ∈ range r, (1+x/((a:ℚ)+i))) * ((a+r-1).choose r:ℚ)
      = ((b+r-1).choose r:ℚ) := by
  have hp : 0 < (r.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos _
  apply mul_left_cancel₀ hp.ne'
  rw [mul_left_comm, ← choose_product a r ha, ← choose_product b r hb, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hi : 0 < (a:ℚ)+i := by positivity
  rw [add_mul,one_mul,div_mul_cancel₀ _ hi.ne']
  linarith only [hx]

lemma star_iff_product (r s q : ℕ) (hr : 3 ≤ r) (hs : 1 ≤ s) (hq : 1 ≤ q) :
    ((r*(s+1)-1).choose r ≤ (r*(s+1)-1+q).choose r -
      (r*(s+1)-1+q-s).choose r) ↔
    (∏ i ∈ range r, (1+((q:ℚ)-s)/((r:ℚ)*s+i))) ≤
      (∏ i ∈ range r, (1+(q:ℚ)/((r:ℚ)*s+i))) - 1 := by
  have hts : s ≤ r*s := Nat.le_mul_of_pos_left _ (by omega)
  have hp : 0 < r*s := by omega
  have hb : 0 < r*s+q-s := by omega
  have hA := shift_product (r*s) (r*s+q) r hp (by omega) (q:ℚ) (by push_cast; rfl)
  have hB := shift_product (r*s) (r*s+q-s) r hp hb ((q:ℚ)-s) (by
    rw [Nat.cast_sub (by omega : s ≤ r*s+q), Nat.cast_add]; ring)
  rw [Nat.cast_mul] at hA hB
  rw [Nat.mul_add, Nat.mul_one, show r*s+r-1+q = r*s+q+r-1 by omega,
    show r*s+q+r-1-s = r*s+q-s+r-1 by omega]
  have hm : 0 < ((r*s+r-1).choose r:ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ r*s+r-1)
  rw [← mul_le_mul_iff_left₀ hm, hB, sub_mul, hA, one_mul, le_sub_iff_add_le,
    add_comm ((r*s+q-s+r-1).choose r:ℚ)]
  have hmn := Nat.choose_le_choose r (show r*s+q-s+r-1 ≤ r*s+q+r-1 by omega)
  rw [Nat.le_sub_iff_add_le hmn]
  norm_cast

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

lemma star_quarter (r s d : ℕ) (hr : 3 ≤ r) (hs : 2 ≤ s) (hd : 1 ≤ d)
    (h : (r*(s+1)-1).choose r ≤ (r*(s+1)+d).choose r - (r*(s+1)+d-s).choose r) :
    s ≤ 4*d := by
  by_contra! hg
  let q := d+1
  have hq : 1 ≤ q := by unfold q; omega
  have hqs : 5*q ≤ 2*s := by unfold q; omega
  have hmul : 0 < r*(s+1) := by positivity
  rw [show r*(s+1)+d = r*(s+1)-1+q by unfold q; omega] at h
  have hAB := (star_iff_product r s q hr (by omega) hq).mp h
  have hr' : 3 ≤ (r:ℚ) := by exact_mod_cast hr
  have hr0 : 0 < (r:ℚ) := by linarith
  have hs0 : 0 < (s:ℚ) := by positivity
  let v := (q:ℚ)/s
  have hv : 0 ≤ v := by unfold v; positivity
  have hu : v ≤ 2/5 := by
    rw [show v = (q:ℚ)/s by rfl,div_le_iff₀ hs0]
    have hqs' : 5*(q:ℚ) ≤ 2*s := by exact_mod_cast hqs
    linarith
  have ha : (∏ i ∈ range r, (1+(q:ℚ)/((r:ℚ)*s+i))) ≤ (1+v/r)^r := by
    calc
      _ ≤ ∏ _i ∈ range r, (1+v/r) := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro i _
        apply add_le_add_right
        unfold v
        rw [show (q:ℚ)/s/r = (q:ℚ)/(r*s) by field_simp]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by simp)
      _ = _ := by rw [prod_const,card_range]
  have hb : (1-(1-v)/r)^r ≤ (∏ i ∈ range r, (1+((q:ℚ)-s)/((r:ℚ)*s+i))) := by
    have hqr : 0 ≤ (s:ℚ)-q := by
      exact sub_nonneg.mpr (by exact_mod_cast (show q ≤ s by omega))
    calc
      _ = ∏ _i ∈ range r, (1-(1-v)/r) := by rw [prod_const,card_range]
      _ ≤ _ := by
        apply prod_le_prod
        · intro _ _
          exact sub_nonneg.mpr ((div_le_one hr0).mpr (by linarith))
        intro i _
        rw [show (q:ℚ)-s = -(s-q) by ring, neg_div, ← sub_eq_add_neg]
        apply sub_le_sub_left
        rw [show (1-v)/r = ((s:ℚ)-q)/(r*s) by unfold v; field_simp]
        exact div_le_div_of_nonneg_left hqr (by positivity) (by simp)
  have hpu := power_upper r (v/r) (by positivity) (by rwa [mul_div_cancel₀ _ hr0.ne'])
  rw [mul_div_cancel₀ _ hr0.ne'] at hpu
  have hpl := power_lower r hr v hv hu
  have hgap := hpl.trans_le (hb.trans (hAB.trans (sub_le_sub_right ha 1)))
  have hp : (2-v)*(1+5*v/4) < (2-v)*(1+v/r)^r :=
    mul_lt_mul_of_pos_left (by linarith only [hgap]) (by linarith)
  nlinarith only [hp,hpu,mul_nonneg hv (sub_nonneg.mpr hu)]

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

lemma product_growth (c : ℚ) (hc : 1 ≤ c) (u v : ℕ → ℚ) (r : ℕ)
    (hu : ∀ i ∈ range r, 0 ≤ u i)
    (hv : ∀ i ∈ range r, c*u i ≤ v i) :
    c*((∏ i ∈ range r, (1+u i))-1) ≤ (∏ i ∈ range r, (1+v i))-1 := by
  induction r with
  | zero => simp
  | succ n ih =>
    have hu' : ∀ i ∈ range n, 0 ≤ u i := fun i hi => hu i (mem_range_succ_iff.mpr (mem_range.mp hi).le)
    have hv' : ∀ i ∈ range n, c*u i ≤ v i := fun i hi => hv i (mem_range_succ_iff.mpr (mem_range.mp hi).le)
    have ih' := ih hu' hv'
    have hpu : 1 ≤ ∏ i ∈ range n, (1+u i) :=
      one_le_prod (fun i hi => le_add_of_nonneg_right (hu' i hi))
    have hcomp : (∏ i ∈ range n, (1+u i)) ≤ ∏ i ∈ range n, (1+v i) := by
      nlinarith only [ih',mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hpu)]
    have hcu : 0 ≤ c*u n := mul_nonneg (by linarith) (hu _ (mem_range_succ_iff.mpr le_rfl))
    have hvn := hv n (mem_range_succ_iff.mpr le_rfl)
    have hstep := mul_le_mul hcomp hvn hcu (zero_le_one.trans (hpu.trans hcomp))
    rw [prod_range_succ, prod_range_succ]
    linarith only [hstep,ih']

lemma geometric_upper (x : ℚ) (hx : 0 ≤ x) (r : ℕ) :
    (1-r*x)*(1+x)^r ≤ 1 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have hh : 0 ≤ ((n:ℚ)+1)*x^2*(1+x)^n := by positivity
    linarith only [hh,ih]

lemma ratio_gate (r a q : ℚ) (hr : 3 ≤ r) (ha : 6 ≤ a) (hq : 2*q ≤ a) :
    r*(a+2)*(q+1) ≤ a*((r-1)*(a+1)+q) := by
  have ha' : 0 ≤ a-6 := by linarith
  have hr' : 0 ≤ r-3 := by linarith
  have hx : 0 ≤ (a-6)^2*(r-3)+2*(a-6)^2+10*(a-6)*(r-3)+16*(a-6)+20*(r-3)+12 :=
    by positivity
  have hy : 0 ≤ (r*(a+2)-a)*(a-2*q) :=
    mul_nonneg (by nlinarith) (by linarith)
  linarith only [hx,hy]

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

lemma paired_upper (r a q i : ℚ) (hr : 3 ≤ r) (ha : 6 ≤ a) (hq : 2*q ≤ a)
    (hp : 0 ≤ q) (hi : 0 ≤ i) (hir : i ≤ r) :
    1+(q-a)/(r*a+i) ≤ (1+1/(r*(a+2)))*(1+(q-(a+1))/(r*(a+1)+i)) := by
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by linarith
  have h₁ : 0 < r*a+i := by positivity
  have h₂ : 0 < r*(a+1)+i := by positivity
  have h₃ : 0 < r*(a+2) := by positivity
  have hm : 0 ≤ (r-1)*(a+1)+q := by
    have : 0 < r-1 := by linarith
    positivity
  have hgap : r*(a+2)*(r*q+i) ≤ (r*a+i)*((r-1)*(a+1)+q+i) := by
    calc
      _ ≤ r*(a+2)*(r*q+r) := mul_le_mul_of_nonneg_left (by linarith) h₃.le
      _ = r*(r*(a+2)*(q+1)) := by ring
      _ ≤ r*(a*((r-1)*(a+1)+q)) := mul_le_mul_of_nonneg_left (ratio_gate r a q hr ha hq) hr0.le
      _ = r*a*((r-1)*(a+1)+q) := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right hi) (le_add_of_nonneg_right hi) hm h₁.le
  field_simp
  linarith only [hgap]

lemma paired_lower (r a q i : ℚ) (hr : 3 ≤ r) (ha : 6 ≤ a)
    (hp : 0 ≤ q) (hi : 0 ≤ i) (hir : i ≤ r) :
    (1+1/(a+1))*(q/(r*(a+1)+i)) ≤ q/(r*a+i) := by
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by linarith
  have h₁ : 0 < r*a+i := by positivity
  have h₂ : 0 < r*(a+1)+i := by positivity
  field_simp
  linarith only [mul_nonneg hp (sub_nonneg.mpr hir)]

lemma power_gate (r : ℕ) (a : ℚ) (hr : 3 ≤ r) (ha : 6 ≤ a) :
    (1+1/((r:ℚ)*(a+2)))^r ≤ 1+1/(a+1) := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < (r:ℚ) := by positivity
  have hg := geometric_upper (1/((r:ℚ)*(a+2))) (by positivity) r
  rw [show (r:ℚ)*(1/((r:ℚ)*(a+2))) = 1/(a+2) by field_simp] at hg
  have hc : 0 < 1-1/(a+2) := sub_pos.mpr ((div_lt_one (by positivity : 0 < a+2)).mpr (by linarith))
  apply le_of_mul_le_mul_left _ hc
  rw [show (1-1/(a+2))*(1+1/(a+1)) = 1 by field_simp; ring]
  exact hg

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

lemma compare_products (r a q : ℕ) (hr : 3 ≤ r) (ha : 6 ≤ a) (hq : 2*q ≤ a)
    (h : (∏ i ∈ range r, (1+((q:ℚ)-(a+1))/((r:ℚ)*(a+1)+i))) ≤
      (∏ i ∈ range r, (1+(q:ℚ)/((r:ℚ)*(a+1)+i))) - 1) :
    (∏ i ∈ range r, (1+((q:ℚ)-a)/((r:ℚ)*a+i))) ≤
      (∏ i ∈ range r, (1+(q:ℚ)/((r:ℚ)*a+i))) - 1 := by
  have hr' : (3:ℚ) ≤ r := by exact_mod_cast hr
  have ha' : (6:ℚ) ≤ a := by exact_mod_cast ha
  have hq' : 2*(q:ℚ) ≤ a := by exact_mod_cast hq
  have hpos : ∀ i ∈ range r, 0 ≤ 1+((q:ℚ)-a)/((r:ℚ)*a+i) := by
    intro i _
    have hp : 0 < (r:ℚ)*a+i := by positivity
    rw [← neg_le_iff_add_nonneg, ← neg_div, div_le_one hp]
    nlinarith
  have hpos' : 0 ≤ ∏ i ∈ range r, (1+((q:ℚ)-(a+1))/((r:ℚ)*(a+1)+i)) := by
    apply prod_nonneg
    intro i _
    have hp : 0 < (r:ℚ)*(a+1)+i := by positivity
    rw [← neg_le_iff_add_nonneg, ← neg_div, div_le_one hp]
    nlinarith
  have hir : ∀ i ∈ range r, (i:ℚ) ≤ r :=
    fun i hi => by exact_mod_cast (mem_range.mp hi).le
  have hc : (1:ℚ) ≤ 1+1/((a:ℚ)+1) := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∏ i ∈ range r, ((1+1/((r:ℚ)*(a+2))) * (1+((q:ℚ)-(a+1))/((r:ℚ)*(a+1)+i))) :=
      prod_le_prod hpos fun i hi => paired_upper _ _ _ _ hr' ha' hq' (by positivity)
        (by positivity) (hir i hi)
    _ = (1+1/((r:ℚ)*(a+2)))^r * ∏ i ∈ range r, (1+((q:ℚ)-(a+1))/((r:ℚ)*(a+1)+i)) := by
      rw [prod_mul_distrib,prod_const,card_range]
    _ ≤ (1+1/((a:ℚ)+1))*((∏ i ∈ range r, (1+(q:ℚ)/((r:ℚ)*(a+1)+i))) - 1) :=
      mul_le_mul (power_gate r a hr ha') h hpos' (by positivity)
    _ ≤ _ := product_growth _ hc (fun i => (q:ℚ)/((r:ℚ)*(a+1)+i)) (fun i => (q:ℚ)/((r:ℚ)*a+i))
      r (fun _ _ => by positivity) (fun i hi =>
        paired_lower _ _ _ _ hr' ha' (by positivity) (by positivity) (hir i hi))

lemma star_predecessor (r a d : ℕ) (hr : 3 ≤ r) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (h : (r*(a+1+1)-1).choose r ≤ (r*(a+1+1)+d).choose r - (r*(a+1+1)+d-(a+1)).choose r) :
    (r*(a+1)-1).choose r ≤ (r*(a+1)+d).choose r - (r*(a+1)+d-a).choose r := by
  have hm : a+1 ≤ r*(a+1) := Nat.le_mul_of_pos_left _ (by omega)
  by_cases hbig : a/2 ≤ d
  · rw [show r*(a+1)+d-a = r*(a+1)+d-(a+1)+1 by omega]
    exact star_large r (a+1) _ (by omega) (by omega) (by omega)
  have hlow := star_quarter r (a+1) d hr (by omega) hd h
  have hr' : 0 < r*(a+1+1) := by positivity
  rw [show r*(a+1+1)+d = r*(a+1+1)-1+(d+1) by omega] at h
  rw [show r*(a+1)+d = r*(a+1)-1+(d+1) by omega]
  apply (star_iff_product r a (d+1) hr ha (by omega)).mpr
  have hh := (star_iff_product r (a+1) (d+1) hr (by omega) (by omega)).mp h
  simp only [Nat.cast_add (R := ℚ) a 1, Nat.cast_one] at hh
  exact compare_products r a (d+1) hr (by omega) (by omega) hh

theorem star_descend (r d : ℕ) (hr : 3 ≤ r) (hd : 1 ≤ d) (b : ℕ) (hb : 1 ≤ b) :
    ∀ s, b ≤ s →
      (r*(s+1)-1).choose r ≤ (r*(s+1)+d).choose r - (r*(s+1)+d-s).choose r →
      (r*(b+1)-1).choose r ≤ (r*(b+1)+d).choose r - (r*(b+1)+d-b).choose r := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact id
  | succ a ha ih => exact fun h => ih (star_predecessor r a d hr (by omega) hd h)

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

/-- The rank argument of R2.star_tail by @aptimass, specialized to one k.
Source: https://github.com/lefttosolve2/open-math-agents/pull/159499 -/
lemma fixed_star_tail (k : ℕ) (hk : 3 ≤ k)
    (h2 : ∀ r n : ℕ, 3 ≤ r → r * k < n → n ≤ r * k + (k - 1) / 2 →
      (r * k - 1).choose r ≤ n.choose r - (n - k + 1).choose r →
      (n - 1).choose r - (n - 1 - k + 1).choose r < (r * k - 1).choose r →
      f n r k ≤ n.choose r - (n - k + 1).choose r) :
    ∀ r, 3 ≤ r → ∀ t, r*k ≤ t →
      (r*k-1).choose r ≤ t.choose r - (t-k+1).choose r →
      (t = r*k ∨ (t-1).choose r - (t-1-k+1).choose r < (r*k-1).choose r) →
      ∀ n, t ≤ n → f n r k ≤ n.choose r - (n-k+1).choose r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr t ht hd hp n hn
    have hb : f t r k ≤ t.choose r - (t-k+1).choose r := by
      by_cases he : t = r*k
      · subst t
        exact (perfect_upper r k (by omega) (by omega)).trans hd
      · have hlt := hp.resolve_left he
        have hmax : t ≤ r*k+(k-1)/2 := by
          by_contra! hgt
          exact hlt.not_ge (star_large r k (t-1) (by omega) (by omega) (by omega))
        exact h2 r t hr (by omega) hmax hd hlt
    by_cases hthree : r = 3
    · subst r
      exact OMA.R_Erdos1020_erdos_1020_R2.Shifting.from_base k (by omega) t ht hb n hn
    obtain ⟨p, rfl⟩ : ∃ p, r = p+1 := ⟨r-1, by omega⟩
    obtain ⟨u, hu, huMax, hdu, hmu⟩ := crossover p k (by omega) (by omega)
    have hup : u = p*k ∨ (u-1).choose p - (u-1-k+1).choose p < (p*k-1).choose p := by
      by_cases he : u = p*k
      · exact Or.inl he
      · exact Or.inr (hmu _ (by omega) (by omega))
    have hprev := ih p (by omega) (by omega) u hu hdu hup
    have hkn : k ≤ (p+1)*k := Nat.le_mul_of_pos_left k (by omega)
    have hb' : f t (p+1) k + (t - (k-1)).choose (p+1) ≤ t.choose (p+1) := by
      have hle := Nat.choose_le_choose (p+1) (show t-k+1 ≤ t by omega)
      rw [show t - (k-1) = t-k+1 by omega]
      omega
    apply OMA.R_Erdos1020_erdos_1020_R2.Shifting.f_of_support (p+1) k n _ (by omega) (by omega)
    intro L hL hLsh hLM
    apply OMA.R_Erdos1020_erdos_1020_R2.Shifting.support_step k p (by omega) ((p+1)*k) t ht ht _ hb' n hn le_rfl L hL hLsh hLM
    intro m hm hmn G hG _ hGM
    have hu_le : u ≤ m := by rw [Nat.add_mul, one_mul] at hm; omega
    have bound := (OMA.R_Erdos1020_erdos_1020_R2.Shifting.transport m p k hmn G hG hGM).trans (hprev m hu_le)
    have hle := Nat.choose_le_choose p (show m-k+1 ≤ m by omega)
    rw [show m-(k-1) = m-k+1 by omega]
    omega

theorem extend_first (s : ℕ) (hs : 1 ≤ s)
    (hstep : 2 ≤ s → ∀ r n : ℕ, 3 ≤ r → r*(s+1) < n → n ≤ r*(s+1)+s/2 →
      (r*(s+1)-1).choose r ≤ n.choose r - (n-s).choose r →
      (n-1).choose r - (n-1-s).choose r < (r*(s+1)-1).choose r →
      f n r (s+1) ≤ n.choose r - (n-s).choose r) :
    ∀ r d : ℕ, 3 ≤ r → 1 ≤ d →
      (r*(s+1)-1).choose r ≤ (r*(s+1)+d).choose r - (r*(s+1)+d-s).choose r →
      ∀ n, r*(s+1)+d ≤ n → f n r (s+1) ≤ n.choose r - (n-s).choose r := by
  intro r d hr hd hdom n hn
  have hm : s+1 ≤ r*(s+1) := Nat.le_mul_of_pos_left _ (by omega)
  by_cases he : s = 1
  · subst s
    have hb := case_two r n hr (by omega)
    have hh := star_large r 2 n (by omega) (by omega) (by omega)
    rw [max_eq_right hh, show n-2+1 = n-1 by omega] at hb
    exact hb
  obtain ⟨t,ht,_,htd,htt⟩ := crossover r (s+1) (by omega) (by omega)
  have hmin : t ≤ r*(s+1)+d := by
    by_contra! hlt
    have hh := htt (r*(s+1)+d) (by omega) hlt
    rw [show r*(s+1)+d-(s+1)+1 = r*(s+1)+d-s by omega] at hh
    exact hh.not_ge hdom
  rw [show n-s = n-(s+1)+1 by omega]
  refine fixed_star_tail (s+1) (by omega) ?_ r hr t ht htd ?_ n (hmin.trans hn)
  · intro p m hp hpm htop hgo hprev
    have hm' : s+1 ≤ p*(s+1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show m-(s+1)+1 = m-s by omega] at hgo ⊢
    rw [show m-1-(s+1)+1 = m-1-s by omega] at hprev
    exact hstep (by omega) p m hp hpm (by omega) hgo hprev
  · by_cases ht' : t = r*(s+1)
    · exact Or.inl ht'
    exact Or.inr (htt _ (by omega) (by omega))

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

section Restrict
variable {α : Type*} [DecidableEq α]

lemma fin_copy (Y : Finset α) (F : Finset (Finset α)) (r k : ℕ)
    (h : ¬ ((Y.powersetCard r).filter (· ∈ F)).HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin Y.card)), (∀ A ∈ G, A.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ G.card = ((Y.powersetCard r).filter (· ∈ F)).card := by
  classical
  let e : Fin Y.card ↪ α := Y.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Y))
  have he : univ.map e = Y := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact (Y.equivFin.symm j).property
    · intro hi
      refine ⟨Y.equivFin ⟨i,hi⟩, mem_univ _, ?_⟩
      change (Y.equivFin.symm (Y.equivFin ⟨i,hi⟩)).val = i
      rw [Equiv.symm_apply_apply]
  let G := ((univ : Finset (Fin Y.card)).powersetCard r).filter (fun T => T.map e ∈ F)
  have heq : (Y.powersetCard r).filter (· ∈ F) = G.map (mapEmbedding e).toEmbedding := by
    conv => lhs; arg 2; rw [← he]
    rw [powersetCard_map, filter_map]
    rfl
  refine ⟨G, fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2, ?_, ?_⟩
  · rintro ⟨M,hM,hc,hpair⟩
    apply h
    rw [heq]
    refine ⟨M.map (mapEmbedding e).toEmbedding, map_subset_map.mpr hM,
      by rw [card_map,hc], ?_⟩
    intro A hA B hB hab
    obtain ⟨U,hU,rfl⟩ := mem_map.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_map.mp hB
    exact (disjoint_map e).mpr (hpair hU hV (fun eq => hab (by rw [eq])))
  · rw [heq,card_map]

variable {n r s k : ℕ} {G : Finset (Finset (Fin n))}

lemma avoiding_eq (hu : ∀ E ∈ G, E.card = r) (Z : Finset (Fin n)) :
    G.filter (Disjoint Z) = ((Zᶜ).powersetCard r).filter (· ∈ G) := by
  ext T
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨hf,hd⟩
    exact ⟨⟨fun i hi => mem_compl.mpr (fun his => disjoint_left.mp hd his hi),hu T hf⟩,hf⟩
  · rintro ⟨⟨ht,_⟩,hf⟩
    exact ⟨hf,disjoint_compl_right.mono_right ht⟩

lemma avoiding_limit (hu : ∀ E ∈ G, E.card = r) (Z : Finset (Fin n))
    (hf : ¬ (G.filter (Disjoint Z)).HasHypergraphMatching k) :
    (G.filter (Disjoint Z)).card ≤ f (n-Z.card) r k := by
  rw [avoiding_eq hu Z] at hf ⊢
  obtain ⟨H,hH,hn,hc⟩ := fin_copy Zᶜ G r k hf
  have hh := le_f (r := r) H (fun E hE => mem_powersetCard.mpr ⟨subset_univ _,hH E hE⟩) hn
  rw [hc,card_compl,Fintype.card_fin] at hh
  exact hh

lemma avoiding_lower (hu : ∀ E ∈ G, E.card = r) (Z : Finset (Fin n)) :
    G.card + (n-Z.card).choose r ≤ n.choose r + (G.filter (Disjoint Z)).card := by
  have hsub : G ⊆ (univ : Finset (Fin n)).powersetCard r :=
    fun E hE => mem_powersetCard.mpr ⟨subset_univ _,hu E hE⟩
  have hh := card_le_card (union_subset hsub (powersetCard_mono (subset_univ Zᶜ)))
  have he : G ∩ ((Zᶜ).powersetCard r) = G.filter (Disjoint Z) := by
    rw [avoiding_eq hu Z]
    ext E
    simp [and_comm]
  have hc := card_union_add_card_inter G ((Zᶜ).powersetCard r)
  rw [he, card_powersetCard,card_compl,Fintype.card_fin] at hc
  rw [card_powersetCard,card_univ,Fintype.card_fin] at hh
  omega

lemma below_submatching (hr : 3 ≤ r) (hu : ∀ E ∈ G, E.card = r)
    (hf : ¬ G.HasHypergraphMatching (s+1)) (M : Finset (Finset (Fin n))) (hM : M ⊆ G)
    (hp : (M : Set (Finset (Fin n))).Pairwise Disjoint) (hms : M.card ≤ s) :
    (G.filter (Disjoint (M.biUnion id))).card ≤ f (n-r*M.card) r (s-M.card+1) := by
  have hc : (M.biUnion id).card = r*M.card := by
    rw [card_biUnion (show (M : Set (Finset (Fin n))).PairwiseDisjoint id from hp)]
    simp only [id_eq]
    rw [sum_congr rfl (g := fun _ => r) (fun E he => hu E (hM he)), sum_const,smul_eq_mul,mul_comm]
  rw [← hc]
  apply avoiding_limit hu
  rintro ⟨L,hL,hcL,hpL⟩
  have hcross : ∀ E ∈ M, ∀ A ∈ L, Disjoint E A := by
    intro E hE A hA
    exact (disjoint_biUnion_left M id A).mp (mem_filter.mp (hL hA)).2 E hE
  have hdis : Disjoint M L := by
    rw [disjoint_left]
    intro E hE hEL
    have hz := (disjoint_self_iff_empty E).mp (hcross E hE E hEL)
    have hr' := hu E (hM hE)
    rw [hz,card_empty] at hr'
    omega
  apply hf
  refine ⟨M ∪ L,union_subset hM (fun _ h => (mem_filter.mp (hL h)).1),?_,?_⟩
  · rw [card_union_of_disjoint hdis,hcL]
    omega
  · rw [coe_union,Set.pairwise_union_of_symm]
    exact ⟨hp,hpL,fun E hE A hA _ => hcross E hE A hA⟩

end Restrict

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

section Extremal
variable {α : Type*} [DecidableEq α]

/-- Extend disjoint edges by a single nonempty edge. -/
lemma extend_edges {F M : Finset (Finset α)} {A : Finset α} {s : ℕ}
    (hA : A ∈ F) (hne : A.Nonempty) (hM : M ⊆ F) (hc : M.card = s)
    (hpair : (M : Set (Finset α)).Pairwise Disjoint)
    (hd : ∀ B ∈ M, Disjoint A B) : F.HasHypergraphMatching (s+1) := by
  have ha : A ∉ M := fun h => hne.ne_empty ((disjoint_self_iff_empty A).mp (hd A h))
  refine ⟨insert A M, insert_subset hA hM, by rw [card_insert_of_notMem ha,hc], ?_⟩
  rw [coe_insert, Set.pairwise_insert_of_symm]
  exact ⟨hpair,fun B hB _ => hd B hB⟩


variable {n r s : ℕ}

theorem exists_saturated (F : Finset (Finset (Fin n)))
    (hF : ∀ E ∈ F, E.card = r) (hf : ¬ F.HasHypergraphMatching (s+1)) :
    ∃ G : Finset (Finset (Fin n)), (∀ E ∈ G, E.card = r) ∧ ¬ G.HasHypergraphMatching (s+1) ∧
      (∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
      ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card) ∧ (∀ T : Finset (Fin n), ∀ i j : Fin n, i < j → i ∉ T → j ∉ T →
      insert j T ∈ G → insert i T ∈ G) ∧ F.card ≤ G.card := by
  classical
  let C := (univ : Finset (Finset (Finset (Fin n)))).filter fun H =>
    (∀ E ∈ H, E.card = r) ∧ ¬ H.HasHypergraphMatching (s+1)
  have hFC : F ∈ C := mem_filter.mpr ⟨mem_univ _,hF,hf⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image C card ⟨F,hFC⟩
  obtain ⟨_,hu,hn⟩ := mem_filter.mp hH
  obtain ⟨G,hc,hg,hgf,hs⟩ := Shifting.exists_shifted r (s+1) H hu hn
  refine ⟨G,hg,hgf,?_,?_,hc.symm ▸ hmax F hFC⟩
  · intro K hk hnk
    rw [hc]
    exact hmax K (mem_filter.mpr ⟨mem_univ _,hk,hnk⟩)
  · intro T i j hij hi hj h
    have hh := Shifting.shifted_mem G hs (insert j T) h i j hij
      (by simp [hij.ne,hi]) (mem_insert_self _ _)
    have eq : (insert j T ∪ {i}) \ {j} = insert i T := by
      ext x
      by_cases he : x = j
      · subst x
        simp [hij.ne',hj]
      · simp [he]
    rwa [eq] at hh

variable {G : Finset (Finset (Fin n))}

lemma blocker (hu : ∀ E ∈ G, E.card = r)
    (hf : ¬ G.HasHypergraphMatching (s+1))
    (hm : ∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
      ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card) (A : Finset (Fin n)) (ha : A.card = r)
    (hA : A ∉ G) :
    ∃ M ⊆ G, M.card = s ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧
      ∀ E ∈ M, Disjoint A E := by
  have hm : (insert A G).HasHypergraphMatching (s+1) := by
    by_contra hf
    have hh := hm (insert A G) (by
      intro E hE
      rcases mem_insert.mp hE with rfl|hE
      · exact ha
      · exact hu _ hE) hf
    rw [card_insert_of_notMem hA] at hh
    omega
  obtain ⟨M,hM,hc,hd⟩ := hm
  have hAM : A ∈ M := by
    by_contra hn
    apply hf
    refine ⟨M, ?_,hc,hd⟩
    intro E he
    exact (mem_insert.mp (hM he)).resolve_left fun eq => hn (eq ▸ he)
  refine ⟨M.erase A, ?_, by rw [card_erase_of_mem hAM,hc]; omega, ?_, ?_⟩
  · intro E hE
    exact (mem_insert.mp (hM (mem_of_mem_erase hE))).resolve_left (mem_erase.mp hE).1
  · intro E he B hb
    exact hd (mem_of_mem_erase he) (mem_of_mem_erase hb)
  · intro E he
    exact hd hAM (mem_of_mem_erase he) (mem_erase.mp he).1.symm

/-- Edges containing a tail label can use any other label instead. -/
theorem tail_exchange (hu : ∀ E ∈ G, E.card = r)
    (hf : ¬ G.HasHypergraphMatching (s+1))
    (hm : ∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
      ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card)
    (hsh : ∀ T : Finset (Fin n), ∀ i j : Fin n, i < j → i ∉ T → j ∉ T →
      insert j T ∈ G → insert i T ∈ G) (hr : 1 ≤ r)
    (T : Finset (Fin n)) (ht : T.card + 1 = r) (i j : Fin n) (hi : i ∉ T) (hj : j ∉ T)
    (hlate : r*(s+1)-1 ≤ j.val) (hT : insert j T ∈ G) : insert i T ∈ G := by
  by_contra hn
  obtain ⟨M,hM,hc,hpair,hd⟩ := blocker hu hf hm (insert i T) (by rw [card_insert_of_notMem hi,ht]) hn
  let U := M.biUnion id ∪ T
  have hu : U.card ≤ s*r + T.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    calc
      (M.biUnion id).card ≤ ∑ E ∈ M, E.card := card_biUnion_le
      _ = ∑ _ ∈ M, r := sum_congr rfl fun E he => hu E (hM he)
      _ = s*r := by rw [sum_const,hc,smul_eq_mul]
  have hroom : U.card < ((univ : Finset (Fin n)).filter (fun x => x.val < j.val+1)).card := by
    rw [Shifting.card_lt _ (by omega)]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm r s] at hlate
    omega
  obtain ⟨x,hx,hxU⟩ := exists_mem_notMem_of_card_lt_card hroom
  have hxT : x ∉ T := fun hh => hxU (mem_union_right _ hh)
  have he : insert x T ∈ G := by
    have hle : x ≤ j := Nat.le_of_lt_succ (mem_filter.mp hx).2
    rcases hle.eq_or_lt with h'|h'
    · rwa [h']
    exact hsh T x j h' hxT hj hT
  apply hf
  apply extend_edges he (by exact ⟨x,mem_insert_self _ _⟩) hM hc hpair
  intro E hE
  rw [disjoint_insert_left]
  refine ⟨fun hxe => hxU (mem_union_left _ (mem_biUnion.mpr ⟨E,hE,hxe⟩)), ?_⟩
  exact (hd E hE).mono_left (subset_insert _ _)


end Extremal

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

section Minimal
variable {r n s : ℕ} {G : Finset (Finset (Fin n))}

lemma lower_level (r n s t : ℕ) (hr : 3 ≤ r) (hn : r*(s+1) < n)
    (ht : 1 ≤ t) (hs : t < s)
    (hdom : (r*(s+1)-1).choose r ≤ n.choose r - (n-s).choose r)
    (ih : ∀ b, b < s → 1 ≤ b → ∀ p d : ℕ, 3 ≤ p → 1 ≤ d →
      (p*(b+1)-1).choose p ≤ (p*(b+1)+d).choose p - (p*(b+1)+d-b).choose p →
      ∀ m, p*(b+1)+d ≤ m → f m p (b+1) ≤ m.choose p - (m-b).choose p) :
    ∀ m, n-r*t ≤ m → f m r (s-t+1) ≤ m.choose r - (m-(s-t)).choose r := by
  let d := n-r*(s+1)
  have hd : 1 ≤ d := by unfold d; omega
  have he : r*(s+1)+d = n := by unfold d; omega
  have hst : r*(s-t+1)+r*t = r*(s+1) := by
    rw [← Nat.mul_add, show s-t+1+t = s+1 by omega]
  have hm : r*(s-t+1)+d = n-r*t := by omega
  rw [← hm]
  apply ih (s-t) (by omega) (by omega) r d hr hd
  apply star_descend r d hr hd (s-t) (by omega) s (by omega)
  rwa [he]

theorem all_matching_deletions (hr : 3 ≤ r) (hu : ∀ E ∈ G, E.card = r)
    (hf : ¬ G.HasHypergraphMatching (s+1))
    (hb : ∀ t, 1 ≤ t → t < s → ∀ m, n-r*t ≤ m →
      f m r (s-t+1) ≤ m.choose r - (m-(s-t)).choose r) :
    ∀ M ⊆ G, (M : Set (Finset (Fin n))).Pairwise Disjoint → 1 ≤ M.card → M.card < s →
      (G.filter (Disjoint (M.biUnion id))).card ≤
        (n-r*M.card).choose r - (n-r*M.card-(s-M.card)).choose r := by
  intro M hM hp ht hs
  exact (below_submatching hr hu hf M hM hp hs.le).trans (hb _ ht hs _ le_rfl)

theorem all_vertex_deletions (hr : 3 ≤ r) (hu : ∀ E ∈ G, E.card = r)
    (hbad : n.choose r - (n-s).choose r < G.card)
    (hb : ∀ t, 1 ≤ t → t < s → ∀ m, n-r*t ≤ m →
      f m r (s-t+1) ≤ m.choose r - (m-(s-t)).choose r) :
    ∀ Z : Finset (Fin n), 1 ≤ Z.card → Z.card < s →
      (G.filter (Disjoint Z)).HasHypergraphMatching (s-Z.card+1) := by
  intro Z ht hs
  by_contra hf
  have ht' : Z.card ≤ r*Z.card := Nat.le_mul_of_pos_left _ (by omega)
  have hh := (avoiding_limit hu Z hf).trans (hb _ ht hs (n-Z.card) (by omega))
  rw [show n-Z.card-(s-Z.card) = n-s by omega] at hh
  have hchoose := Nat.choose_le_choose r (show n-s ≤ n-Z.card by omega)
  have hlo := avoiding_lower hu Z
  omega
end Minimal

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R2
open Finset Erdos1020 OMA.R_Erdos1020_erdos_1020_R2

/-- A uniform stability theorem. One choice of s centers with few escapes
suffices, with an absolute threshold independent of both r and s. -/
def H1 : Prop :=
  ∀ r s n : ℕ, 3 ≤ r → 2 ≤ s → 4*(r*(s+1))+s ≤ 4*n → n ≤ 2*(r*(s+1)) →
    ∀ G : Finset (Finset (Fin n)), (∀ E ∈ G, E.card = r) →
      ¬ G.HasHypergraphMatching (s+1) →
      ∀ S : Finset (Fin n), S.card = s →
        10^90 * (G.filter (Disjoint S)).card ≤ (n-s).choose r →
        G.card ≤ n.choose r - (n-s).choose r

/-- The inverse problem. At the first star point, find approximate centers
in a hypothetical strict violation. One can assume maximum cardinality,
shifting with terminal exchange, sharp simultaneous bounds after removing
any disjoint submatching, and resilience to deleting arbitrary vertices. -/
def H2 : Prop :=
  ∀ r s n : ℕ, 3 ≤ r → 2 ≤ s → 4*(r*(s+1))+s ≤ 4*n → n ≤ r*(s+1)+s/2 →
    (r*(s+1)-1).choose r ≤ n.choose r - (n-s).choose r →
    (n-1).choose r - (n-1-s).choose r < (r*(s+1)-1).choose r →
    ∀ G : Finset (Finset (Fin n)), (∀ E ∈ G, E.card = r) →
      ¬ G.HasHypergraphMatching (s+1) →
      n.choose r - (n-s).choose r < G.card →
      (∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
        ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card) →
      (∀ T : Finset (Fin n), ∀ i j : Fin n, i < j ∨ r*(s+1)-1 ≤ j.val →
        i ∉ T → j ∉ T → insert j T ∈ G → insert i T ∈ G) →
      (∀ M ⊆ G, (M : Set (Finset (Fin n))).Pairwise Disjoint → 1 ≤ M.card → M.card < s →
        (G.filter (Disjoint (M.biUnion id))).card ≤
          (n-r*M.card).choose r - (n-r*M.card-(s-M.card)).choose r) →
      (∀ Z : Finset (Fin n), 1 ≤ Z.card → Z.card < s →
        (G.filter (Disjoint Z)).HasHypergraphMatching (s-Z.card+1)) →
      ∃ S : Finset (Fin n), S.card = s ∧ 10^90 * (G.filter (Disjoint S)).card ≤ (n-s).choose r

lemma minimal_endpoint (h1 : H1) (h2 : H2) (s : ℕ)
    (ih : ∀ b, b < s → 1 ≤ b → ∀ p d : ℕ, 3 ≤ p → 1 ≤ d →
      (p*(b+1)-1).choose p ≤ (p*(b+1)+d).choose p - (p*(b+1)+d-b).choose p →
      ∀ m, p*(b+1)+d ≤ m → f m p (b+1) ≤ m.choose p - (m-b).choose p) :
    2 ≤ s → ∀ r n : ℕ, 3 ≤ r → r*(s+1) < n → n ≤ r*(s+1)+s/2 →
      (r*(s+1)-1).choose r ≤ n.choose r - (n-s).choose r →
      (n-1).choose r - (n-1-s).choose r < (r*(s+1)-1).choose r →
      f n r (s+1) ≤ n.choose r - (n-s).choose r := by
  intro hs r n hr hn hn' hd hp
  have hlow : 4*(r*(s+1))+s ≤ 4*n := by
    have h := star_quarter r s (n-r*(s+1)) hr hs (by omega) (by
      rwa [Nat.add_sub_of_le hn.le])
    omega
  have hbig : s+1 ≤ r*(s+1) := Nat.le_mul_of_pos_left _ (by omega)
  apply Shifting.f_le_forall
  intro F hF hf
  obtain ⟨G,hu,hg,hm,hsh,hc⟩ := exists_saturated F
    (fun E hE => (mem_powersetCard.mp (hF hE)).2) hf
  apply hc.trans
  by_contra! hbad
  have hl := fun t ht hs' => lower_level r n s t hr hn ht hs' hd ih
  have hM := all_matching_deletions hr hu hg hl
  have hZ := all_vertex_deletions hr hu hbad hl
  have hswap : ∀ T : Finset (Fin n), ∀ i j : Fin n, i < j ∨ r*(s+1)-1 ≤ j.val →
      i ∉ T → j ∉ T → insert j T ∈ G → insert i T ∈ G := by
    intro T i j hj hi hj' ht
    rcases hj with hij|hlate
    · exact hsh _ _ _ hij hi hj' ht
    have hcard := hu _ ht
    rw [card_insert_of_notMem hj'] at hcard
    exact tail_exchange hu hg hm hsh (by omega) T hcard i j hi hj' hlate ht
  obtain ⟨S,hS,hA⟩ := h2 r s n hr hs hlow hn' hd hp G hu hg hbad hm hswap hM hZ
  exact hbad.not_ge (h1 r s n hr hs hlow (by omega) G hu hg S hS hA)

lemma close_tail (h1 : H1) (h2 : H2) :
    ∀ s, 1 ≤ s → ∀ r d : ℕ, 3 ≤ r → 1 ≤ d →
      (r*(s+1)-1).choose r ≤ (r*(s+1)+d).choose r - (r*(s+1)+d-s).choose r →
      ∀ n, r*(s+1)+d ≤ n → f n r (s+1) ≤ n.choose r - (n-s).choose r := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    exact extend_first s hs (minimal_endpoint h1 h2 s ih)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R2.H2 := by
  intro h1 h2 r k n hr hk hn _ hd _
  obtain ⟨s,rfl⟩ : ∃ s, k = s+1 := ⟨k-1, by omega⟩
  have hbig : s+1 ≤ r*(s+1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [show n-(s+1)+1 = n-s by omega] at hd ⊢
  have he : r*(s+1)+(n-r*(s+1)) = n := by omega
  exact close_tail h1 h2 s (by omega) r (n-r*(s+1)) hr (by omega) (by rwa [he]) n he.le

end OMA.R_Erdos1020_erdos_1020_R2_H2_R2
