import OMAStatements.S_mo_136716

/-!
Balanced-circle distance inequality mo-136716.
Credit: @jarrettbranch #81193 for the statement; @manolosake's PLAN note
(2026-11-30 21:23 UTC) for the polynomial/moment/square-completion outline.
The explicit degree-3/degree-15 certificates and this implementation were
constructed for this submission. Source question: MathOverflow 136716.
-/

open scoped BigOperators
open Complex

namespace CircleBound
noncomputable section

def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*cheb (n+1) x - cheb n x

lemma re_pow_cheb (w : ℂ) (hw : ‖w‖ = 1) (n : ℕ) :
    (w^n).re = cheb n w.re := by
  have hs : w.re^2+w.im^2=1 := by
    have h := Complex.sq_norm_sub_sq_re w
    rw [hw] at h
    nlinarith
  have hq : w^2 = (2*(w.re:ℂ))*w-1 := by
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hr (k : ℕ) : (w^(k+2)).re = 2*w.re*(w^(k+1)).re-(w^k).re := by
    have hc : w^(k+2) = (2*(w.re:ℂ))*w^(k+1)-w^k := by
      calc w^(k+2) = w^k*w^2 := by rw [pow_add]
           _ = w^k*((2*(w.re:ℂ))*w-1) := by rw [hq]
           _ = (2*(w.re:ℂ))*w^(k+1)-w^k := by rw [pow_succ]; ring
    simpa [Complex.mul_re] using congrArg Complex.re hc
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n h0 h1 => rw [hr, h0, h1, cheb]

def s3 (x : ℝ) : ℝ := 1-x/2-x^2/8-x^3/16

def s15 (x : ℝ) : ℝ :=
    (1/1:ℝ) * x^0 +
    (-1/2:ℝ) * x^1 +
    (-1/8:ℝ) * x^2 +
    (-1/16:ℝ) * x^3 +
    (-5/128:ℝ) * x^4 +
    (-7/256:ℝ) * x^5 +
    (-21/1024:ℝ) * x^6 +
    (-33/2048:ℝ) * x^7 +
    (-429/32768:ℝ) * x^8 +
    (-715/65536:ℝ) * x^9 +
    (-2431/262144:ℝ) * x^10 +
    (-4199/524288:ℝ) * x^11 +
    (-29393/4194304:ℝ) * x^12 +
    (-52003/8388608:ℝ) * x^13 +
    (-185725/33554432:ℝ) * x^14 +
    (-334305/67108864:ℝ) * x^15

def weights (k : Fin 15) : ℝ :=
  ![(644658718275/1099511627776:ℝ), (29113619535/274877906944:ℝ), (42977247885/1099511627776:ℝ), (2310604725/137438953472:ℝ), (9116385915/1099511627776:ℝ), (1017958725/274877906944:ℝ), (2103781365/1099511627776:ℝ), (51895935/68719476736:ℝ), (423361575/1099511627776:ℝ), (33166575/274877906944:ℝ), (65334825/1099511627776:ℝ), (1770363/137438953472:ℝ), (6678671/1099511627776:ℝ), (185725/274877906944:ℝ), (334305/1099511627776:ℝ)] k

def pairConst : ℝ := (62386327575/68719476736:ℝ)

lemma weights_nonneg (k : Fin 15) : 0 ≤ weights k := by
  fin_cases k <;> norm_num [weights]

lemma pow_bound {x : ℝ} (hx : |x| ≤ 1) (j : ℕ) : x^j ≤ 1 := by
  calc x^j ≤ |x^j| := le_abs_self _
       _ = |x|^j := abs_pow _ _
       _ ≤ 1 := pow_le_one₀ (abs_nonneg x) hx

lemma s3_nonneg {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ s3 x := by
  have h1 := pow_bound hx 1
  have h2 := pow_bound hx 2
  have h3 := pow_bound hx 3
  unfold s3
  nlinarith only [h1,h2,h3]

lemma s15_nonneg {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ s15 x := by
  have h1 := pow_bound hx 1
  have h2 := pow_bound hx 2
  have h3 := pow_bound hx 3
  have h4 := pow_bound hx 4
  have h5 := pow_bound hx 5
  have h6 := pow_bound hx 6
  have h7 := pow_bound hx 7
  have h8 := pow_bound hx 8
  have h9 := pow_bound hx 9
  have h10 := pow_bound hx 10
  have h11 := pow_bound hx 11
  have h12 := pow_bound hx 12
  have h13 := pow_bound hx 13
  have h14 := pow_bound hx 14
  have h15 := pow_bound hx 15
  unfold s15
  nlinarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]

lemma s3_square (x : ℝ) : 1-x ≤ (s3 x)^2 := by
  have he : (s3 x)^2-(1-x) = x^4*((x+2)^2+16)/256 := by unfold s3; ring
  have hh : 0 ≤ x^4*((x+2)^2+16)/256 := by positivity
  linarith

lemma s15_square {x : ℝ} (hx : -1 ≤ x) : 1-x ≤ (s15 x)^2 := by
  have hp : 0 ≤ 1+x := by linarith
  let cert : ℝ := x^16 * (
    (111759833025/4503599627370496:ℝ) * x^14 +
    (2851425/536870912:ℝ) * x^0 +
    (3991995/1073741824:ℝ) * x^0 * (1+x) +
    (770385/1073741824:ℝ) * x^2 +
    (850425/536870912:ℝ) * x^2 * (1+x) +
    (2551275/8589934592:ℝ) * x^4 +
    (29084535/34359738368:ℝ) * x^4 * (1+x) +
    (21497265/137438953472:ℝ) * x^6 +
    (16439085/34359738368:ℝ) * x^6 * (1+x) +
    (807707043/8796093022208:ℝ) * x^8 +
    (4713633639/17592186044416:ℝ) * x^8 * (1+x) +
    (2018035847/35184372088832:ℝ) * x^10 +
    (2435560505/17592186044416:ℝ) * x^10 * (1+x) +
    (5243053895/140737488355328:ℝ) * x^12 +
    (62088796125/1125899906842624:ℝ) * x^12 * (1+x))
  have he : (s15 x)^2-(1-x) = cert := by dsimp [s15,cert]; ring
  have hh : 0 ≤ cert := by dsimp [cert]; positivity
  linarith

lemma chord_square (w : ℂ) (hw : ‖w‖=1) : ‖1-w‖^2=2*(1-w.re) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,hw]
  simp
  ring

lemma norm_from_poly (w : ℂ) (hw : ‖w‖=1) (s : ℝ)
    (hs : 0 ≤ s) (hsq : 1-w.re ≤ s^2) : ‖1-w‖ ≤ Real.sqrt 2*s := by
  have hp : 0 ≤ Real.sqrt 2*s := mul_nonneg (Real.sqrt_nonneg _) hs
  apply (sq_le_sq₀ (norm_nonneg _) hp).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),chord_square w hw]
  linarith

lemma s3_cheb (x : ℝ) : s3 x = 15/16-35/64*cheb 1 x-1/16*cheb 2 x-1/64*cheb 3 x := by
  simp [s3,cheb]
  ring

lemma s15_cheb (x : ℝ) : s15 x = pairConst-
    ∑ k : Fin 15, weights k * cheb (k.val+1) x := by
  norm_num [s15,pairConst,weights,Fin.sum_univ_succ,cheb]
  ring

lemma star_majorant (w : ℂ) (hw : ‖w‖=1) :
    ‖1-w‖ ≤ Real.sqrt 2*(15/16-35/64*w.re-1/16*(w^2).re-1/64*(w^3).re) := by
  have hx : |w.re| ≤ 1 := by simpa [hw] using Complex.abs_re_le_norm w
  have hh := norm_from_poly w hw (s3 w.re) (s3_nonneg hx) (s3_square w.re)
  rw [s3_cheb] at hh
  simpa only [←re_pow_cheb w hw, pow_one] using hh

lemma pair_majorant (w : ℂ) (hw : ‖w‖=1) :
    ‖1-w‖ ≤ Real.sqrt 2*(pairConst-
      ∑ k : Fin 15, weights k * (w^(k.val+1)).re) := by
  have hx : |w.re| ≤ 1 := by simpa [hw] using Complex.abs_re_le_norm w
  have hh := norm_from_poly w hw (s15 w.re) (s15_nonneg hx) (s15_square (abs_le.mp hx).1)
  rw [s15_cheb] at hh
  simpa only [←re_pow_cheb w hw] using hh

end
end CircleBound


namespace CircleBound
open ComplexConjugate
noncomputable section

variable {ι : Type*} [Fintype ι]

def moment (z : ι → ℂ) (k : ℕ) : ℂ := ∑ i, (z i)^k

def kernel (z : ι → ℂ) (i j : ι) (k : ℕ) : ℝ :=
  ((z i * conj (z j))^k).re

def anchorMoment (z : ι → ℂ) (a : ι) (k : ℕ) : ℝ :=
  ((z a)^k * conj (moment z k)).re

lemma kernel_sum (z : ι → ℂ) (k : ℕ) :
    ∑ i, ∑ j, kernel z i j k = ‖moment z k‖^2 := by
  have h : ∑ i, ∑ j, (z i * conj (z j))^k =
      moment z k * conj (moment z k) := by
    simp only [moment, mul_pow, map_pow, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hr := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, kernel] using hr

lemma anchor_sum (z : ι → ℂ) (a : ι) (k : ℕ) :
    ∑ j, kernel z a j k = anchorMoment z a k := by
  unfold kernel anchorMoment moment
  rw [←Complex.re_sum]
  congr 1
  simp only [mul_pow, map_pow, map_sum, Finset.mul_sum]

lemma anchor_sq_le (z : ι → ℂ) (a : ι) (ha : ‖z a‖=1) (k : ℕ) :
    anchorMoment z a k ^2 ≤ ‖moment z k‖^2 := by
  have h := Complex.re_sq_le_normSq ((z a)^k * conj (moment z k))
  simpa only [←pow_two,Complex.normSq_eq_norm_sq,norm_mul,norm_pow,
    norm_conj,ha,one_pow,one_mul,anchorMoment] using h

lemma chord_quotient (a b : ℂ) (hb : ‖b‖=1) :
    ‖a-b‖ = ‖1-a*conj b‖ := by
  have h : (a-b)*conj b = a*conj b-1 := by
    rw [sub_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,hb]
    norm_num
  calc ‖a-b‖ = ‖(a-b)*conj b‖ := by rw [norm_mul,norm_conj,hb,mul_one]
       _ = ‖a*conj b-1‖ := by rw [h]
       _ = ‖1-a*conj b‖ := norm_sub_rev _ _

lemma star_sum_bound (z : ι → ℂ) (a : ι) (hz : ∀ i, ‖z i‖=1)
    (hbal : ∑ i, z i=0) :
    (∑ j, ‖z a-z j‖) ≤ Real.sqrt 2 *
      (15/16*(Fintype.card ι:ℝ)-1/16*anchorMoment z a 2-
        1/64*anchorMoment z a 3) := by
  classical
  have hm : moment z 1=0 := by simpa [moment] using hbal
  have h1 : anchorMoment z a 1=0 := by simp [anchorMoment,hm]
  have h (j : ι) : ‖z a-z j‖ ≤ Real.sqrt 2 *
      (15/16-35/64*kernel z a j 1-1/16*kernel z a j 2-
        1/64*kernel z a j 3) := by
    rw [chord_quotient _ _ (hz j)]
    have hu : ‖z a*conj (z j)‖=1 := by simp [norm_mul,hz]
    simpa only [kernel,pow_one] using star_majorant _ hu
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,anchor_sum,h1,mul_zero,sub_zero] at hh
  nlinarith only [hh]

lemma weighted_kernel_sum (z : ι → ℂ) :
    (∑ i, ∑ j, ∑ k : Fin 15, weights k*kernel z i j (k.val+1)) =
      ∑ k : Fin 15, weights k*‖moment z (k.val+1)‖^2 := by
  calc (∑ i, ∑ j, ∑ k : Fin 15, weights k*kernel z i j (k.val+1)) =
      ∑ i, ∑ k : Fin 15, ∑ j, weights k*kernel z i j (k.val+1) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ k : Fin 15, ∑ i, ∑ j, weights k*kernel z i j (k.val+1) := by
        rw [Finset.sum_comm]
    _ = ∑ k : Fin 15, weights k*‖moment z (k.val+1)‖^2 := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [←Finset.mul_sum,kernel_sum]

lemma pair_sum_bound (z : ι → ℂ) (hz : ∀ i, ‖z i‖=1) :
    (∑ i, ∑ j, ‖z i-z j‖) ≤ Real.sqrt 2 *
      (pairConst*(Fintype.card ι:ℝ)^2-
        ∑ k : Fin 15, weights k*‖moment z (k.val+1)‖^2) := by
  classical
  have h (i j : ι) : ‖z i-z j‖ ≤ Real.sqrt 2 *
      (pairConst-∑ k : Fin 15, weights k*kernel z i j (k.val+1)) := by
    rw [chord_quotient _ _ (hz j)]
    have hu : ‖z i*conj (z j)‖=1 := by simp [norm_mul,hz]
    exact pair_majorant _ hu
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j))
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,weighted_kernel_sum] at hh
  nlinarith only [hh]

lemma moments_drop (z : ι → ℂ) :
    (21/200:ℝ)*‖moment z 2‖^2+(39/1000:ℝ)*‖moment z 3‖^2 ≤
      ∑ k : Fin 15, weights k*‖moment z (k.val+1)‖^2 := by
  classical
  have hsub : ({(1 : Fin 15),2} : Finset (Fin 15)) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : Fin 15 => weights k*‖moment z (k.val+1)‖^2) hsub
    (fun k _ _ => mul_nonneg (weights_nonneg k) (sq_nonneg _))
  have h2 : (21/200:ℝ) ≤ weights (1:Fin 15) := by norm_num [weights]
  have h3 : (39/1000:ℝ) ≤ weights (2:Fin 15) := by
    change (39/1000:ℝ) ≤ 42977247885/1099511627776
    norm_num
  have h2' := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖moment z 2‖)
  have h3' := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖moment z 3‖)
  norm_num only [Finset.sum_insert,Finset.sum_singleton,Finset.mem_singleton,
    show (1:Fin 15) ≠ 2 by decide,not_false_eq_true,Fin.val_one,Fin.val_two] at h
  exact (add_le_add h2' h3').trans h

lemma pair_sum_coarse (z : ι → ℂ) (a : ι) (hz : ∀ i, ‖z i‖=1) :
    (∑ i, ∑ j, ‖z i-z j‖) ≤ Real.sqrt 2 *
      (227/250*(Fintype.card ι:ℝ)^2-
        21/200*anchorMoment z a 2^2-39/1000*anchorMoment z a 3^2) := by
  have h := pair_sum_bound z hz
  have hd := moments_drop z
  have h2 := anchor_sq_le z a (hz a) 2
  have h3 := anchor_sq_le z a (hz a) 3
  have hc : pairConst ≤ (227/250:ℝ) := by norm_num [pairConst]
  have hcn := mul_le_mul_of_nonneg_right hc (sq_nonneg (Fintype.card ι:ℝ))
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
  nlinarith only [hd,h2,h3,hcn]

end
end CircleBound


namespace CircleBound
noncomputable section

lemma scalar_finish (N S D A B : ℝ) (hN : 0 < N)
    (hS : S ≤ Real.sqrt 2*(15/16*N-1/16*A-1/64*B))
    (hD : D ≤ Real.sqrt 2*(227/250*N^2-21/200*A^2-39/1000*B^2)) :
    2*N*S+D ≤ 4*N^2 := by
  have hc := Real.sqrt_nonneg (2:ℝ)
  have hS' := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*N)
  have hA : 0 ≤ Real.sqrt 2*(21/200)*(A+25/42*N)^2 := by positivity
  have hB : 0 ≤ Real.sqrt 2*(39/1000)*(B+125/312*N)^2 := by positivity
  have hNN : 0 ≤ Real.sqrt 2*N^2 := by positivity
  have hmid : 2*N*S+D ≤ (707/250)*Real.sqrt 2*N^2 := by
    nlinarith only [hS',hD,hA,hB,hNN]
  have hc' : (707/500)*Real.sqrt 2 ≤ (2:ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith only [hsq,hc]
  have hlast := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 2*N^2)
  nlinarith only [hmid,hlast]

lemma ordered_pair_eq {m : ℕ} (z : Fin m → ℂ) :
    (∑ i, ∑ j, ‖z i-z j‖) =
      2*(∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0) := by
  classical
  have hp (i j : Fin m) : ‖z i-z j‖ =
      (if i < j then ‖z i-z j‖ else 0)+
        (if j < i then ‖z j-z i‖ else 0) := by
    rcases lt_trichotomy i j with hij | hij | hji
    · simp [hij,not_lt_of_ge (le_of_lt hij)]
    · subst j
      simp
    · simp [hji,not_lt_of_ge (le_of_lt hji),norm_sub_rev]
  calc (∑ i, ∑ j, ‖z i-z j‖) =
      ∑ i, ∑ j, ((if i < j then ‖z i-z j‖ else 0)+
        (if j < i then ‖z j-z i‖ else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hp i j
    _ = (∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0)+
        (∑ i, ∑ j, if j < i then ‖z j-z i‖ else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0)+
        (∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0) := by
          congr 1
          exact Finset.sum_comm
    _ = 2*(∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0) := by ring

lemma whole (n : ℕ) (z : Fin (n+1) → ℂ)
    (hz : ∀ i, ‖z i‖=1) (hbal : ∑ i, z i=0) :
    (∑ j, ‖z 0-z j‖)/(n+1)+
      (∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0)/((n:ℝ)+1)^2 ≤ 2 := by
  have hs := star_sum_bound z 0 hz hbal
  have hd := pair_sum_coarse z 0 hz
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hs hd
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hh := scalar_finish ((n:ℝ)+1) _ _ _ _ hN hs hd
  rw [ordered_pair_eq] at hh
  have hN0 : (n:ℝ)+1 ≠ 0 := ne_of_gt hN
  calc (∑ j, ‖z 0-z j‖)/(n+1)+
      (∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0)/((n:ℝ)+1)^2 =
      ((∑ j, ‖z 0-z j‖)*((n:ℝ)+1)+
        (∑ i, ∑ j, if i < j then ‖z i-z j‖ else 0))/((n:ℝ)+1)^2 := by
          field_simp [hN0]
    _ ≤ 2 := (div_le_iff₀ (sq_pos_of_pos hN)).mpr (by nlinarith only [hh])

end
end CircleBound


theorem OMA.solution : type_of% @OMA.S_mo_136716.main := by
  intro n z hz hbal
  exact CircleBound.whole n z hz hbal
