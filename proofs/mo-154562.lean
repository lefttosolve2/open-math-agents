import OMAStatements.S_mo_154562

namespace AdderProof
open OMA.S_mo_154562
abbrev Word (n k : ℕ) := Fin n → Fin k
abbrev Law (n : ℕ) := Word n 2 → ℝ
abbrev cut {n : ℕ} (p : Law (n+1)) (i : Fin 2) : Law n := fun x => p (Fin.cons i x)

lemma tanPow {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1) : s ^ a ≤ 1 + a*(s-1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted ha (sub_nonneg.mpr ha') hs zero_le_one (show a+(1-a)=1 by ring)
  simpa [Real.one_rpow] using h.trans_eq (by ring)

lemma scalarAux {s t w a : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 ≤ w) (ha : 0 < a) (ha' : a < 1)
    (hst : s+t ≤ 2) (hall : s^2+t^2+2*w ≤ 4) :
    (s^a)^2 + (t^a)^2 + (2:ℝ)^a * w^a ≤ 2+(2:ℝ)^a := by
  let b := (2:ℝ)^a
  have hb : 0 ≤ b := by positivity
  have hb' : b ≤ 2 := by simpa [b] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha'.le
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hba : 2*a ≤ b := by
    have H := Real.add_one_le_exp ((a-1)*Real.log 2)
    have E : Real.exp ((a-1)*Real.log 2) = b/2 := by rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
    rw [E] at H; nlinarith [mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr hl)]
  have hs' := tanPow hs ha.le ha'.le
  have ht' := tanPow ht ha.le ha'.le
  have hw' := tanPow hw ha.le ha'.le
  change (s^a)^2 + (t^a)^2 + b * w^a ≤ 2+b
  have hh : 0 ≤ b*a/2 - a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hba) ha.le]
  nlinarith only [sq_le_sq' (by linarith [Real.rpow_nonneg hs a] : -(1+a*(s-1)) ≤ s^a) hs', sq_le_sq' (by linarith [Real.rpow_nonneg ht a] : -(1+a*(t-1)) ≤ t^a) ht', mul_le_mul_of_nonneg_left hw' hb, mul_nonneg (show 0 ≤ 4-(s^2+t^2+2*w) by linarith) (mul_nonneg hb ha.le), mul_nonneg (show 0 ≤ 2-(s+t) by linarith) (mul_nonneg ha.le (sub_nonneg.mpr hb')), mul_nonneg (sq_nonneg (s-1)) hh, mul_nonneg (sq_nonneg (t-1)) hh]

lemma scalar {x y z a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 < a) (ha' : a < 1)
    (hs : Real.sqrt x + Real.sqrt z ≤ 1) (hxyz : x+y+z ≤ 1) : x^a+y^a+z^a ≤ (1/4:ℝ)^a+(1/2:ℝ)^a+(1/4:ℝ)^a := by
  have he (s : ℝ) (hs : 0 ≤ s) : (s^a)^2 = (s^2)^a := by rw [← Real.rpow_natCast_mul hs, ← Real.rpow_mul_natCast hs]; ring_nf
  have H := scalarAux (s := 2 * Real.sqrt x) (t := 2 * Real.sqrt z) (w := 2*y) (by positivity) (by positivity) (by positivity) ha ha' (by linarith) (by nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hz])
  rw [he _ (by positivity), he _ (by positivity), mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hz, Real.mul_rpow (by positivity) hx, Real.mul_rpow (by positivity) hz, Real.mul_rpow (by norm_num) hy] at H
  have e : (2:ℝ)^a * 2^a = 4^a := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e' : (4:ℝ)^a * (1/4:ℝ)^a = 1 := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e'' : (4:ℝ)^a * (1/2:ℝ)^a = 2^a := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  apply le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ)<4^a)
  norm_num at H
  simp only [mul_add, e', e'']; nlinarith [H, congrArg (· * y^a) e]

lemma scaled {x y z T a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 < a) (ha' : a < 1)
    (hs : Real.sqrt x + Real.sqrt z ≤ Real.sqrt T) (hxyz : x+y+z ≤ T) : x^a+y^a+z^a ≤ ((1/4:ℝ)^a+(1/2:ℝ)^a+(1/4:ℝ)^a)*T^a := by
  by_cases hT : 0 < T
  · have H := scalar (x := x/T) (y := y/T) (z := z/T) (by positivity) (by positivity) (by positivity) ha ha' (by rw [Real.sqrt_div hx, Real.sqrt_div hz, ← add_div, div_le_one (Real.sqrt_pos.mpr hT)]; exact hs) (by rwa [← add_div, ← add_div, div_le_one hT])
    rwa [Real.div_rpow hx hT.le, Real.div_rpow hy hT.le, Real.div_rpow hz hT.le, ← add_div, ← add_div, div_le_iff₀ (Real.rpow_pos_of_pos hT _)] at H
  · have ex : x=0 := by linarith
    have ey : y=0 := by linarith
    have ez : z=0 := by linarith
    have eT : T=0 := by linarith
    simp [ex,ey,ez,eT, Real.zero_rpow ha.ne']

lemma splitSum {n k : ℕ} (f : Word (n+1) k → ℝ) :
    ∑ x, f x = ∑ b, ∑ t, f (Fin.cons b t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin k)).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma consMass {n : ℕ} (p q : Law (n+1)) (k : Fin 3) (z : Word n 3) :
    outputMass p q (Fin.cons k z) = ∑ i : Fin 2, ∑ j : Fin 2,
      if i.val+j.val=k.val then outputMass (cut p i) (cut q j) z else 0 := by
  classical
  unfold outputMass
  rw [splitSum]
  simp_rw [splitSum (n := n) (k := 2) (fun y => ite _ (_ * q y) 0)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i.val+j.val=k.val <;> simp [h, Fin.forall_fin_succ, cut]

lemma addMass {n : ℕ} (p u q v : Law n) (z : Word n 3) :
    outputMass (p+u) (q+v) z = outputMass p q z + outputMass p v z + outputMass u q z + outputMass u v z := by
  classical
  simp only [outputMass, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> ring

lemma massPos {n : ℕ} {p q : Law n} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (z : Word n 3) : 0 ≤ outputMass p q z := by
  classical
  unfold outputMass
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ite_nonneg (mul_nonneg (hp x) (hq y)) le_rfl

lemma powInv {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) : (x ^ a) ^ (1/a) = x := by rw [← Real.rpow_mul hx, mul_one_div_cancel ha.ne', Real.rpow_one]
lemma invPow {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) : (x ^ (1/a)) ^ a = x := by rw [← Real.rpow_mul hx, one_div_mul_cancel ha.ne', Real.rpow_one]

lemma mink {I J : Type} [Fintype I] [Fintype J] {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (f : I → J → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i, (∑ j, (f i j)^a)^(1/a))^a ≤ ∑ j, (∑ i, f i j)^a := by
  classical
  have H (s : Finset J) : (∑ i, (∑ j ∈ s, (f i j)^a)^(1/a))^a ≤ ∑ j ∈ s, (∑ i, f i j)^a := by
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow ha.ne', Real.zero_rpow (inv_ne_zero ha.ne')]
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have h := Real.Lp_add_le_of_nonneg Finset.univ (f := fun i => (f i j)^a) (g := fun i => ∑ k ∈ s, (f i k)^a) (p := 1/a) (by rw [le_div_iff₀ ha]; linarith) (fun i _ => Real.rpow_nonneg (hf _ _) _) (fun i _ => Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hf _ _) _)
      simp only [one_div_one_div, fun i => powInv (hf i j) ha] at h
      exact h.trans (add_le_add le_rfl ih)
  exact H Finset.univ

lemma boundSqrt {x z D u v p q : ℝ} (hD : 0 ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : x ≤ D*u*p) (hz : z ≤ D*v*q) :
    Real.sqrt x + Real.sqrt z ≤ Real.sqrt (D*(u+v)*(p+q)) := by
  apply (add_le_add (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hz)).trans
  simp only [Real.sqrt_mul (mul_nonneg hD hu), Real.sqrt_mul (mul_nonneg hD hv), Real.sqrt_mul (mul_nonneg hD (add_nonneg hu hv)), Real.sqrt_mul hD]
  rw [mul_assoc, mul_assoc, ← mul_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h := sq_nonneg (Real.sqrt u * Real.sqrt q - Real.sqrt v * Real.sqrt p)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [Real.sq_sqrt hu,Real.sq_sqrt hv,Real.sq_sqrt hp,Real.sq_sqrt hq,Real.sq_sqrt (add_nonneg hu hv),Real.sq_sqrt (add_nonneg hp hq)]

set_option maxHeartbeats 2200000 in
lemma bound {a K : ℝ} (ha : 0 < a) (ha' : a < 1) (hK : 0 ≤ K)
    (hs : ∀ x y z T : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → Real.sqrt x + Real.sqrt z ≤ Real.sqrt T → x+y+z ≤ T → x^a+y^a+z^a ≤ K^a*T^a)
    (n : ℕ) (p q : Law n) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    (∑ z, (outputMass p q z)^a)^(1/a) ≤ K^n*(∑ x, p x)*(∑ y, q y) := by
  classical
  induction n with
  | zero =>
    simp [outputMass]
    rw [← one_div]
    apply le_of_eq
    exact powInv (mul_nonneg (hp _) (hq _)) ha
  | succ n ih =>
    let F (k : Fin 3) (z : Word n 3) := outputMass p q (Fin.cons k z)
    have hF (k z) : 0 ≤ F k z := massPos hp hq _
    let E (k : Fin 3) := (∑ z, (F k z)^a)^(1/a)
    have he (k) : 0 ≤ E k := Real.rpow_nonneg (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hF k z) _) _
    have he' (k) : (E k)^a = ∑ z, (F k z)^a := invPow (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hF k z) _) ha
    have e0 (z) : F 0 z = outputMass (cut p 0) (cut q 0) z := by simpa [F, Fin.sum_univ_two] using consMass p q 0 z
    have e1 (z) : F 1 z = outputMass (cut p 0) (cut q 1) z + outputMass (cut p 1) (cut q 0) z := by simpa [F, Fin.sum_univ_two] using consMass p q 1 z
    have e2 (z) : F 2 z = outputMass (cut p 1) (cut q 1) z := by simpa [F, Fin.sum_univ_two] using consMass p q 2 z
    have et (z) : ∑ k, F k z = outputMass (cut p 0+cut p 1) (cut q 0+cut q 1) z := by rw [Fin.sum_univ_three, e0, e1, e2, addMass]; ring
    let P (k) := ∑ x, cut p k x
    let Q (k) := ∑ x, cut q k x
    have hP (k) : 0 ≤ P k := Finset.sum_nonneg fun x _ => hp _
    have hQ (k) : 0 ≤ Q k := Finset.sum_nonneg fun x _ => hq _
    have h0 : E 0 ≤ K^n * P 0 * Q 0 := by dsimp only [E]; simp_rw [e0]; exact ih _ _ (fun x => hp _) (fun x => hq _)
    have h2 : E 2 ≤ K^n * P 1 * Q 1 := by dsimp only [E]; simp_rw [e2]; exact ih _ _ (fun x => hp _) (fun x => hq _)
    let T := K^n*(P 0+P 1)*(Q 0+Q 1)
    have hT : 0 ≤ T := mul_nonneg (mul_nonneg (pow_nonneg hK n) (add_nonneg (hP 0) (hP 1))) (add_nonneg (hQ 0) (hQ 1))
    have hall : E 0+E 1+E 2 ≤ T := by
      have H := mink ha ha' F hF
      change (∑ k, E k)^a ≤ _ at H
      simp_rw [et] at H
      have HH := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun k _ => he k) _) H (by positivity : (0:ℝ) ≤ 1/a)
      rw [powInv (Finset.sum_nonneg fun k _ => he k) ha, Fin.sum_univ_three] at HH
      apply HH.trans
      simpa only [Pi.add_apply, Finset.sum_add_distrib, T, P, Q] using ih (cut p 0+cut p 1) (cut q 0+cut q 1) (fun x => add_nonneg (hp _) (hp _)) (fun x => add_nonneg (hq _) (hq _))
    have H : E 0^a+E 1^a+E 2^a ≤ K^a*T^a := hs _ _ _ _ (he 0) (he 1) (he 2) (boundSqrt (pow_nonneg hK n) (hP 0) (hP 1) (hQ 0) (hQ 1) h0 h2) hall
    have eSum : (∑ z, (outputMass p q z)^a) = E 0^a + E 1^a + E 2^a := by rw [splitSum, Fin.sum_univ_three, he', he', he']
    rw [eSum, splitSum p, splitSum q, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [← Real.mul_rpow hK hT] at H
    have HH := Real.rpow_le_rpow (add_nonneg (add_nonneg (Real.rpow_nonneg (he 0) a) (Real.rpow_nonneg (he 1) a)) (Real.rpow_nonneg (he 2) a)) H (by positivity : (0:ℝ) ≤ 1/a)
    rw [powInv (mul_nonneg hK hT) ha] at HH
    change _ ≤ K^(n+1)*(P 0+P 1)*(Q 0+Q 1)
    dsimp only [T] at HH; rw [pow_succ]; linarith only [HH]
end AdderProof

open AdderProof in
theorem OMA.solution : type_of% @OMA.S_mo_154562.main := by
  intro n _ a ha ha' p q hp hq hP hQ
  let c := (1/4:ℝ)^a+(1/2:ℝ)^a+(1/4:ℝ)^a
  have hc : 0 ≤ c := by positivity
  let K := c ^ (1/a)
  have hK : 0 ≤ K := Real.rpow_nonneg hc _
  have hKa : K^a=c := invPow hc ha
  have H := bound (K := K) ha ha' hK (by intro x y z T hx hy hz h1 h2; rw [hKa]; exact scaled hx hy hz ha ha' h1 h2) n p q hp hq
  rw [hP,hQ,mul_one,mul_one] at H
  have hv := Finset.sum_nonneg (s := Finset.univ) fun z _ => Real.rpow_nonneg (massPos hp hq z) a
  have HH := Real.rpow_le_rpow (Real.rpow_nonneg hv (1/a)) H ha.le
  rw [invPow hv ha] at HH
  have eqn : (K^n)^a = (K^a)^n := by rw [← Real.rpow_natCast_mul hK, ← Real.rpow_mul_natCast hK]; ring_nf
  rw [eqn,hKa] at HH; exact HH