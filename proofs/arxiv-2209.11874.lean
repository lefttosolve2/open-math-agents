import OMAStatements.S_arxiv_2209_11874

namespace PellBounds

open OMA.S_arxiv_2209_11874

lemma omega_re : omega.re = -(1/2 : ℝ) := by
  unfold omega
  rw [Complex.exp_ofReal_mul_I_re]
  rw [show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring,
    Real.cos_two_mul, Real.cos_pi_div_three]
  norm_num

lemma omega_im : omega.im = Real.sqrt 3 / 2 := by
  unfold omega
  rw [Complex.exp_ofReal_mul_I_im]
  rw [show 2 * Real.pi / 3 = Real.pi - (Real.pi / 3) by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

lemma omega_relation : omega * omega = -1 - omega := by
  apply Complex.ext
  · simp [Complex.mul_re,omega_re,omega_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · simp [Complex.mul_im,omega_re,omega_im]
    <;> ring

noncomputable def coord (x y : ℤ) : ℂ := (x : ℂ) + (y : ℂ)*omega

lemma coord_add (a b c d : ℤ) :
    coord (a+c) (b+d) = coord a b + coord c d := by push_cast [coord]; ring

lemma coord_mul (a b c d : ℤ) :
    coord a b * coord c d = coord (a*c-b*d) (a*d+b*c-b*d) := by
  push_cast [coord]
  linear_combination (b : ℂ)*(d : ℂ)*omega_relation

lemma coord_mk (a b : ℤ) : coord a b ∈ integers := by
  exact integers.add_mem (intCast_mem integers a)
    (integers.mul_mem (intCast_mem integers b) omegaInt.property)

noncomputable def el (a b : ℤ) : Eisenstein := ⟨coord a b, coord_mk a b⟩

lemma elements (x : Eisenstein) : ∃ a b : ℤ, (x : ℂ) = coord a b := by
  obtain ⟨x,hx⟩ := x
  change ∃ a b : ℤ, x = coord a b
  induction hx using Subring.closure_induction with
  | mem u hu => obtain rfl := Set.mem_singleton_iff.mp hu; exact ⟨0,1,by simp [coord]⟩
  | zero => exact ⟨0,0,by simp [coord]⟩
  | one => exact ⟨1,0,by simp [coord]⟩
  | add x y hx hy ih jh =>
    obtain ⟨a,b,rfl⟩ := ih
    obtain ⟨c,d,rfl⟩ := jh
    exact ⟨a+c,b+d,(coord_add ..).symm⟩
  | mul x y hx hy ih jh =>
    obtain ⟨a,b,rfl⟩ := ih
    obtain ⟨c,d,rfl⟩ := jh
    exact ⟨a*c-b*d,a*d+b*c-b*d,coord_mul ..⟩
  | neg x hx ih =>
    obtain ⟨a,b,rfl⟩ := ih
    exact ⟨-a,-b,by push_cast [coord]; ring⟩

lemma coord_re (a b : ℤ) : (coord a b).re = (a:ℝ) - (b:ℝ)/2 := by
  simp [coord, Complex.mul_re,omega_re] <;> ring

lemma coord_im (a b : ℤ) : (coord a b).im = (b:ℝ)*Real.sqrt 3/2 := by
  simp [coord, Complex.mul_im,omega_im] <;> ring

lemma coord_inj {a b c d : ℤ} (h : coord a b = coord c d) : a=c ∧ b=d := by
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [coord_re] at hr
  simp only [coord_im] at hi
  have hs : 0 < Real.sqrt 3 := by positivity
  have hb : (b:ℝ) = d := by nlinarith [hi, mul_self_nonneg (Real.sqrt 3)]
  exact ⟨by exact_mod_cast (show (a:ℝ) = c by linarith),by exact_mod_cast hb⟩

def quad (a b : ℤ) : ℤ := a*a-a*b+b*b

lemma coord_norm (a b : ℤ) : ‖coord a b‖^2 = (quad a b : ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply,coord_re,coord_im]
  push_cast [quad]
  linear_combination ((b:ℝ)^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

lemma quad_lower (a b : ℤ) : a*a+b*b ≤ 2*quad a b := by
  unfold quad
  nlinarith [sq_nonneg (a-b)]

lemma norm_ge_one {x : Eisenstein} (hx : x ≠ 0) : 1 ≤ ‖(x:ℂ)‖ := by
  obtain ⟨a,b,h⟩ := elements x
  have hp : 0 < ‖(x:ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast hx)
  have hn : 0 < (quad a b : ℝ) := by rw [←coord_norm,←h]; positivity
  have hi : 1 ≤ quad a b := by
    have hpos : 0 < quad a b := by exact_mod_cast hn
    omega
  have hr : (1:ℝ) ≤ quad a b := by exact_mod_cast hi
  rw [←coord_norm,←h] at hr
  nlinarith [norm_nonneg (x:ℂ)]

end PellBounds

namespace PellBounds

open OMA.S_arxiv_2209_11874

noncomputable def size (x : Eisenstein) : ℕ := ⌊‖(x:ℂ)‖^2⌋₊

lemma cast_size (x : Eisenstein) : (size x : ℝ) = ‖(x:ℂ)‖^2 := by
  obtain ⟨a,b,h⟩ := elements x
  have hn : 0 ≤ quad a b := by
    exact_mod_cast (show (0:ℝ) ≤ quad a b by rw [←coord_norm]; positivity)
  have hr : ((quad a b).toNat : ℝ) = quad a b := by exact_mod_cast Int.toNat_of_nonneg hn
  simp only [size,h,coord_norm,←hr,Nat.floor_natCast]

lemma size_pos {x : Eisenstein} (hx : x ≠ 0) : 0 < size x := by
  have h := norm_ge_one hx
  have : (0:ℝ) < size x := by rw [cast_size]; positivity
  exact_mod_cast this

lemma size_mul (x y : Eisenstein) : size (x*y) = size x * size y := by
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_mul,cast_size,cast_size,cast_size,Subring.coe_mul,norm_mul,mul_pow]

lemma gauss_norm_denom (a : Eisenstein) : a ∣ (size a : Eisenstein) := by
  obtain ⟨x,y,h⟩ := elements a
  refine ⟨el (x-y) (-y),?_⟩
  apply Subtype.ext
  change (↑(size a) : ℂ) = (a:ℂ) * coord (x-y) (-y)
  rw [h,coord_mul]
  have eq : (size a : ℂ) = quad x y := by
    have hr := cast_size a
    rw [h,coord_norm] at hr
    exact_mod_cast hr
  rw [eq]
  push_cast [coord,quad]
  ring

lemma el_formula (x y : ℤ) : el x y = (x : Eisenstein)+(y:Eisenstein)*omegaInt := by
  apply Subtype.ext
  rfl

lemma quot_surj {a : Eisenstein} (ha : a ≠ 0) :
    Function.Surjective (fun t : Fin (size a) × Fin (size a) =>
      Ideal.Quotient.mk (Ideal.span {a}) (el t.1.val t.2.val)) := by
  let I : Ideal Eisenstein := Ideal.span {a}
  let q := Ideal.Quotient.mk I
  have hk : (0:ℤ) < size a := by exact_mod_cast size_pos ha
  have hzero : q (size a : Eisenstein) = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (gauss_norm_denom a))
  have hz : ((size a : ℕ) : Eisenstein ⧸ I) = 0 := by simpa [q] using hzero
  let red (i : ℤ) : Fin (size a) :=
    ⟨(i % size a).toNat, by
      have h₀ := Int.emod_nonneg i (ne_of_gt hk)
      have h₁ := Int.emod_lt_of_pos i hk
      omega⟩
  have reduct (i : ℤ) : ((red i).val : Eisenstein ⧸ I) = (i : Eisenstein ⧸ I) := by
    have hm : ((red i).val : ℤ) = i % size a := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hk))
    have he : i % (size a : ℤ) = i - (size a : ℤ) * (i / size a) := Int.emod_def _ _
    have hcast := congrArg (fun z : ℤ => (z : Eisenstein ⧸ I)) (hm.trans he)
    push_cast at hcast
    simpa [hz] using hcast
  intro z
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I) z
  obtain ⟨i,j,h⟩ := elements w
  have hw : w = el i j := Subtype.ext h
  refine ⟨(red i,red j),?_⟩
  change q (el ((red i).val : ℤ) ((red j).val : ℤ)) = q w
  rw [hw,el_formula,el_formula,map_add,map_add,map_mul,map_mul]
  simp only [map_intCast,map_natCast,Int.cast_natCast,reduct]

lemma omega_norm : ‖omega‖ = 1 := by exact Complex.norm_exp_ofReal_mul_I _

lemma omega_diff (i j : Fin 3) : ‖omega^i.val-omega^j.val‖ < 2 := by
  have h : ‖omega^i.val-omega^j.val‖^2 < 4 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two,omega_relation,Complex.sub_re,Complex.sub_im,omega_re,omega_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith [norm_nonneg (omega^i.val-omega^j.val)]

lemma omega_powers_ne {i j : Fin 3} (h : i ≠ j) :
    omega^i.val ≠ omega^j.val := by
  have he : omega = Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) := by
    unfold omega
    congr 1
    push_cast
    ring
  have hp : IsPrimitiveRoot omega 3 := by
    rw [he]
    exact Complex.isPrimitiveRoot_exp 3 (by decide)
  exact fun e => h (Fin.ext (hp.pow_inj i.isLt j.isLt e))

lemma primary_prime_norm {p : Eisenstein} (hp : Prime p) (hpri : (3 : Eisenstein) ∣ p-1) :
    2 ≤ ‖(p:ℂ)‖ := by
  obtain ⟨w,hw⟩ := hpri
  have hn : w ≠ 0 := by
    intro h
    rw [h,mul_zero,sub_eq_zero] at hw
    exact hp.not_unit (hw ▸ isUnit_one)
  have h := norm_ge_one hn
  have he : (p:ℂ)-1 = 3*(w:ℂ) := by exact congrArg Subtype.val hw
  have he' := congrArg norm he
  rw [norm_mul] at he'
  norm_num at he'
  have ht := norm_sub_le (p:ℂ) 1
  rw [norm_one] at ht
  linarith

lemma prime_symbol_bound (b p : Eisenstein) (hp : Prime p) (hpri : (3:Eisenstein) ∣ p-1) :
    ‖primeSymbol b p‖ ≤ 1 := by
  classical
  let e := (⌊‖(p:ℂ)‖ ^ 2⌋₊ - 1)/3
  let P (i : Fin 3) := p ∣ b^e-omegaInt^i.val
  have uniq {i j : Fin 3} (hi : P i) (hj : P j) : i=j := by
    by_contra ne
    obtain ⟨v,hv⟩ := dvd_sub hj hi
    have hh : (omegaInt^i.val-omegaInt^j.val) = p*v := by
      calc _ = (b^e-omegaInt^j.val) - (b^e-omegaInt^i.val) := by ring
           _ = _ := hv
    have hc : omega^i.val-omega^j.val = (p:ℂ)*(v:ℂ) := by exact congrArg Subtype.val hh
    have hz : v ≠ 0 := by
      intro h
      rw [h] at hc
      simp at hc
      exact omega_powers_ne ne (sub_eq_zero.mp hc)
    have hp' := primary_prime_norm hp hpri
    have hv' := norm_ge_one hz
    have ht := omega_diff i j
    rw [hc,norm_mul] at ht
    nlinarith
  change ‖∑ i : Fin 3, if P i then omega^i.val else 0‖ ≤ 1
  by_cases h : ∃ i, P i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hi,norm_pow,omega_norm]
    · intro j _ hj
      simp only [if_neg (fun h => hj (uniq h hi))]
    · simp
  · push_neg at h
    simp [h]

lemma cubic_symbol_bound (a b : Eisenstein) : ‖cubicSymbol b a‖ ≤ 1 := by
  classical
  unfold cubicSymbol
  dsimp only
  split
  next h =>
    rw [norm_prod]
    apply Finset.prod_le_one
    · intros; positivity
    · intro p hp
      have hh := h.mem_toFinset.mp hp
      exact prime_symbol_bound b p hh.1 hh.2.1
  next => simp

end PellBounds

namespace PellBounds

open OMA.S_arxiv_2209_11874

lemma additive_norm (z : ℂ) : ‖additiveCharacter z‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

lemma gauss_bound (μ : ℂ) {a : Eisenstein} (ha : a ≠ 0) :
    ‖gaussSum μ a‖ ≤ ‖(a:ℂ)‖^4 := by
  classical
  let I : Ideal Eisenstein := Ideal.span {a}
  have sur := quot_surj ha
  letI : Finite (Eisenstein ⧸ I) := Finite.of_surjective _ sur
  letI := Fintype.ofFinite (Eisenstein ⧸ I)
  have card : Fintype.card (Eisenstein ⧸ I) ≤ size a * size a := by
    simpa [Fintype.card_prod] using Fintype.card_le_of_surjective _ sur
  unfold OMA.S_arxiv_2209_11874.gaussSum
  change ‖∑' r : Eisenstein ⧸ I, cubicSymbol (3*r.out) a *
    additiveCharacter (3*μ*(r.out:ℂ)/(a:ℂ))‖ ≤ _
  rw [tsum_fintype]
  calc
    _ ≤ ∑ r : Eisenstein ⧸ I, ‖cubicSymbol (3*r.out) a *
          additiveCharacter (3*μ*(r.out:ℂ)/(a:ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Eisenstein ⧸ I, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      simpa only [norm_mul,additive_norm,mul_one] using cubic_symbol_bound a (3*r.out)
    _ ≤ ((size a:ℝ)*(size a:ℝ)) := by simpa using (show (Fintype.card (Eisenstein ⧸ I):ℝ) ≤ _ by exact_mod_cast card)
    _ = ‖(a:ℂ)‖^4 := by rw [cast_size]; ring

lemma additive_integer (x : Eisenstein) : additiveCharacter (x:ℂ) = 1 := by
  obtain ⟨a,b,h⟩ := elements x
  unfold additiveCharacter
  rw [h,coord_re]
  convert Complex.exp_int_mul_two_pi_mul_I (2*a-b) using 2
  push_cast
  ring

lemma gauss_one (μ : Eisenstein) : gaussSum (μ:ℂ) 1 = 1 := by
  classical
  let I : Ideal Eisenstein := Ideal.span {(1:Eisenstein)}
  have htop : I = ⊤ := by simp [I]
  haveI : Subsingleton (Eisenstein ⧸ I) := htop ▸ inferInstance
  have hs (b : Eisenstein) : cubicSymbol b 1 = 1 := by
    have empty : {p : Eisenstein | Prime p ∧ (3:Eisenstein) ∣ p-1 ∧ p ∣ 1} = ∅ := by
      ext p
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      rintro ⟨hp,_,hd⟩
      exact hp.not_unit (isUnit_of_dvd_one hd)
    simp [cubicSymbol,empty]
  unfold OMA.S_arxiv_2209_11874.gaussSum
  change (∑' r : Eisenstein ⧸ I, cubicSymbol (3*r.out) 1 *
    additiveCharacter (3*(μ:ℂ)*(r.out:ℂ)/(1:ℂ))) = 1
  rw [tsum_eq_single (0:Eisenstein ⧸ I) (fun b h => (h (Subsingleton.elim b 0)).elim)]
  simp only [hs,one_mul,div_one]
  exact additive_integer (3*μ*(0:Eisenstein ⧸ I).out)

lemma primary_nonzero {a : Eisenstein} (ha : (3:Eisenstein) ∣ a-1) : a ≠ 0 := by
  rintro rfl
  obtain ⟨v,hv⟩ := ha
  have hne : v ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
  have h := norm_ge_one hne
  have e : (0:ℂ)-1 = 3*(v:ℂ) := by exact congrArg Subtype.val hv
  have he := congrArg norm e
  norm_num [norm_mul] at he
  linarith

lemma norm_lambda_sq : ‖lambda‖^2 = 3 := by
  have h : lambda = coord 1 2 := by unfold lambda coord; push_cast; ring
  rw [h,coord_norm]
  norm_num [quad]

lemma lambda_norm : ‖lambda‖ = Real.sqrt 3 :=
  ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).2 norm_lambda_sq.symm).symm

lemma lambda_ne : lambda ≠ 0 := by
  intro h
  have t := norm_lambda_sq
  rw [h,norm_zero] at t
  norm_num at t

lemma phase_norm (j : Fin 3) : ‖phase j‖ = 1 := by
  unfold phase
  split
  · simp
  · exact Complex.norm_exp_ofReal_mul_I _

lemma norm_signed {u : ℂ} (hu : u=1 ∨ u= -1) : ‖u‖=1 := by rcases hu with rfl|rfl <;> simp

lemma index_first {μ : ℂ} {a b : Eisenstein} {n : ℕ} {j : Fin 3} {u : ℂ}
    (hn : 1 ≤ n) (hu : u = 1 ∨ u = -1)
    (h : μ = u * omega^j.val * lambda^((3*(n:ℤ))-4) * (a:ℂ) * (b:ℂ)^3) :
    ‖lambda^3*μ‖ = ‖lambda‖^(3*n-1)*‖(a:ℂ)‖*‖(b:ℂ)‖^3 := by
  have hp : lambda^3*lambda^((3*(n:ℤ))-4) = lambda^(3*n-1) := by
    rw [← zpow_natCast (n:=3) lambda, ← zpow_add₀ lambda_ne, ← zpow_natCast (n:=3*n-1) lambda]
    congr 1
    omega
  rw [h, show lambda^3*(u*omega^j.val*lambda^((3*(n:ℤ))-4)*(a:ℂ)*(b:ℂ)^3) =
    u*omega^j.val*(lambda^3*lambda^((3*(n:ℤ))-4))*(a:ℂ)*(b:ℂ)^3 by ring, hp]
  simp only [norm_mul,norm_pow,norm_signed hu,omega_norm,one_pow,one_mul]

lemma index_second {μ : ℂ} {a b : Eisenstein} {n : ℕ} {u : ℂ}
    (hu : u = 1 ∨ u = -1)
    (h : μ = u * lambda^((3*(n:ℤ))-3) * (a:ℂ) * (b:ℂ)^3) :
    ‖lambda^3*μ‖ = ‖lambda‖^(3*n)*‖(a:ℂ)‖*‖(b:ℂ)‖^3 := by
  have hp : lambda^3*lambda^((3*(n:ℤ))-3) = lambda^(3*n) := by
    rw [← zpow_natCast (n:=3) lambda, ← zpow_add₀ lambda_ne, ← zpow_natCast (n:=3*n) lambda]
    congr 1
    omega
  rw [h, show lambda^3*(u*lambda^((3*(n:ℤ))-3)*(a:ℂ)*(b:ℂ)^3) =
    u*(lambda^3*lambda^((3*(n:ℤ))-3))*(a:ℂ)*(b:ℂ)^3 by ring, hp]
  simp only [norm_mul,norm_pow,norm_signed hu,one_mul]

end PellBounds

namespace PellBounds

open OMA.S_arxiv_2209_11874

lemma lambda_one : 1 ≤ ‖lambda‖ := by nlinarith [norm_lambda_sq,norm_nonneg lambda]

lemma half_power (n : ℕ) : (3:ℝ)^((n:ℝ)/2) = ‖lambda‖^n := by
  rw [lambda_norm,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
  congr 1
  ring

lemma factor_first (n : ℕ) : (3:ℝ)^((n:ℝ)/2+2) ≤ 27*‖lambda‖^n := by
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 3),half_power]
  norm_num
  linarith [pow_nonneg (norm_nonneg lambda) n]

lemma factor_second (n : ℕ) : (3:ℝ)^(((n:ℝ)+5)/2) ≤ 27*‖lambda‖^n := by
  rw [show ((n:ℝ)+5)/2 = (n:ℝ)/2+5/2 by ring,Real.rpow_add (by norm_num : (0:ℝ) < 3),half_power]
  have h : (3:ℝ)^(5/2:ℝ) ≤ (3:ℝ)^3 := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le <;> norm_num
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg lambda) n)]

lemma theta_factor_bound (a b : Eisenstein) (μ : ℂ) (f t : ℝ) (m n : ℕ)
    (hp : ThetaDecomposition a b) (hnt : n ≤ m)
    (ht : t = ‖lambda‖^m * ‖(a:ℂ)‖ * ‖(b:ℂ)‖^3)
    (hf : 0 ≤ f) (hf' : f ≤ 27*‖lambda‖^n) :
    ‖gaussSum μ a‖ * (‖(b:ℂ)/(a:ℂ)‖ * f) ≤ 27*t^6 := by
  have ha := norm_ge_one (primary_nonzero hp.2.1)
  have hb := norm_ge_one (primary_nonzero hp.2.2)
  have hm := one_le_pow₀ lambda_one (n:=m)
  have hnm := pow_le_pow_right₀ lambda_one hnt
  have hb3 : 1 ≤ ‖(b:ℂ)‖^3 := one_le_pow₀ hb
  have hbb : ‖(b:ℂ)‖ ≤ ‖(b:ℂ)‖^3 := by nlinarith [mul_self_nonneg (‖(b:ℂ)‖-1),pow_nonneg (sub_nonneg.mpr hb) 3]
  have h1 : ‖lambda‖^n ≤ t := by
    rw [ht]
    calc _ ≤ ‖lambda‖^m := hnm
         _ ≤ ‖lambda‖^m*‖(a:ℂ)‖ := le_mul_of_one_le_right (by positivity) ha
         _ ≤ _ := le_mul_of_one_le_right (by positivity) hb3
  have h2 : ‖(a:ℂ)‖ ≤ t := by
    rw [ht]
    calc _ ≤ ‖lambda‖^m*‖(a:ℂ)‖ := le_mul_of_one_le_left (by positivity) hm
         _ ≤ _ := le_mul_of_one_le_right (by positivity) hb3
  have h3 : ‖(b:ℂ)‖ ≤ t := by
    rw [ht]
    exact hbb.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hm ha))
  have ht0 : 0 ≤ t := (norm_nonneg _).trans h2
  have hr : ‖(b:ℂ)/(a:ℂ)‖ ≤ t := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) ha).trans h3
  calc
    _ ≤ t^4 * (t*(27*t)) := mul_le_mul
      ((gauss_bound μ (primary_nonzero hp.2.1)).trans (pow_le_pow_left₀ (by positivity) h2 4))
      (mul_le_mul hr (hf'.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))) hf ht0)
      (mul_nonneg (norm_nonneg _) hf) (pow_nonneg ht0 _)
    _ = _ := by ring

lemma theta_bound (μ : ℂ) : ‖theta μ‖ ≤ 27*‖lambda^3*μ‖^6 := by
  classical
  unfold theta
  split
  next h =>
    obtain hh | hh := Classical.choose_spec h
    · obtain ⟨a,b,n,j,u,hp,hn,hu,he,hz⟩ := hh
      rw [hz,norm_mul,norm_mul,phase_norm,one_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
      exact theta_factor_bound a b _ _ _ (3*n-1) n hp (by omega) (index_first hn hu he) (by positivity) (factor_first n)
    · obtain ⟨a,b,n,u,hp,hu,he,hz⟩ := hh
      rw [hz,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
      exact theta_factor_bound a b _ _ _ (3*n) n hp (by omega) (index_second hu he) (by positivity) (factor_second n)
  next => simp; positivity

end PellBounds

namespace PellBounds

open OMA.S_arxiv_2209_11874
open scoped Topology

noncomputable def lamEl : Eisenstein := 1+2*omegaInt

lemma lamEl_coe : (lamEl:ℂ) = lambda := rfl

lemma lambda_square : lambda^2 = -(3:ℂ) := by
  unfold lambda
  linear_combination 4*omega_relation

lemma lambda_cube : lambda^3 = -3*lambda := by rw [pow_succ,lambda_square]

noncomputable def shift (a : Eisenstein) : Eisenstein := lamEl^3+2*a
noncomputable def nu (a : Eisenstein) : ℂ := (a:ℂ)/lambda^3
noncomputable def other (a : Eisenstein) : ℂ := 1+2*nu a
noncomputable def weight (a : Eisenstein) : ℕ := size a * size (shift a)
noncomputable def coeff (a : Eisenstein) : ℂ := theta (nu a)*star (theta (other a))
noncomputable def scaled (a : Eisenstein) : ℂ := coeff a * ((729:ℝ)/(weight a:ℝ) : ℝ)^5

lemma unscale_nu (a : Eisenstein) : lambda^3*nu a = (a:ℂ) := by
  unfold nu
  field_simp [lambda_ne]

lemma unscale_other (a : Eisenstein) : lambda^3*other a = (shift a:ℂ) := by
  change lambda^3*(1+2*((a:ℂ)/lambda^3)) = lambda^3+2*(a:ℂ)
  field_simp [lambda_ne]

lemma weight_norm (a : Eisenstein) : (weight a : ℝ) = ‖(a:ℂ)‖^2*‖(shift a:ℂ)‖^2 := by
  simp only [weight,Nat.cast_mul,cast_size]

lemma base_norm (a : Eisenstein) : ‖nu a*other a‖^2 = (weight a:ℝ)/729 := by
  rw [weight_norm,←unscale_nu,←unscale_other,norm_mul,norm_mul,norm_mul,norm_pow]
  have h : ‖lambda‖^6 = 27 := by linear_combination (‖lambda‖^4+3*‖lambda‖^2+9)*norm_lambda_sq
  have hh : (‖lambda‖^3)^2 = 27 := by simpa only [←pow_mul] using h
  rw [mul_pow,mul_pow,mul_pow,hh]
  ring

lemma coeff_bound (a : Eisenstein) : ‖coeff a‖ ≤ 729*(weight a:ℝ)^3 := by
  rw [coeff,norm_mul,norm_star,weight_norm]
  have h := theta_bound (nu a)
  have g := theta_bound (other a)
  rw [unscale_nu] at h
  rw [unscale_other] at g
  calc _ ≤ (27*‖(a:ℂ)‖^6)*(27*‖(shift a:ℂ)‖^6) :=
         mul_le_mul h g (norm_nonneg _) (by positivity)
       _ = _ := by ring

noncomputable def parametrization : ℤ × ℤ ≃ Eisenstein :=
  Equiv.ofBijective (fun t => el t.1 t.2) (by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      exact Prod.ext (coord_inj (congrArg Subtype.val h)).1 (coord_inj (congrArg Subtype.val h)).2
    · intro a
      obtain ⟨x,y,h⟩ := elements a
      exact ⟨(x,y),Subtype.ext h.symm⟩)

noncomputable def harmonic (i : ℤ) : ℝ := (1+(i:ℝ)^2)⁻¹

lemma harmonic_summable : Summable harmonic := by
  have hp := (Real.summable_one_div_int_pow (p:=2)).mpr (by decide)
  have hz : Summable (fun i : ℤ => if i=0 then (1:ℝ) else 0) := by
    exact (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
  apply (hz.add hp).of_nonneg_of_le (fun i => by unfold harmonic; positivity)
  intro i
  by_cases h : i = 0
  · simp [h,harmonic]
  · simp only [h,if_false,zero_add,harmonic,one_div]
    exact inv_anti₀ (by exact sq_pos_of_ne_zero (by exact_mod_cast h)) (by linarith)

lemma scaled_bound (x y : ℤ) :
    ‖scaled (el x y)‖ ≤ (6561*(729:ℝ)^5)*(harmonic x * harmonic y) := by
  let a := el x y
  by_cases hz : weight a = 0
  · change ‖scaled a‖ ≤ _
    simp [scaled,hz,harmonic]
    positivity
  let q : ℝ := weight a
  have hq : 1 ≤ q := by change (1:ℝ) ≤ (weight a:ℝ); exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hq0 : 0 < q := by linarith
  have hNs : 1 ≤ size (shift a) := by
    have hh : 0 < size a * size (shift a) := Nat.pos_of_ne_zero hz
    exact Nat.one_le_iff_ne_zero.mpr (fun h => by simp [h] at hh)
  have hle : (size a:ℝ) ≤ q := by
    change (size a:ℝ) ≤ ((size a * size (shift a):ℕ):ℝ)
    push_cast
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hNs)
  have hx := quad_lower x y
  have hr : (x:ℝ)^2+(y:ℝ)^2 ≤ 2*(size a:ℝ) := by
    rw [cast_size]
    change (x:ℝ)^2+(y:ℝ)^2 ≤ 2*‖coord x y‖^2
    rw [coord_norm]
    exact_mod_cast (by simpa [pow_two] using hx : x^2+y^2 ≤ 2*quad x y)
  have hx' : 1+(x:ℝ)^2 ≤ 3*q := by nlinarith [sq_nonneg (y:ℝ)]
  have hy' : 1+(y:ℝ)^2 ≤ 3*q := by nlinarith [sq_nonneg (x:ℝ)]
  have hd := mul_le_mul hx' hy' (by positivity : 0 ≤ 1+(y:ℝ)^2) (by positivity : 0 ≤ 3*q)
  change ‖scaled a‖ ≤ _
  rw [scaled,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (729:ℝ)/(weight a:ℝ) by positivity)]
  calc ‖coeff a‖*(729/q)^5 ≤ (729*q^3)*(729/q)^5 :=
         mul_le_mul_of_nonneg_right (coeff_bound a) (by positivity)
       _ = 729*(729:ℝ)^5/q^2 := by field_simp <;> ring
       _ ≤ _ := by
         unfold harmonic
         field_simp
         nlinarith only [hd]

lemma scaled_summable : Summable (fun a => ‖scaled a‖) := by
  apply parametrization.summable_iff.mp
  have h := harmonic_summable.mul_of_nonneg harmonic_summable
    (fun _ => by unfold harmonic; positivity) (fun _ => by unfold harmonic; positivity)
  exact (h.mul_left (6561*(729:ℝ)^5)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => scaled_bound p.1 p.2)

lemma scaled_zero (a : Eisenstein) (h : weight a = 0) : scaled a = 0 := by simp [scaled,h]

end PellBounds

namespace PellBounds

open OMA.S_arxiv_2209_11874

lemma primary_small {a : Eisenstein} (h : (3:Eisenstein) ∣ a-1) (ha : ‖(a:ℂ)‖ < 2) : a=1 := by
  obtain ⟨v,hv⟩ := h
  by_cases e : v = 0
  · exact sub_eq_zero.mp (by simpa [e] using hv)
  · have hv' := norm_ge_one e
    have hh : (a:ℂ)-1 = 3*(v:ℂ) := by exact congrArg Subtype.val hv
    have ht := norm_sub_le (a:ℂ) 1
    rw [hh,norm_mul,norm_one] at ht
    norm_num at ht
    linarith

lemma primary_not_three {a : Eisenstein} (h : (3:Eisenstein) ∣ a-1) : ‖(a:ℂ)‖ ≠ 3 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨x,y,hxy⟩ := elements v
  have he : (a:ℂ) = coord (1+3*x) (3*y) := by
    have h' : (a:ℂ)-1 = 3*(v:ℂ) := by exact congrArg Subtype.val hv
    rw [hxy] at h'
    push_cast [coord] at h' ⊢
    linear_combination h'
  intro hn
  have hs := coord_norm (1+3*x) (3*y)
  rw [←he,hn] at hs
  have hi : quad (1+3*x) (3*y) = 9 := by exact_mod_cast (show (quad (1+3*x) (3*y):ℝ)=9 by linarith)
  have eq : quad (1+3*x) (3*y) = 1+3*(2*x+3*x^2-y-3*x*y+3*y^2) := by unfold quad;ring
  rw [eq] at hi
  omega

lemma unit_index (s : ℂ) (hs : s=1 ∨ s= -1) (j : Fin 3) :
    ‖lambda^3*(s*omega^j.val/lambda)‖ = 3 := by
  rw [show lambda^3*(s*omega^j.val/lambda) = lambda^2*(s*omega^j.val) by field_simp [lambda_ne] <;> ring]
  simp [norm_mul,norm_pow,omega_norm,norm_signed hs,norm_lambda_sq]

lemma low_degree (m : ℕ) (a b : Eisenstein) (hp : ThetaDecomposition a b)
    (e : (3:ℝ) = ‖lambda‖^m * ‖(a:ℂ)‖ * ‖(b:ℂ)‖^3) : m ≤ 2 := by
  have ha := norm_ge_one (primary_nonzero hp.2.1)
  have hb := one_le_pow₀ (norm_ge_one (primary_nonzero hp.2.2)) (n:=3)
  by_contra! h
  have h₁ := pow_le_pow_right₀ lambda_one (show 3 ≤ m by omega)
  have h₂ := le_mul_of_one_le_right (show 0 ≤ ‖lambda‖^m by positivity) ha
  have h₃ := le_mul_of_one_le_right (show 0 ≤ ‖lambda‖^m*‖(a:ℂ)‖ by positivity) hb
  have hl : 1 < ‖lambda‖ := by nlinarith [norm_lambda_sq,norm_nonneg lambda]
  have hc : 3 < ‖lambda‖^3 := by rw [pow_succ,norm_lambda_sq]; linarith
  linarith

lemma signed_powers (i j : Fin 3) {s u : ℂ} (hs : s=1 ∨ s= -1) (hu : u=1 ∨ u= -1)
    (he : s*omega^i.val = u*omega^j.val) : i=j := by
  have hn (k l : Fin 3) : omega^k.val ≠ -omega^l.val := by
    intro h
    have hr := congrArg Complex.re h
    fin_cases k <;> fin_cases l <;>
      norm_num [pow_two,omega_relation,omega_re] at hr
  by_contra h
  rcases hs with rfl|rfl <;> rcases hu with rfl|rfl
  · exact omega_powers_ne h (by simpa using he)
  · exact hn i j (by simpa using he)
  · exact hn j i (by simpa using he.symm)
  · exact omega_powers_ne h (by simpa using he)

lemma gauss_unit_arg (j : Fin 3) : OMA.S_arxiv_2209_11874.gaussSum (omega^j.val*lambda^2) 1 = 1 := by
  have h : ((omegaInt^j.val*lamEl^2 : Eisenstein):ℂ) = omega^j.val*lambda^2 := by
    simp only [Subring.coe_mul,Subring.coe_pow,lamEl_coe]
    rfl
  rw [←h]
  exact gauss_one _

noncomputable def amp : ℝ := (3:ℝ)^(5/2:ℝ)

lemma amp_pos : 0 < amp := by unfold amp; positivity

lemma theta_value_unit (s : ℂ) (hs : s=1 ∨ s= -1) (j : Fin 3) (z : ℂ)
    (hz : ThetaValue (s*omega^j.val/lambda) z) : z = phase j * (amp:ℂ) := by
  rcases hz with ⟨a,b,n,k,u,hp,hn,hu,he,hz⟩ | ⟨a,b,n,u,hp,hu,he,hz⟩
  · have e := index_first hn hu he
    rw [unit_index s hs j] at e
    have hm := low_degree _ a b hp e
    have h1 : n=1 := by omega
    subst n
    norm_num [norm_lambda_sq] at e
    have hA := norm_ge_one (primary_nonzero hp.2.1)
    have hB := norm_ge_one (primary_nonzero hp.2.2)
    have hB3 := one_le_pow₀ hB (n:=3)
    have hBB : ‖(b:ℂ)‖ ≤ ‖(b:ℂ)‖^3 := by simpa using (pow_le_pow_right₀ hB (by decide : 1 ≤ 3))
    have ha : a = 1 := primary_small hp.2.1 (by nlinarith [mul_le_mul_of_nonneg_left hB3 (norm_nonneg (a:ℂ))])
    have hb : b = 1 := primary_small hp.2.2 (by nlinarith [mul_le_mul_of_nonneg_right hA (pow_nonneg (norm_nonneg (b:ℂ)) 3)])
    subst a; subst b
    have H : s*omega^j.val = u*omega^k.val := by
      norm_num [zpow_neg_one] at he
      field_simp [lambda_ne] at he
      simpa [mul_comm,mul_left_comm,mul_assoc] using he
    obtain rfl := signed_powers j k hs hu H
    rw [hz,gauss_unit_arg]
    norm_num [amp]
  · have e := index_second hu he
    rw [unit_index s hs j] at e
    have H := low_degree _ a b hp e
    have hn : n=0 := by omega
    subst n
    norm_num at e
    have hA := norm_ge_one (primary_nonzero hp.2.1)
    have hB := norm_ge_one (primary_nonzero hp.2.2)
    have hb : b=1 := primary_small hp.2.2 (by
      by_contra! h
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3
      nlinarith [mul_le_mul_of_nonneg_right hA (pow_nonneg (norm_nonneg (b:ℂ)) 3)])
    subst b
    exact (primary_not_three hp.2.1 (by simpa using e.symm)).elim

lemma theta_unit (s : ℂ) (hs : s=1 ∨ s= -1) (j : Fin 3) :
    theta (s*omega^j.val/lambda) = phase j*(amp:ℂ) := by
  classical
  have ex : ∃ z, ThetaValue (s*omega^j.val/lambda) z := by
    refine ⟨_,Or.inl ⟨1,1,1,j,s,?_,le_rfl,hs,?_,rfl⟩⟩
    · simp [ThetaDecomposition]
    · norm_num [div_eq_mul_inv]
  unfold theta
  rw [dif_pos ex]
  exact theta_value_unit s hs j _ (Classical.choose_spec ex)

lemma phase_re_pos (j : Fin 3) : 0 < (phase j).re := by
  unfold phase
  split
  · norm_num
  · rw [Complex.exp_ofReal_mul_I_re]
    apply Real.cos_pos_of_mem_Ioo
    split <;> constructor <;> linarith [Real.pi_pos]

end PellBounds

namespace PellBounds

open OMA.S_arxiv_2209_11874

lemma shift_el (x y : ℤ) : shift (el x y) = el (2*x-3) (2*y-6) := by
  apply Subtype.ext
  change lambda^3+2*coord x y = coord (2*x-3) (2*y-6)
  rw [lambda_cube]
  push_cast [coord,lambda]
  ring

lemma int_size_el (x y : ℤ) : (size (el x y):ℤ) = quad x y := by
  have h := cast_size (el x y)
  change (size (el x y):ℝ) = ‖coord x y‖^2 at h
  rw [coord_norm] at h
  exact_mod_cast h

lemma int_weight_el (x y : ℤ) :
    (weight (el x y):ℤ) = quad x y * quad (2*x-3) (2*y-6) := by
  simp only [weight,Nat.cast_mul,shift_el,int_size_el]

def translateIdx (i : Fin 27) : ℤ := (i.val:ℤ)-13

set_option maxRecDepth 4096 in
def finite_shell :
    ∀ i j : Fin 27,
      let x := translateIdx i
      let y := translateIdx j
      quad x y*quad (2*x-3) (2*y-6) = 81 → (x=0 ∧ y=3) ∨ (x=3 ∧ y=3) := by
  decide

lemma shell_coords (x y : ℤ) (h : quad x y*quad (2*x-3) (2*y-6)=81) :
    (x=0 ∧ y=3) ∨ (x=3 ∧ y=3) := by
  have qnn (a b : ℤ) : 0 ≤ quad a b := by nlinarith [quad_lower a b,sq_nonneg a,sq_nonneg b]
  have q1 : 1 ≤ quad (2*x-3) (2*y-6) := by
    have hn := qnn (2*x-3) (2*y-6)
    by_contra! hc
    have he : quad (2*x-3) (2*y-6)=0 := by omega
    rw [he,mul_zero] at h
    omega
  have qle : quad x y ≤ 81 := by
    rw [←h]
    exact le_mul_of_one_le_right (qnn x y) q1
  have htotal := quad_lower x y
  have zbd (z : ℤ) (hz : z*z ≤ 162) : -13 ≤ z ∧ z ≤ 13 := by
    constructor <;> nlinarith [sq_nonneg (z-13),sq_nonneg (z+13)]
  have xx := zbd x (by nlinarith [sq_nonneg y])
  have yy := zbd y (by nlinarith [sq_nonneg x])
  let i : Fin 27 := ⟨(x+13).toNat,by omega⟩
  let j : Fin 27 := ⟨(y+13).toNat,by omega⟩
  have ei : translateIdx i = x := by dsimp [i,translateIdx];omega
  have ej : translateIdx j = y := by dsimp [j,translateIdx];omega
  have hh := finite_shell i j
  simpa only [ei,ej] using hh (by simpa only [ei,ej] using h)

lemma shell_iff (a : Eisenstein) : weight a = 81 ↔ a = el 0 3 ∨ a = el 3 3 := by
  constructor
  · obtain ⟨x,y,h⟩ := elements a
    have he : a = el x y := Subtype.ext h
    subst a
    intro H
    have hq := int_weight_el x y
    rw [H] at hq
    rcases shell_coords x y hq.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · rintro (rfl|rfl)
    all_goals
      apply Nat.cast_injective (R:=ℤ)
      norm_num [int_weight_el,quad]

lemma shell_values :
    nu (el 0 3) = (-1:ℂ)*omega^(1:Fin 3).val/lambda ∧
    other (el 0 3) = (1:ℂ)*omega^(0:Fin 3).val/lambda ∧
    nu (el 3 3) = (1:ℂ)*omega^(2:Fin 3).val/lambda ∧
    other (el 3 3) = (-1:ℂ)*omega^(0:Fin 3).val/lambda := by
  have a : (el 0 3:ℂ) = 3*omega := by norm_num [el,coord]
  have b : (el 3 3:ℂ) = -3*omega^2 := by
    norm_num [el,coord,pow_two,omega_relation] <;> ring
  have l := lambda_ne
  have h1 : nu (el 0 3) = -omega/lambda := by unfold nu; rw [a,lambda_cube];field_simp <;> ring
  have h2 : nu (el 3 3) = omega^2/lambda := by unfold nu; rw [b,lambda_cube];field_simp <;> ring
  constructor
  · simpa using h1
  constructor
  · rw [other,h1]
    norm_num
    field_simp
    unfold lambda
    ring
  constructor
  · simpa using h2
  · rw [other,h2]
    norm_num
    field_simp
    unfold lambda
    linear_combination 2*omega_relation

lemma coeff_real_pos {a : Eisenstein} (hw : weight a = 81) : 0 < (coeff a).re := by
  have hap := amp_pos
  obtain ⟨ha,hb,hc,hd⟩ := shell_values
  rcases (shell_iff a).mp hw with rfl|rfl
  · rw [coeff,ha,hb,theta_unit (-1) (Or.inr rfl),theta_unit 1 (Or.inl rfl)]
    have h := phase_re_pos (1:Fin 3)
    have h₀ : phase 0 = 1 := by norm_num [phase]
    rw [h₀,one_mul]
    simp only [Complex.star_def,Complex.conj_ofReal,Complex.re_mul_ofReal]
    positivity
  · rw [coeff,hc,hd,theta_unit 1 (Or.inl rfl),theta_unit (-1) (Or.inr rfl)]
    have h := phase_re_pos (2:Fin 3)
    have h₀ : phase 0 = 1 := by norm_num [phase]
    rw [h₀,one_mul]
    simp only [Complex.star_def,Complex.conj_ofReal,Complex.re_mul_ofReal]
    positivity

lemma scaled_shell_pos : 0 < ∑' a, if weight a = 81 then (scaled a).re else 0 := by
  classical
  let a := el 0 3
  let b := el 3 3
  have ha : weight a = 81 := (shell_iff _).mpr (Or.inl rfl)
  have hb : weight b = 81 := (shell_iff _).mpr (Or.inr rfl)
  have ne : a ≠ b := by
    intro h
    have hh := (coord_inj (show coord 0 3 = coord 3 3 from congrArg Subtype.val h)).1
    norm_num at hh
  have pos (z : Eisenstein) (hz : weight z = 81) : 0 < (scaled z).re := by
    rw [scaled,hz]
    norm_num [Complex.mul_re]
    linarith [coeff_real_pos hz]
  rw [tsum_eq_sum (s:={a,b})]
  · simpa [a,b,ha,hb,ne] using add_pos (pos a ha) (pos b hb)
  · intro z h
    have hw : weight z ≠ 81 := by
      intro e
      rcases (shell_iff z).mp e with he|he <;> exact h (by simp [a,b,he])
    simp [hw]

end PellBounds

namespace PellMoments

open Filter
open scoped Topology

variable {ι : Type*}

noncomputable def cut (w : ι → ℕ) (u : ι → ℝ) (k c n : ℕ) (i : ι) : ℝ :=
  if k ≤ w i then u i*((c:ℝ)/(w i:ℝ))^n else 0

lemma summable_cut (w : ι → ℕ) (u : ι → ℝ) (hu : Summable fun i => ‖u i‖) (k c n : ℕ) :
    Summable (cut w u k c n) := by
  apply (hu.mul_right ((c:ℝ)^n)).of_norm_bounded
  intro i
  unfold cut
  split
  · rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ ((c:ℝ)/(w i:ℝ))^n by positivity)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    by_cases h : w i = 0
    · simp [h]
    · exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  · simp
    positivity

lemma tsum_cut (w : ι → ℕ) (u : ι → ℝ) (hu : Summable fun i => ‖u i‖) (k c n : ℕ)
    (hprev : ∀ j < k, (∑' i, if w i = j then u i else 0) = 0) :
    (∑' i, cut w u k c n i) = ∑' i, u i*((c:ℝ)/(w i:ℝ))^n := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    let s (i : ι) : ℝ := if w i = k then u i else 0
    have hs : Summable s := hu.of_norm_bounded (fun i => by
      dsimp only [s]
      split <;> simp)
    have he (i : ι) : cut w u k c n i =
        cut w u (k+1) c n i + s i*((c:ℝ)/(k:ℝ))^n := by
      by_cases h : w i = k
      · simp [s,cut,h]
      · by_cases h₀ : k ≤ w i
        · have h₁ : k+1 ≤ w i := by omega
          simp [cut,s,h,h₀,h₁]
        · have h₁ : ¬k+1 ≤ w i := by omega
          simp [cut,s,h,h₀,h₁]
    have hzero : (∑' i, s i) = 0 := hprev k (by omega)
    have e := ih (fun j hj => hprev j (by omega))
    rw [tsum_congr he,(summable_cut w u hu (k+1) c n).tsum_add (hs.mul_right _),
      tsum_mul_right,hzero,zero_mul,add_zero] at e
    exact e

lemma shell_zero (w : ι → ℕ) (u : ι → ℝ) (hu : Summable fun i => ‖u i‖)
    (hz : ∀ i, w i = 0 → u i = 0) (K : ℕ)
    (decay : ∀ c, 0 < c → c ≤ K → Tendsto
      (fun n : ℕ => ∑' i, u i*((c:ℝ)/(w i:ℝ))^n) atTop (𝓝 0)) :
    ∀ k ≤ K, (∑' i, if w i = k then u i else 0) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have he (i : ι) : (if w i = 0 then u i else 0) = 0 := by
        by_cases e : w i = 0 <;> simp [e,hz]
      simp only [he,tsum_zero]
    have lim (i : ι) : Tendsto (fun n => cut w u k k n i) atTop
        (𝓝 (if w i = k then u i else 0)) := by
      by_cases h : w i = k
      · simpa [cut,h,Nat.ne_of_gt hpos] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => u i) atTop (𝓝 (u i)))
      · by_cases hle : k ≤ w i
        · have hlt : (k:ℝ) < w i := by exact_mod_cast (show k < w i by omega)
          have hd : (0:ℝ) < w i := by exact_mod_cast (show 0 < w i by omega)
          have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (k:ℝ)/(w i:ℝ) by positivity)
            ((div_lt_one hd).mpr hlt)
          simpa [cut,h,hle] using (hp.const_mul (u i))
        · simp [cut,h,hle,tendsto_const_nhds]
    have bd : ∀ᶠ n : ℕ in atTop, ∀ i, ‖cut w u k k n i‖ ≤ ‖u i‖ :=
      Eventually.of_forall fun n i => by
        unfold cut
        split
        next h =>
          have hd : (0:ℝ) < w i := by exact_mod_cast (show 0 < w i by omega)
          have hle : (k:ℝ)/(w i:ℝ) ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast h)
          rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ ((k:ℝ)/(w i:ℝ))^n by positivity)]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hle)
        next => simp
    have T := tendsto_tsum_of_dominated_convergence hu lim bd
    have eqn (n : ℕ) := tsum_cut w u hu k k n (fun j h => ih j h (by omega))
    exact tendsto_nhds_unique T ((decay k hpos hk).congr (fun n => (eqn n).symm))

end PellMoments

namespace PellBounds

open OMA.S_arxiv_2209_11874 Filter
open scoped Topology

noncomputable def arg (n : ℕ) : ℂ := ((2*(n+5):ℕ):ℂ)

lemma positive_arg (n : ℕ) : (arg n).re = 2*((n:ℝ)+5) := by simp [arg]
lemma norm_arg (n : ℕ) : ‖arg n‖ = 2*((n:ℝ)+5) := by rw [arg,Complex.norm_natCast];push_cast;ring

lemma index_term (a : Eisenstein) (n : ℕ) :
    ((‖nu a*other a‖:ℝ):ℂ)^(-arg n) = (((729:ℝ)/(weight a:ℝ))^(n+5):ℝ) := by
  rw [arg,Complex.cpow_neg,Complex.cpow_natCast,pow_mul]
  push_cast
  have h : ((‖nu a*other a‖:ℝ):ℂ)^2 = (weight a:ℂ)/729 := by simpa only [Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using congrArg Complex.ofReal (base_norm a)
  rw [h,←inv_pow]
  simp [div_eq_mul_inv,mul_comm]

lemma series_even (n : ℕ) : pellSeries 2 (arg n) =
    ∑' a : Eisenstein, scaled a * ((((729:ℝ)/(weight a:ℝ))^n:ℝ):ℂ) := by
  unfold pellSeries
  apply tsum_congr
  intro a
  change coeff a * ((‖nu a*other a‖:ℝ):ℂ)^(-arg n) = _
  rw [index_term,scaled]
  push_cast
  ring

lemma bounded_ratio (a : Eisenstein) : (729:ℝ)/(weight a:ℝ) ≤ 729 := by
  by_cases h : weight a = 0
  · simp [h]
  · exact div_le_self (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

lemma series_summable (n : ℕ) :
    Summable (fun a : Eisenstein => scaled a * ((((729:ℝ)/(weight a:ℝ))^n:ℝ):ℂ)) := by
  apply (scaled_summable.mul_right ((729:ℝ)^n)).of_norm_bounded
  intro a
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (bounded_ratio a) n) (norm_nonneg _)

lemma moment (c n : ℕ) :
    (∑' a, (scaled a).re * ((c:ℝ)/(weight a:ℝ))^n) =
      ((c:ℝ)/729)^n * (pellSeries 2 (arg n)).re := by
  rw [series_even,Complex.re_tsum (series_summable n),←tsum_mul_left]
  apply tsum_congr
  intro a
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [show (c:ℝ)/(weight a:ℝ) = ((c:ℝ)/729)*(729/(weight a:ℝ)) by ring,mul_pow]
  ring

lemma moments_impossible (C : ℝ) (hC : 0 < C)
    (growth : ∀ n : ℕ, ‖pellSeries 2 (arg n)‖ ≤ C*(2*((n:ℝ)+5))^4) : False := by
  have hs : Summable (fun i : Eisenstein => ‖(scaled i).re‖) :=
    scaled_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => Complex.abs_re_le_norm _)
  have decay (c : ℕ) (hc : 0 < c) (hle : c ≤ 81) :
      Tendsto (fun n : ℕ => ∑' a, (scaled a).re*((c:ℝ)/(weight a:ℝ))^n) atTop (𝓝 0) := by
    have hlt : (c:ℝ)/729 < 1 := by
      have : (c:ℝ) ≤ 81 := by exact_mod_cast hle
      linarith
    have r := tendsto_pow_const_mul_const_pow_of_lt_one 4 (show 0 ≤ (c:ℝ)/729 by positivity) hlt
    have r' := r.const_mul (C*12^4)
    apply squeeze_zero_norm' _ (by simpa using r')
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [moment,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by positivity) _)]
    have hb : 2*((n:ℝ)+5) ≤ 12*n := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hb' := pow_le_pow_left₀ (by positivity) hb 4
    have hz := (Complex.abs_re_le_norm (pellSeries 2 (arg n))).trans (growth n)
    calc
      _ ≤ ((c:ℝ)/729)^n*(C*(12*n)^4) :=
        mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hb' hC.le)) (by positivity)
      _ = _ := by ring
  have eqn := PellMoments.shell_zero weight (fun a => (scaled a).re) hs
    (fun a h => by rw [scaled_zero a h]; rfl) 81 decay 81 le_rfl
  exact (ne_of_gt scaled_shell_pos) eqn

end PellBounds

open OMA.S_arxiv_2209_11874 PellBounds

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_11874.main) := by
  intro h
  have cf : ∀ p : ℕ, p.Prime → ¬ p^3 ∣ 2 := by
    intro p hp hd
    have hi := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hl := Nat.pow_le_pow_left hp.two_le 3
    omega
  obtain ⟨G,_,agree,bound⟩ := h 2 (by decide) cf
  obtain ⟨C,hC,hg⟩ := bound 1 (by norm_num)
  apply moments_impossible C hC
  intro n
  have hr := positive_arg n
  have hpos : (1:ℝ) < (arg n).re := by rw [hr];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hne : arg n - 2/3 ≠ 0 := by
    intro e
    apply_fun Complex.re at e
    norm_num [positive_arg] at e
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hh : 1 < ‖arg n-2/3‖ := by
    calc 1 < (arg n-2/3).re := by rw [Complex.sub_re,hr]; norm_num; linarith [Nat.cast_nonneg (α:=ℝ) n]
         _ ≤ _ := Complex.re_le_norm _
  have hb := hg (arg n) (by rw [hr]; norm_num;linarith [Nat.cast_nonneg (α:=ℝ) n]) hh
  rw [agree _ hpos,mul_div_cancel_left₀ _ hne,norm_arg] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le
  · linarith [Nat.cast_nonneg (α:=ℝ) n]
  · norm_num
