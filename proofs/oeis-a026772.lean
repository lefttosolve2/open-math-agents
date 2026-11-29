import OMAStatements.S_oeis_a026772

/-!
Split the path recurrence into diagonals on either side of the boundary.
The positive and negative levels have the large Schröder and Catalan
series as their respective step factors. The level-zero equation identifies
the common factor for both sides.

The second part writes the shifted series in four quadratic basis terms.
The Euler differential operator for the proposed recurrence acts on their
polynomial coefficients. Integer list arithmetic checks the resulting
polynomial identities in the kernel, and coefficient extraction gives the
recurrence at every requested index.
-/

open PowerSeries
namespace OMA.DiagonalSteps
open OMA.S_oeis_a026772
private abbrev PS := PowerSeries ℚ

private def schCoeff : ℕ → ℚ
  | 0 => 1
  | n+1 => schCoeff n + ∑ i : Fin (n+1), schCoeff i.val * schCoeff (n-i.val)
termination_by n => n
decreasing_by
  all_goals first | have := i.isLt; omega | omega

private noncomputable def P : PS := PowerSeries.mk schCoeff
private noncomputable def Cc : PS := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

private lemma P_zero : constantCoeff P=1 := by rw [P,constantCoeff_mk,schCoeff]
private lemma C_zero : constantCoeff Cc=1 := by simp [Cc,← coeff_zero_eq_constantCoeff_apply,coeff_map]

private lemma P_eq : P=1+X*(P+P^2) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,P_zero]
  | succ n =>
    rw [map_add,coeff_one,if_neg n.succ_ne_zero,zero_add,coeff_succ_X_mul,map_add]
    simp only [sq,P,coeff_mk,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [schCoeff,Fin.sum_univ_eq_sum_range (fun i => schCoeff i * schCoeff (n-i))]

private lemma C_eq : Cc=1+X*Cc^2 := by
  have e := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simpa only [Cc,map_add,map_mul,map_pow,map_one,map_X,add_comm,mul_comm] using e.symm

private noncomputable def E : PS := invOfUnit (1-X*(P+Cc)) (1:ℚˣ)
private noncomputable def upper (h : ℕ) : PS := E*P^h
private noncomputable def lower (h : ℕ) : PS := E*Cc^h

private lemma E_one : E*(1-X*(P+Cc))=1 := invOfUnit_mul _ _ (by simp)
private lemma E_zero : constantCoeff E=1 := by simp [E]
private lemma E_eq : E=1+X*(upper 1+lower 1) := by
  unfold upper lower
  linear_combination E_one

private lemma up_eq (h : ℕ) : upper (h+1)=upper h+X*upper (h+2)+X*upper (h+1) := by
  unfold upper
  simp only [pow_succ]
  linear_combination (E*P^h)*P_eq

private lemma lo_eq (h : ℕ) : lower (h+1)=lower h+X*lower (h+2) := by
  unfold lower
  simp only [pow_succ]
  linear_combination (E*Cc^h)*C_eq

private lemma every_diagonal (n : ℕ) : ∀ h, coeff n (upper h)=(paths n (n+h):ℚ) ∧
    coeff n (lower h)=(paths (n+h) n:ℚ) := by
  induction n with
  | zero =>
    intro h
    have e : paths h 0=1 := by cases h <;> simp [paths.eq_1,paths.eq_2]
    simp [upper,lower,coeff_zero_eq_constantCoeff_apply,E_zero,P_zero,C_zero,e,paths.eq_1]
  | succ n ih =>
    have diag : coeff (n+1) E=(paths (n+1) (n+1):ℚ) := by
      rw [E_eq,map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,map_add,
        (ih 1).1,(ih 1).2,paths.eq_3]
      simp only [lt_irrefl,if_false,add_zero,Nat.cast_add]
    intro h
    induction h with
    | zero => simpa [upper,lower] using And.intro diag diag
    | succ h ihh =>
      constructor
      · rw [up_eq h,map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,ihh.1,(ih (h+2)).1,(ih (h+1)).1]
        have e : n+1+(h+1)=(n+h+1)+1 := by omega
        rw [e,paths.eq_3]
        simp only [show n<n+h+1 by omega,if_true,Nat.cast_add]
        rw [show n+1+h=n+h+1 by omega,show n+(h+2)=n+h+1+1 by omega,
          show n+(h+1)=n+h+1 by omega]
        ring
      · rw [lo_eq h,map_add,coeff_succ_X_mul,ihh.2,(ih (h+2)).2]
        have e : n+1+(h+1)=(n+h+1)+1 := by omega
        rw [e,paths.eq_3]
        simp only [show ¬ (n+h+1<n) by omega,if_false,add_zero,Nat.cast_add]
        rw [show n+1+h=n+h+1 by omega,show n+(h+2)=n+h+1+1 by omega]

private noncomputable def F : PS := X^2*upper 4

private lemma F_coeff (n : ℕ) : coeff n F=(a n:ℚ) := by
  rw [F,coeff_X_pow_mul',a]
  by_cases h : 2≤n
  · rw [if_pos h,if_neg (by omega), (every_diagonal (n-2) 4).1]
    congr 2
    omega
  · rw [if_neg h,if_pos (by omega),Nat.cast_zero]

private noncomputable def theta (f : PS) : PS := X*PowerSeries.derivative ℚ f

private lemma theta_add (f g : PS) : theta (f+g)=theta f+theta g := by simp [theta,mul_add]
private lemma theta_sub (f g : PS) : theta (f-g)=theta f-theta g := by simp [theta,mul_sub]
private lemma theta_mul (f g : PS) : theta (f*g)=theta f*g+f*theta g := by
  unfold theta
  simp only [Derivation.leibniz,smul_eq_mul]
  ring
private lemma theta_zero : theta 0=0 := by simp [theta]
private lemma theta_one : theta 1=0 := by simp [theta]
private lemma theta_X : theta X=X := by simp [theta]
private lemma theta_int (i : ℤ) : theta (i:PS)=0 := by simp [theta,Derivation.map_intCast]
private lemma theta_ofNat (n : ℕ) [n.AtLeastTwo] : theta (OfNat.ofNat n : PS)=0 := by
  rw [←map_ofNat (PowerSeries.C : ℚ →+* PS) n]
  simp [theta]
private lemma theta_coeff (n : ℕ) (f : PS) : coeff n (theta f)=(n:ℚ)*coeff n f := by
  cases n with
  | zero => simp [theta,coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [theta,coeff_succ_X_mul,coeff_derivative]; push_cast; ring

private def horner {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | a::b => (a:R)+x*horner x b

private def addPoly : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::addPoly p q

private def scalePoly (a : ℤ) := List.map (a * ·)

private def mulPoly : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => addPoly (scalePoly a q) (0::mulPoly p q)

private def powPoly (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => mulPoly p (powPoly p n)

private def degreeTimes (start : ℕ) : List ℤ → List ℤ
  | [] => []
  | a::p => (start:ℤ)*a :: degreeTimes (start+1) p

private def trim : List ℤ → List ℤ
  | [] => []
  | a::as =>
      let t := trim as
      if a = 0 ∧ t = [] then [] else a::t

private noncomputable abbrev ev := horner (X:PS)
private lemma ev_cons (a : ℤ) (p : List ℤ) : ev (a::p)=(a:PS)+X*ev p := rfl

private lemma ev_add (p q : List ℤ) : ev (addPoly p q)=ev p+ev q := by
  induction p generalizing q with
  | nil => simp [addPoly,horner]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly,horner]
    | cons b q => simp [addPoly,horner,ih]; ring

private lemma ev_scale (c : ℤ) (p : List ℤ) : ev (scalePoly c p)=(c:PS)*ev p := by
  induction p with
  | nil => simp [scalePoly,horner]
  | cons a p ih =>
    simp only [scalePoly,List.map_cons,ev_cons,Int.cast_mul] at ih ⊢
    rw [ih]
    ring

private lemma ev_mul (p q : List ℤ) : ev (mulPoly p q)=ev p*ev q := by
  induction p with
  | nil => simp [mulPoly,horner]
  | cons a p ih =>
    rw [mulPoly,ev_add,ev_scale,ev_cons,ih,ev_cons]
    push_cast
    ring

private lemma ev_pow (p : List ℤ) (n : ℕ) : ev (powPoly p n)=ev p^n := by
  induction n with
  | zero => simp [powPoly,horner]
  | succ n ih => rw [powPoly,ev_mul,ih,pow_succ']

private lemma ev_degree (n : ℕ) (p : List ℤ) :
    ev (degreeTimes n p)=(n:PS)*ev p+theta (ev p) := by
  induction p generalizing n with
  | nil => simp [degreeTimes,horner,theta_zero]
  | cons a p ih =>
    simp only [degreeTimes,horner,Int.cast_mul,Int.cast_natCast,ih,theta_add,theta_int,
      theta_mul,theta_X,Nat.cast_add,Nat.cast_one,zero_add]
    ring

private lemma ev_trim (p : List ℤ) : ev (trim p)=ev p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    rw [trim]
    split
    · rename_i h
      rcases h with ⟨rfl,h⟩
      rw [h] at ih
      simp only [horner,Int.cast_zero,←ih,mul_zero,zero_add]
    · rw [ev_cons,ih,ev_cons]

private lemma ev_shift (n : ℕ) (p : List ℤ) : ev (List.replicate n 0++p)=X^n*ev p := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.cons_append,horner,Int.cast_zero,zero_add,ih,pow_succ',mul_assoc]

private lemma ev_coeff (p : List ℤ) {n : ℕ} (h : p.length ≤ n) : coeff n (ev p)=0 := by
  induction p generalizing n with
  | nil => simp [horner]
  | cons a p ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [ev_cons,map_add,coeff_succ_X_mul,ih (by simpa using h)]
      have e : (a:PS)=PowerSeries.C (a:ℚ) := by simp only [map_intCast]
      rw [e,coeff_C,if_neg (by omega),add_zero]

private noncomputable def r : PS := 1-X-2*X*P
private noncomputable def s : PS := 1-2*X*Cc
private noncomputable def Z : PS := 4*X^3*F

private lemma r_sq : r^2=1-6*X+X^2 := by unfold r; linear_combination (-4)*X*P_eq
private lemma s_sq : s^2=1-4*X := by unfold s; linear_combination (-4)*X*C_eq

private def radR : List ℤ := [1,-6,1]
private def radS : List ℤ := [1,-4]
private def den : List ℤ := mulPoly radR radS
private def logR : List ℤ := mulPoly [0,-3,1] radS
private def logS : List ℤ := mulPoly [0,-2] radR
private def logBoth : List ℤ := addPoly logR logS
private def f0 : List ℤ := [1,-10,26,-15,2]
private def fs : List ℤ := [1,-6,6,-1]
private def fr : List ℤ := [-1,7,-9,2]
private def frs : List ℤ := [-1,3,-1]

private lemma ev_radR : ev radR=r^2 := by rw [r_sq]; simp [radR,horner]; ring
private lemma ev_radS : ev radS=s^2 := by rw [s_sq]; simp [radS,horner]; ring

private lemma Z_form : Z=ev f0+ev fs*s+ev fr*r+ev frs*(r*s) := by
  have hn : 2*(X+r+s)≠0 := by
    intro e
    have e' := congrArg (constantCoeff : PS →+* ℚ) e
    have c : (2:PS)=C (2:ℚ) := by simp only [map_ofNat]
    rw [c] at e'
    norm_num [r,s] at e'
  apply mul_left_cancel₀ hn
  have hab : (X+r+s)*E=2 := by unfold r s; linear_combination 2*E_one
  have hz : 2*(X+r+s)*Z=X*(1-X-r)^4 := by
    unfold Z F upper
    have e : 1-X-r=2*X*P := by unfold r; ring
    rw [e]
    linear_combination 8*X^5*P^4*hab
  rw [hz]
  simp only [f0,fs,fr,frs,horner,Int.cast_ofNat,Int.cast_neg,Int.cast_one,mul_zero,add_zero]
  linear_combination
    (r^2*X+4*r*X^2-4*r*X+2*s*X^2-6*s*X+2*s+3*X^3-7*X+2)*r_sq +
    (2*(r*X^2-3*r*X+r+X^3-6*X^2+6*X-1))*s_sq

private lemma r_deriv : r*theta r=X*(X-3) := by
  have h6 : theta (6:PS)=0 := theta_ofNat 6
  have h := congrArg theta r_sq
  simp only [pow_two,theta_add,theta_sub,theta_mul,theta_X,theta_one,zero_mul,zero_add,h6] at h
  apply mul_left_cancel₀ (show (2:PS)≠0 by
    intro h
    have e := congrArg (constantCoeff : PS →+* ℚ) h
    rw [show (2:PS)=C (2:ℚ) by simp only [map_ofNat]] at e
    norm_num at e)
  linear_combination h

private lemma s_deriv : s*theta s= -2*X := by
  have h4 : theta (4:PS)=0 := theta_ofNat 4
  have h := congrArg theta s_sq
  simp only [pow_two,theta_sub,theta_mul,theta_X,theta_one,zero_mul,zero_add,h4] at h
  apply mul_left_cancel₀ (show (2:PS)≠0 by
    intro h
    have e := congrArg (constantCoeff : PS →+* ℚ) h
    rw [show (2:PS)=C (2:ℚ) by simp only [map_ofNat]] at e
    norm_num at e)
  linear_combination h

private lemma r_log : ev den * theta r=ev logR*r := by
  simp only [den,logR,ev_mul,ev_radR,ev_radS]
  simp only [horner,Int.cast_zero,Int.cast_neg,Int.cast_ofNat,Int.cast_one,mul_zero,add_zero,zero_add]
  linear_combination (r*s^2)*r_deriv

private lemma s_log : ev den * theta s=ev logS*s := by
  simp only [den,logS,ev_mul,ev_radR,ev_radS]
  simp only [horner,Int.cast_zero,Int.cast_neg,Int.cast_ofNat,mul_zero,add_zero,zero_add]
  linear_combination (s*r^2)*s_deriv

private lemma rs_log : ev den * theta (r*s)=ev logBoth*(r*s) := by
  rw [theta_mul,logBoth,ev_add]
  linear_combination s*r_log+r*s_log

private lemma one_log : ev den * theta 1=ev []*1 := by simp [theta_one,horner]

private lemma theta_pow_scaled (f : PS) (n : ℕ) : f*theta (f^n)=(n:PS)*f^n*theta f := by
  induction n with
  | zero => simp [theta_one]
  | succ n ih => rw [pow_succ,theta_mul,Nat.cast_succ]; linear_combination f*ih

private lemma theta_scaled (q f : PS) (n : ℕ) :
    q^(n+1)*theta f=q*theta (q^n*f)-(n:PS)*theta q*(q^n*f) := by
  rw [theta_mul,pow_succ]
  linear_combination (-f)*theta_pow_scaled q n

private noncomputable def applyRow (off : ℤ) (l : List ℤ) (f : PS) : PS :=
  match l with
  | [] => 0
  | c::cs => (c:PS)*f + theta (applyRow off cs f) + (off:PS)*applyRow off cs f

private def rowNum (off : ℤ) (base log : List ℤ) : List ℤ → List ℤ
  | [] => []
  | c::cs =>
    let e := cs.length
    let n := rowNum off base log cs
    addPoly (scalePoly c (mulPoly (powPoly den (e+1)) base))
      (addPoly (mulPoly den (degreeTimes 0 n))
        (mulPoly (addPoly log (addPoly (scalePoly off den) (scalePoly (-(e:ℤ)) (degreeTimes 0 den)))) n))

private lemma row_semantics (off : ℤ) (base log l : List ℤ) (t : PS)
    (h : ev den*theta t=ev log*t) :
    ev den^l.length*applyRow off l (ev base*t) = ev (rowNum off base log l)*t := by
  induction l with
  | nil => simp [applyRow,rowNum,horner]
  | cons c l ih =>
    simp only [List.length_cons,applyRow,rowNum,ev_add,ev_scale,ev_mul,ev_pow,ev_degree,
      Nat.cast_zero,zero_mul,zero_add,Int.cast_neg,Int.cast_natCast]
    rw [mul_add,mul_add,theta_scaled]
    simp only [ih,theta_mul]
    linear_combination (ev (rowNum off base log l))*h + (off:PS)*(ev den)*ih

private lemma row_add (off : ℤ) (l : List ℤ) (f g : PS) :
    applyRow off l (f+g)=applyRow off l f+applyRow off l g := by
  induction l with
  | nil => simp [applyRow]
  | cons c l ih => simp only [applyRow,ih,theta_add]; ring

private lemma row_coeff (off : ℤ) (l : List ℤ) (f : PS) (n : ℕ) :
    coeff n (applyRow off l f)=horner ((n:ℚ)+(off:ℚ)) l*coeff n f := by
  induction l with
  | nil => simp [applyRow,horner]
  | cons c l ih =>
    have c_eq : (c:PS)=PowerSeries.C (c:ℚ) := by simp only [map_intCast]
    have o_eq : (off:PS)=PowerSeries.C (off:ℚ) := by simp only [map_intCast]
    rw [applyRow,map_add,map_add,c_eq,coeff_C_mul,theta_coeff,o_eq,coeff_C_mul,ih,horner]
    ring

private def row : ℕ → List ℤ
  | 0 => [0, -21427606647247326, -13755695485713455, -154064952047346, 683440564498775]
  | 1 => [-65860485649119456, 89795231149462, 171122823428053147, 47944516114669262, -14680943042715007]
  | 2 => [-329302428245597280, 647464064695228030, 337449371031094809, -727966310087371570, 115576812096278739]
  | 3 => [-1580651655578866944, 5446737046090126798, -7064840562647596109, 3103154468191226534, -346716352496404327]
  | 4 => [-59916163930294990824, 87091315541398186522, -35539506928992363997, 5220327857917926494, -254358906902769779]
  | 5 => [1469340925940446228608, -1440579074098159574434, 502301501960009575069, -75037442829872206910, 4096127756151299723]
  | 6 => [-7425674215347839990712, 5696178287053438445634, -1613433648622480143829, 200559435809555913066, -9245640254696084879]
  | 7 => [11895887009351293007160, -7605473927193409984358, 1814954924843492047041, -191405326508832207718, 7520597900530912203]
  | 8 => [-4311587663746720367040, 2535475574907151569444, -550847342145163076920, 52434071499821800860, -1845523424802523016]
  | 9 => [438995220435311471880, -243139548859927755388, 49185082174839836660, -4310598271455442064, 138449032213542448]
  | _ => []

private def residual : List ℤ := [0, 0, 0, 0, 0, -352701863286987360, 844033546370221440, 1974851368029897600, 217959977557549440, -5030371893872483424]

private lemma row_len (j : ℕ) (hj : j < 10) : (row j).length=5 := by
  interval_cases j <;> rfl

private lemma row_p (j : ℕ) (hj : j < 10) (n : ℤ) : horner (n:ℚ) (row j)=(p j n:ℚ) := by
  interval_cases j <;> simp [row,p,horner]

private def totalNum (base log : List ℤ) : ℕ → List ℤ
  | 0 => []
  | j+1 => addPoly (totalNum base log j) (List.replicate j 0++rowNum ((j:ℤ)-3) base log (row j))

private lemma total_eval (base log : List ℤ) (N : ℕ) :
    ev (totalNum base log N) = ∑ j ∈ Finset.range N, X^j * ev (rowNum ((j:ℤ)-3) base log (row j)) := by
  induction N with
  | zero => simp [totalNum,horner]
  | succ N ih => rw [totalNum,ev_add,ev_shift,ih,Finset.sum_range_succ]

private noncomputable def operator (f : PS) : PS :=
  ∑ j ∈ Finset.range 10, X^j*applyRow ((j:ℤ)-3) (row j) f

private lemma operator_add (f g : PS) : operator (f+g)=operator f+operator g := by
  simp [operator,row_add,mul_add,Finset.sum_add_distrib]

private lemma scaled_operator (base log : List ℤ) (t : PS) (h : ev den*theta t=ev log*t) :
    ev den^5*operator (ev base*t)=ev (totalNum base log 10)*t := by
  rw [operator,total_eval,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h' := row_semantics ((j:ℤ)-3) base log (row j) t h
  rw [row_len _ (Finset.mem_range.mp hj)] at h'
  linear_combination X^j*h'

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private lemma numeric_zero :
    trim (totalNum f0 [] 10)=trim (mulPoly (powPoly den 5) residual) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private lemma numeric_s : trim (totalNum fs logS 10)=[] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private lemma numeric_r : trim (totalNum fr logR 10)=[] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private lemma numeric_both : trim (totalNum frs logBoth 10)=[] := by decide +kernel

private lemma scaled_residual : ev den^5*operator Z=ev den^5*ev residual := by
  have h0 := congrArg ev numeric_zero
  rw [ev_trim,ev_trim,ev_mul,ev_pow] at h0
  have hS := congrArg ev numeric_s
  have hR := congrArg ev numeric_r
  have hB := congrArg ev numeric_both
  simp only [ev_trim,horner] at hS hR hB
  have e0 := scaled_operator f0 [] 1 one_log
  rw [mul_one,mul_one,h0] at e0
  rw [Z_form,operator_add,operator_add,operator_add]
  simp only [mul_add]
  rw [e0,scaled_operator fs logS s s_log,scaled_operator fr logR r r_log,
    scaled_operator frs logBoth (r*s) rs_log,hS,hR,hB]
  simp

private lemma residual_eq : operator Z=ev residual := by
  have hn : ev den≠0 := by
    intro hz
    have e := congrArg (constantCoeff : PS →+* ℚ) hz
    simp [den,ev_mul,ev_radR,ev_radS,r,s] at e
  exact mul_left_cancel₀ (pow_ne_zero 5 hn) scaled_residual

private lemma Z_coeff (n : ℕ) (hn : 3 ≤ n) : coeff n Z=4*(a (n-3):ℚ) := by
  have eq : (4:PS)=C (4:ℚ) := by simp only [map_ofNat]
  rw [Z,mul_assoc,eq,coeff_C_mul,coeff_X_pow_mul',if_pos hn,F_coeff]

private lemma final (n : ℕ) (hn : 11 ≤ n) :
    ∑ j ∈ Finset.range 10, p j (n : ℤ)*(a (n-j):ℤ)=0 := by
  have hz := congrArg (coeff (n+3)) residual_eq
  have hq : coeff (n+3) (ev residual)=0 := ev_coeff _ (by
    have hl : residual.length=10 := rfl
    omega)
  rw [hq,operator,map_sum] at hz
  have e : (∑ j ∈ Finset.range 10, coeff (n+3) (X^j*applyRow ((j:ℤ)-3) (row j) Z)) =
      (∑ j ∈ Finset.range 10, (p j (n:ℤ):ℚ)*(4*(a (n-j):ℚ))) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [coeff_X_pow_mul',if_pos (by omega),row_coeff,Z_coeff _ (by omega),
      show (n+3-j-3 : ℕ)=n-j by omega,
      show ((n+3-j:ℕ):ℚ)+(((j:ℤ)-3:ℤ):ℚ)=(n:ℚ) by
        push_cast [Nat.cast_sub (by omega : j≤n+3)]; ring,
      show (n:ℚ) = ((n:ℤ):ℚ) by push_cast; rfl, row_p _ h n]
  rw [e] at hz
  have q : (∑ j ∈ Finset.range 10, (p j (n:ℤ):ℚ)*(a (n-j):ℚ))=0 := by
    apply (mul_eq_zero.mp _).resolve_left (show (4:ℚ)≠0 by norm_num)
    rw [Finset.mul_sum]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hz
  exact_mod_cast q
end OMA.DiagonalSteps
open OMA.DiagonalSteps in
theorem OMA.solution : type_of% @OMA.S_oeis_a026772.main := final
