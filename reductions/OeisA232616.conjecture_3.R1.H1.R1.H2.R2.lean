import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Credit: @ordinarybob

/-! Prime valuations and continued fractions for the odd-exponent equation. -/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R2

/-- At every prime divisor of the base the valuation of the exponent must
be exactly twice the valuation of the putative square root. -/
theorem base_valuation (x z n p : ℕ) (hp : p.Prime) (base : p ∣ x)
    (hn : 0<n) (hz : 0<z) (eq : x^n+n=z^2) : padicValNat p n=2*padicValNat p z := by
  let : Fact p.Prime := ⟨hp⟩
  let v := padicValNat p n
  have size : v<n := lt_of_lt_of_le (Nat.lt_pow_self (n:=v) hp.one_lt)
    (Nat.le_of_dvd hn (pow_padicValNat_dvd : p^v ∣ n))
  have transfer (k : ℕ) (le : k≤n) : p^k ∣ n ↔ p^k ∣ z^2 := by
    rw [←eq]
    exact Nat.dvd_add_iff_right (pow_dvd_pow_of_dvd_of_le base le)
  have nz : z^2≠0 := pow_ne_zero _ hz.ne'
  have lower : v≤padicValNat p (z^2) :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one nz).mp ((transfer v size.le).mp pow_padicValNat_dvd)
  have upper : ¬v+1≤padicValNat p (z^2) := by
    intro high
    exact pow_succ_padicValNat_not_dvd (p:=p) hn.ne' ((transfer (v+1) size).mpr
      ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one nz).mpr high))
  have same : v=padicValNat p (z^2) := by omega
  simpa only [v,padicValNat.pow] using same

/-- The moduli are chosen from the base itself. Every divisor of x−1
forces n+1 to be a square, and every divisor of x+1 forces n−1 to be a square. -/
theorem neighbor_tests (x z n : ℕ) (hx : 0<x) (hn : Odd n) (eq : x^n+n=z^2) :
    IsSquare ((n:ZMod (x-1))+1) ∧ IsSquare ((n:ZMod (x+1))-1) := by
  have left : (x:ZMod (x-1))=1 := by
    have he : x=(x-1)+1 := by omega
    have h := congrArg (fun a : ℕ => (a:ZMod (x-1))) he
    simpa only [Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add] using h
  have right : (x:ZMod (x+1))= -1 := by
    have h := ZMod.natCast_self (x+1)
    rw [Nat.cast_add,Nat.cast_one] at h
    linear_combination h
  constructor
  · refine ⟨(z:ZMod (x-1)),?_⟩
    have h := congrArg (fun a : ℕ => (a:ZMod (x-1))) eq
    simp only [Nat.cast_add,Nat.cast_pow,left,one_pow] at h
    linear_combination h
  · refine ⟨(z:ZMod (x+1)),?_⟩
    have h := congrArg (fun a : ℕ => (a:ZMod (x+1))) eq
    simp only [Nat.cast_add,Nat.cast_pow,right,hn.neg_one_pow] at h
    linear_combination h

private theorem denominator_divides (a b : ℕ) : ((a:ℚ)/(b:ℚ)).den ∣ b := by
  have d := Rat.den_dvd (a:ℤ) (b:ℤ)
  rw [Rat.divInt_eq_div] at d
  exact Int.natCast_dvd_natCast.mp (by simpa only [Int.cast_natCast] using d)

/-- The positive norm error gives a strict Legendre bound even on the
boundary c²=x. The reduced fraction is an upper convergent of √x. -/
theorem norm_convergent (x a b c : ℕ) (hb : 0<b) (hc : 0<c)
    (small : c^2≤x) (norm : a^2=x*b^2+c) :
    ∃ k : ℕ, (a:ℚ)/b=(Real.sqrt x).convergent k := by
  let q : ℚ := (a:ℚ)/b
  let s := Real.sqrt (x:ℝ)
  have bpos : 0<(b:ℝ) := by exact_mod_cast hb
  have cpos : 0<(c:ℝ) := by exact_mod_cast hc
  have s0 : 0≤ s := Real.sqrt_nonneg _
  have ss : s^2=(x:ℝ) := Real.sq_sqrt (by positivity)
  have cs : (c:ℝ)≤ s := (sq_le_sq₀ cpos.le s0).mp (by rw [ss]; exact_mod_cast small)
  have qb : (q:ℝ)*(b:ℝ)=(a:ℝ) := by
    dsimp [q]
    push_cast
    exact div_mul_cancel₀ _ bpos.ne'
  have energy : ((q:ℝ)^2-s^2)*(b:ℝ)^2=(c:ℝ) := by
    calc _=((q:ℝ)*(b:ℝ))^2-s^2*(b:ℝ)^2 := by ring
         _=(c:ℝ) := by rw [qb,ss]; exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (by omega : a^2=c+x*b^2))
  have positive : 0<(q:ℝ)^2-s^2 := pos_of_mul_pos_left (energy ▸ cpos) (sq_nonneg _)
  have qs : s<(q:ℝ) := by
    have qpos : 0≤(q:ℝ) := by dsimp [q]; positivity
    exact (sq_lt_sq₀ s0 qpos).mp (by linarith)
  have sum : 0<(q:ℝ)+s := by linarith
  have bound : ((q:ℝ)-s)*(2*(b:ℝ)^2)<1 := by
    apply (mul_lt_mul_iff_left₀ sum).mp
    calc ((q:ℝ)-s)*(2*(b:ℝ)^2)*((q:ℝ)+s)=2*(c:ℝ) := by linear_combination 2*energy
         _<1*((q:ℝ)+s) := by linarith
  have den : q.den ∣ b := denominator_divides a b
  have le : (q.den:ℝ)≤(b:ℝ) := by exact_mod_cast Nat.le_of_dvd hb den
  apply Real.exists_rat_eq_convergent
  change |s-(q:ℝ)|<1/(2*(q.den:ℝ)^2)
  rw [abs_of_neg (sub_neg.mpr qs)]
  apply (lt_div_iff₀ (by positivity : 0<2*(q.den:ℝ)^2)).mpr
  calc -(s-(q:ℝ))*(2*(q.den:ℝ)^2)≤((q:ℝ)-s)*(2*(b:ℝ)^2) := by
         rw [neg_sub]
         gcongr
       _<1 := bound

/-- The cancellation in z/b is exactly a square factor of the exponent.
Consequently any possible convergent denominator lies between b/√n and b. -/
theorem canceled_denominator (x z b n : ℕ) (hb : 0<b) (hz : 0<z) (hn : 0<n)
    (norm : z^2=x*b^2+n) :
    ∃ g a v c : ℕ, 0<g ∧ 0<v ∧ 0<c ∧ g*a=z ∧ g*v=b ∧ g^2*c=n ∧
      a.Coprime v ∧ a^2=x*v^2+c ∧ ((z:ℚ)/(b:ℚ)).den=v ∧ b^2≤n*v^2 := by
  let g := z.gcd b
  let a := z/g
  let v := b/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left b hz
  have az : g*a=z := Nat.mul_div_cancel' (Nat.gcd_dvd_left z b)
  have vb : g*v=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right z b)
  have hv : 0<v := Nat.pos_of_ne_zero (fun zero => hb.ne' (vb.symm.trans (by rw [zero,mul_zero])))
  have right : g^2 ∣ z^2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left z b) 2
  have left : g^2 ∣ x*b^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right z b) 2) _
  obtain ⟨c,cn⟩ := (Nat.dvd_add_iff_right left).mpr (norm ▸ right)
  have hc : 0<c := Nat.pos_of_ne_zero (fun zero => hn.ne' (cn.trans (by rw [zero,mul_zero])))
  have cop : a.Coprime v := Nat.gcd_div_gcd_div_gcd_of_pos_left hz
  have form : a^2=x*v^2+c := by
    apply Nat.eq_of_mul_eq_mul_left (n:=g^2) (pow_pos hg 2)
    calc g^2*a^2=z^2 := by rw [←az]; ring
         _=x*b^2+n := norm
         _=g^2*(x*v^2+c) := by rw [←vb,cn]; ring
  have rat : (z:ℚ)/(b:ℚ)=(a:ℚ)/(v:ℚ) := by
    apply (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hv.ne')).mpr
    exact_mod_cast (by rw [←az,←vb]; ring : z*v=a*b)
  have den := Rat.den_div_eq_of_coprime (a:=(a:ℤ)) (b:=(v:ℤ)) (by exact_mod_cast hv) (by simpa using cop)
  refine ⟨g,a,v,c,hg,hv,hc,az,vb,cn.symm,cop,form,?_,?_⟩
  · rw [rat]
    exact Int.natCast_inj.mp (by simpa only [Int.cast_natCast] using den)
  · rw [←vb,cn,mul_pow]
    have le : g^2≤g^2*c := Nat.le_mul_of_pos_right _ hc
    exact Nat.mul_le_mul_right _ le

/-- Cancellation enlarges the convergent branch, even when the unreduced
error n is too large. Only the primitive error c=n/g² enters Legendre's
criterion. The other branch has x<c². -/
theorem primitive_alternative (x z b n : ℕ) (hb : 0<b) (hz : 0<z) (hn : 0<n)
    (norm : z^2=x*b^2+n) :
    ∃ g a v c : ℕ, g*a=z ∧ g*v=b ∧ g^2*c=n ∧ a.Coprime v ∧
      ((z:ℚ)/(b:ℚ)).den=v ∧ b^2≤n*v^2 ∧
      (x<c^2 ∨ ∃ k : ℕ, (z:ℚ)/(b:ℚ)=(Real.sqrt x).convergent k) := by
  obtain ⟨g,a,v,c,_,hv,hc,az,vb,cn,cop,form,den,size⟩ :=
    canceled_denominator x z b n hb hz hn norm
  refine ⟨g,a,v,c,az,vb,cn,cop,den,size,?_⟩
  by_cases fits : c^2≤x
  · right
    obtain ⟨k,hk⟩ := norm_convergent x a v c hv hc fits form
    refine ⟨k,?_⟩
    rw [←hk]
    apply (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hv.ne')).mpr
    exact_mod_cast (by rw [←az,←vb]; ring : z*v=a*b)
  · exact Or.inl (by omega)

/-- A squarefree exponent forces the base and square root to be coprime.
In that case the convergent denominator undergoes no cancellation. -/
theorem squarefree_primitive (x z n : ℕ) (hn : 0<n) (hz : 0<z)
    (free : Squarefree n) (eq : x^n+n=z^2) : x.Coprime n ∧ z.Coprime x := by
  have first : x.Coprime n := by
    by_contra fail
    obtain ⟨p,prime,base,exponent⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
    let : Fact p.Prime := ⟨prime⟩
    have val := base_valuation x z n p prime base hn hz eq
    have pos := one_le_padicValNat_of_dvd hn.ne' exponent
    have power : p^2 ∣ n := (Nat.pow_dvd_iff_le_padicValNat prime.ne_one hn.ne').mpr (by omega)
    exact prime.not_isUnit (free p (by simpa [pow_two] using power))
  refine ⟨first,?_⟩
  by_contra fail
  obtain ⟨p,prime,root,base⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
  have xp : p ∣ x^n := base.trans (dvd_pow_self x hn.ne')
  have zp : p ∣ z^2 := root.trans (dvd_pow_self z (by decide))
  have exponent : p ∣ n := (Nat.dvd_add_iff_right xp).mpr (eq ▸ zp)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,base,exponent⟩) first

theorem squarefree_denominator (x z n : ℕ) (hx : 0<x) (hn : 0<n) (hz : 0<z)
    (free : Squarefree n) (eq : x^n+n=z^2) :
    ((z:ℚ)/(x^(n/2):ℕ)).den=x^(n/2) := by
  let b := x^(n/2)
  have hb : 0<b := pow_pos hx _
  have cop : z.Coprime b := (squarefree_primitive x z n hn hz free eq).2.pow_right _
  have h := Rat.den_div_eq_of_coprime (a:=(z:ℤ)) (b:=(b:ℤ)) (by exact_mod_cast hb) (by simpa using cop)
  change ((z:ℚ)/(b:ℚ)).den=b
  exact Int.natCast_inj.mp (by simpa only [Int.cast_natCast] using h)

private def squareAt (x n : ℕ) : Bool :=
  let v := x^n+n
  decide (1<x ∧ 1<n ∧ ¬2∣n ∧ x%2=1 ∧ (x+n)%4=0 ∧ v.sqrt^2=v)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- Exhaustive kernel certificate for the finite-base branch through n=63. -/
private theorem checked_exponents :
    (List.range 64).all (fun n =>
      (List.range (n^2+1)).all (fun x => !(squareAt x n)))=true := by decide +kernel

theorem small_exponents (x n : ℕ) (hx : 1<x) (hn : 1<n) (oddN : ¬2∣n)
    (oddX : Odd x) (sum : (x+n)%4=0) (limit : n≤63) (base : x≤n^2) :
    ¬IsSquare (x^n+n) := by
  obtain ⟨k,hk⟩ := oddX
  have residue : x%2=1 := by omega
  have row := List.all_eq_true.mp checked_exponents n (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row x (List.mem_range.mpr (by omega))
  rintro ⟨z,hz⟩
  have eq : x^n+n=z^2 := by simpa [pow_two] using hz
  have root : (x^n+n).sqrt^2=x^n+n := by simp [eq,pow_two,Nat.sqrt_eq]
  simp [squareAt,hx,hn,oddN,residue,sum,root] at cell

theorem nonsquare_base (x z n : ℕ) (hx : 1<x) (hn : 0<n)
    (eq : x^n+n=z^2) : ¬IsSquare x := by
  rintro ⟨w,hw⟩
  have large : 1<w := by
    by_contra! small
    interval_cases w <;> simp_all
  have gap := Nat.lt_pow_self (n:=n) large
  have power : x^n=(w^n)^2 := by rw [hw,mul_pow,pow_two]
  have hsq : (w^n)^2<z^2 := by rw [←power]; omega
  have step : w^n+1≤z := by
    by_contra! h
    have bad := Nat.pow_le_pow_left (by omega : z≤w^n) 2
    omega
  have big := Nat.pow_le_pow_left step 2
  rw [power] at eq
  nlinarith

/-- The putative root is uniquely determined without searching over z:
it is exactly the next integer above the square root of x^n. -/
theorem next_square (x z n : ℕ) (hx : 1<x) (hn : 0<n) (odd : Odd n)
    (eq : x^n+n=z^2) : z=(x^n).sqrt+1 := by
  obtain ⟨k,hk⟩ := odd
  let b := x^k
  have xp : x^n=x*b^2 := by rw [hk,pow_succ,Nat.mul_comm 2 k,pow_mul]; ring
  have bs : b^2≤x^n := by rw [xp]; exact Nat.le_mul_of_pos_left _ (by omega)
  have up : (x^n).sqrt<z := Nat.sqrt_lt'.mpr (by omega)
  have bz : b<z := by
    by_contra! le
    have bad := Nat.pow_le_pow_left le 2
    omega
  have small := Nat.lt_pow_self (n:=k) hx
  have hgap : n<2*z-1 := by change k<b at small; omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  have hsmall : n≤2*w := by rw [hw] at hgap; omega
  have expanded : x^n+n=w^2+2*w+1 := by rw [eq,hw,Nat.succ_eq_add_one]; ring
  have bottom : w^2≤x^n := by omega
  have down := Nat.le_sqrt'.mpr bottom
  omega

/-- The exponential denominator dominates the square of the exponent
uniformly once n=2k+1 and k≥9. -/
private theorem exponential_bound (x k : ℕ) (hx : 1<x) (hk : 9≤k) : (2*k+1)^2<x^k := by
  have aux : ∀ j : ℕ, (2*(9+j)+1)^2<2^(9+j) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 9+(j+1)=(9+j)+1 by omega,pow_succ 2 (9+j)]
      calc (2*(9+j+1)+1)^2≤(2*(9+j)+1)^2*2 := by ring_nf; omega
           _<2^(9+j)*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj]
  exact lt_of_lt_of_le (aux j) (Nat.pow_le_pow_left (by omega : 2≤x) _)

/-- General quadratic norm estimate with both the original and reduced
denominators bounded. The squared error formulation avoids real exponents. -/
theorem smooth_norm_approximation (x z b n : ℕ) (hx : 1<x) (hb : 0<b) (hn : 0<n)
    (growth : n^2<b) (norm : z^2=x*b^2+n) :
    ∃ q : ℚ, q.den ∣ b ∧ b≤q.den^2 ∧
      0<(q:ℝ)-Real.sqrt x ∧ ((q:ℝ)-Real.sqrt x)^2*(q.den:ℝ)^3<1 := by
  let q : ℚ := (z:ℚ)/b
  let s := Real.sqrt (x:ℝ)
  have hz : 0<z := Nat.pos_of_ne_zero (by
    intro zero
    rw [zero,zero_pow (by decide)] at norm
    omega)
  have nb : n≤b := by nlinarith
  obtain ⟨g,a,v,c,_,_,_,_,_,_,_,_,den,interval⟩ := canceled_denominator x z b n hb hz hn norm
  have size : b≤q.den^2 := by
    change q.den=v at den
    rw [den]
    have h : b*b≤b*v^2 := le_trans (by simpa only [pow_two] using interval) (Nat.mul_le_mul_right _ nb)
    exact Nat.le_of_mul_le_mul_left h hb
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have qz : (q:ℝ)*(b:ℝ)=(z:ℝ) := by dsimp [q]; push_cast; exact div_mul_cancel₀ _ hbR.ne'
  have ss : s^2=(x:ℝ) := Real.sq_sqrt (by positivity)
  have s0 : 0≤ s := Real.sqrt_nonneg _
  have sone : 1<s := (sq_lt_sq₀ (by norm_num) s0).mp (by rw [ss]; exact_mod_cast (by simpa using hx))
  have energy : ((q:ℝ)^2-s^2)*(b:ℝ)^2=(n:ℝ) := by
    calc _=((q:ℝ)*(b:ℝ))^2-s^2*(b:ℝ)^2 := by ring
         _=(n:ℝ) := by rw [qz,ss]; apply sub_eq_iff_eq_add.mpr; exact_mod_cast (by omega : z^2=n+x*b^2)
  have q0 : 0≤(q:ℝ) := by dsimp [q]; positivity
  have pos := pos_of_mul_pos_left (energy ▸ hnR) (sq_nonneg _)
  have above : s<(q:ℝ) := (sq_lt_sq₀ s0 q0).mp (by linarith)
  let err := (q:ℝ)-s
  have he : 0<err := sub_pos.mpr above
  have exactError : err*(b:ℝ)^2*((q:ℝ)+s)=(n:ℝ) := by dsimp [err]; linear_combination energy
  have less : err*(b:ℝ)^2<(n:ℝ) := by
    rw [←exactError]
    exact lt_mul_of_one_lt_right (by positivity) (by linarith)
  have squareLess := (sq_lt_sq₀ (by positivity : 0≤err*(b:ℝ)^2) hnR.le).mpr less
  have bbig : (n:ℝ)^2<(b:ℝ) := by exact_mod_cast growth
  have bound : err^2*(b:ℝ)^3<1 := by
    apply (mul_lt_mul_iff_left₀ hbR).mp
    calc err^2*(b:ℝ)^3*(b:ℝ)=(err*(b:ℝ)^2)^2 := by ring
         _<(n:ℝ)^2 := squareLess
         _<1*(b:ℝ) := by simpa using bbig
  have divides : q.den ∣ b := denominator_divides z b
  have le : (q.den:ℝ)≤(b:ℝ) := by exact_mod_cast Nat.le_of_dvd hb divides
  refine ⟨q,divides,size,he,lt_of_le_of_lt ?_ bound⟩
  change err^2*(q.den:ℝ)^3≤err^2*(b:ℝ)^3
  gcongr

theorem restricted_approximation (x z k : ℕ) (hx : 1<x) (hk : 9≤k)
    (eq : x^(2*k+1)+(2*k+1)=z^2) :
    ∃ q : ℚ, q.den ∣ x^k ∧ 2*k+1≤q.den^2 ∧
      0<(q:ℝ)-Real.sqrt x ∧ ((q:ℝ)-Real.sqrt x)^2*(q.den:ℝ)^3<1 := by
  have growth := exponential_bound x k hx hk
  have norm : z^2=x*(x^k)^2+(2*k+1) := by rw [←eq,pow_succ,Nat.mul_comm 2 k,pow_mul]; ring
  obtain ⟨q,dvd,size,above,bound⟩ := smooth_norm_approximation x z (x^k) (2*k+1)
    hx (by positivity) (by omega) growth norm
  have le : 2*k+1≤x^k := by nlinarith
  exact ⟨q,dvd,le.trans size,above,bound⟩

/-- Ridout's 1957 theorem supplies the displayed finiteness hypothesis
for algebraic irrational √x, using the primes dividing x and ε=1/2.
This lemma proves the remaining fixed-base implication in Lean. -/
theorem fixed_base_finite_of_restricted_approximation (x : ℕ) (hx : 1<x)
    (ridout : {q : ℚ | (∃ k : ℕ, q.den ∣ x^k) ∧ 0<(q:ℝ)-Real.sqrt x ∧
      ((q:ℝ)-Real.sqrt x)^2*(q.den:ℝ)^3<1}.Finite) :
    {n : ℕ | Odd n ∧ ∃ z : ℕ, x^n+n=z^2}.Finite := by
  let good : Set ℚ := {q | (∃ k : ℕ, q.den ∣ x^k) ∧ 0<(q:ℝ)-Real.sqrt x ∧
    ((q:ℝ)-Real.sqrt x)^2*(q.den:ℝ)^3<1}
  have ranges := Set.Finite.biUnion (s:=good) ridout (fun q _ => Set.finite_Iic (q.den^2))
  apply ((Set.finite_Iic 17).union ranges).subset
  rintro n ⟨⟨k,hk⟩,z,eq⟩
  by_cases small : k<9
  · exact Or.inl (by change n≤17; omega)
  · rw [hk] at eq ⊢
    obtain ⟨q,divides,large,above,bound⟩ := restricted_approximation x z k hx (by omega) eq
    right
    exact Set.mem_iUnion₂.mpr ⟨q,⟨⟨k,divides⟩,above,bound⟩,large⟩

private theorem split_square_part (x : ℕ) (pos : 0<x) :
    ∃ d t : ℕ, Squarefree d ∧ x=d*t^2 := by
  induction x using Nat.strong_induction_on with
  | h x recur =>
    by_cases free : Squarefree x
    · exact ⟨x,1,free,by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at free
      push Not at free
      obtain ⟨p,prime,y,hy⟩ := free
      have yp : 0<y := Nat.pos_of_ne_zero (fun zero => pos.ne' (hy.trans (by rw [zero,mul_zero])))
      have big : 1<p*p := one_lt_mul (by exact prime.one_lt.le) prime.one_lt
      have less : y<x := by rw [hy]; simpa [mul_comm] using lt_mul_of_one_lt_right yp big
      obtain ⟨d,t,hd,dy⟩ := recur y less yp
      exact ⟨d,p*t,hd,by rw [hy,dy]; ring⟩

/-- With a fixed finite prime support (the primes dividing M), the
restricted-denominator theorem bounds both coordinates of the equation.
The finiteness input is the ε=1/2 case of D. Ridout, Mathematika 4 (1957),
125–131, DOI 10.1112/S0025579300001182. -/
theorem finite_pairs_of_restricted_approximation (M : ℕ) (hM : 0<M)
    (ridout : ∀ d : ℕ, d≤M → 1<d → Squarefree d →
      {q : ℚ | (∃ j : ℕ, q.den ∣ M^j) ∧ 0<(q:ℝ)-Real.sqrt d ∧
        ((q:ℝ)-Real.sqrt d)^2*(q.den:ℝ)^3<1}.Finite) :
    {pair : ℕ×ℕ | 1<pair.1 ∧ 1<pair.2 ∧ Odd pair.2 ∧ (∃ j : ℕ, pair.1 ∣ M^j) ∧
      ∃ z : ℕ, pair.1^pair.2+pair.2=z^2}.Finite := by
  let ds : Set ℕ := {d | d≤M ∧ 1<d ∧ Squarefree d}
  let good (d : ℕ) : Set ℚ := {q | (∃ j : ℕ, q.den ∣ M^j) ∧ 0<(q:ℝ)-Real.sqrt d ∧
        ((q:ℝ)-Real.sqrt d)^2*(q.den:ℝ)^3<1}
  let box (q : ℚ) : Set (ℕ×ℕ) := Set.Iic (q.den^2) ×ˢ Set.Iic (q.den^2)
  have df : ds.Finite := (Set.finite_Iic M).subset fun _ h => h.1
  have top := df.biUnion (fun d hd => (ridout d hd.1 hd.2.1 hd.2.2).biUnion
    (fun q _ => (Set.finite_Iic (q.den^2)).prod (Set.finite_Iic (q.den^2))))
  apply (((Set.finite_Iic 289).prod (Set.finite_Iic 17)).union top).subset
  rintro ⟨x,n⟩ ⟨hx,hn,⟨k,hk⟩,⟨j,support⟩,z,eq⟩
  change x^n+n=z^2 at eq
  change n=2*k+1 at hk
  change 1<x at hx
  change 1<n at hn
  change x ∣ M^j at support
  obtain ⟨d,t,free,form⟩ := split_square_part x (by omega)
  have dLarge : 1<d := by
    by_contra! low
    have one : d=1 := by have := free.ne_zero; omega
    exact nonsquare_base x z n hx (by omega) eq ⟨t,by rw [form,one,one_mul,pow_two]⟩
  have tpos : 0<t := Nat.pos_of_ne_zero (fun zero => (by omega : x≠0) (form.trans (by rw [zero]; simp)))
  have dx : d ∣ x := ⟨t^2,form⟩
  have dM := free.isRadical j M (dx.trans support)
  have memD : d∈ds := ⟨Nat.le_of_dvd hM dM,dLarge,free⟩
  let B := t*x^k
  have xB : x≤B := by
    have step : x^1≤x^k := Nat.pow_le_pow_right (by omega) (by omega : 1≤k)
    exact le_trans (by simpa using step) (Nat.le_mul_of_pos_left _ tpos)
  have norm : z^2=d*B^2+n := by
    rw [←eq]
    have hpow : x^n=x*(x^k)^2 := by rw [hk,pow_succ,Nat.mul_comm 2 k,pow_mul]; ring
    rw [hpow]
    change x*(x^k)^2+n=d*(t*x^k)^2+n
    nth_rw 1 [form]
    ring
  by_cases grow : n^2<B
  · have nb : n≤B := by nlinarith
    obtain ⟨q,qB,upper,above,error⟩ := smooth_norm_approximation d z B n dLarge
      (by omega) (by omega) grow norm
    have tx : t ∣ x := ⟨d*t,by rw [form]; ring⟩
    have Bpower : B ∣ x^(k+1) := by
      rw [pow_succ,mul_comm]
      exact Nat.mul_dvd_mul tx dvd_rfl
    have supportPower := pow_dvd_pow_of_dvd support (k+1)
    rw [←pow_mul] at supportPower
    have memQ : q∈good d := ⟨⟨j*(k+1),qB.trans (Bpower.trans supportPower)⟩,above,error⟩
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨d,memD,Set.mem_iUnion₂.mpr ⟨q,memQ,xB.trans upper,nb.trans upper⟩⟩)
  · have short : k<9 := by
      by_contra! long
      have hard := exponential_bound x k hx long
      have lower : x^k≤B := Nat.le_mul_of_pos_left _ tpos
      rw [←hk] at hard
      omega
    have nbound : n≤17 := by omega
    have bound := Nat.pow_le_pow_left nbound 2
    exact Or.inl ⟨by change x≤289; omega,nbound⟩

/-- For each exponent only finitely many bases are in this branch. -/
def H1 : Prop := ∀ x n : ℕ, 1<x → 1<n → Odd n → Odd x → (x+n)%4=0 → 10^7<n*x^(2*(n%3)) →
    63<n → x≤n^2 → (¬IsSquare x ∧ (∀ p : ℕ, p.Prime → p ∣ x → Even (padicValNat p n)) ∧
    IsSquare ((n:ZMod (x-1))+1) ∧ IsSquare ((n:ZMod (x+1))-1)) → ((x^n).sqrt+1)^2≠x^n+n

/-- For larger bases any possible root must come from an upper convergent
to √x whose reduced denominator divides the specified power of x. -/
def H2 : Prop := ∀ x n : ℕ, 1<x → 1<n → Odd n → Odd x → (x+n)%4=0 → 10^7<n*x^(2*(n%3)) →
    n^2<x → (¬IsSquare x ∧ (∀ p : ℕ, p.Prime → p ∣ x → Even (padicValNat p n)) ∧
    IsSquare ((n:ZMod (x-1))+1) ∧ IsSquare ((n:ZMod (x+1))-1)) → ∀ k : ℕ,
      let q := (Real.sqrt (x:ℝ)).convergent k
      q.den ∣ x^(n/2) → (x^(n/2))^2≤n*q.den^2 → (Squarefree n → q.den=x^(n/2)) → (q*(x^(n/2):ℕ))^2≠((x^n+n:ℕ):ℚ)

/-- Published finite-range consequence of the complete Mordell tables of
M. Bennett and A. Ghadermarzi, LMS J. Comput. Math. 18 (2015), §5.3,
Table 5, DOI 10.1112/S1461157015000182. Every positive-k exceptional
row has X<25k² and every unlisted solution has X≤ k². -/
def H3 : Prop := ∀ X Y k : ℕ, 0<k → k≤10^7 → X^3+k=Y^2 → X≤25*k^2

private theorem cubic_growth (m : ℕ) (large : 9≤ m) : 225*m^2<3^m := by
  have growth : ∀ j : ℕ, 225*(9+j)^2<3^(9+j) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 9+(j+1)=(9+j)+1 by omega,pow_succ 3 (9+j)]
      calc 225*(9+j+1)^2≤225*(9+j)^2*3 := by ring_nf; omega
           _<3^(9+j)*3 := Nat.mul_lt_mul_of_pos_right ih (by decide)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  exact growth j

set_option maxRecDepth 10000 in
private theorem checked_mordell_remainder :
    ([3,9,15,21] : List ℕ).all (fun n => (List.range 226).all (fun x =>
      decide (1<x ∧ Odd x → (x^n+n).sqrt^2≠x^n+n)))=true := by decide +kernel

/-- All 1,666,667 odd multiples of three through ten million are ruled
out for every odd base by the single published Mordell bound H3. -/
theorem mordell_interval (height : H3) (x z n : ℕ) (hx : 1<x) (oddX : Odd x)
    (hn : 1<n) (oddN : Odd n) (divisible : 3∣n) (range : n≤10^7) :
    x^n+n≠z^2 := by
  intro eq
  obtain ⟨m,hm⟩ := divisible
  have exp : (x^m)^3=x^n := by rw [←pow_mul]; congr 1; omega
  have curve : (x^m)^3+n=z^2 := by rw [exp,eq]
  have bound := height (x^m) z n (by omega) range curve
  have x3 : 3≤ x := by obtain ⟨j,hj⟩ := oddX; omega
  have short : m<9 := by
    by_contra! big
    have hard := cubic_growth m big
    have lower := Nat.pow_le_pow_left x3 m
    have scaled : 25*n^2=225*m^2 := by rw [hm]; ring
    omega
  have cases : m=1 ∨ m=3 ∨ m=5 ∨ m=7 := by obtain ⟨j,hj⟩ := oddN; omega
  have small : x≤225 := by
    by_cases one : m=1
    · simpa [hm,one] using bound
    · have m3 : 3≤ m := by omega
      have xpower := Nat.pow_le_pow_right (by omega : 0<x) m3
      have nsmall : n≤21 := by omega
      have top := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left nsmall 2)
      by_contra! bigger
      have floor := Nat.pow_le_pow_left (by omega : 226≤ x) 3
      norm_num at floor top
      omega
  have membership : n∈([3,9,15,21] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  have row := List.all_eq_true.mp checked_mordell_remainder n membership
  have cell := List.all_eq_true.mp row x (List.mem_range.mpr (by omega))
  have ruled := of_decide_eq_true cell ⟨hx,oddX⟩
  exact ruled (by rw [eq,Nat.sqrt_eq'])

/-- Clearing an arbitrary exponent modulo three gives an integral Mordell
point. Applying the fourth power of the ε=1/4 bound from H. Pasten,
arXiv:2608.23559, Theorem 1.1, yields an effective exponent restriction. -/
theorem mordell_height_restriction (C : ℝ)
    (height : ∀ X Y K : ℕ, 0<K → X^3+K=Y^2 → (Real.log (X:ℝ))^4≤C*(K:ℝ)^3)
    (x z n : ℕ) (hx : 1<x) (hn : 0<n) (eq : x^n+n=z^2) :
    (n:ℝ)*(Real.log (x:ℝ))^4≤81*C*(x:ℝ)^(6*(n%3)) := by
  let r := n%3
  let m := (n+2*r)/3
  have index : 3*m=n+2*r := by dsimp [m,r]; omega
  have x0 : 0<x := by omega
  have curve : (x^m)^3+(n*x^(2*r))=(z*x^r)^2 := by
    rw [←pow_mul x m 3, Nat.mul_comm m 3,index,pow_add,mul_pow,←pow_mul x r 2,Nat.mul_comm r 2]
    rw [←add_mul,eq]
  have estimate := height _ _ _ (Nat.mul_pos hn (pow_pos x0 _)) curve
  simp only [Nat.cast_pow,Nat.cast_mul,Real.log_pow] at estimate
  let L := Real.log (x:ℝ)
  have lpos : 0≤L := (Real.log_pos (by exact_mod_cast hx)).le
  have size : (n:ℝ)≤3*(m:ℝ) := by exact_mod_cast (by omega : n≤3*m)
  have fewer : (n:ℝ)*L≤3*((m:ℝ)*L) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right size lpos
  have p4 := pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤(n:ℝ)) lpos) fewer 4
  have npos : 0<(n:ℝ)^3 := by positivity
  apply (mul_le_mul_iff_left₀ npos).mp
  change (n:ℝ)*L^4*(n:ℝ)^3≤81*C*(x:ℝ)^(6*r)*(n:ℝ)^3
  calc (n:ℝ)*L^4*(n:ℝ)^3=((n:ℝ)*L)^4 := by ring
       _≤(3*((m:ℝ)*L))^4 := p4
       _=81*((m:ℝ)*L)^4 := by ring
       _≤81*(C*((n:ℝ)*(x:ℝ)^(2*r))^3) := by
         apply mul_le_mul_of_nonneg_left _ (by norm_num)
         exact estimate
       _=81*C*(x:ℝ)^(6*r)*(n:ℝ)^3 := by
         rw [mul_pow,←pow_mul,show 2*r*3=6*r by omega]
         ring

theorem cubic_height_restriction (C : ℝ)
    (height : ∀ X Y K : ℕ, 0<K → X^3+K=Y^2 → (Real.log (X:ℝ))^4≤C*(K:ℝ)^3)
    (x z n : ℕ) (hx : 1<x) (hn : 0<n) (divisible : 3∣n) (eq : x^n+n=z^2) :
    (n:ℝ)*(Real.log (x:ℝ))^4≤81*C := by
  have h := mordell_height_restriction C height x z n hx hn eq
  simpa only [Nat.mod_eq_zero_of_dvd divisible,mul_zero,pow_zero,mul_one] using h

private theorem shifted_growth (m : ℕ) (big : 21≤ m) : 225*m^2<3^(m-8) := by
  have h : ∀ j : ℕ, 225*(21+j)^2<3^(13+j) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 13+(j+1)=(13+j)+1 by omega,pow_succ 3 (13+j)]
      calc 225*(21+(j+1))^2≤225*(21+j)^2*3 := by ring_nf; omega
           _<3^(13+j)*3 := Nat.mul_lt_mul_of_pos_right ih (by decide)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le big
  rw [show 21+j-8=13+j by omega]
  exact h j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked_twist_remainder :
    ([5,7,11,13,17,19,23,25] : List ℕ).all (fun n =>
      (List.range 1826).all (fun x =>
        if 1<x ∧ Odd x ∧ (x+n)%4=0 ∧ n^2<x ∧ n*x^(2*(n%3))≤10^7 then
          decide ((x^n+n).sqrt^2≠x^n+n) else true))=true := by decide +kernel

/-- The Mordell table actually eliminates the whole twisted region
n*x^(2*(n%3))≤10^7, including both nonzero residue classes of n. -/
theorem twisted_mordell_interval (height : H3) (x z n : ℕ) (hx : 1<x) (oddX : Odd x)
    (hn : 1<n) (oddN : Odd n) (sum : (x+n)%4=0) (range : n*x^(2*(n%3))≤10^7) :
    x^n+n≠z^2 := by
  intro eq
  let r := n%3
  let m := (n+2*r)/3
  have index : 3*m=n+2*r := by dsimp [m,r]; omega
  have r2 : r≤2 := by dsimp [r]; omega
  by_cases zero : r=0
  · have nlim : n≤10^7 := by change n*x^(2*r)≤10^7 at range; simpa [zero] using range
    exact mordell_interval height x z n hx oddX hn oddN (Nat.dvd_iff_mod_eq_zero.mpr zero) nlim eq
  have x3 : 3≤ x := by obtain ⟨j,hj⟩ := oddX; omega
  change n*x^(2*r)≤10^7 at range
  have curve : (x^m)^3+(n*x^(2*r))=(z*x^r)^2 := by
    rw [←pow_mul x m 3,Nat.mul_comm m 3,index,pow_add,mul_pow,←pow_mul x r 2,Nat.mul_comm r 2,←add_mul,eq]
  have bound := height _ _ _ (Nat.mul_pos (by omega) (pow_pos (by omega : 0<x) _)) range curve
  rw [mul_pow,←pow_mul,show 2*r*2=4*r by omega] at bound
  have nM : n≤3*m := by omega
  have short : m<21 := by
    by_contra! big
    have expo := shifted_growth m big
    have b3 := Nat.pow_le_pow_left x3 (m-8)
    have n2 := Nat.pow_le_pow_left nM 2
    have nr : 25*n^2≤225*m^2 := by nlinarith
    have r8 := Nat.pow_le_pow_right (by omega : 0<x) (by omega : 4*r≤8)
    have all : x^(m-8)*x^8≤(225*m^2)*x^8 := by
      calc x^(m-8)*x^8=x^m := by rw [←pow_add,show m-8+8=m by omega]
           _≤25*(n^2*x^(4*r)) := bound
           _=(25*n^2)*x^(4*r) := by ring
           _≤_ := Nat.mul_le_mul nr r8
    have small := Nat.le_of_mul_le_mul_right all (pow_pos (by omega : 0<x) 8)
    omega
  have n63 : n≤63 := by omega
  have oddDiv : ¬2∣n := by obtain ⟨a,ha⟩ := oddN; omega
  by_cases low : x≤ n^2
  · exact small_exponents x n hx hn oddDiv oddX sum n63 low ⟨z,by simpa [pow_two] using eq⟩
  have xsq := Nat.pow_le_pow_right (by omega : 0<x) (by omega : 2≤2*r)
  have bound2 : n*x^2≤10^7 := (Nat.mul_le_mul_left n xsq).trans range
  have n25 : n≤25 := by
    by_contra! large
    have h : n^5≤ n*x^2 := by
      calc n^5=n*(n^2)^2 := by ring
           _≤ n*x^2 := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by omega : n^2≤ x) 2)
    have floor := Nat.pow_le_pow_left (by omega : 26≤ n) 5
    norm_num at floor
    omega
  have xbound : x≤1825 := by
    by_contra! more
    have ng : 3≤ n := by obtain ⟨a,ha⟩ := oddN; omega
    have floor := Nat.mul_le_mul ng (Nat.pow_le_pow_left (by omega : 1826≤ x) 2)
    norm_num at floor
    omega
  have mem : n∈([5,7,11,13,17,19,23,25] : List ℕ) := by
    obtain ⟨a,ha⟩ := oddN
    change n%3≠0 at zero
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have row := List.all_eq_true.mp checked_twist_remainder n mem
  have cell := List.all_eq_true.mp row x (List.mem_range.mpr (by omega))
  have pass : 1<x ∧ Odd x ∧ (x+n)%4=0 ∧ n^2<x ∧ n*x^(2*(n%3))≤10^7 :=
    ⟨hx,oddX,sum,by omega,range⟩
  simp only [if_pos pass,decide_eq_true_eq] at cell
  exact cell (by rw [eq,Nat.sqrt_eq'])

theorem main : H1 → H2 → H3 → OMA.R_OeisA232616_conjecture_3_R1_H1_R1.H2 := by
  intro small large height x z n hx hz hn oddN oddX sum eq
  have odd : Odd n := by exact Nat.not_even_iff_odd.mp (fun h => oddN h.two_dvd)
  have remaining : 10^7<n*x^(2*(n%3)) := by
    by_contra! bound
    exact twisted_mordell_interval height x z n hx oddX hn odd sum bound eq
  have filters : (¬IsSquare x ∧ (∀ p : ℕ, p.Prime → p ∣ x → Even (padicValNat p n)) ∧
    IsSquare ((n:ZMod (x-1))+1) ∧ IsSquare ((n:ZMod (x+1))-1)) := by
    refine ⟨nonsquare_base x z n hx (by omega) eq,?_,neighbor_tests x z n (by omega) odd eq⟩
    intro p prime base
    exact ⟨padicValNat p z,by rw [base_valuation x z n p prime base (by omega) (by omega) eq]; ring⟩
  by_cases range : x≤n^2
  · have isq : IsSquare (x^n+n) := ⟨z,by simpa [pow_two] using eq⟩
    by_cases checked : n≤63
    · exact small_exponents x n hx hn oddN oddX sum checked range isq
    · exact small x n hx hn odd oddX sum remaining (by omega) range filters (by rw [←next_square x z n hx (by omega) odd eq,eq])
  · let b := x^(n/2)
    have hb : 0<b := pow_pos (by omega : 0<x) _
    have xp : x^n=x*b^2 := by
      obtain ⟨j,hj⟩ := odd
      have half : n/2*2+1=n := by omega
      change x^n=x*(x^(n/2))^2
      conv_lhs => rw [←half,pow_succ,pow_mul,mul_comm]
    have norm : z^2=x*b^2+n := by rw [←xp,eq]
    obtain ⟨k,convergent⟩ := norm_convergent x z b n hb (by omega) (by omega) norm
    have test := large x n hx hn odd oddX sum remaining (by omega) filters k
    rw [←convergent] at test
    obtain ⟨g,a,v,c,_,_,_,_,_,_,_,_,den,interval⟩ := canceled_denominator x z b n hb (by omega) (by omega) norm
    apply test (denominator_divides z b) (by simpa only [den] using interval)
      (fun free => squarefree_denominator x z n (by omega) (by omega) (by omega) free eq)
    change ((z:ℚ)/(b:ℚ)*(b:ℚ))^2=((x^n+n:ℕ):ℚ)
    rw [div_mul_cancel₀ _ (by exact_mod_cast hb.ne')]
    exact_mod_cast eq.symm

end OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R2
