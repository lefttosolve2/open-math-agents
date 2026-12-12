import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace BealLayers.GaussianPowers

private def ii : GaussianInt := ⟨0,1⟩

private theorem gauss_unit_four (e : GaussianIntˣ) : (e:GaussianInt)^4=1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) (e:GaussianInt)).mpr e.isUnit
  let w : GaussianInt := e
  change w.norm=1 at h
  change w^4=1
  obtain ⟨x,y⟩ := w
  change x*x-(-1)*y*y=1 at h
  have ⟨xl,xu⟩ : -1≤x ∧ x≤1 := by constructor <;> nlinarith [sq_nonneg y]
  have ⟨yl,yu⟩ : -1≤y ∧ y≤1 := by constructor <;> nlinarith [sq_nonneg x]
  interval_cases x <;> interval_cases y <;> first | decide | norm_num at h

theorem conic_norm_conditions {a b c n : ℕ} (ap : 0<a) (bp : 0<b)
    (ab : a.Coprime b) (n2 : 2≤n) (eq : a^2+b^2=c^n) :
    Odd c ∧ 3≤c ∧ (2*a*b).Coprime c := by
  have cp : 0<c := by
    by_contra! z; have zz : c=0 := by omega
    rw [zz,zero_pow (by omega : n≠0)] at eq
    nlinarith
  have oc : Odd c := by
    apply Nat.odd_iff.mpr
    by_contra! e
    have ec : 2∣c := by omega
    have four : 4∣c^n := (pow_dvd_pow_of_dvd ec 2).trans (pow_dvd_pow c n2)
    have zero := (ZMod.natCast_eq_zero_iff (a^2+b^2) 4).mpr (eq ▸ four)
    push_cast at zero
    have halves : ∀ x y : ZMod 4, x^2+y^2=0 → x.val%2=0 ∧ y.val%2=0 := by decide
    obtain ⟨ea,eb⟩ := halves _ _ zero
    rw [ZMod.val_natCast] at ea eb
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (by omega : 2∣a) (by omega : 2∣b)) ab
  have notone : c≠1 := by
    rintro rfl; rw [one_pow] at eq
    have al := Nat.pow_pos (n:=2) ap
    have bl := Nat.pow_pos (n:=2) bp
    omega
  have three : 3≤c := by obtain ⟨j,h⟩ := oc; omega
  have abc : (a*b).Coprime c := by
    by_contra nc
    obtain ⟨q,hr,qab,qc⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    have qsum := eq ▸ dvd_pow qc (by omega : n≠0)
    rcases hr.dvd_mul.mp qab with qa|qb
    · have qb := hr.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow qa (by decide : (2:ℕ)≠0))).mp qsum)
      exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt qa qb) ab
    · have qa := hr.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow qb (by decide : (2:ℕ)≠0))).mp qsum)
      exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt qa qb) ab
  exact ⟨oc,three,by rw [Nat.mul_assoc]; exact (Nat.prime_two.coprime_iff_not_dvd.mpr oc.not_two_dvd_nat).mul_left abc⟩

/-- Squaring the original Gaussian integer removes the possible rotation by
a Gaussian unit, up to an ordinary sign, for all exponents including even ones. -/
theorem conic_gaussian_square {a b c n : ℕ} (co : a.Coprime b) (oc : Odd c) (nn : n≠0)
    (eq : a^2+b^2=c^n) : ∃ w : GaussianInt, w.norm=(c:ℤ) ∧
      ((w^2)^n=(⟨(a:ℤ),(b:ℤ)⟩:GaussianInt)^2 ∨
       (w^2)^n= -(⟨(a:ℤ),(b:ℤ)⟩:GaussianInt)^2) := by
  let G : GaussianInt := ⟨a,b⟩
  have su : G+star G=2*(a:GaussianInt) := by ext <;> simp [G] <;> ring
  have df : (G-star G)*(-ii)=2*(b:GaussianInt) := by ext <;> simp [G,ii] <;> ring
  have norm : G*star G=(c:GaussianInt)^n := by
    rw [←Nat.cast_pow,←eq]; ext <;> simp [G,sq] <;> ring
  have gc : IsRelPrime G (star G) := by
    intro d d1 d2
    have da : d∣2*(a:GaussianInt) := su ▸ dvd_add d1 d2
    have db : d∣2*(b:GaussianInt) := df ▸ dvd_mul_of_dvd_left (dvd_sub d1 d2) _
    obtain ⟨U,V,bez⟩ : IsCoprime (a:GaussianInt) b := co.cast
    have dd : d∣2 := by
      convert dvd_add (dvd_mul_of_dvd_right da U) (dvd_mul_of_dvd_right db V) using 1
      linear_combination -2*bez
    have dc : d∣(c:GaussianInt)^n := norm ▸ dvd_mul_of_dvd_left d1 _
    have cp := Nat.prime_two.coprime_iff_not_dvd.mpr oc.not_two_dvd_nat
    exact (show IsCoprime (2:GaussianInt) ((c:GaussianInt)^n) from
      (show IsCoprime (2:GaussianInt) c from cp.cast).pow_right).isUnit_of_dvd' dd dc
  letI := UniqueFactorizationMonoid.toGCDMonoid GaussianInt
  obtain ⟨w,e,h⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr gc) norm
  have ep := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) (e:GaussianInt)).mpr e.isUnit
  have hN := congrArg (Zsqrtd.normMonoidHom : GaussianInt →* ℤ) h
  change (Zsqrtd.normMonoidHom : GaussianInt →* ℤ) (w^n*(e:GaussianInt))=G.norm at hN
  rw [map_mul,map_pow,show (Zsqrtd.normMonoidHom : GaussianInt →* ℤ) (e:GaussianInt)=1 from ep,mul_one] at hN
  have Gnorm : G.norm=(c:ℤ)^n := by
    change (a:ℤ)*a-(-1)*(b:ℤ)*b=(c:ℤ)^n
    have cc : (a:ℤ)^2+(b:ℤ)^2=(c:ℤ)^n := by exact_mod_cast eq
    linear_combination cc
  have wn : 0≤w.norm := by change 0≤w.re*w.re-(-1)*w.im*w.im; nlinarith [sq_nonneg w.re,sq_nonneg w.im]
  have wc : w.norm=(c:ℤ) := (pow_left_inj₀ wn (by positivity) nn).mp (hN.trans Gnorm)
  have ef : ((e:GaussianInt)^2)^2=1 := by simpa only [←pow_mul] using gauss_unit_four e
  have sqh := congrArg (·^2) h
  rw [mul_pow,pow_right_comm] at sqh
  refine ⟨w,wc,?_⟩
  rcases sq_eq_one_iff.mp ef with plus|minus
  · exact Or.inl (by simpa [plus,G] using sqh)
  · exact Or.inr (by rw [minus,mul_neg_one] at sqh; simpa [G] using congrArg Neg.neg sqh)

end BealLayers.GaussianPowers

namespace BealLayers.GaussianPowers

abbrev ModG (r : ℕ) := QuadraticAlgebra (ZMod r) (-1) 0

def redG (r : ℕ) : GaussianInt →+* ModG r where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by ext <;> simp [show (1:ModG r).re=1 by rfl,show (1:ModG r).im=0 by rfl]
  map_zero' := by ext <;> simp [show (0:ModG r).re=0 by rfl,show (0:ModG r).im=0 by rfl]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

theorem modG_norm (r : ℕ) (z : GaussianInt) : (redG r z).norm=((z.norm:ℤ):ZMod r) := by
  simp [redG,QuadraticAlgebra.norm_def,Zsqrtd.norm]

theorem gaussian_frobenius {r : ℕ} (hr : r.Prime) (z : ModG r) :
    (r%4=1 → z^r=z) ∧ (r%4=3 → z^r=star z) := by
  let : Fact r.Prime := ⟨hr⟩
  let : CharP (ModG r) r := charP_of_injective_algebraMap (fun _ _ h => QuadraticAlgebra.algebraMap_inj.mp h) r
  let w : ModG r := QuadraticAlgebra.omega
  let c := algebraMap (ZMod r) (ModG r)
  have rep : z=c z.re+c z.im*w := by ext <;> simp [c,w,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  have fourth : w^4=1 := by
    ext <;> simp [w,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      show (1:ModG r).re=1 by rfl,show (1:ModG r).im=0 by rfl]
  have cube : w^3=star w := by
    ext <;> simp [w,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      show (1:ModG r).re=1 by rfl,show (1:ModG r).im=0 by rfl]
  have pw : w^r=w^(r%4) := by
    calc w^r=w^(r%4+4*(r/4)) := congrArg (w^·) (Nat.mod_add_div r 4).symm
         _ = _ := by rw [pow_add,pow_mul,fourth,one_pow,mul_one]
  have sm : z^r=c z.re+c z.im*w^(r%4) := by
    calc z^r=(c z.re+c z.im*w)^r := congrArg (·^r) rep
         _ = _ := by rw [add_pow_char,mul_pow,←map_pow,←map_pow,ZMod.pow_card,ZMod.pow_card,pw]
  constructor
  · intro h; simpa only [sm,h,pow_one] using rep.symm
  · intro h; rw [sm,h,cube]; ext <;> simp [c,w,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

theorem real_reduction_iff {r n : ℕ} (hr : r.Prime) (r2 : r≠2) (z : GaussianInt) :
    (redG r z)^n=star ((redG r z)^n) ↔ (r:ℤ)∣(z^n).im := by
  let : Fact r.Prime := ⟨hr⟩
  have two : (2:ZMod r)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (fun d => r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d))
  rw [←map_pow]
  constructor
  · intro e
    have d := congrArg QuadraticAlgebra.im e
    change ((z^n).im:ZMod r)= -((z^n).im:ZMod r) at d
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact (mul_eq_zero.mp (show 2*((z^n).im:ZMod r)=0 by linear_combination d)).resolve_left two
  · intro d
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    ext <;> simp [redG,zero]

/-- The Frobenius sign in the reduced Gaussian algebra is determined by
the splitting of its rational residue prime. -/
theorem gaussian_ratio_order {p k r : ℕ} (pp : p.Prime) (hr : r.Prime) (r2 : r≠2)
    {z : ModG r} (zu : IsUnit z) (full : z^(p^(k+1))=star (z^(p^(k+1))))
    (prev : z^(p^k)≠star (z^(p^k))) :
    (r%4=1 ∧ p^(k+1)∣r-1) ∨ (r%4=3 ∧ p^(k+1)∣r+1) := by
  let : Fact p.Prime := ⟨pp⟩
  let U := zu.unit
  let D : (ModG r)ˣ := U/star U
  have test (n : ℕ) : D^n=1 ↔ z^n=star (z^n) := by
    change (U/star U)^n=1 ↔ _
    rw [div_pow,div_eq_one,star_pow]
    constructor
    · intro e
      have h := congrArg (fun u : (ModG r)ˣ => (u:ModG r)) e
      change (U:ModG r)^n=(star (U:ModG r))^n at h
      simpa only [show (U:ModG r)=z from zu.unit_spec] using h
    · intro e; apply Units.ext; change (U:ModG r)^n=(star (U:ModG r))^n
      rw [show (U:ModG r)=z from zu.unit_spec,e]
  have ord := orderOf_eq_prime_pow (mt (test _).mp prev) ((test _).mpr full)
  have conj : star D=D⁻¹ := by simp [D,star_div,inv_div]
  have odd := hr.odd_of_ne_two r2
  have mods : r%4=1 ∨ r%4=3 := by obtain ⟨j,hj⟩ := odd; omega
  have f := gaussian_frobenius hr (D:ModG r)
  rcases mods with h|h
  · refine Or.inl ⟨h,?_⟩
    have he : D^r=D := Units.ext (f.1 h)
    have pow : D^(r-1)=1 := by
      apply mul_right_cancel (b:=D)
      rw [one_mul,←pow_succ,Nat.sub_add_cancel (by have := hr.two_le; omega),he]
    exact ord ▸ orderOf_dvd_of_pow_eq_one pow
  · refine Or.inr ⟨h,?_⟩
    have he : D^r=star D := Units.ext (f.2 h)
    have pow : D^(r+1)=1 := by rw [pow_succ,he,conj,inv_mul_cancel]
    exact ord ▸ orderOf_dvd_of_pow_eq_one pow

noncomputable def gaussianOrder (r : ℕ) (w : GaussianInt) : ℕ := by
  classical
  exact if h : IsUnit (redG r (w^2)) then orderOf (h.unit/star h.unit) else 0

theorem gaussian_order_exact {p k r : ℕ} (pp : p.Prime) {w : GaussianInt}
    (zu : IsUnit (redG r (w^2))) (full : (redG r (w^2))^(p^(k+1))=star ((redG r (w^2))^(p^(k+1))))
    (prev : (redG r (w^2))^(p^k)≠star ((redG r (w^2))^(p^k))) :
    gaussianOrder r w=p^(k+1) := by
  classical
  rw [gaussianOrder,dif_pos zu]
  let : Fact p.Prime := ⟨pp⟩
  let z := redG r (w^2)
  let U := zu.unit
  let D : (ModG r)ˣ := U/star U
  have test (n : ℕ) : D^n=1 ↔ z^n=star (z^n) := by
    change (U/star U)^n=1 ↔ _
    rw [div_pow,div_eq_one,star_pow]
    constructor
    · intro e
      have h := congrArg (fun u : (ModG r)ˣ => (u:ModG r)) e
      change (U:ModG r)^n=(star (U:ModG r))^n at h
      simpa only [show (U:ModG r)=z from zu.unit_spec] using h
    · intro e; apply Units.ext; change (U:ModG r)^n=(star (U:ModG r))^n
      rw [show (U:ModG r)=z from zu.unit_spec,e]
  exact orderOf_eq_prime_pow (mt (test _).mp prev) ((test _).mpr full)

end BealLayers.GaussianPowers

namespace BealLayers.GaussianPowers

theorem gaussian_re_im_expansion (z : GaussianInt) (n : ℕ) :
    ∃ k j : ℤ, (z^(n+1)).re=z.re^(n+1)+z.im^2*k ∧
      (z^(n+1)).im=z.im*((n+1:ℤ)*z.re^n+z.im^2*j) := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨k,j,hr,hi⟩ := ih
    refine ⟨z.re*k-((n+1:ℤ)*z.re^n+z.im^2*j),z.re*j+k,?_,?_⟩
    · change (z^(n+2)).re=_
      rw [pow_succ,Zsqrtd.re_mul,hr,hi]
      push_cast; simp only [pow_succ]; ring
    · change (z^(n+2)).im=_
      rw [pow_succ,Zsqrtd.im_mul,hr,hi]
      push_cast; simp only [pow_succ]; ring

private theorem gaussian_cofactor_large {a b V p : ℕ} {z : GaussianInt} (p3 : 3≤p)
    (V3 : 3≤V) (ap : 0<a) (bp : 0<b) (eq : a^2+b^2=V^p)
    (small : z.im.natAbs≤V) (R : ℤ) (im : 2*a*b=z.im.natAbs*R.natAbs) : p<R.natAbs := by
  obtain ⟨k,pk⟩ : ∃ k : ℕ, p=k+3 := ⟨p-3,by omega⟩
  have ind (k : ℕ) : (k+3)^2≤3*(3:ℕ)^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      change (k+4)^2≤3*3^(k+2)
      calc (k+4)^2 ≤ 3*(k+3)^2 := by nlinarith only [Nat.zero_le (k^2),Nat.zero_le k]
           _ ≤ 3*(3*3^(k+1)) := Nat.mul_le_mul_left 3 ih
           _ = _ := by rw [show 3^(k+2)=3^(k+1)*3 by exact pow_succ _ _]; ring
  have ub : p^2 ≤ 3*V^(k+1) := (pk ▸ ind k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left V3 _))
  have pw : V^(k+1)*V^2=V^p := by rw [←pow_add]; congr 1; omega
  have top : p^2*V^2≤3*(V^p) := by
    have e := Nat.mul_le_mul_right (V^2) ub
    rwa [Nat.mul_assoc,pw] at e
  have big : 4<V^p := by
    calc 4 < 3^3 := by decide
         _ ≤ V^3 := Nat.pow_le_pow_left V3 _
         _ ≤ V^p := Nat.pow_le_pow_right (by omega) p3
  have apos : 1≤a^2 := Nat.pow_pos ap
  have bpos : 1≤b^2 := Nat.pow_pos bp
  have rich : 4*(V^p)≤(2*a*b)^2+4 := by
    rw [←eq]
    have h := Nat.mul_le_mul_left (a^2-1) bpos
    have l : a^2-1+1=a^2 := by omega
    nlinarith [congrArg (·*b^2) l]
  by_contra! bad
  have prod := Nat.mul_le_mul small bad
  rw [←im] at prod
  have sq := Nat.pow_le_pow_left prod 2
  rw [mul_pow] at sq
  nlinarith

/-- The large factor in the imaginary coordinate of the top odd Gaussian
layer contains an odd prime not present in the preceding imaginary coordinate. -/
theorem gaussian_lucas_prime {a b V p : ℕ} {z : GaussianInt} (pp : p.Prime) (p3 : 3≤p)
    (V3 : 3≤V) (ap : 0<a) (bp : 0<b) (eq : a^2+b^2=V^p) (co : (2*a*b).Coprime V)
    (norm : z.norm=(V:ℤ)^2) (even_im : (2:ℤ)∣z.im)
    (im : (z^p).im.natAbs=2*a*b) :
    ∃ r : ℕ, r.Prime ∧ r∣a*b ∧ r≠2 ∧ ¬(r:ℤ)∣z.im := by
  let n := p-1
  have pn : n+1=p := by dsimp [n]; omega
  have ci : (n:ℤ)+1=p := by exact_mod_cast pn
  obtain ⟨-,j,-,hi⟩ := gaussian_re_im_expansion z n
  rw [pn,ci] at hi
  let R := (p:ℤ)*z.re^n+z.im^2*j
  change (z^p).im=z.im*R at hi
  have form : 2*a*b=z.im.natAbs*R.natAbs := by rw [←im,hi,Int.natAbs_mul]
  have nn : z.re^2+z.im^2=(V:ℤ)^2 := by
    change z.re*z.re-(-1)*z.im*z.im=(V:ℤ)^2 at norm
    linear_combination norm
  have small : z.im.natAbs≤V := by
    have h : |z.im|≤(V:ℤ) := by nlinarith [sq_abs z.im,sq_nonneg z.re,abs_nonneg z.im]
    exact_mod_cast (by simpa using h : (z.im.natAbs:ℤ)≤V)
  have big := gaussian_cofactor_large p3 V3 ap bp eq small R form
  have on_tmp (r : ℕ) (d : r∣R.natAbs) : r∣2*a*b := form ▸ dvd_mul_of_dvd_right d _
  have nv (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) : ¬r∣V :=
    fun dv => (Nat.not_coprime_of_dvd_of_dvd hr.one_lt (on_tmp r d) dv) co
  have no_re (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) (di : (r:ℤ)∣z.im) : ¬(r:ℤ)∣z.re := by
    intro dr
    have dol : (r:ℤ)∣(V:ℤ)^2 := nn ▸ dvd_add
      (dvd_pow dr (by decide : (2:ℕ)≠0)) (dvd_pow di (by decide : (2:ℕ)≠0))
    exact nv r hr d (hr.dvd_of_dvd_pow (by exact_mod_cast dol : r∣V^2))
  have coll (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) (di : (r:ℤ)∣z.im) : r=p := by
    have dR : (r:ℤ)∣R := Int.natAbs_dvd_natAbs.mp (by simpa using d)
    have dt : (r:ℤ)∣z.im^2*j := dvd_mul_of_dvd_left (dvd_pow di (by decide : (2:ℕ)≠0)) _
    have dp : (r:ℤ)∣(p:ℤ)*z.re^n := (dvd_add_left dt).mp dR
    rcases (Nat.prime_iff_prime_int.mp hr).dvd_mul.mp dp with q|q
    · exact (Nat.prime_dvd_prime_iff_eq hr pp).mp (by exact_mod_cast q)
    · exact False.elim (no_re r hr d di ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow q))
  have good : ∃ r : ℕ, r.Prime ∧ r∣R.natAbs ∧ ¬(r:ℤ)∣z.im := by
    by_contra! none
    obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : R.natAbs≠1)
    obtain rfl := coll r hr rd (none r hr rd)
    have di := none r hr rd
    obtain ⟨j0,h0⟩ := rd
    obtain ⟨s,hs,ds⟩ := Nat.exists_prime_and_dvd (by rintro rfl; omega : j0≠1)
    have dsR : s∣R.natAbs := h0 ▸ dvd_mul_of_dvd_right ds _
    have sr := coll s hs dsR (none s hs dsR)
    subst s
    have r2R : r^2∣R.natAbs := by rw [h0,sq]; exact Nat.mul_dvd_mul_left _ ds
    have rR : (r:ℤ)^2∣R := Int.natAbs_dvd_natAbs.mp (by simpa using r2R)
    have sqim : (r:ℤ)^2∣z.im^2*j := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd di _) _
    have dt : (r:ℤ)^2∣(r:ℤ)*z.re^n := (dvd_add_left sqim).mp rR
    rw [sq] at dt
    have dd := (mul_dvd_mul_iff_left (by exact_mod_cast hr.ne_zero : (r:ℤ)≠0)).mp dt
    exact no_re r hr ⟨j0,h0⟩ di ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow dd)
  obtain ⟨r,hr,rd,di⟩ := good
  have ne : r≠2 := by rintro rfl; exact di even_im
  have da := on_tmp r rd
  rw [Nat.mul_assoc] at da
  exact ⟨r,hr,(hr.dvd_mul.mp da).resolve_left
    (fun q => ne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp q)),ne,di⟩

end BealLayers.GaussianPowers

namespace BealLayers.GaussianPowers

theorem square_coordinate_abs {a b n : ℕ} {w : GaussianInt}
    (sq : (w^2)^n=(⟨(a:ℤ),(b:ℤ)⟩:GaussianInt)^2 ∨
      (w^2)^n= -(⟨(a:ℤ),(b:ℤ)⟩:GaussianInt)^2) : ((w^2)^n).im.natAbs=2*a*b := by
  have t : ((⟨(a:ℤ),(b:ℤ)⟩:GaussianInt)^2).im=2*a*b := by simp [pow_two]; ring
  rcases sq with h|h <;> rw [h] <;> simp [t,Int.natAbs_mul]

theorem gaussian_norm_pow (w : GaussianInt) (n : ℕ) : (w^n).norm=w.norm^n :=
  map_pow (Zsqrtd.normMonoidHom : GaussianInt →* ℤ) w n

theorem conic_odd_mark_at_root {a b c p k : ℕ} {w : GaussianInt} (ap : 0<a) (bp : 0<b)
    (c3 : 3≤c) (cc : (2*a*b).Coprime c) (pp : p.Prime) (p3 : 3≤p)
    (eq : a^2+b^2=c^(p^(k+1))) (wn : w.norm=(c:ℤ))
    (top : ((w^2)^(p^(k+1))).im.natAbs=2*a*b) :
    ∃ r : ℕ, r.Prime ∧ r∣a*b ∧ gaussianOrder r w=p^(k+1) ∧
      ((r%4=1 ∧ 4*p^(k+1)∣r-1) ∨ (r%4=3 ∧ 4*p^(k+1)∣r+1)) := by
  let m := p^k
  let V := c^m
  have mp : 0 < m := Nat.pow_pos pp.pos
  have pk : p^(k+1)=m*p := pow_succ _ _
  let z := (w^2)^m
  have zf : z=(w^m)^2 := pow_right_comm _ _ _
  have eN : a^2+b^2=V^p := eq.trans (pk ▸ pow_mul c m p)
  have V3 : 3≤V := c3.trans (Nat.le_of_dvd (Nat.pow_pos (by omega : 0<c)) (dvd_pow_self _ mp.ne'))
  have zn : z.norm=(V:ℤ)^2 := by rw [zf,gaussian_norm_pow,gaussian_norm_pow,wn]; norm_cast
  have even : (2:ℤ)∣z.im := by
    rw [zf,sq]; refine ⟨(w^m).re*(w^m).im,?_⟩; simp; ring
  have im : (z^p).im.natAbs=2*a*b := by simpa only [pk,pow_mul] using top
  obtain ⟨r,hr,rd,odd,miss⟩ := gaussian_lucas_prime pp p3 V3 ap bp eN (cc.pow_right m) zn even im
  have rc : ¬r∣c := fun h => (Nat.not_coprime_of_dvd_of_dvd hr.one_lt
    (show r∣2*a*b by rw [Nat.mul_assoc]; exact dvd_mul_of_dvd_right rd _) h) cc
  let : Fact r.Prime := ⟨hr⟩
  have nc : (c:ZMod r)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp rc
  have unit : IsUnit (redG r (w^2)) := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    rw [modG_norm,gaussian_norm_pow,wn,Int.cast_pow,Int.cast_natCast]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ nc)
  have di : (r:ℤ)∣((w^2)^(p^(k+1))).im := Int.natAbs_dvd_natAbs.mp
    (by rw [Int.natAbs_natCast,top,Nat.mul_assoc]; exact dvd_mul_of_dvd_right rd _)
  have present := (real_reduction_iff hr odd (w^2)).mpr di
  have absent := mt (real_reduction_iff hr odd (w^2)).mp miss
  have nc4 : (4:ℕ).Coprime p := (pp.coprime_iff_not_dvd.mpr (by
    intro d
    have p2 := pp.dvd_of_dvd_pow (show p∣2^2 by simpa using d)
    have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp p2; omega)).symm
  refine ⟨r,hr,rd,gaussian_order_exact pp unit present absent,?_⟩
  rcases gaussian_ratio_order pp hr odd unit present absent with ⟨h,d⟩|⟨h,d⟩
  · left; exact ⟨h,(nc4.pow_right _).mul_dvd_of_dvd_of_dvd (by omega) d⟩
  · right; exact ⟨h,(nc4.pow_right _).mul_dvd_of_dvd_of_dvd (by omega) d⟩

/-- Every odd prime-power exponent induces a full signed order mark on
one of the two legs of a primitive integral point on a norm conic. -/
theorem conic_odd_order {a b c p k : ℕ} (ap : 0<a) (bp : 0<b)
    (ab : a.Coprime b) (pp : p.Prime) (p3 : 3≤p) (eq : a^2+b^2=c^(p^(k+1))) :
    ∃ r : ℕ, r.Prime ∧ r∣a*b ∧
      ((r%4=1 ∧ 4*p^(k+1)∣r-1) ∨ (r%4=3 ∧ 4*p^(k+1)∣r+1)) := by
  have pbound := Nat.le_of_dvd (Nat.pow_pos pp.pos (n:=k+1)) (dvd_pow_self p (by omega : k+1≠0))
  obtain ⟨oc,c3,cc⟩ := conic_norm_conditions ap bp ab (by omega) eq
  obtain ⟨w,wn,ws⟩ := conic_gaussian_square ab oc (pow_ne_zero _ pp.ne_zero) eq
  obtain ⟨r,hr,rd,-,rm⟩ := conic_odd_mark_at_root ap bp c3 cc pp p3 eq wn (square_coordinate_abs ws)
  exact ⟨r,hr,rd,rm⟩

end BealLayers.GaussianPowers

namespace BealLayers.GaussianPowers

theorem conic_two_mark_at_root {a b c k : ℕ} {w : GaussianInt}
    (oc : Odd c) (c3 : 3≤c) (cc : (2*a*b).Coprime c) (wn : w.norm=(c:ℤ))
    (top : ((w^2)^(2^(k+1))).im.natAbs=2*a*b) :
    ∃ r : ℕ, r.Prime ∧ r∣a*b ∧ gaussianOrder r w=2^(k+1) ∧
      ((r%4=1 ∧ 2^(k+2)∣r-1) ∨ (r%4=3 ∧ 2^(k+2)∣r+1)) := by
  let m := 2^k
  let M := c^m
  have mp : 0 < m := Nat.pow_pos (by decide)
  have ei : 2^(k+1)=m*2 := pow_succ _ _
  let u := w^m
  let t := w^(2^(k+1))
  have tu : t=u^2 := by dsimp [t,u]; rw [ei,pow_mul]
  have un : u.norm=(M:ℤ) := by simp [u,M,gaussian_norm_pow,wn]
  have tn : t.norm=(M:ℤ)^2 := by rw [tu,gaussian_norm_pow,un]
  have tn' : t.re^2+t.im^2=(M:ℤ)^2 := by
    change t.re*t.re-(-1)*t.im*t.im=(M:ℤ)^2 at tn
    linear_combination tn
  have ttop : (t^2).im.natAbs=2*a*b := by
    dsimp [t]; rw [pow_right_comm]; exact top
  have im : (t^2).im=2*t.re*t.im := by simp [sq]; ring
  have prod : t.re.natAbs*t.im.natAbs=a*b := by
    rw [im,Int.natAbs_mul,Int.natAbs_mul,show (2:ℤ).natAbs=2 by rfl] at ttop
    nlinarith
  have M3 : 3≤M := c3.trans (Nat.le_of_dvd (Nat.pow_pos (by omega : 0<c)) (dvd_pow_self _ mp.ne'))
  have notone : t.re.natAbs≠1 := by
    intro one
    have A : |t.re|=1 := by simpa using congrArg ((↑):ℕ→ℤ) one
    have sqR := sq_abs t.re
    have sqI := sq_abs t.im
    rw [A] at sqR
    have Mi : (3:ℤ)≤M := by exact_mod_cast M3
    have lt : |t.im|<(M:ℤ) := by nlinarith [abs_nonneg t.im]
    have gap : |t.im|+1≤(M:ℤ) := by omega
    have gapBound := mul_nonneg (sub_nonneg.mpr gap) (show 0≤(M:ℤ)+(|t.im|+1) by have := abs_nonneg t.im; omega)
    nlinarith [abs_nonneg t.im]
  obtain ⟨r,hr,dre⟩ := Nat.exists_prime_and_dvd notone
  have rab : r∣a*b := prod ▸ dvd_mul_of_dvd_left dre _
  have dri : (r:ℤ)∣t.re := Int.natAbs_dvd_natAbs.mp (by simpa using dre)
  have evenDiff : (2:ℤ)∣u.norm-t.re := by
    rw [tu]; refine ⟨u.im^2,?_⟩; simp [sq,Zsqrtd.norm]; ring
  have ne : r≠2 := by
    rintro rfl
    have even := dvd_add evenDiff dri
    rw [sub_add_cancel,un] at even
    exact oc.pow.not_two_dvd_nat (by exact_mod_cast even)
  have rc : ¬r∣c := fun d => (Nat.not_coprime_of_dvd_of_dvd hr.one_lt
    (show r∣2*a*b by rw [Nat.mul_assoc]; exact dvd_mul_of_dvd_right rab _) d) cc
  have miss : ¬(r:ℤ)∣t.im := by
    intro di
    have d := (tn' ▸ dvd_add (dvd_pow dri (by decide : (2:ℕ)≠0))
      (dvd_pow di (by decide : (2:ℕ)≠0)) : (r:ℤ)∣(M:ℤ)^2)
    exact rc (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow (by exact_mod_cast d : r∣M^2)))
  have hit : (r:ℤ)∣(w^(2^((k+1)+1))).im := by
    rw [pow_succ,pow_mul]
    change (r:ℤ)∣(t^2).im
    rw [im]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dri _) _
  let : Fact r.Prime := ⟨hr⟩
  have unit : IsUnit (redG r w) := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    rw [modG_norm,wn,Int.cast_natCast]
    exact isUnit_iff_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff _ _).mp rc)
  have present := (real_reduction_iff hr ne w).mpr hit
  have absent := mt (real_reduction_iff hr ne w).mp miss
  have hit2 : (r:ℤ)∣((w^2)^(2^(k+1))).im := by
    rw [←pow_mul,Nat.mul_comm,←pow_succ]
    exact hit
  have miss2 : ¬(r:ℤ)∣((w^2)^(2^k)).im := by
    rw [←pow_mul,Nat.mul_comm,←pow_succ]
    exact miss
  have G2 : IsUnit (redG r (w^2)) := by rw [map_pow]; exact unit.pow 2
  refine ⟨r,hr,rab,gaussian_order_exact Nat.prime_two G2 ((real_reduction_iff hr ne _).mpr hit2)
    (mt (real_reduction_iff hr ne _).mp miss2),gaussian_ratio_order Nat.prime_two hr ne unit present absent⟩

/-- The dyadic layer has twice its exponent as a residue order. -/
theorem conic_two_order {a b c k : ℕ} (ap : 0<a) (bp : 0<b)
    (ab : a.Coprime b) (eq : a^2+b^2=c^(2^(k+1))) :
    ∃ r : ℕ, r.Prime ∧ r∣a*b ∧
      ((r%4=1 ∧ 2^(k+2)∣r-1) ∨ (r%4=3 ∧ 2^(k+2)∣r+1)) := by
  have n2 : 2≤2^(k+1) := Nat.le_of_dvd (by positivity) (dvd_pow_self 2 (by omega : k+1≠0))
  obtain ⟨oc,c3,cc⟩ := conic_norm_conditions ap bp ab n2 eq
  obtain ⟨w,wn,ws⟩ := conic_gaussian_square ab oc (by positivity) eq
  obtain ⟨r,hr,rd,-,rm⟩ := conic_two_mark_at_root oc c3 cc wn (square_coordinate_abs ws)
  exact ⟨r,hr,rd,rm⟩

end BealLayers.GaussianPowers

namespace BealLayers.GaussianPowers

theorem divide_im_power (w : GaussianInt) {d n : ℕ} (dn : d∣n) :
    (w^d).im ∣ (w^n).im := by
  obtain ⟨j,hj⟩ := dn
  rw [hj,pow_mul]
  obtain _|j := j
  · simp
  obtain ⟨-,k,-,h⟩ := gaussian_re_im_expansion (w^d) j
  exact ⟨_,h⟩

theorem abs_double_leg (w : GaussianInt) (d : ℕ) :
    ((w^2)^d).im.natAbs=2*((w^d).re.natAbs*(w^d).im.natAbs) := by
  rw [pow_right_comm]
  have e : ((w^d)^2).im=2*(w^d).re*(w^d).im := by simp [sq]; ring
  rw [e,Int.natAbs_mul,Int.natAbs_mul,show (2:ℤ).natAbs=2 by rfl,Nat.mul_assoc]

def markModulus (p k : ℕ) := (if p=2 then 2 else 4)*p^(k+1)

/-- A single Gaussian root supplies all prime-power layers. Since each rational
prime has a uniquely determined order, different layer indices have distinct
prime divisors of the original two legs. -/
theorem gaussian_conic_all_layers {a b c n : ℕ} (ap : 0<a) (bp : 0<b)
    (ab : a.Coprime b) (n2 : 2≤n) (eq : a^2+b^2=c^n) :
    ∃ w : GaussianInt, w.norm=(c:ℤ) ∧
      ∀ p k : ℕ, p.Prime → p^(k+1)∣n → ∃ r : ℕ, r.Prime ∧ r∣a*b ∧
      gaussianOrder r w=p^(k+1) ∧ ((r%4=1 ∧ markModulus p k∣r-1) ∨
        (r%4=3 ∧ markModulus p k∣r+1)) := by
  obtain ⟨oc,c3,cc⟩ := conic_norm_conditions ap bp ab n2 eq
  obtain ⟨w,wn,ws⟩ := conic_gaussian_square ab oc (by omega) eq
  have top := square_coordinate_abs ws
  refine ⟨w,wn,?_⟩
  intro p k pp dn
  let d := p^(k+1)
  let A := (w^d).re.natAbs
  let B := (w^d).im.natAbs
  have df : 2*(A*B)∣2*(a*b) := by
    have z := Int.natAbs_dvd_natAbs.mpr (divide_im_power (w^2) dn)
    rw [top,abs_double_leg,Nat.mul_assoc] at z
    exact z
  have div := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp df
  have pos := Nat.pos_of_dvd_of_pos div (Nat.mul_pos ap bp)
  have Apos : 0<A := Nat.pos_of_mul_pos_right pos
  have Bpos : 0<B := Nat.pos_of_mul_pos_left pos
  have cop : (2*A*B).Coprime c :=
    cc.of_dvd_left (by rw [Nat.mul_assoc,Nat.mul_assoc]; exact Nat.mul_dvd_mul_left _ div)
  have vals : A^2+B^2=c^d := by
    have e := gaussian_norm_pow w d
    rw [wn] at e
    have ni : ((A:ℕ):ℤ)^2+((B:ℕ):ℤ)^2=(c:ℤ)^d := by
      dsimp only [A,B]
      rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs]
      change (w^d).re*(w^d).re-(-1)*(w^d).im*(w^d).im=(c:ℤ)^d at e
      linear_combination e
    exact_mod_cast ni
  have absd : ((w^2)^d).im.natAbs=2*A*B := (abs_double_leg w d).trans (Nat.mul_assoc ..).symm
  by_cases pt : p=2
  · subst p
    obtain ⟨r,hr,rd,ord,rm⟩ := conic_two_mark_at_root oc c3 cop wn absd
    have mm : markModulus 2 k=2^(k+2) := by simp [markModulus,pow_succ,Nat.mul_comm]
    exact ⟨r,hr,rd.trans div,ord,mm ▸ rm⟩
  · have p3 : 3≤p := by have := pp.two_le; omega
    obtain ⟨r,hr,rd,ord,rm⟩ := conic_odd_mark_at_root Apos Bpos c3 cop pp p3 vals wn absd
    exact ⟨r,hr,rd.trans div,ord,by simpa [markModulus,pt] using rm⟩

end BealLayers.GaussianPowers

namespace BealLayers.GaussianPowers

abbrev LayerIndex := Σ _ : ℕ, ℕ

def conicIndices (n : ℕ) : Finset LayerIndex :=
  n.primeFactors.sigma (fun p => Finset.range (n.factorization p))

def oddSupport (t : ℕ) := t.primeFactors.erase 2

theorem conic_indices_card (n : ℕ) : (conicIndices n).card=ArithmeticFunction.cardFactors n := by
  simp [conicIndices,Finset.card_sigma,ArithmeticFunction.cardFactors_eq_sum_factorization,Finsupp.sum,
    Nat.support_factorization]

set_option maxHeartbeats 2000000 in
/-- The total number of prime factors of the norm exponent, counted
with multiplicity, is bounded by the number of distinct odd leg primes.
The same injection yields an explicit product lower bound for the odd radical. -/
theorem conic_radical_spectrum {a b c n : ℕ} (ap : 0<a) (bp : 0<b)
    (ab : a.Coprime b) (n2 : 2≤n) (eq : a^2+b^2=c^n) :
    ArithmeticFunction.cardFactors n ≤ (oddSupport (a*b)).card ∧
      (∏ t∈conicIndices n, (markModulus t.1 t.2-1)) ≤ ∏ r∈oddSupport (a*b), r := by
  classical
  let S := conicIndices n
  let R := oddSupport (a*b)
  obtain ⟨w,_,layers⟩ := gaussian_conic_all_layers ap bp ab n2 eq
  have marks (t : LayerIndex) (ht : t∈S) :
      ∃ r∈R, gaussianOrder r w=t.1^(t.2+1) ∧ markModulus t.1 t.2-1≤r := by
    obtain ⟨p,k⟩ := t
    have mt := Finset.mem_sigma.mp ht
    have pp := Nat.prime_of_mem_primeFactors mt.1
    have exp : k+1≤n.factorization p := Finset.mem_range.mp mt.2
    have d := (pp.pow_dvd_iff_le_factorization (by omega : n≠0)).mpr exp
    obtain ⟨r,hr,rd,ord,hm⟩ := layers p k pp d
    have ne : r≠2 := by rintro rfl; rcases hm with ⟨h,_⟩|⟨h,_⟩ <;> norm_num at h
    have rb := hr.two_le
    have low : markModulus p k-1≤r := by
      rcases hm with ⟨_,h⟩|⟨_,h⟩
      · have := Nat.le_of_dvd (by omega : 0<r-1) h; omega
      · have := Nat.le_of_dvd (by omega : 0<r+1) h; omega
    exact ⟨r,Finset.mem_erase.mpr ⟨ne,hr.mem_primeFactors rd (Nat.mul_pos ap bp).ne'⟩,ord,low⟩
  let f (t : LayerIndex) := if h : t∈S then (marks t h).choose else 0
  have spec (t : LayerIndex) (ht : t∈S) :
      f t∈R ∧ gaussianOrder (f t) w=t.1^(t.2+1) ∧ markModulus t.1 t.2-1≤f t := by
    simpa only [f,dif_pos ht] using (marks t ht).choose_spec
  have inj : Set.InjOn f S := by
    rintro ⟨p,k⟩ h₁ ⟨q,j⟩ h₂ same
    have hp := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp h₁).1
    have hq := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp h₂).1
    have eq := (spec _ h₁).2.1.symm.trans ((congrArg (fun r => gaussianOrder r w) same).trans (spec _ h₂).2.1)
    obtain ⟨rfl,rfl⟩ := hp.pow_inj hq eq
    rfl
  have maps : Set.MapsTo f S R := fun t ht => (spec t ht).1
  have sub : S.image f⊆R := by rintro r hr; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr; exact maps ht
  have old : 0<∏ r∈R, r := Finset.prod_pos fun r hr => Nat.pos_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  refine ⟨(conic_indices_card n) ▸ Finset.card_le_card_of_injOn f maps inj,?_⟩
  calc _ ≤ ∏ t∈S, f t := Finset.prod_le_prod' (fun t ht => (spec t ht).2.2)
       _ = ∏ r∈S.image f, r := show (∏ t∈S, id (f t))=∏ r∈S.image f, id r from (Finset.prod_image inj).symm
       _ ≤ _ := Nat.le_of_dvd old (Finset.prod_dvd_prod_of_subset _ _ id sub)

/-- On a primitive conic whose two legs are powers, only the underlying
bases enter the radical and prime count. -/
theorem powered_legs_spectrum {A B C i j n : ℕ} (ap : 0<A) (bp : 0<B)
    (ab : A.Coprime B) (ip : 0 < i) (jp : 0 < j) (np : 2≤n)
    (eq : A^(2*i)+B^(2*j)=C^n) :
    ArithmeticFunction.cardFactors n ≤ (oddSupport (A*B)).card ∧
      (∏ t∈conicIndices n, (markModulus t.1 t.2-1)) ≤ ∏ r∈oddSupport (A*B), r := by
  have cp : (A^i).Coprime (B^j) := (ab.pow_left i).pow_right j
  have h := conic_radical_spectrum (Nat.pow_pos ap) (Nat.pow_pos bp) cp np (c:=C)
    (show (A^i)^2+(B^j)^2=C^n by simpa only [←pow_mul,Nat.mul_comm] using eq)
  have pr : (A^i*B^j).primeFactors=(A*B).primeFactors := by
    ext r
    rw [Nat.mem_primeFactors_of_ne_zero (Nat.mul_pos (Nat.pow_pos ap) (Nat.pow_pos bp)).ne',
      Nat.mem_primeFactors_of_ne_zero (Nat.mul_pos ap bp).ne']
    constructor
    · rintro ⟨hr,d⟩
      exact ⟨hr,hr.dvd_mul.mpr ((hr.dvd_mul.mp d).imp hr.dvd_of_dvd_pow hr.dvd_of_dvd_pow)⟩
    · rintro ⟨hr,d⟩
      exact ⟨hr,hr.dvd_mul.mpr ((hr.dvd_mul.mp d).imp (fun h => dvd_pow h ip.ne') (fun h => dvd_pow h jp.ne'))⟩
  simpa only [oddSupport,pr] using h

end BealLayers.GaussianPowers

namespace BealLayers.GaussianPowers

private theorem multiply_bounds {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℕ) (K : ℕ) (K2 : 2≤K) (pos : ∀t∈s, 0<f t)
    (low : ∀t∈s, K*f t≤g t+1) (ne : s.Nonempty) :
    K*(∏ t∈s,f t)≤(∏ t∈s,g t)+1 := by
  induction s using Finset.induction_on with
  | empty => simp at ne
  | insert a s fresh ih =>
    have af := pos a (Finset.mem_insert_self a s)
    have ag := low a (Finset.mem_insert_self a s)
    have slope : 2*f a≤g a+1 := (Nat.mul_le_mul_right _ K2).trans ag
    rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
    by_cases ns : s.Nonempty
    · have L := ih (fun t ht => pos t (Finset.mem_insert_of_mem ht))
        (fun t ht => low t (Finset.mem_insert_of_mem ht)) ns
      let P := ∏ t∈s, g t
      have pp : 0<P := Finset.prod_pos fun t ht => by
        have h := low t (Finset.mem_insert_of_mem ht)
        have p := pos t (Finset.mem_insert_of_mem ht)
        have b := Nat.mul_le_mul_right (f t) K2
        omega
      have aa := Nat.mul_le_mul_left (f a) L
      have enough : f a≤g a := by omega
      have tail := Nat.mul_le_mul_left (g a-f a) (show 1≤P by omega)
      have e : g a-f a+f a=g a := Nat.sub_add_cancel enough
      change f a*(K*_)≤f a*(P+1) at aa
      change K*(f a*_)≤g a*P+1
      nlinarith [congrArg (·*P) e]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ns,Finset.prod_empty,Finset.prod_empty,mul_one,mul_one]
      exact ag

theorem conic_exponent_bound {a b c n : ℕ} (ap : 0<a) (bp : 0<b) (ab : a.Coprime b)
    (n2 : 2≤n) (eq : a^2+b^2=c^n) :
    (if Odd n then 4 else 2)*n ≤ (∏ r∈oddSupport (a*b), r)+1 := by
  let S := conicIndices n
  let K := if Odd n then 4 else 2
  have K2 : 2≤K := by dsimp [K]; split <;> decide
  obtain ⟨-,rad⟩ := conic_radical_spectrum ap bp ab n2 eq
  have prod : (∏ t∈S, t.1)=n := by
    simpa only [S,conicIndices,Finset.prod_sigma,Finset.prod_const,Finset.card_range] using (Nat.prod_primeFactors_pow_factorization (by omega : n≠0)).symm
  have non : S.Nonempty := by
    by_contra! e
    rw [e,Finset.prod_empty] at prod
    omega
  have low (t : LayerIndex) (ht : t∈S) : K*t.1≤(markModulus t.1 t.2-1)+1 := by
    have mt := Finset.mem_sigma.mp ht
    have pp := Nat.prime_of_mem_primeFactors mt.1
    have pk := Nat.le_of_dvd (Nat.pow_pos pp.pos (n:=t.2+1)) (dvd_pow_self _ (by omega : t.2+1≠0))
    by_cases two : t.1=2
    · have even : 2∣n := two ▸ Nat.dvd_of_mem_primeFactors mt.1
      have no : ¬Odd n := fun h => h.not_two_dvd_nat even
      simp only [K,if_neg no,markModulus,if_pos two]; omega
    · dsimp only [K,markModulus]
      rw [if_neg two]
      split <;> omega
  have fin := multiply_bounds S (fun t => t.1) (fun t => markModulus t.1 t.2-1) K K2
    (fun _ h => Nat.pos_of_mem_primeFactors (Finset.mem_sigma.mp h).1) low non
  rw [prod] at fin
  exact fin.trans (Nat.add_le_add_right rad _)

end BealLayers.GaussianPowers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro X Y Z
  dsimp only
  rintro hx hy co sum ⟨a,rfl⟩ ⟨b,rfl⟩ n n2 ⟨c,rfl⟩
  have pos {t:ℕ} (hp:0<t^2) : 0<t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp
  have cp:a.Coprime b := by rwa [Nat.coprime_pow_left_iff (by decide : 0<2),Nat.coprime_pow_right_iff (by decide : 0<2)] at co
  have left := (BealLayers.GaussianPowers.conic_radical_spectrum (pos hx) (pos hy) cp n2 sum).1
  have right := BealLayers.GaussianPowers.conic_exponent_bound (pos hx) (pos hy) cp n2 sum
  simpa [BealLayers.GaussianPowers.oddSupport,←mul_pow,Nat.primeFactors_pow] using And.intro left right
