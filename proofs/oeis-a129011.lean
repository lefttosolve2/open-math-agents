import OMAStatements.S_oeis_a129011

/-!
A complete proof of the Churchhouse conjecture for floor(n^(4/3)).
The statement is by @niclorusso. The merged reduction and its analytic
estimates are by @masmt555 (PR #135506). The middle-range boxes and
tiling are from our PR #204080. The range 100001 through 2^28 is handled
here with a new certificate, made directly from these box estimates and
short bit convolutions. No data or proof from the pending H1 submission
is used. @AlexZander-666 independently produced an H1 proof in #185820.
The searches only suggest certificates. All inequalities and bit masks
below are checked in Lean.
-/

-- Reduction of Churchhouse's question, OEIS A129011, by @masmt555.
-- The sufficiently-large result for fixed powers below 3/2 is due to
-- S. V. Konyagin, An Additive Problem with Fractional Powers (2003),
-- DOI 10.4213/mzm626. The explicit bound and the proof below use
-- elementary tangent inequalities and discrete lattice paths.

namespace Churchhouse
open OMA.S_oeis_a129011

theorem fourth_thirds (x : ℝ) (hx : 0≤x) : (x^(1/3:ℝ))^4 = x^(4/3:ℝ) := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

theorem cube_of_third (x : ℝ) (hx : 0≤x) : (x^(1/3:ℝ))^3=x := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

theorem floor_formula (i k : ℕ) : a i=k ↔ k^3 ≤ i^4 ∧ i^4 < (k+1)^3 := by
  rw [a,Nat.floor_eq_iff (by positivity)]
  have E : ((i:ℝ)^(4/3:ℝ))^3=(i:ℝ)^4 := by
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h1 : (k:ℝ) ≤ (i:ℝ)^(4/3:ℝ) ↔ (k:ℝ)^3 ≤ (i:ℝ)^4 := by
    rw [←E, pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)]
  have h2 : (i:ℝ)^(4/3:ℝ) < (k:ℝ)+1 ↔ (i:ℝ)^4 < ((k:ℝ)+1)^3 := by
    rw [←E,pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)]
  rw [h1,h2]; norm_cast

theorem tangent {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    4*x^(1/3:ℝ)*(y-x) ≤ 3*(y^(4/3:ℝ)-x^(4/3:ℝ)) ∧
    3*(y^(4/3:ℝ)-x^(4/3:ℝ)) ≤ 4*y^(1/3:ℝ)*(y-x) := by
  have hy := hx.trans hxy
  let u := y^(1/3:ℝ)
  let v := x^(1/3:ℝ)
  have eu : u^3=y := cube_of_third y hy
  have ev : v^3=x := cube_of_third x hx
  have up : 0≤u := Real.rpow_nonneg hy _
  have vp : 0≤v := Real.rpow_nonneg hx _
  rw [←fourth_thirds x hx,←fourth_thirds y hy]
  change 4*v*(y-x) ≤ 3*(u^4-v^4) ∧ 3*(u^4-v^4) ≤ 4*u*(y-x)
  rw [←eu,←ev]
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg (u-v)) (show 0≤3*u^2+2*u*v+v^2 by positivity)]
  · nlinarith only [mul_nonneg (sq_nonneg (u-v)) (show 0≤u^2+2*u*v+3*v^2 by positivity)]

theorem increment_upper {s x k : ℕ} (h : 64*k^3*(x+k) ≤ 27*s^3) :
    a (x+k) ≤ a x+s := by
  have E := (tangent (x:=(x:ℝ)) (y:=((x+k:ℕ):ℝ)) (by positivity) (by exact_mod_cast Nat.le_add_right x k)).2
  have hs : 4*(k:ℝ)*(((x+k:ℕ):ℝ)^(1/3:ℝ))≤3*s := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,cube_of_third _ (by positivity),mul_pow,mul_pow]
    norm_num
    exact_mod_cast h
  unfold a
  rw [←Nat.floor_add_natCast (by positivity)]
  apply Nat.floor_mono
  push_cast at E hs ⊢
  linarith only [E,hs]

theorem increment_lower {s x : ℕ} (h : 27*s^3 ≤ 64*x) : a x+s ≤ a (x+1) := by
  have E := (tangent (x:=(x:ℝ)) (y:=((x+1:ℕ):ℝ)) (by positivity) (by exact_mod_cast Nat.le_add_right x 1)).1
  have hs : 3*(s:ℝ) ≤ 4*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast h
  unfold a
  rw [←Nat.floor_add_natCast (by positivity)]
  apply Nat.floor_mono
  push_cast at E ⊢
  linarith only [E,hs]

theorem discrete_cover (f : ℕ→ℕ) (t N : ℕ) (lo : f 0 ≤ N) (hi : N ≤ f t)
    (walk : ∀ i<t, f (i+1) ≤ f i+1) : ∃ i≤t, f i=N := by
  induction t with
  | zero => exact ⟨0,le_rfl,le_antisymm lo hi⟩
  | succ t ih =>
    by_cases old : N≤f t
    · obtain ⟨i,b,e⟩ := ih old (fun j hj => walk j (by omega))
      exact ⟨i,by omega,e⟩
    · exact ⟨t+1,le_rfl,by have := walk t (by omega); omega⟩

theorem interval_cover (x y k t s N : ℕ) (ht : t≤y)
    (hu : 64*k^3*(x+k*t) ≤ 27*(s+1)^3) (hl : 27*s^3 ≤ 64*(y-t))
    (start : a x+a y≤N) (finish : N≤a (x+k*t)+a (y-t)) :
    ∃ i j, a i+a j=N := by
  let f (i : ℕ) := a (x+k*i)+a (y-i)
  obtain ⟨i,hi,e⟩ := discrete_cover f t N (by simpa [f] using start) finish (by
    intro j hj
    have e : x+k*(j+1)=(x+k*j)+k := by ring
    have I : 64*k^3*(x+k*j+k) ≤27*(s+1)^3 := by
      rw [←e]
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)).trans hu
    have J : 27*s^3≤64*(y-(j+1)) := hl.trans (Nat.mul_le_mul_left _ (by omega))
    have upper := increment_upper I
    have lower := increment_lower J
    have e' : y-(j+1)+1=y-j := by omega
    rw [e'] at lower
    dsimp [f]
    rw [e]
    omega)
  exact ⟨x+k*i,y-i,e⟩

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem drift (x y k t s d : ℕ) (ht : t≤y) (hd : 8*(d+2)≤t)
    (hx : 27*(16*s+13)^3 ≤ (64*k)^3*x)
    (hy : 64^3*y ≤ 27*(16*s+11)^3) :
    a x+a y+d ≤ a (x+k*t)+a (y-t) := by
  have low : (3:ℝ)*(16*s+13) ≤ 64*(k:ℝ)*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast hx
  have high : 64*(y:ℝ)^(1/3:ℝ) ≤ (3:ℝ)*(16*s+11) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast hy
  have E := (tangent (x:=(x:ℝ)) (y:=((x+k*t:ℕ):ℝ)) (by positivity) (by exact_mod_cast Nat.le_add_right x (k*t))).1
  have F := (tangent (x:=((y-t:ℕ):ℝ)) (y:=(y:ℝ)) (by positivity) (by exact_mod_cast Nat.sub_le y t)).2
  have get {r : ℕ} : (a r:ℝ)≤(r:ℝ)^(4/3:ℝ) ∧ (r:ℝ)^(4/3:ℝ)<(a r:ℝ)+1 :=
    ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have up := (get (r:=x+k*t)).2
  have dn := (get (r:=y-t)).2
  have a0 := (get (r:=x)).1
  have b0 := (get (r:=y)).1
  have df : 8*((d:ℝ)+2)≤t := by exact_mod_cast hd
  have castSub : ((y-t:ℕ):ℝ)=(y:ℝ)-t := Nat.cast_sub ht
  rw [castSub] at F dn
  push_cast at E up
  have t0 := (Nat.cast_nonneg t : 0≤(t:ℝ))
  have W := mul_le_mul_of_nonneg_right low t0
  have V := mul_le_mul_of_nonneg_right high t0
  exact_mod_cast (show (a x:ℝ)+a y+d ≤ a (x+k*t)+a (y-t) from by
    linarith only [E,F,W,V,up,dn,a0,b0,df])

theorem row_cover (x0 x1 y k t s d : ℕ) (xx : x0≤x1) (ty : t≤y) (dd : 8*(d+2)≤t)
    (lo : 27*(16*s+13)^3 ≤ (64*k)^3*x0) (hi : 64^3*y ≤ 27*(16*s+11)^3)
    (eu : 64*k^3*(x1+k*t) ≤ 27*(s+1)^3) (el : 27*s^3≤64*(y-t))
    (ex : 64*(x1+1)≤27*d^3) {N : ℕ} (n0 : a x0+a y≤N) (n1 : N≤a x1+a y) :
    ∃ i j, a i+a j=N := by
  induction x1,xx using Nat.le_induction with
  | base => exact ⟨x0,y,by omega⟩
  | succ m hm ih =>
    by_cases done : N≤a m+a y
    · exact ih (by exact (Nat.mul_le_mul_left _ (by omega)).trans eu) (by omega) done
    · have e : 64*(m+1) ≤ 27*d^3 := by omega
      have inc := increment_upper (x:=m) (k:=1) (s:=d) (by simpa using e)
      have L := drift m y k t s d ty dd (lo.trans (Nat.mul_le_mul_left _ hm)) hi
      exact interval_cover m y k t s N ty ((Nat.mul_le_mul_left _ (by omega)).trans eu)
        el (by omega) (by omega)

theorem box_cover (x0 x1 y0 y1 k t s d : ℕ) (xx : x0≤x1) (yy : y0≤y1)
    (ty : t≤y0) (dd : 8*(d+2)≤t)
    (lo : 27*(16*s+13)^3 ≤ (64*k)^3*x0) (hi : 64^3*y1 ≤ 27*(16*s+11)^3)
    (eu : 64*k^3*(x1+k*t) ≤ 27*(s+1)^3) (el : 27*s^3≤64*(y0-t))
    (ex : 64*(x1+1)≤27*d^3) (span : a x0+(s+1)≤a x1)
    {N : ℕ} (n0 : a x0+a y0≤N) (n1 : N≤a x1+a y1) :
    ∃ i j, a i+a j=N := by
  induction y1,yy using Nat.le_induction with
  | base => exact row_cover x0 x1 y0 k t s d xx ty dd lo hi eu el ex n0 n1
  | succ m hm ih =>
    by_cases done : N≤a x1+a m
    · apply ih (by exact (Nat.mul_le_mul_left _ (by omega)).trans hi) done
    · have hw : 64*(m+1)≤27*(s+1)^3 := by
        have h := hi
        have v : 16*s+11≤16*(s+1) := by omega
        have vv := Nat.pow_le_pow_left v 3
        nlinarith only [h,vv]
      have inc := increment_upper (x:=m) (k:=1) (s:=s+1) (by simpa using hw)
      exact row_cover x0 x1 (m+1) k t s d xx (by omega) dd lo hi eu
        (el.trans (Nat.mul_le_mul_left _ (by omega))) ex (by omega) n1

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem ceil_enclose (a b : ℕ) (hb : 0 < b) :
    a ≤ b*((a+b-1)/b) ∧ b*((a+b-1)/b) ≤ a+b := by
  have hu := Nat.mod_add_div (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  omega

theorem floor_model_up {x p d : ℕ} (h : d^3*x ≤ p^3) : d^4*a x ≤ p^4 := by
  have rr := cube_of_third (x:ℝ) (by positivity)
  have sl : (d:ℝ)*(x:ℝ)^(1/3:ℝ) ≤ p := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,rr]
    exact_mod_cast h
  have v := pow_le_pow_left₀ (by positivity) sl 4
  rw [mul_pow,fourth_thirds _ (by positivity)] at v
  have aw : (a x:ℝ) ≤ (x:ℝ)^(4/3:ℝ) := Nat.floor_le (by positivity)
  exact_mod_cast (mul_le_mul_of_nonneg_left aw (by positivity : 0 ≤ (d:ℝ)^4)).trans v

theorem floor_model_low {x p d : ℕ} (hd : 0<d) (h : p^3 ≤ d^3*x) : p^4 < d^4*(a x+1) := by
  have rr := cube_of_third (x:ℝ) (by positivity)
  have sl : (p:ℝ) ≤ d*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,rr]
    exact_mod_cast h
  have v := pow_le_pow_left₀ (by positivity) sl 4
  rw [mul_pow,fourth_thirds _ (by positivity)] at v
  have aw : (x:ℝ)^(4/3:ℝ)<(a x:ℝ)+1 := Nat.lt_floor_add_one _
  exact_mod_cast v.trans_lt (mul_lt_mul_of_pos_left aw (by positivity : 0<(d:ℝ)^4))

theorem span_four_k {x s k : ℕ} (hs : 1 ≤ s) (h : 27*(16*s+13)^3 ≤ (64*k)^3*x) :
    a x+(s+1) ≤ a (x+4*k) := by
  have low : (3:ℝ)*(16*s+13) ≤ 64*(k:ℝ)*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast h
  have E := (tangent (x:=(x:ℝ)) (y:=((x+4*k:ℕ):ℝ)) (by positivity) (by exact_mod_cast Nat.le_add_right x (4*k))).1
  have ax : (a x:ℝ) ≤ (x:ℝ)^(4/3:ℝ) := Nat.floor_le (by positivity)
  have au : ((x+4*k:ℕ):ℝ)^(4/3:ℝ)<(a (x+4*k):ℝ)+1 := Nat.lt_floor_add_one _
  push_cast at E au
  have s0 : (1:ℝ) ≤ s := by exact_mod_cast hs
  exact_mod_cast (show (a x:ℝ)+(s+1) ≤ a (x+4*k) from by linarith only [E,ax,au,low,s0])

theorem param_bounds {k s : ℕ} (hk : 2 ≤ k) (hs : 36*k^3 ≤ s) :
    27*(16*s+13)^3+(64*k)^3*(1+4*k+8*s+32*k) ≤ 4096*27*(s+1)^3 ∧
    512*(27*s^3+64*(1+8*(s+4))) ≤ 27*(8*s+1)^3 ∧
    8*27*(8*s+5)^3+64^3 ≤ 27*(16*s+11)^3 ∧
    27*(8*s+1)^3 ≤ 27*(8*s+5)^3 ∧
    4096*(s+1)^4+k^4*(8*s+1)^4 ≤ 16*(1+k^4)*(4*s+1)^4 ∧
    2097152+81*256*(2*s+1)^4 ≤ 81*(8*s+5)^4 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> omega

theorem band {N k s : ℕ} (hk : 2 ≤ k) (hs : 36*k^3 ≤ s)
    (NL : 81*(1+k^4)*(4*s+1)^4 ≤ 65536*k^4*N)
    (NU : 4096*k^4*N ≤ 81*(1+k^4)*(2*s+1)^4) : ∃ i j, a i+a j=N := by
  let D := (64*k)^3
  let A := 27*(16*s+13)^3
  let x := (A+D-1)/D
  let d := s/k+2
  let t := 8*(d+2)
  let y := (27*s^3+63)/64+t
  let z := 27*(16*s+11)^3/64^3
  have kp : 0<k := by omega
  have s1 : 1 ≤ s := by have : 1 ≤ k^3 := Nat.one_le_pow _ _ kp; omega
  have bounds := param_bounds hk hs
  obtain ⟨B1,B2,B3,B4,B5,B6⟩ := bounds
  obtain ⟨xlo,xhi⟩ := ceil_enclose A D (by dsimp [D]; positivity)
  change A ≤ D*x at xlo
  change D*x ≤ A+D at xhi
  obtain ⟨ylo,yhi⟩ := ceil_enclose (27*s^3) 64 (by decide)
  have yeq : 27*s^3+64-1=27*s^3+63 := by omega
  rw [yeq] at ylo yhi
  have z1 := Nat.mod_add_div (27*(16*s+11)^3) (64^3)
  have z2 := Nat.mod_lt (27*(16*s+11)^3) (by decide : 0<64^3)
  change _+64^3*z=_ at z1
  have q1 := Nat.mod_add_div s k
  have q2 := Nat.mod_lt s kp
  have q3 : s/k ≤ s := Nat.div_le_self _ _
  have kd : s+1 ≤ k*d := by dsimp [d]; rw [Nat.mul_add]; omega
  have kt : k*t ≤ 8*s+32*k := by dsimp [t,d]; nlinarith only [q1, Nat.zero_le (s%k)]
  have tt : t ≤ 8*(s+4) := by dsimp [t,d]; omega
  have yt : t ≤ y := by dsimp [y]; omega
  have hE : 64*k^3*(x+4*k+k*t) ≤ 27*(s+1)^3 := by
    have S := Nat.mul_le_mul_left D kt
    dsimp [D,A] at xhi S
    nlinarith only [xhi,S,B1]
  have yB : 32^3*y ≤ (3*(8*s+1))^3 := by
    dsimp [y]
    nlinarith only [yhi,tt,B2]
  have zB : (3*(8*s+5))^3 ≤ 32^3*z := by
    nlinarith only [z1,z2,B3]
  have yz : y ≤ z := by nlinarith only [yB,zB,B4]
  have hD : 64*(x+4*k+1) ≤ 27*d^3 := by
    have W := Nat.pow_le_pow_left kd 3
    have ht : 1 ≤ k*t := by dsimp [t,d]; exact Nat.succ_le_of_lt (by positivity)
    have M := Nat.mul_le_mul_left (64*k^3) (show x+4*k+1 ≤ x+4*k+k*t by omega)
    exact Nat.le_of_mul_le_mul_left (c:=k^3) (by nlinarith only [M,hE,W]) (by positivity)
  apply box_cover x (x+4*k) y z k t s d (by omega) yz yt (by rfl) xlo (by omega)
    hE (by dsimp [y]; simpa using ylo) hD (span_four_k s1 xlo)
  · have X := floor_model_up (x:=x) (p:=3*(s+1)) (d:=4*k) (by have vv := (Nat.mul_le_mul_left (64*k^3) (show x ≤ x+4*k+k*t by omega)).trans hE; nlinarith only [vv])
    have Y := floor_model_up yB
    have Y1 := Nat.mul_le_mul_left (k^4) Y
    have S := Nat.mul_le_mul_left 81 B5
    apply Nat.le_of_mul_le_mul_left (c:=k^4) _ (by positivity)
    nlinarith only [X,Y1,S,NL]
  · have X := floor_model_low (x:=x+4*k) (p:=3*(2*s+1)) (d:=8*k) (by positivity) (by
      dsimp [A,D] at xlo
      have Q : (16*s+8)^3 ≤ (16*s+13)^3 := Nat.pow_le_pow_left (by omega) 3
      nlinarith only [xlo,Q,Nat.zero_le (k^4)])
    have Y := floor_model_low (d:=32) (by decide) zB
    have Y1 := Nat.mul_lt_mul_of_pos_left Y (show 0<k^4 by positivity)
    have Diff := Nat.mul_le_mul_left (k^4) B6
    apply Nat.le_of_mul_le_mul_left (c:=k^4) _ (by positivity)
    nlinarith only [X,Y1,Diff,NU]
end Churchhouse

namespace Churchhouse

theorem fourth_sandwich {b T x y : ℝ} (hb : 1 ≤ b) (hT : 0 ≤ T) (hx : 0 ≤ x)
    (L : 4*b*x ≤ (4*b-1)*T) (U : (4*b+3)*T ≤ 4*(b+1)*y) :
    (b+1)*x^4 ≤ b*T^4 ∧ b*T^4 ≤ (b+1)*y^4 := by
  have bp : 0<b := by linarith
  have LL : (b+1)*(4*b-1)^4 ≤ b*(4*b)^4 := by
    obtain ⟨v,hv,e⟩ : ∃ v:ℝ, 0≤v ∧ b=1+v := ⟨b-1,by linarith,by ring⟩
    rw [e]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have UU : b*(4*(b+1))^4 ≤ (b+1)*(4*b+3)^4 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  constructor
  · apply le_of_mul_le_mul_left (a:=(4*b)^4) _ (by positivity)
    calc
      _ = (b+1)*(4*b*x)^4 := by ring
      _ ≤ (b+1)*((4*b-1)*T)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) L 4) (by positivity)
      _ = ((b+1)*(4*b-1)^4)*T^4 := by ring
      _ ≤ _ := by simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right LL (by positivity : 0≤T^4)
  · apply le_of_mul_le_mul_left (a:=(4*(b+1))^4) _ (by positivity)
    calc
      _ = (b*(4*(b+1))^4)*T^4 := by ring
      _ ≤ ((b+1)*(4*b+3)^4)*T^4 := mul_le_mul_of_nonneg_right UU (by positivity)
      _ = (b+1)*((4*b+3)*T)^4 := by ring
      _ ≤ (b+1)*(4*(b+1)*y)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) U 4) (by positivity)
      _ = _ := by ring

theorem choice (T : ℝ) (hT : 1390896≤T) :
    ∃ k s : ℕ, 2≤k ∧ 36*k^3 ≤ s ∧
      (((k:ℝ)^4+1)*((s:ℝ)+1/4)^4 ≤ (k:ℝ)^4*T^4) ∧
      ((k:ℝ)^4*T^4 ≤ ((k:ℝ)^4+1)*((s:ℝ)+1/2)^4) := by
  have T0 : 0 ≤ T := by linarith
  let s := ⌊T-47/64⌋₊
  have ss : ((s:ℝ)+47/64) ≤ T ∧ T < (s:ℝ)+111/64 := by
    have aa := Nat.floor_le (show 0 ≤ T-47/64 by linarith)
    have bb := Nat.lt_floor_add_one (T-47/64)
    change (s:ℝ) ≤ _ at aa
    change _ < (s:ℝ)+1 at bb
    constructor <;> linarith
  let e := T-s-1/4
  have ep : 31/64≤e ∧ e<95/64 := by dsimp [e]; constructor <;> linarith
  have ex : ∃ j:ℕ, T≤4*e*(j:ℝ)^4 := by
    obtain ⟨j,hj⟩ := exists_nat_gt T
    refine ⟨j,?_⟩
    have jp : 1≤(j:ℝ) := by linarith
    have pow := le_self_pow₀ jp (by decide : 4≠0)
    nlinarith [mul_nonneg (show 0≤4*e-1 by linarith) (sq_nonneg ((j:ℝ)^2))]
  let k := Nat.find ex
  have above := Nat.find_spec ex
  change T≤4*e*(k:ℝ)^4 at above
  have hk : 23≤k := by
    by_contra! hk
    have he : (k:ℝ)≤22 := by exact_mod_cast (show k≤22 by omega)
    have w := pow_le_pow_left₀ (Nat.cast_nonneg k) he 4
    nlinarith only [above,hT, w, mul_nonneg (show 0≤95/64-e by linarith) (sq_nonneg ((k:ℝ)^2))]
  have prev := Nat.find_min ex (m:=k-1) (show k-1<k by omega)
  push Not at prev
  have kd : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤k)]; simp
  rw [kd] at prev
  have kr : 23≤(k:ℝ) := by exact_mod_cast hk
  have polynomial : (36:ℝ)*(k:ℝ)^3+2≤(31/16)*((k:ℝ)-1)^4 ∧
      6*((k:ℝ)^4+1-((k:ℝ)-1)^4)≤(k:ℝ)^4+1 := by
    obtain ⟨v,hv,hv'⟩ : ∃ v:ℝ, 0≤v ∧ (k:ℝ)=23+v := ⟨(k:ℝ)-23,by linarith,by ring⟩
    rw [hv']
    constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  have wide : 36*(k:ℝ)^3 ≤ s := by
    nlinarith only [ss.2,prev,polynomial.1,mul_nonneg (show 0≤4*e-31/16 by linarith) (sq_nonneg (((k:ℝ)-1)^2))]
  refine ⟨k,s,by omega,by exact_mod_cast wide,?_⟩
  apply fourth_sandwich (by exact one_le_pow₀ (by linarith : 1≤(k:ℝ))) T0 (by positivity)
  · dsimp [e] at above
    nlinarith only [above, sq_nonneg ((k:ℝ)^2)]
  · have w : 0≤(k:ℝ)^4+1-((k:ℝ)-1)^4 := by
      have key := pow_le_pow_left₀ (show 0≤(k:ℝ)-1 by linarith) (show (k:ℝ)-1≤k by linarith) 4
      linarith
    have ee := mul_nonneg (show 0≤3/2-e by linarith) w
    dsimp [e] at ee prev
    nlinarith only [ee,prev,polynomial.2]

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem all_large {N : ℕ} (large : 2^80 ≤ N) : ∃ i j, a i+a j=N := by
  let R := (N:ℝ)^(1/4:ℝ)
  let T := (4/3:ℝ)*R
  have Rp : 0≤R := Real.rpow_nonneg (by positivity) _
  have nr : R^4=N := by dsimp [R]; rw [←Real.rpow_mul_natCast (by positivity)]; norm_num
  have low : (1048576:ℝ) ≤ R := by
    apply (pow_le_pow_iff_left₀ (by norm_num) Rp (by decide : 4≠0)).mp
    rw [nr]
    have hn : 1048576^4 ≤ N := by
      rw [show (1048576:ℕ)^4=2^80 by decide]
      exact large
    exact_mod_cast hn
  obtain ⟨k,s,hk,hs,hl,hu⟩ := choice T (by dsimp [T]; linarith)
  apply band hk hs
  · exact_mod_cast (show 81*(1+(k:ℝ)^4)*(4*(s:ℝ)+1)^4 ≤ 65536*(k:ℝ)^4*N from by
      dsimp [T] at hl
      rw [mul_pow,nr] at hl
      linarith only [hl])
  · exact_mod_cast (show 4096*(k:ℝ)^4*(N:ℝ) ≤ 81*(1+(k:ℝ)^4)*(2*(s:ℝ)+1)^4 from by
      dsimp [T] at hu
      rw [mul_pow,nr] at hu
      linarith only [hu])

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem symmetric_gain {x t : ℝ} (ht : 0≤t) (hx : 2*t≤x) :
    (4*((x+t)^(1/3:ℝ)-(x-t)^(1/3:ℝ)))*t ≤
    3*((x+2*t)^(4/3:ℝ)+(x-2*t)^(4/3:ℝ)-2*x^(4/3:ℝ)) := by
  have t1 := (tangent (x:=x+t) (y:=x+2*t) (by linarith) (by linarith)).1
  have t2 := (tangent (x:=x-2*t) (y:=x-t) (by linarith) (by linarith)).2
  have t3 := (tangent (x:=x) (y:=x+t) (by linarith) (by linarith)).1
  have t4 := (tangent (x:=x-t) (y:=x) (by linarith) (by linarith)).2
  linarith only [t1,t2,t3,t4]

theorem diagonal_gain {x u s : ℕ} (ht : 2*u≤x)
    (hu : 64*(x+2*u) ≤ 27*(s+1)^3)
    (hg : 81*(s+1)^2*(2*s+4) ≤ 128*u^2) :
    2*a x+2*(s+1) ≤ a (x+2*u)+a (x-2*u) := by
  let A := ((x:ℝ)+u)^(1/3:ℝ)
  let B := ((x:ℝ)-u)^(1/3:ℝ)
  let S := (3/4:ℝ)*((s:ℝ)+1)
  have ht' : 2*(u:ℝ)≤x := by exact_mod_cast ht
  have u0 := (Nat.cast_nonneg u : 0≤(u:ℝ))
  have A0 : 0≤A := Real.rpow_nonneg (by positivity) _
  have B0 : 0≤B := Real.rpow_nonneg (by linarith) _
  have a3 : A^3=(x:ℝ)+u := cube_of_third _ (by positivity)
  have b3 : B^3=(x:ℝ)-u := cube_of_third _ (by linarith)
  have ba : B≤A := (pow_le_pow_iff_left₀ B0 A0 (by decide : 3≠0)).mp (by rw [a3,b3]; linarith)
  have au : A≤S := by
    apply (pow_le_pow_iff_left₀ A0 (show 0≤S by dsimp [S]; positivity) (by decide : 3≠0)).mp
    have h : 64*((x:ℝ)+2*u)≤27*((s:ℝ)+1)^3 := by exact_mod_cast hu
    rw [a3]; dsimp [S]; linarith only [h,u0]
  have ab : A^2+A*B+B^2 ≤ 3*S^2 := by
    have bs:=ba.trans au
    nlinarith only [mul_self_le_mul_self A0 au,mul_self_le_mul_self B0 bs,
      mul_le_mul au bs B0 (A0.trans au)]
  have change_v : 2*(u:ℝ) ≤ 3*S^2*(A-B) := by
    nlinarith only [mul_le_mul_of_nonneg_right ab (sub_nonneg.mpr ba),a3,b3]
  have diff := symmetric_gain (x:=(x:ℝ)) (t:=(u:ℝ)) u0 ht'
  change 4*(A-B)*(u:ℝ)≤_ at diff
  have gain : 2*(s:ℝ)+4 ≤
      ((x:ℝ)+2*u)^(4/3:ℝ)+((x:ℝ)-2*u)^(4/3:ℝ)-2*(x:ℝ)^(4/3:ℝ) := by
    apply le_of_mul_le_mul_left (a:=81*((s:ℝ)+1)^2) _ (by positivity)
    have h : 81*((s:ℝ)+1)^2*(2*s+4) ≤ 128*(u:ℝ)^2 := by exact_mod_cast hg
    dsimp [S] at change_v
    nlinarith only [h,mul_le_mul_of_nonneg_right change_v u0,
      mul_le_mul_of_nonneg_right diff (show 0≤((s:ℝ)+1)^2 by positivity)]
  have L : (a x:ℝ)≤(x:ℝ)^(4/3:ℝ) := Nat.floor_le (by positivity)
  have R1 : (((x+2*u:ℕ):ℝ))^(4/3:ℝ)<(a (x+2*u):ℝ)+1 := Nat.lt_floor_add_one _
  have R2 : (((x-2*u:ℕ):ℝ))^(4/3:ℝ)<(a (x-2*u):ℝ)+1 := Nat.lt_floor_add_one _
  rw [Nat.cast_sub ht] at R2
  push_cast at R1 R2
  exact_mod_cast (show 2*(a x:ℝ)+2*((s:ℝ)+1) ≤ (a (x+2*u):ℝ)+a (x-2*u) from
    by linarith only [gain,L,R1,R2])

theorem diagonal_cover {x u s N : ℕ} (hu0 : 0<u) (ht : 2*u≤x)
    (lo : 27*s^3 ≤ 64*(x-2*u)) (hi : 64*(x+2*u) ≤ 27*(s+1)^3)
    (gain : 81*(s+1)^2*(2*s+4) ≤ 128*u^2)
    (Nx : 2*a x ≤ N) (Nx' : N < 2*a (x+1)) : ∃ i j, a i+a j=N := by
  have hu : 64*1^3*(x+1)≤27*(s+1)^3 := by omega
  have inc := increment_upper hu
  apply interval_cover x x 1 (2*u) s N ht (by simpa using hi) lo (by omega)
  have d := diagonal_gain ht hi gain
  simpa only [one_mul] using (show N ≤ a (x+2*u)+a (x-2*u) by omega)

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem self_le_a (m : ℕ) : m ≤ a m := by
  by_contra! h
  obtain ⟨_,b⟩ := (floor_formula m (a m)).mp rfl
  have e := Nat.pow_le_pow_left (show a m+1 ≤ m by omega) 3
  have f : m^3 ≤ m^4 := Nat.pow_le_pow_right (by omega : 0 < m) (by decide)
  omega

theorem centered (N : ℕ) : ∃ m, 2*a m ≤ N ∧ N < 2*a (m+1) := by
  classical
  have ex : ∃ i, N < 2*a i := ⟨N+1,by have := self_le_a (N+1); omega⟩
  let i := Nat.find ex
  have next : N < 2*a i := Nat.find_spec ex
  have zero : a 0=0 := (floor_formula _ _).mpr (by decide)
  have hp : 0 < i := by
    by_contra! e
    have w : i=0 := by omega
    rw [w,zero] at next
    omega
  have old := Nat.find_min ex (m:=i-1) (show i-1 < i by omega)
  exact ⟨i-1,by omega,by simpa [Nat.sub_add_cancel hp] using next⟩

theorem slope_cell (m : ℕ) : ∃ s : ℕ, 27*s^3 ≤ 64*m ∧ 64*m < 27*(s+1)^3 := by
  let s := Nat.nthRoot 3 (64*m/27)
  have h1 : s^3 ≤ 64*m/27 := (Nat.pow_nthRoot_le_iff).mpr (Or.inl (by decide))
  have h2 : 64*m/27  < (s+1)^3 :=
    (Nat.nthRoot_lt_iff (by decide : 3≠0)).mp (Nat.lt_succ_self _)
  refine ⟨s,?_,?_⟩  <;> omega

theorem outside_resonance {N m s : ℕ} (m0 : 2*a m  ≤  N) (m1 : N < 2*a (m+1))
    (hlo : 27*s^3+128*((s+1)*(Nat.sqrt (2*s+4)+1)) ≤ 64*m)
    (hhi : 64*m+128*((s+1)*(Nat.sqrt (2*s+4)+1)) ≤ 27*(s+1)^3) :
    ∃ i j, a i+a j=N := by
  let u := (s+1)*(Nat.sqrt (2*s+4)+1)
  have h := Nat.lt_succ_sqrt' (2*s+4)
  have hh := Nat.mul_le_mul_left ((s+1)^2) (Nat.le_of_lt h)
  have u0 : 0 < u := by dsimp [u]; positivity
  have hu : 2*u ≤ m := by change 27*s^3+128*u ≤ 64*m at hlo; omega
  apply diagonal_cover (s:=s) u0 hu _ _ _ m0 m1
  · change 27*s^3+128*u ≤ 64*m at hlo
    omega
  · change 64*m+128*u ≤ 27*(s+1)^3 at hhi
    omega
  · dsimp [u]
    rw [mul_pow]
    rw [Nat.mul_assoc]
    change _  ≤  _*(Nat.sqrt (2*s+4)+1)^2 at hh
    omega
end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem numeric_eq (i : ℕ) : Nat.nthRoot 3 (i^4)=a i := by
  symm
  apply (floor_formula _ _).mpr
  exact ⟨(Nat.pow_nthRoot_le_iff).mpr (Or.inl (by decide)),
    (Nat.nthRoot_lt_iff (by decide : 3≠0)).mp (Nat.lt_succ_self _)⟩

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

theorem linear_prefix (N A B : ℕ) :
    let q := fun i : ℕ => Nat.nthRoot 3 (i^4)
    let mask := fun (v k : ℕ) => Nat.rec (motive:=fun _=>ℕ) 0
      (fun i prev => prev ||| (v <<< q i)) k
    (mask (mask 1 B) A) % 2^N=2^N-1 → ∀ n<N, ∃ i j, a i+a j=n := by
  intro q mask check n hn
  have spec {v k b : ℕ} (h : (mask v k).testBit b) :
      ∃ i<k, ∃ j, v.testBit j ∧ a i+j=b := by
    induction k with
    | zero => change (0:ℕ).testBit b = true at h; simp at h
    | succ k ih =>
      change (mask v k ||| (v <<< q k)).testBit b = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨i,hi,j,hj,e⟩:=ih h
        exact ⟨i,by omega,j,hj,e⟩
      · rw [Nat.testBit_shiftLeft] at h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        have hk : q k=a k := numeric_eq _
        exact ⟨k,by omega,b-q k,h.2,by omega⟩
  have H := congrArg (fun z : ℕ => z.testBit n) check
  simp [Nat.testBit_mod_two_pow,hn] at H
  obtain ⟨i,_,j,hj,e⟩ := spec H
  obtain ⟨l,_,k,hk,e'⟩ := spec hj
  rw [show (1:ℕ)=2^0 by decide,Nat.testBit_two_pow] at hk
  simp at hk
  exact ⟨i,l,by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem first_hundred_thousand : ∀ n ≤ 100000, ∃ i j, a i+a j=n := by
  have C := linear_prefix 100001 205 5625 (by decide +kernel)
  exact fun n hn => C n (by omega)
end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011
theorem probe_of_representation {N : ℕ} (sol : ∃ i j, a i+a j=N) :
    ∃ i ≤ N, let v := Nat.nthRoot 3 (i^4)
             let q := N-v
             v ≤ N ∧ q^3 ≤ (Nat.nthRoot 4 ((q+1)^3-1))^4 := by
  obtain ⟨i,j,e⟩ := sol
  have v := numeric_eq i
  have vi := self_le_a i
  refine ⟨i,by omega,by omega,?_⟩
  have eqj : N-Nat.nthRoot 3 (i^4)=a j := by omega
  rw [eqj]
  obtain ⟨lo,hi⟩ := (floor_formula j (a j)).mp rfl
  have ch : j ≤ Nat.nthRoot 4 ((a j+1)^3-1) := (Nat.le_nthRoot_iff (by decide : 4≠0)).mpr (by omega)
  exact lo.trans (Nat.pow_le_pow_left ch 4)

theorem segment_of_representation {N : ℕ} (sol : ∃ i j, a i+a j=N) :
    ∃ x y k t h : ℕ, 0 < k ∧ t ≤ y ∧
    64*k^3*(x+k*t) ≤ 27*(h+1)^3 ∧ 27*h^3 ≤ 64*(y-t) ∧
    a x+a y ≤ N ∧ N ≤ a (x+k*t)+a (y-t) := by
  obtain ⟨x,y,hxy,e⟩ : ∃ x y, x ≤ y ∧ a x+a y=N := by
    obtain ⟨i,j,e⟩ := sol
    rcases le_total i j with h|h
    · exact ⟨i,j,h,e⟩
    · exact ⟨j,i,h,by omega⟩
  obtain ⟨h,lo,hi⟩ := slope_cell x
  refine ⟨x,y,1,0,h,by decide,by omega,?_,?_,by omega,?_⟩
  · simpa using hi.le
  · simp; omega
  · simpa using e.ge
end Churchhouse

namespace OMA.R_oeis_a129011_R1
open OMA.S_oeis_a129011 Churchhouse

-- A one-dimensional integer test for the computational range.  Once the
-- first index is chosen, only the largest fourth power below (q+1)^3
-- needs to be tested against q^3.
def H1 : Prop := ∀ N : ℕ, 100000 < N → N ≤ 2^28 →
  ∃ i ≤ N, let v := Nat.nthRoot 3 (i^4)
           let q := N-v
           v ≤ N ∧ q^3 ≤ (Nat.nthRoot 4 ((q+1)^3-1))^4

-- Above the tabulation range, only narrow strips next to the integer
-- derivative at the balanced pair survive.  The tilted bands that have
-- already been proved are also removed.  The requested certificate is
-- an integer line segment whose two endpoint sums straddle N.
def H2 : Prop := ∀ N m s : ℕ, 2^28 < N → N < 2^80 →
  2*a m ≤ N → N < 2*a (m+1) →
  27*s^3 ≤ 64*m → 64*m < 27*(s+1)^3 →
  (let u := (s+1)*(Nat.sqrt (2*s+4)+1)
   64*m < 27*s^3+128*u ∨ 27*(s+1)^3 < 64*m+128*u) →
  (∀ k h : ℕ, 2 ≤ k → 36*k^3 ≤ h →
    65536*k^4*N < 81*(1+k^4)*(4*h+1)^4 ∨
    81*(1+k^4)*(2*h+1)^4 < 4096*k^4*N) →
  ∃ x y k t h : ℕ, 0 < k ∧ t ≤ y ∧
    64*k^3*(x+k*t) ≤ 27*(h+1)^3 ∧ 27*h^3 ≤ 64*(y-t) ∧
    a x+a y ≤ N ∧ N ≤ a (x+k*t)+a (y-t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129011.main := by
  intro small sparse N hN
  by_cases P : N ≤ 100000
  · exact first_hundred_thousand N P
  by_cases M : N ≤ 2^28
  · obtain ⟨i,_,leN,lb⟩ := small N (by omega) M
    let v := Nat.nthRoot 3 (i^4)
    let q := N-v
    let j := Nat.nthRoot 4 ((q+1)^3-1)
    change v ≤ N at leN
    change q^3 ≤ j^4 at lb
    have ub : j^4 ≤ (q+1)^3-1 := (Nat.pow_nthRoot_le_iff).mpr (Or.inl (by decide))
    have qpos : 0 < (q+1)^3 := by positivity
    have hq : a j=q := (floor_formula _ _).mpr ⟨lb,by omega⟩
    have hv : a i=v := (numeric_eq _).symm
    exact ⟨i,j,by rw [hv,hq]; dsimp [q]; omega⟩
  by_cases L : 2^80 ≤ N
  · exact all_large L
  classical
  by_cases B : ∃ k h : ℕ, 2 ≤ k ∧ 36*k^3 ≤ h ∧
      81*(1+k^4)*(4*h+1)^4 ≤ 65536*k^4*N ∧ 4096*k^4*N ≤ 81*(1+k^4)*(2*h+1)^4
  · obtain ⟨k,h,hk,hs,hl,hu⟩ := B
    exact band hk hs hl hu
  obtain ⟨m,m0,m1⟩ := centered N
  obtain ⟨s,s0,s1⟩ := slope_cell m
  let u := (s+1)*(Nat.sqrt (2*s+4)+1)
  by_cases D : 27*s^3+128*u ≤ 64*m ∧ 64*m+128*u ≤ 27*(s+1)^3
  · exact outside_resonance m0 m1 D.1 D.2
  have near : 64*m < 27*s^3+128*u ∨ 27*(s+1)^3 < 64*m+128*u := by omega
  obtain ⟨x,y,k,t,h,_,ht,hu,hl,lo,hi⟩ := sparse N m s (by omega) (by omega) m0 m1 s0 s1 near
    (fun k h hk hs => by
      by_contra! e
      exact B ⟨k,h,hk,hs,e.1,e.2⟩)
  exact interval_cover x y k t h N ht hu hl lo hi
end OMA.R_oeis_a129011_R1


/-!
Churchhouse, OEIS A129011, R1.H2. QYshen-0521 with Codex.
Uses the reduction and tangent estimates of @masmt555.
This proves representability throughout the entire open interval (2^28,2^80).

Put T = (256 N / 81)^(1/4). For k >= 1 we cover a band where
T / (1 + k^(-4))^(1/4) lies between s + 1/12 and s + 11/12.
For k >= 2, take a short strip across the level curve and walk in
the direction (k,-1) or (-k,1). The two slopes after scaling by k
and 1 stay within the same unit interval, so a step cannot skip a
value. A lower bound on the total gain bridges gaps between starts.
The diagonal case k = 1 has its own argument.

We use 152 individual boxes for short gaps. In the longer stretches
the bands form chains indexed by the integer part of T. Homogeneity
and interpolation let two endpoint checks certify each comparison
throughout a block. All data are checked in Lean.
-/

-- Two-step generalization of the tangent and discrete-cover method of @masmt555.
namespace Churchhouse
open OMA.S_oeis_a129011

private theorem step_lower {s x k : ℕ} (h : 27*s^3 ≤ 64*k^3*x) :
    a x+s ≤ a (x+k) := by
  have E := (tangent (x:=(x:ℝ)) (y:=((x+k:ℕ):ℝ))
    (by positivity) (by exact_mod_cast Nat.le_add_right x k)).1
  have hs : 3*(s:ℝ) ≤ 4*(k:ℝ)*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast h
  unfold a
  rw [←Nat.floor_add_natCast (by positivity)]
  apply Nat.floor_mono
  push_cast at E ⊢
  linarith only [E,hs]

private theorem pair_drift (x y k l t d A B D : ℕ) (ht : l*t ≤ y) (hD : 0 < D)
    (dd : D*(d+2) ≤ t*(A-B))
    (hx : 27*A^3 ≤ (4*D*k)^3*x) (hy : (4*D*l)^3*y ≤ 27*B^3) :
    a x+a y+d ≤ a (x+k*t)+a (y-l*t) := by
  have hAB : B ≤ A := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le, mul_zero] at dd
    exact (Nat.mul_pos hD (by omega)).not_ge dd
  have low : 3*(A:ℝ) ≤ 4*(D:ℝ)*k*(x:ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,mul_pow,cube_of_third _ (by positivity)]
    norm_num
    exact_mod_cast hx
  have high : 4*(D:ℝ)*l*(y:ℝ)^(1/3:ℝ) ≤ 3*(B:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    rw [mul_pow,cube_of_third _ (by positivity),mul_pow 3]
    norm_num
    exact_mod_cast hy
  have E := (tangent (x:=(x:ℝ)) (y:=((x+k*t:ℕ):ℝ))
    (by positivity) (by exact_mod_cast Nat.le_add_right x (k*t))).1
  have F := (tangent (x:=((y-l*t:ℕ):ℝ)) (y:=(y:ℝ))
    (by positivity) (by exact_mod_cast Nat.sub_le y (l*t))).2
  have get {r : ℕ} : (a r:ℝ) ≤ (r:ℝ)^(4/3:ℝ) ∧ (r:ℝ)^(4/3:ℝ) < (a r:ℝ)+1 :=
    ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have up := (get (r:=x+k*t)).2
  have dn := (get (r:=y-l*t)).2
  have a0 := (get (r:=x)).1
  have b0 := (get (r:=y)).1
  have df : (D:ℝ)*((d:ℝ)+2) ≤ t*((A:ℝ)-B) := by
    rw [← Nat.cast_sub hAB]
    exact_mod_cast dd
  rw [Nat.cast_sub ht] at F dn
  push_cast at E F up dn
  have t0 := (Nat.cast_nonneg t : 0 ≤ (t:ℝ))
  have D0 : 0 < (D:ℝ) := by exact_mod_cast hD
  have slope : 3*((d:ℝ)+2) ≤ 4*(k:ℝ)*t*(x:ℝ)^(1/3:ℝ)-4*(l:ℝ)*t*(y:ℝ)^(1/3:ℝ) := by
    apply (mul_le_mul_iff_right₀ D0).mp
    linarith only [df, mul_le_mul_of_nonneg_right low t0, mul_le_mul_of_nonneg_right high t0]
  exact_mod_cast (show (a x:ℝ)+a y+d ≤ a (x+k*t)+a (y-l*t) from by
    linarith only [E,F,slope,up,dn,a0,b0])

private theorem span_walk (x y k l t s N : ℕ) (ht : l*t ≤ y)
    (eu : 64*k^3*(x+k*t) ≤ 27*(s+1)^3) (el : 27*s^3 ≤ 64*l^3*(y-l*t))
    (n0 : a x+a y ≤ N) (finish : N ≤ a (x+k*t)+a (y-l*t)) : ∃ i j, a i+a j=N := by
  let f (i : ℕ) := a (x+k*i)+a (y-l*i)
  obtain ⟨i,_,e⟩ := discrete_cover f t N (by simpa [f] using n0) finish (by
    intro j hj
    have hk := Nat.mul_le_mul_left k (show j+1 ≤ t from hj)
    have hl := Nat.mul_le_mul_left l (show j+1 ≤ t from hj)
    have e : x+k*(j+1) = x+k*j+k := by ring
    have e' : y-l*(j+1)+l = y-l*j := by rw [mul_add, mul_one] at hl ⊢; omega
    have u : 64*k^3*(x+k*j+k) ≤ 27*(s+1)^3 :=
      (Nat.mul_le_mul_left _ (by omega)).trans eu
    have v : 27*s^3 ≤ 64*l^3*(y-l*(j+1)) :=
      el.trans (Nat.mul_le_mul_left _ (by omega))
    have upper := increment_upper u
    have lower := step_lower v
    rw [e'] at lower
    dsimp [f]
    rw [e]
    omega)
  exact ⟨x+k*i,y-l*i,e⟩

private theorem pair_cover (x y k l t s d A B D N : ℕ) (ht : l*t ≤ y) (hD : 0 < D)
    (dd : D*(d+2) ≤ t*(A-B))
    (lo : 27*A^3 ≤ (4*D*k)^3*x) (hi : (4*D*l)^3*y ≤ 27*B^3)
    (eu : 64*k^3*(x+k*t) ≤ 27*(s+1)^3) (el : 27*s^3 ≤ 64*l^3*(y-l*t))
    (n0 : a x+a y ≤ N) (n1 : N ≤ a x+a y+d) : ∃ i j, a i+a j=N := by
  have finish := n1.trans (pair_drift x y k l t d A B D ht hD dd lo hi)
  exact span_walk x y k l t s N ht eu el n0 finish

-- Overlapping rows reduce the covering problem to filling each gap
-- between two horizontally consecutive starting points.
private theorem stitch {N a b : ℕ} {P : Prop} (lo hi : ℕ → ℕ) (hab : a ≤ b)
    (h₀ : lo a ≤ N) (h₁ : N ≤ hi b)
    (adj : ∀ i, a ≤ i → i < b → lo (i+1) ≤ hi i)
    (part : ∀ i, a ≤ i → i ≤ b → lo i ≤ N → N ≤ hi i → P) : P := by
  induction b, hab using Nat.le_induction with
  | base => exact part a le_rfl le_rfl h₀ h₁
  | succ m hm ih =>
    by_cases h : N ≤ hi m
    · exact ih h (fun i a b => adj i a (by omega)) (fun i a b => part i a (by omega))
    · exact part (m+1) (by omega) le_rfl ((adj m hm (by omega)).trans (by omega)) h₁

private theorem rectangle (x0 x1 y0 y1 s d N : ℕ) (xx : x0 ≤ x1) (yy : y0 ≤ y1)
    (ex : 64*(x1+1) ≤ 27*d^3) (ey : 64*y1 ≤ 27*(s+1)^3) (span : a x0+(s+1) ≤ a x1)
    (n0 : a x0+a y0 ≤ N) (n1 : N ≤ a x1+a y1)
    (fill : ∀ x y, x0 ≤ x → x ≤ x1 → y0 ≤ y → y ≤ y1 →
      a x+a y ≤ N → N ≤ a x+a y+d → ∃ i j, a i+a j=N) : ∃ i j, a i+a j=N := by
  refine stitch (fun y => a x0+a y) (fun y => a x1+a y) yy n0 n1 ?_ ?_
  · intro y _ hy
    have w : 64*(y+1) ≤ 27*(s+1)^3 := by omega
    have v := increment_upper (x:=y) (k:=1) (s:=s+1) (by simpa using w)
    omega
  intro y hy₀ hy₁ lo hi
  refine stitch (fun x => a x+a y) (fun x => a x+a y+d) xx lo (by omega) ?_ ?_
  · intro x _ hx
    have w : 64*(x+1) ≤ 27*d^3 := by omega
    have v := increment_upper (x:=x) (k:=1) (s:=d) (by simpa using w)
    omega
  exact fun x hx₀ hx₁ => fill x y hx₀ hx₁ hy₀ hy₁

theorem box_forward (x0 x1 y0 y1 k l t s d A B D : ℕ) (xx : x0 ≤ x1) (yy : y0 ≤ y1)
    (ht : l*t ≤ y0) (hD : 0 < D) (dd : D*(d+2) ≤ t*(A-B))
    (lo : 27*A^3 ≤ (4*D*k)^3*x0) (hi : (4*D*l)^3*y1 ≤ 27*B^3)
    (eu : 64*k^3*(x1+k*t) ≤ 27*(s+1)^3) (el : 27*s^3 ≤ 64*l^3*(y0-l*t))
    (ex : 64*(x1+1) ≤ 27*d^3) (ey : 64*y1 ≤ 27*(s+1)^3) (span : a x0+(s+1) ≤ a x1)
    {N : ℕ} (n0 : a x0+a y0 ≤ N) (n1 : N ≤ a x1+a y1) : ∃ i j, a i+a j=N := by
  refine rectangle x0 x1 y0 y1 s d N xx yy ex ey span n0 n1 ?_
  intro x y hx₀ hx₁ hy₀ hy₁ p q
  exact pair_cover x y k l t s d A B D N (ht.trans hy₀) hD dd
    (lo.trans (Nat.mul_le_mul_left _ hx₀)) ((Nat.mul_le_mul_left _ hy₁).trans hi)
    ((Nat.mul_le_mul_left _ (by omega)).trans eu) (el.trans (Nat.mul_le_mul_left _ (by omega)))
    p q

theorem box_reverse (x0 x1 y0 y1 k l t s d A B D : ℕ) (xx : x0 ≤ x1) (yy : y0 ≤ y1)
    (ht : k*t ≤ x0) (hD : 0 < D) (dd : D*(d+2) ≤ t*(A-B))
    (lo : 27*A^3 ≤ (4*D*l)^3*y0) (hi : (4*D*k)^3*x1 ≤ 27*B^3)
    (eu : 64*l^3*(y1+l*t) ≤ 27*(s+1)^3) (el : 27*s^3 ≤ 64*k^3*(x0-k*t))
    (ex : 64*(x1+1) ≤ 27*d^3) (ey : 64*y1 ≤ 27*(s+1)^3) (span : a x0+(s+1) ≤ a x1)
    {N : ℕ} (n0 : a x0+a y0 ≤ N) (n1 : N ≤ a x1+a y1) : ∃ i j, a i+a j=N := by
  refine rectangle x0 x1 y0 y1 s d N xx yy ex ey span n0 n1 ?_
  intro x y hx₀ hx₁ hy₀ hy₁ p q
  exact pair_cover y x l k t s d A B D N (ht.trans hx₀) hD dd
    (lo.trans (Nat.mul_le_mul_left _ hy₀)) ((Nat.mul_le_mul_left _ hx₁).trans hi)
    ((Nat.mul_le_mul_left _ (by omega)).trans eu) (el.trans (Nat.mul_le_mul_left _ (by omega)))
    (by omega) (by omega)

end Churchhouse

namespace Churchhouse
open OMA.S_oeis_a129011

-- Equal-width secants are increasing. In the overlapping case we
-- compare the two uncovered intervals, which have equal widths.
private noncomputable def power43 (x : ℝ) := x^(4/3:ℝ)

private theorem disjoint_secants (x y z w : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hw : w-z = y-x) :
    power43 y - power43 x ≤ power43 w - power43 z := by
  have hy := hx.trans hxy
  have hu := (tangent hx hxy).2
  have hv := (tangent (hy.trans hyz) (show z ≤ w by linarith)).1
  have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy hyz (by norm_num : 0 ≤ (1/3:ℝ)))
    (sub_nonneg.mpr hxy)
  rw [hw] at hv
  unfold power43
  linarith only [h,hu,hv]

private theorem boost_secant (x y k : ℕ) (hxy : x ≤ y) :
    power43 (↑(x+k) : ℝ) - power43 x ≤ power43 (↑(y+k) : ℝ) - power43 y := by
  push_cast
  have h : (x:ℝ) ≤ y := by exact_mod_cast hxy
  by_cases he : (x:ℝ)+k ≤ y
  · exact disjoint_secants x (x+k) y (y+k) (by positivity) (by simp) he (by ring)
  · have v := disjoint_secants x y (x+k) (y+k) (by positivity) h (le_of_not_ge he) (by ring)
    linarith only [v]

private theorem smooth_floor (x : ℕ) : (a x:ℝ) ≤ power43 x ∧ power43 x < (a x:ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

private theorem power_cube (x : ℕ) : (power43 x)^3 = (x:ℝ)^4 := by
  unfold power43
  rw [←Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem power_upper {x R : ℕ} (h : x^4 ≤ R^3) : power43 x ≤ (R:ℝ) := by
  apply (pow_le_pow_iff_left₀ (show 0 ≤ power43 x by unfold power43; positivity)
    (by positivity) (by decide : 3≠0)).mp
  rw [power_cube]
  exact_mod_cast h

private theorem power_lower {x R : ℕ} (h : R^3 ≤ x^4) : (R:ℝ) ≤ power43 x := by
  apply (pow_le_pow_iff_left₀ (by positivity) (show 0 ≤ power43 x by unfold power43; positivity)
    (by decide : 3≠0)).mp
  rw [power_cube]
  exact_mod_cast h

private theorem floor_upper' {x R : ℕ} (h : x^4 ≤ R^3) : a x ≤ R := by
  exact_mod_cast (smooth_floor x).1.trans (power_upper h)

private theorem floor_lower' {x R : ℕ} (h : R^3 ≤ x^4) : R ≤ a x :=
  Nat.le_floor (power_lower h)

private theorem boost_drift {x y u v p q d R S T : ℕ}
    (hx : u ≤ x) (hy : y ≤ v) (hq : q ≤ y)
    (hR : u^4 ≤ R^3) (hS : v^4 ≤ S^3)
    (hT : T^3 ≤ (u+p)^4) (hW : (R+S+d+2-T)^3 ≤ (v-q)^4) :
    a x+a y+d ≤ a (x+p)+a (y-q) := by
  have h₁ := boost_secant u x p hx
  have h₂ := boost_secant (y-q) (v-q) q (by omega)
  rw [Nat.sub_add_cancel hq,Nat.sub_add_cancel (hq.trans hy)] at h₂
  have h₃ : (R:ℝ)+S+d+2 ≤ T+(↑(R+S+d+2-T):ℝ) := by
    exact_mod_cast (show R+S+d+2 ≤ T+(R+S+d+2-T) by omega)
  exact_mod_cast (show (a x:ℝ)+a y+d ≤ a (x+p)+a (y-q) by
    linarith only [h₁,h₂,h₃,power_upper hR,power_upper hS,power_lower hT,power_lower hW,
      (smooth_floor x).1,(smooth_floor y).1,(smooth_floor (x+p)).2,(smooth_floor (y-q)).2])

-- The polynomial inequalities check the allowed path and its endpoint
-- gain at the least favorable starting corner.
private def gainOK (u0 u1 v0 v1 k l t s d R S T : ℕ) : Bool :=
  decide (l*t ≤ v0 ∧ 64*k^3*(u1+k*t) ≤ 27*(s+1)^3 ∧ 27*s^3 ≤ 64*l^3*(v0-l*t) ∧
    u0^4 ≤ R^3 ∧ v1^4 ≤ S^3 ∧ T^3 ≤ (u0+k*t)^4 ∧ (R+S+d+2-T)^3 ≤ (v1-l*t)^4)

private theorem gain_covers {u0 u1 v0 v1 k l t s d R S T x y N : ℕ}
    (h : gainOK u0 u1 v0 v1 k l t s d R S T = true)
    (hx₀ : u0 ≤ x) (hx₁ : x ≤ u1) (hy₀ : v0 ≤ y) (hy₁ : y ≤ v1)
    (n0 : a x+a y ≤ N) (n1 : N ≤ a x+a y+d) : ∃ i j, a i+a j=N := by
  unfold gainOK at h
  obtain ⟨ht,eu,el,hR,hS,hT,hW⟩ := of_decide_eq_true h
  exact span_walk x y k l t s N (ht.trans hy₀)
    ((Nat.mul_le_mul_left _ (by omega)).trans eu) (el.trans (Nat.mul_le_mul_left _ (by omega)))
    n0 (n1.trans (boost_drift hx₀ hy₁ (ht.trans hy₀) hR hS hT hW))

private structure GapBox where
  x : ℕ
  y : ℕ
  z : ℕ
  X : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  s : ℕ
  d : ℕ
  rev : Bool
  R : ℕ
  S : ℕ
  T : ℕ

private def boxOK (L U : ℕ) : GapBox → Bool
  | ⟨x,y,z,X,k,l,t,s,d,rev,R,S,T⟩ =>
    decide (y ≤ z ∧ 64*(x+2*k+1) ≤ 27*d^3 ∧ 64*z ≤ 27*(s+1)^3 ∧
      27*(s+1)^3 ≤ 64*(2*k)^3*x ∧ X ≤ L ∧ x^4 ≤ X^3 ∧ X^3 ≤ (x+2*k)^4 ∧
      y^4 ≤ (L-X)^3 ∧ (U-X)^3 ≤ z^4) &&
    (if rev then gainOK y z x (x+2*k) l k t s d R S T
      else gainOK x (x+2*k) y z k l t s d R S T)

private theorem boxOK_covers {L U N : ℕ} (b : GapBox) (h : boxOK L U b = true)
    (lo : L ≤ N) (hi : N ≤ U) : ∃ i j, a i+a j=N := by
  obtain ⟨x,y,z,X,k,l,t,s,d,rev,R,S,T⟩ := b
  simp only [boxOK, Bool.and_eq_true] at h
  obtain ⟨yy,ex,ey,sp,hX,xl,xh,yl,yh⟩ := of_decide_eq_true h.1
  have n0 : a x+a y ≤ N := by
    have := floor_upper' xl
    have := floor_upper' yl
    omega
  have n1 : N ≤ a (x+2*k)+a z := by
    have := floor_lower' xh
    have := floor_lower' yh
    omega
  refine rectangle x (x+2*k) y z s d N (by omega) yy ex ey (step_lower sp) n0 n1 ?_
  intro i j a₀ a₁ b₀ b₁ h₀ h₁
  cases rev
  · exact gain_covers h.2 a₀ a₁ b₀ b₁ h₀ h₁
  · exact gain_covers h.2 b₀ b₁ a₀ a₁ (by omega) (by omega)

private def boxesOK : List (ℕ × ℕ) → List GapBox → Bool
  | [], _ => true
  | (L,U)::xs, b::bs => boxOK L U b && boxesOK xs bs
  | _, [] => false

private theorem boxesOK_covers (ps : List (ℕ × ℕ)) (bs : List GapBox)
    (h : boxesOK ps bs = true) {L U N : ℕ} (hm : (L,U) ∈ ps)
    (lo : L ≤ N) (hi : N ≤ U) : ∃ i j, a i+a j=N := by
  induction ps generalizing bs with
  | nil => simp at hm
  | cons p ps ih =>
    cases bs with
    | nil => simp [boxesOK] at h
    | cons b bs =>
      obtain ⟨l,u⟩ := p
      rw [boxesOK, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with he | he
      · cases he
        exact boxOK_covers b h.1 lo hi
      · exact ih bs h.2 he

def special : List (ℕ × ℕ) := [
  (280225621,280385286),
  (286880902,287164377),
  (287164377,287447852),
  (287447852,288014802),
  (329336081,329724297),
  (337044406,338124551),
  (384635209,385305123),
  (393529842,394504978),
  (446622298,447633237),
  (456834183,457658608),
  (515816011,517233795),
  (527485311,528107338),
  (592754381,593703008),
  (593703008,594651636),
  (606030796,606392438),
  (665287672,665544723),
  (677994818,680155513),
  (693037887,693074548),
  (758102500,758774641),
  (772430376,774495971),
  (860305974,861472442),
  (876489008,878326026),
  (972510850,974258418),
  (990723346,992261669),
  (1095349257,1097772541),
  (1115776091,1116938262),
  (1229472695,1232674470),
  (1252309628,1253010540),
  (1353925614,1354281279),
  (1375552037,1377388226),
  (1377388226,1379224416),
  (1401006025,1401152609),
  (1510801518,1511839446),
  (1534716450,1538263240),
  (1680930627,1682761334),
  (1707548226,1710675163),
  (1865039163,1867782052),
  (1894582278,1897189642),
  (2063872720,2067656391),
  (2096576124,2098555504),
  (2278196264,2283158824),
  (2314306967,2315540950),
  (2474824940,2475254667),
  (2508794132,2514556856),
  (2548571692,2548933550),
  (2720011183,2721485411),
  (2757010868,2762654260),
  (2982979773,2985645482),
  (3023722720,3028672849),
  (3264570397,3268584807),
  (3309333186,3313455544),
  (3565642116,3571172994),
  (3614714603,3617864637),
  (3887073358,3894299335),
  (3940758990,3942781794),
  (4179470398,4179915342),
  (4229761929,4238287437),
  (4288378051,4289108053),
  (4541108798,4543069975),
  (4595212611,4603696191),
  (4925723271,4929389310),
  (4984818456,4992238798),
  (5334266968,5339838092),
  (5398689022,5404871643),
  (5767712414,5775400745),
  (5837811463,5842570485),
  (6227051506,6237081381),
  (6303192617,6306330455),
  (6642145991,6642504503),
  (6713295512,6725350017),
  (6795859003,6797166055),
  (7152270923,7154741320),
  (7228011405,7240215446),
  (7691230236,7696047985),
  (7773432142,7784091978),
  (8260090546,8267504056),
  (8349153477,8358049465),
  (8859937843,8870208779),
  (8956277380,8963177129),
  (9491877489,9505281080),
  (9595925508,9600583568),
  (10157034218,10173477708),
  (10269239197,10271396748),
  (10754473372,10757438372),
  (10856887714,10873837694),
  (18603791605,18604995949),
  (18755839821,18768105407),
  (19687794299,19706991632),
  (19863513441,19872785975),
  (20829680627,20846323249),
  (21849898773,21853619004),
  (22023511096,22026212954),
  (34993748828,35012667223),
  (36477599652,36505454793),
  (36753878925,36770547214),
  (38284800964,38311778886),
  (39891176621,39894938110),
  (40163742135,40168715612),
  (60014308708,60041668415),
  (62233691544,62271346240),
  (62642029971,62669813570),
  (64924283119,64965424404),
  (67306886616,67309373805),
  (67710273592,67718716930),
  (96527043922,96564702903),
  (99691968112,99739993526),
  (100267626462,100311319409),
  (103514803069,103574668595),
  (107460921888,107474394986),
  (147606314775,147656152693),
  (151953163335,152011376078),
  (152734980160,152800587181),
  (157187824873,157271756093),
  (162578291530,162598763704),
  (216691317413,216755187873),
  (222482847035,222550125199),
  (223513054699,223607927424),
  (229439600675,229553767374),
  (236589775107,236619672847),
  (307586083827,307665766617),
  (315111424879,315185524066),
  (316435465590,316568438756),
  (324131170703,324282618759),
  (325563750204,325577695791),
  (333387553294,333429808023),
  (1273093890964,1273432179319),
  (1294857508092,1295155832804),
  (1298761740438,1298992684323),
  (1320932352846,1321101379638),
  (1569954829189,1570156610225),
  (1599707805425,1599864712830),
  (3624436802560,3624524909714),
  (3671997946144,3672187052715),
  (3680160102486,3680176211844),
  (4200143801106,4200164501690),
  (4208961073740,4209272519358),
  (4262168887425,4263234432636),
  (4272130259203,4272278277331),
  (4316175237257,4316492183180),
  (4325384267911,4326372723997),
  (4380375102521,4380675598400),
  (4982153424761,4982204978919),
  (4992195981715,4992255813714),
  (39340584606112,39343507355211),
  (39624211559994,39627909870854),
  (39675230380438,39675459776898),
  (39961143544957,39961570308174),
  (42749933641602,42750419323569),
  (43052594387079,43054369910171),
  (43356859377180,43358006486843),
  (241294554077132,241306036052013),
  (242401532051330,242410181390085)]

private def specialBoxes : List GapBox := [
  ⟨254822,2071522,2072462,16155333,2,1,141,169,85,true,264070204,16155671,264094169⟩,
  ⟨260803,2107588,2109247,16662882,2,1,217,170,86,true,270218009,16663223,270255105⟩,
  ⟨80990,2185742,2187381,3504090,3,1,438,173,58,false,3504090,283943925,3580095⟩,
  ⟨80990,2187380,2190655,3504090,3,1,438,173,58,false,3504090,284510730,3580095⟩,
  ⟨290262,2336924,2339119,19218534,2,1,276,176,89,true,310117389,19218887,310166224⟩,
  ⟨91220,2464748,2470744,4106326,3,1,475,180,61,false,4106326,334018355,4192077⟩,
  ⟨100647,2721434,2725033,4681674,3,1,507,186,63,false,4681674,380623579,4776244⟩,
  ⟨102278,2768535,2773743,4783102,3,1,513,187,63,false,4783102,389722033,4879305⟩,
  ⟨112439,3044200,3049431,5426952,3,1,546,193,65,false,5426952,442206459,5532619⟩,
  ⟨114305,3096274,3100517,5547368,3,1,515,194,65,false,5547368,452111433,5647566⟩,
  ⟨125470,3391410,3398486,6281353,3,1,469,200,67,false,6281353,510952640,6375445⟩,
  ⟨415971,3325798,3328924,31051607,2,1,1170,199,100,false,31051607,497055832,31284727⟩,
  ⟨139219,3764149,3768722,7215471,3,1,461,207,70,false,7215471,586487559,7311200⟩,
  ⟨139345,3768679,3773251,7224180,3,1,251,207,70,true,586478637,7224595,586530717⟩,
  ⟨461414,3690802,3692558,35655048,2,1,2848,206,104,false,35655048,570737534,36243118⟩,
  ⟨488810,3961298,3962518,38505265,2,1,218,210,106,true,626782246,38505685,626828237⟩,
  ⟨153937,4163245,4173315,8250065,3,1,268,214,72,true,669744711,8250494,669802195⟩,
  ⟨2538066,2541483,2541686,346208093,1,1,5234,181,182,false,346208093,346866637,347160353⟩,
  ⟨542590,4367210,4370294,44255004,2,1,428,217,109,true,713847486,44255439,713940766⟩,
  ⟨169228,4591168,4600487,9360441,3,1,191,221,74,true,763069766,9360884,763112092⟩,
  ⟨183221,4977665,4982789,10406396,3,1,151,227,76,true,849899460,10406850,849933836⟩,
  ⟨185651,5047776,5055807,10590824,3,1,152,228,77,true,865898059,10591280,865932824⟩,
  ⟨200684,5457096,5464540,11749436,3,1,160,234,79,true,960761206,11749904,960798764⟩,
  ⟨203104,5533696,5540219,11938726,3,1,108,235,79,true,978784454,11939196,978809923⟩,
  ⟨219052,5966421,5976440,13204734,3,1,113,241,81,true,1082144342,13205216,1082171668⟩,
  ⟨729570,5833406,5838249,65678409,2,1,1406,240,121,false,65678409,1051260028,66016153⟩,
  ⟨1697803,5736614,5750024,202542607,3,2,666,477,160,true,1026929993,202543562,1027247932⟩,
  ⟨795270,6361109,6363947,73680540,2,1,3780,247,124,false,73680540,1179330161,74615912⟩,
  ⟨4196410,4197293,4198947,676867847,1,1,3658,215,216,true,677057754,676868277,677844621⟩,
  ⟨1408577,6518432,6525804,157897090,5,3,776,747,150,false,157897090,1219491286,158477269⟩,
  ⟨262337,7084293,7091463,16793688,3,1,961,256,86,false,16793688,1362430807,17040213⟩,
  ⟨4303406,4308265,4308942,699975912,1,1,7442,216,217,false,699975912,701176789,701590360⟩,
  ⟨909590,7325348,7329357,88130771,2,1,290,258,130,true,1422670573,88131288,1422745668⟩,
  ⟨284445,7682923,7696401,18706725,3,1,1015,263,88,false,18706725,1519556724,18974208⟩,
  ⟨304355,8225663,8232464,20472644,3,1,1061,269,90,false,20472644,1662288705,20758615⟩,
  ⟨307761,8323228,8334798,20778688,3,1,1069,270,91,false,20778688,1689896495,21067884⟩,
  ⟨328733,8892612,8902540,22687732,3,1,1117,276,93,false,22687732,1845094347,22996616⟩,
  ⟨332318,8998156,9007557,23018225,3,1,1126,277,93,false,23018225,1874171627,23330724⟩,
  ⟨354614,9594594,9607946,25100046,3,1,1097,283,95,false,25100046,2042556467,25411113⟩,
  ⟨1170854,9362101,9369145,123406204,2,1,1521,281,141,false,123406204,1975149382,123833884⟩,
  ⟨382312,10332415,10349499,27747503,3,1,411,290,97,true,2250448722,27748084,2250568079⟩,
  ⟨1260533,10082409,10086693,136167133,2,1,4713,288,145,false,136167133,2179373858,137526460⟩,
  ⟨6596742,6598454,6600173,1237198350,1,1,6657,250,251,false,1237198350,1238056389,1238863295⟩,
  ⟨410380,11107469,11126835,30496378,3,1,345,297,100,true,2478297734,30496972,2478400369⟩,
  ⟨6741228,6747783,6749220,1273460137,1,1,10039,251,252,false,1273460137,1275473520,1275989337⟩,
  ⟨1414062,11385301,11390217,158717423,2,1,408,299,150,true,2561293550,158718022,2561415931⟩,
  ⟨439789,11922119,11940642,33444586,3,1,271,304,102,true,2723566205,33445194,2723648749⟩,
  ⟨466048,12647891,12656472,36133293,3,1,187,310,104,true,2946846306,36133913,2946904398⟩,
  ⟨470571,12777315,12793193,36601612,3,1,189,311,104,true,2987120912,36602235,2987179824⟩,
  ⟨498324,13533297,13545930,39507760,3,1,196,317,106,true,3225062612,39508395,3225124889⟩,
  ⟨503053,13672361,13685290,40008444,3,1,197,318,107,true,3269324451,40009080,3269387258⟩,
  ⟨532057,14459088,14476113,43113262,3,1,205,324,109,true,3522528654,43113911,3522595243⟩,
  ⟨229300,14699019,14708664,14034774,4,1,230,326,82,true,3600679519,14035427,3600754640⟩,
  ⟨4020865,13604457,13627153,639380406,3,2,395,636,213,true,3247692855,639381678,3247944311⟩,
  ⟨1879010,15029105,15035254,231866918,2,1,5592,329,165,false,231866918,3710915163,233708858⟩,
  ⟨9772464,9775360,9776922,2089322297,1,1,9322,285,286,false,2089322297,2090593203,2091980071⟩,
  ⟨257516,16537614,16562705,16383460,4,1,177,339,85,true,4213378434,16384139,4213438560⟩,
  ⟨9966570,9962053,9964598,2144837011,1,1,6512,286,287,false,2144837011,2144271189,2146705751⟩,
  ⟨2077248,16721807,16727560,265043892,2,1,551,340,171,true,4276064776,265044572,4276252643⟩,
  ⟨647566,17487737,17512245,56024594,3,1,1756,346,116,false,56024594,4547671640,56633102⟩,
  ⟨2218858,17767647,17778184,289404989,2,1,1397,347,174,true,4636318074,289405685,4636804127⟩,
  ⟨687662,18588595,18609601,60696927,3,1,1828,353,118,false,60696927,4931542146,61343181⟩,
  ⟨723320,19557665,19573173,64929287,3,1,1891,359,120,false,64929287,5274909095,65609160⟩,
  ⟨729380,19734709,19751866,65655604,3,1,1901,360,121,false,65655604,5339216206,66340973⟩,
  ⟨766454,20738017,20759003,70142536,3,1,1965,366,123,false,70142536,5705258442,70862768⟩,
  ⟨773542,20926727,20939679,71008750,3,1,1713,367,123,false,71008750,5771561925,71638437⟩,
  ⟨812493,21964523,21991379,75815762,3,1,543,373,125,true,6151235698,75816509,6151438457⟩,
  ⟨2672509,21375603,21384083,370873300,2,1,6368,370,186,false,370873300,5935457167,373231727⟩,
  ⟨13832102,13836601,13837722,3320352894,1,1,12601,320,321,false,3320352894,3322151767,3324386613⟩,
  ⟨858645,23239023,23270698,81611532,3,1,423,380,127,true,6631683957,81612292,6631844904⟩,
  ⟨14076624,14070936,14074998,3398844903,1,1,8197,321,322,false,3398844903,3398321443,3401484080⟩,
  ⟨14624680,14622935,14630512,3576419847,1,1,8408,326,327,true,3575850879,3576420499,3578592565⟩,
  ⟨906513,24563278,24594760,87733486,3,1,292,387,130,true,7140277623,87734260,7140390797⟩,
  ⟨3096675,24819777,24832164,451364610,2,1,1030,388,195,true,7239865536,451365387,7240266135⟩,
  ⟨956582,25940962,25967966,94253237,3,1,303,394,132,true,7679178629,94254025,7679298223⟩,
  ⟨1000938,27149775,27168273,100125087,3,1,312,400,134,true,8159965321,100125887,8160090351⟩,
  ⟨1008462,27369220,27391357,101129855,3,1,314,401,134,true,8248023584,101130658,8248149754⟩,
  ⟨1054396,28615646,28640828,107317777,3,1,323,407,136,true,8752619981,107318591,8752751708⟩,
  ⟨7531337,25434720,25452315,1476259737,3,2,9013,784,262,false,1476259737,7486917588,1483330716⟩,
  ⟨471990,30321492,30353726,36748849,4,1,213,415,104,true,9455128232,36749679,9455216791⟩,
  ⟨3662836,29296307,29307640,564620487,2,1,6989,411,206,false,564620487,9035963425,567495228⟩,
  ⟨8276885,27951394,27992022,1674258689,3,2,1278,809,270,true,8482775292,1674260308,8483809577⟩,
  ⟨19184935,19177944,19183990,5135867090,1,1,10077,356,357,false,5135867090,5135529787,5139464263⟩,
  ⟨19857792,19856731,19864944,5377428070,1,1,10310,361,362,true,5377044986,5377428792,5380767796⟩,
  ⟨1234190,33325972,33365469,132386195,3,1,2700,429,144,false,132386195,10741451665,133545928⟩,
  ⟨29948943,29955439,29958349,9300550725,1,1,20056,414,415,false,9300550725,9304445600,9308856088⟩,
  ⟨13105134,44281330,44307331,3089740138,3,2,868,943,315,true,15666099314,3089742024,15666918214⟩,
  ⟨3297138,51573426,51612102,490737787,5,2,498,992,199,true,19197056503,490739771,19197550822⟩,
  ⟨6321203,50557949,50576756,1168780571,2,1,7554,493,247,false,1168780571,18704005733,1172506647⟩,
  ⟨14175234,47906473,47940837,3430628168,3,2,915,968,323,true,17399052459,3430630104,17399938642⟩,
  ⟨33791271,33792834,33801465,10924612377,1,1,14696,431,432,true,10925286133,10924613239,10931621583⟩,
  ⟨33997464,33988994,33995250,11013584718,1,1,14758,431,432,false,11013584718,11012628418,11019959712⟩,
  ⟨2963684,80168932,80201837,425705435,3,1,555,574,192,true,34568043305,425706584,34568362385⟩,
  ⟨1299909,83224354,83272200,141867833,4,1,1570,582,146,false,141867833,36363587128,142782406⟩,
  ⟨10028569,80209265,80238252,2162645268,2,1,6872,575,288,false,2162645268,34607902504,2166597999⟩,
  ⟨22369900,75626932,75674774,6303068935,3,2,1240,1127,376,true,31981731779,6303071189,31983130135⟩,
  ⟨53071272,53077538,53085046,19944018229,1,1,26123,501,502,false,19944018229,19950920162,19957108557⟩,
  ⟨53349791,53342520,53352430,20083695579,1,1,19929,501,502,false,20083695579,20085020203,20093699313⟩,
  ⟨4437473,120145969,120187553,729201632,3,1,547,657,220,true,59285106711,729202946,59285466594⟩,
  ⟨32238083,108851886,108911028,10260273687,3,2,23755,1273,425,false,10260273687,52011072558,10290526422⟩,
  ⟨32390261,109391334,109434903,10324901808,3,2,23830,1275,426,false,10324901808,52344912288,10355297718⟩,
  ⟨2002051,128243980,128305163,252328816,4,1,1815,672,169,false,252328816,64713095877,253549572⟩,
  ⟨78566014,78579549,78583905,33649578358,1,1,39328,571,572,false,33649578358,33659795625,33672038976⟩,
  ⟨78927712,78923683,78938446,33856288846,1,1,25875,571,572,false,33856288846,33862428162,33871088537⟩,
  ⟨20688943,165475817,165527261,5679599830,2,1,6668,732,367,false,5679599830,90885103275,5684481746⟩,
  ⟨45888720,155002745,155069794,16428878778,3,2,2002,1432,478,true,83263089045,16428881642,83265956837⟩,
  ⟨46081252,155677582,155738495,16520848938,3,2,2008,1434,479,true,83746777215,16520851806,83749657770⟩,
  ⟨2839019,181963570,182042799,401998469,4,1,528,755,189,true,103112804330,401999980,103113203263⟩,
  ⟨22342000,179383892,179401810,6292589433,2,1,2788,751,376,true,101168332058,6292590935,101170428552⟩,
  ⟨28449004,227550245,227611468,8684725346,2,1,10637,814,408,false,8684725346,138971427879,8693385607⟩,
  ⟨8926102,241150903,241221043,1851608335,3,1,1597,829,277,true,150101554512,1851609995,150102879891⟩,
  ⟨63171105,213465154,213547482,25158879688,3,2,2478,1593,532,true,127576099919,25158882874,127580049162⟩,
  ⟨64616973,218069508,218174082,25929579828,3,2,19086,1605,536,false,25929579828,131342176776,25960219766⟩,
  ⟨30487834,244699670,244724219,9524351793,2,1,2812,833,417,true,153053939164,9524353459,153056284288⟩,
  ⟨37940995,303480234,303551515,12749063613,2,1,15786,896,449,false,12749063613,204006124819,12763210816⟩,
  ⟨11854789,320989470,321063163,2703077130,3,1,812,912,305,true,219779769845,2703078954,219780511141⟩,
  ⟨5051788,324124248,324227829,866815808,4,1,517,915,229,true,222646238789,866817638,222646712302⟩,
  ⟨85775238,289611614,289741024,37828220252,3,2,45606,1764,589,false,37828220252,191725547907,37908693466⟩,
  ⟨40414301,324205569,324238210,13869051547,2,1,4493,915,458,true,222720722867,13869053377,222724838306⟩,
  ⟨49339374,394661580,394743052,18096371920,2,1,22259,978,490,false,18096371920,289569395469,18118145885⟩,
  ⟨250074909,250081238,250169443,157553053997,2,2,13954,1680,841,true,157558370577,157553057357,157581814802⟩,
  ⟨6573275,420672310,420805403,1231333616,4,1,4628,999,250,false,1231333616,315337105221,1235959445⟩,
  ⟨111122045,375297118,375454578,53423659488,3,2,3611,1923,642,true,270707511023,53423663334,270714456829⟩,
  ⟨256236934,256311049,256327515,162750490274,1,1,113476,846,847,false,162750490274,162827205578,162846597353⟩,
  ⟨52280848,419304737,419347078,19548952785,2,1,1731,997,499,true,313838600420,19548954779,313840327898⟩,
  ⟨9564411,1197086348,1197325291,2030225635,5,1,507,1415,284,true,1271063664846,2030228465,1271064382620⟩,
  ⟨314106988,1060403644,1060623049,213519133231,3,2,108335,2719,907,false,213519133231,1081636699734,213813753653⟩,
  ⟨723489491,723297558,723490508,649495734023,2,2,28331,2393,1197,false,649495734023,649496951341,649563557551⟩,
  ⟨147002019,1177456796,1177576847,77582612435,2,1,6769,1407,704,true,1243349739142,77582615249,1243359269560⟩,
  ⟨167533323,1340192724,1340329985,92356670994,2,1,97083,1470,736,false,92356670994,1477799940061,92499416631⟩,
  ⟨845793752,845768545,845892981,799869794518,1,1,125772,1260,1261,false,799869794518,799994918532,800028389079⟩,
  ⟨313771376,2510050554,2510099179,213215004077,2,1,139275,1812,907,false,213215004077,3411309907210,213467416414⟩,
  ⟨1577289484,1577238040,1577359883,1836038894851,1,1,139096,1552,1553,false,1836038894851,1836148159312,1836254783708⟩,
  ⟨1579767900,1580017099,1580027473,1839886558416,1,1,381522,1552,1553,false,1839886558416,1840289653877,1840479038237⟩,
  ⟨1744454454,1744582895,1744595793,2099968820598,1,1,332217,1605,1606,false,2099968820598,2100195681590,2100502066569⟩,
  ⟨1747308978,1747220278,1747414213,2104551759107,1,1,204011,1605,1606,false,2104551759107,2104720761636,2104879394397⟩,
  ⟨23704055,2962799108,2963355507,6809212090,5,1,6963,1915,384,false,6809212090,4256425221049,6822549932⟩,
  ⟨1766761264,1767029758,1767121583,2135848734672,1,1,411063,1611,1612,false,2135848734672,2136429543601,2136511342537⟩,
  ⟨1780566707,1780513868,1780709990,2158130313256,1,1,206579,1616,1617,true,2158044922552,2158130316488,2158378770279⟩,
  ⟨776191149,2620085949,2620623681,713331794081,3,2,197999,3676,1226,false,713331794081,3613040930722,714059743598⟩,
  ⟨361205585,2893481019,2893639178,257240458943,2,1,1447,1899,950,true,4123134642013,257240462741,4123137391262⟩,
  ⟨1982790542,1982913700,1982944478,2490973562064,1,1,345096,1675,1676,false,2490973562064,2491231417821,2491551636199⟩,
  ⟨1985677238,1986020761,1986056462,2495810131193,1,1,444353,1675,1676,false,2495810131193,2496445683442,2496554839049⟩,
  ⟨1876334145,15010075830,15010964461,2314267602781,2,1,258371,3289,1645,false,2314267602781,37029239754780,2315117440150⟩,
  ⟨579604779,15648531201,15649640126,483254540924,3,1,81980,3335,1112,false,483254540924,39144655332825,483527968680⟩,
  ⟨9399358042,9400176284,9400257805,19836463958079,1,1,1252688,2813,2814,false,19836463958079,19838995819083,19839988943818⟩,
  ⟨1896946333,15188075894,15188205140,2348226901709,2,1,53872,3301,1651,true,37612916641549,2348226908311,37613094525327⟩,
  ⟨9940541955,9941412860,9941582268,21373718413397,1,1,1300321,2866,2867,false,21373718413397,21376700912749,21377446352434⟩,
  ⟨616328999,16653552841,16654074297,524505608419,3,1,11316,3404,1135,true,42528088776390,524505615227,42528127306538⟩,
  ⟨10046890742,10046390395,10046789109,21679149446792,1,1,154401,2877,2878,false,21679149446792,21678857042792,21679593669256⟩,
  ⟨953342706,61043805298,61045992363,938279146638,4,1,8513,5249,1313,true,240356274926006,938279157136,240356319618567⟩,
  ⟨7335485774,58703407524,58705076646,14252963476353,2,1,48218,5181,2591,true,228148568570636,14252963486716,228148818433909⟩]

private theorem special_accept : boxesOK special specialBoxes = true := by
  decide +kernel

theorem special_covers (L U N : ℕ) (h : (L,U) ∈ special) (lo : L ≤ N) (hi : N ≤ U) :
    ∃ i j, a i+a j=N :=
  boxesOK_covers special specialBoxes special_accept h lo hi

end Churchhouse


namespace Churchhouse

open OMA.S_oeis_a129011

/-- A quadratic lower bound for the gap from a tangent to the fourth-thirds power.
Writing the arguments as cubes makes the estimate a polynomial identity. -/
private lemma tangent_sq (x y S : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxs : x ≤ S) (hys : y ≤ S) :
    2 * (y^3 - x^3)^2 ≤ 3*S^2 * (3*(y^4 - x^4) - 4*x*(y^3 - x^3)) := by
  have h : 0 ≤ 3*S^2*(3*y^2 + 2*y*x + x^2) - 2*(y^2 + y*x + x^2)^2 := by
    rcases le_total x y with h | h
    · obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le h
      obtain ⟨e, he, rfl⟩ := exists_nonneg_add_of_le hys
      ring_nf
      positivity
    · obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le h
      obtain ⟨e, he, rfl⟩ := exists_nonneg_add_of_le hxs
      ring_nf
      positivity
  nlinarith only [mul_nonneg h (sq_nonneg (y-x))]

private lemma diagGain {x t s : ℕ} (ht : t ≤ x)
    (hi : 64*(x+t+1) ≤ 27*(s+1)^3) (hg : 81*(s+1)^2*(s+4) ≤ 64*t^2) :
    2*a x+s+2 ≤ a (x+t)+a (x-t) := by
  let S := (3/4 : ℝ)*((s:ℝ)+1)
  have hb : (x:ℝ) + t ≤ S^3 := by
    have h : 64*((x:ℝ)+t+1) ≤ 27*((s:ℝ)+1)^3 := by exact_mod_cast hi
    dsimp [S]
    linarith only [h]
  have ht' : (t:ℝ) ≤ x := by exact_mod_cast ht
  have hm (y : ℝ) (hy : 0 ≤ y) (hys : y ≤ S^3) :
      2*(y-x)^2 ≤ 3*S^2*(3*(y^(4/3:ℝ)-(x:ℝ)^(4/3:ℝ))-4*(x:ℝ)^(1/3:ℝ)*(y-x)) := by
    have b (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ S^3) : z^(1/3:ℝ) ≤ S := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by dsimp [S]; positivity) (by decide : 3≠0)).mp
      rw [cube_of_third z hz]
      exact hu
    have hh := tangent_sq ((x:ℝ)^(1/3:ℝ)) (y^(1/3:ℝ)) S (by positivity) (by positivity)
      (b x (by positivity) (by linarith)) (b y hy hys)
    rwa [cube_of_third y hy, cube_of_third _ (by positivity),
      fourth_thirds y hy, fourth_thirds _ (by positivity)] at hh
  have hp := hm ((x:ℝ)+t) (by positivity) hb
  have hn := hm ((x:ℝ)-t) (by linarith) (by linarith)
  have he : (s:ℝ)+4 ≤
      ((x:ℝ)+t)^(4/3:ℝ)+((x:ℝ)-t)^(4/3:ℝ)-2*(x:ℝ)^(4/3:ℝ) := by
    apply le_of_mul_le_mul_left (a := 81*((s:ℝ)+1)^2) _ (by positivity)
    have h : 81*((s:ℝ)+1)^2*((s:ℝ)+4) ≤ 64*(t:ℝ)^2 := by exact_mod_cast hg
    dsimp [S] at hp hn
    linarith only [h,hp,hn]
  have h0 : (a x:ℝ) ≤ (x:ℝ)^(4/3:ℝ) := Nat.floor_le (by positivity)
  have h1 : ((↑(x+t):ℝ)^(4/3:ℝ)) < (a (x+t):ℝ)+1 := Nat.lt_floor_add_one _
  have h2 : ((↑(x-t):ℝ)^(4/3:ℝ)) < (a (x-t):ℝ)+1 := Nat.lt_floor_add_one _
  rw [Nat.cast_add] at h1
  rw [Nat.cast_sub ht] at h2
  exact_mod_cast (show 2*(a x:ℝ)+s+2 ≤ (a (x+t):ℝ)+a (x-t) by linarith only [he,h0,h1,h2])

/-- Use both diagonals, starting at (x,x) and (x+1,x), so the required spread
is just over one increment. -/
theorem diagCover {x t s N : ℕ} (ht : t ≤ x)
    (lo : 27*s^3 ≤ 64*(x-t)) (hi : 64*(x+t+1) ≤ 27*(s+1)^3)
    (gain : 81*(s+1)^2*(s+4) ≤ 64*t^2)
    (hN : 2*a x ≤ N) (hN' : N < 2*a (x+1)) : ∃ i j, a i+a j=N := by
  have inc := increment_upper (show 64*1^3*(x+1) ≤ 27*(s+1)^3 by omega)
  have g := diagGain ht hi gain
  by_cases h : N ≤ a (x+1)+a x
  · apply interval_cover x x 1 t s N ht (by omega) lo (by omega)
    simpa only [one_mul] using (show N ≤ a (x+t)+a (x-t) by omega)
  · apply interval_cover (x+1) x 1 t s N ht (by omega) lo (by omega)
    have hh := increment_lower (show 27*s^3 ≤ 64*(x+t) by omega)
    rw [one_mul, show x+1+t = x+t+1 by omega]
    omega

private lemma parameters12 (s : ℕ) (hs : 140 ≤ s) :
    let t := s^2/10
    81*(s+1)^2*(s+4) ≤ 64*t^2 ∧
    27*64*s^3 + 4096*(t+1) ≤ (12*s+1)^3 ∧
    (12*s+11)^3 + 4096*(t+2) ≤ 27*64*(s+1)^3 := by
  let t := s^2/10
  have h1 : 10*t ≤ s^2 := by dsimp [t]; omega
  have h2 : s^2 ≤ 10*t+9 := by dsimp [t]; omega
  have h3 : s^4 ≤ 100*t^2+18*s^2+81 := by
    nlinarith only [Nat.mul_le_mul h2 h2, h1]
  have hp :
      100*81*(s+1)^2*(s+4)+64*(18*s^2+81) ≤ 64*s^4 ∧
      10*27*64*s^3+4096*(s^2+10) ≤ 10*(12*s+1)^3 ∧
      10*(12*s+11)^3+4096*(s^2+20) ≤ 10*27*64*(s+1)^3 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
    ring_nf
    omega
  change 81*(s+1)^2*(s+4) ≤ 64*t^2 ∧
    27*64*s^3 + 4096*(t+1) ≤ (12*s+1)^3 ∧
    (12*s+11)^3 + 4096*(t+2) ≤ 27*64*(s+1)^3
  rcases hp with ⟨hg, hl, hu⟩
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h3, hg]
  · linarith only [h1, hl]
  · linarith only [h1, hu]

/-- The middle five sixths of each slope cell are covered by the two diagonals. -/
theorem diagBand (s N : ℕ) (hs : 140 ≤ s)
    (hl : 2*81*(12*s+1)^4 ≤ 256*12^4*N)
    (hu : 256*12^4*N ≤ 2*81*(12*s+11)^4) : ∃ i j, a i+a j=N := by
  obtain ⟨x, hN, hN'⟩ := centered N
  let t := s^2/10
  obtain ⟨hg, h1, h2⟩ := parameters12 s hs
  change 27*64*s^3 + 4096*(t+1) ≤ (12*s+1)^3 at h1
  change (12*s+11)^3 + 4096*(t+2) ≤ 27*64*(s+1)^3 at h2
  have h3 : (12*s+1)^3 < 4096*(x+1) := by
    by_contra! he
    have hb := floor_model_up (d:=16) (p:=12*s+1) (x:=x+1) he
    omega
  have ht : t ≤ x := by omega
  have h4 : 27*s^3 ≤ 64*(x-t) := by omega
  have h5 : 64*(x+t+1) ≤ 27*(s+1)^3 := by
    by_contra! he
    have hs' : 2 ≤ x := by
      have h : 140^3 ≤ s^3 := Nat.pow_le_pow_left hs 3
      omega
    have hi := increment_lower (s:=1) (x:=x-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at hi
    have hb := floor_model_low (p:=12*s+11) (d:=16) (x:=x-1) (by decide)
      (show (12*s+11)^3 ≤ 16^3*(x-1) by omega)
    omega
  exact diagCover ht h4 h5 hg hN hN'

end Churchhouse


namespace Churchhouse.Tilt
open OMA.S_oeis_a129011

def pos (s v z : ℕ) : ℕ :=
  (27*(256*s+z)^3+(1024*v)^3-1)/(1024*v)^3

set_option maxRecDepth 8192 in
theorem slope (s v z : ℕ) (hv : 0 < v) (hm : 16384*v^3 ≤ 81*s^2) :
    27*(256*s+z)^3 ≤ (1024*v)^3*pos s v z ∧
    (1024*v)^3*pos s v z ≤ 27*(256*s+z+1)^3 := by
  obtain ⟨lo,hi⟩ := ceil_enclose (27*(256*s+z)^3) ((1024*v)^3) (by positivity)
  refine ⟨lo,hi.trans ?_⟩
  have h := Nat.mul_le_mul_left 65536 hm
  clear hm lo hi
  calc
    _ ≤ 27*(256*s+z)^3 + 65536*(81*s^2) := by
      rw [show (1024*v)^3=65536*(16384*v^3) by ring]
      exact Nat.add_le_add_left h _
    _ ≤ 27*(256*s+z+1)^3 := by
      rw [show 27*(256*s+z+1)^3 = 27*(256*s+z)^3+65536*(81*s^2)+
        (81*(512*s*z+z^2)+81*(256*s+z)+27) by ring]
      exact Nat.le_add_right _ _

theorem height (s v z : ℕ) (hv : 0 < v) (hm : 16384*v^3 ≤ 81*s^2) :
    81*(256*s+z)^4 < (1024*v)^4*(a (pos s v z)+1) ∧
    (1024*v)^4*a (pos s v z) ≤ 81*(256*s+z+1)^4 := by
  obtain ⟨lo,hi⟩ := slope s v z hv hm
  have p := floor_model_low (x:=pos s v z) (p:=3*(256*s+z)) (d:=1024*v)
    (by positivity) (by simpa [mul_pow] using lo)
  have q := floor_model_up (x:=pos s v z) (p:=3*(256*s+z+1)) (d:=1024*v)
    (by simpa [mul_pow] using hi)
  constructor
  · simpa [mul_pow] using p
  · simpa [mul_pow] using q

theorem order (s v z w : ℕ) (h : z≤w) : pos s v z ≤ pos s v w := by
  unfold pos
  gcongr

theorem down (s v z m t : ℕ) (hv : 0 < v) (hm : 16384*v^3 ≤ 81*s^2)
    (move : 16384*v^4*t ≤ 81*s^2*m) (hz : m ≤ z) :
    v*t ≤ pos s v z ∧ 27*s^3 ≤ 64*v^3*(pos s v z-v*t) := by
  have lo := (slope s v z hv hm).1
  have step := Nat.mul_le_mul_left (81*s^2) hz
  have big : 27*s^3+64*v^3*(v*t) ≤ 64*v^3*pos s v z := by
    ring_nf at move lo step ⊢
    omega
  have ok : v*t ≤ pos s v z := Nat.le_of_mul_le_mul_left
    (show 64*v^3*(v*t) ≤ 64*v^3*pos s v z by omega) (by positivity)
  exact ⟨ok,by rw [Nat.mul_sub_left_distrib];omega⟩

theorem up (s v z m t : ℕ) (hv : 0 < v) (hm : 16384*v^3 ≤ 81*s^2)
    (move : 16384*v^4*t ≤ 81*s^2*m) (hz : z+1+m ≤ 256) :
    64*v^3*(pos s v z+v*t) ≤ 27*(s+1)^3 := by
  have hi := (slope s v z hv hm).2
  have step : 27*(256*s+z+1+m)^3 ≤ 27*(256*(s+1))^3 := by
    gcongr;omega
  ring_nf at move hi step ⊢
  omega

theorem size (s k : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s) :
    128 ≤ s ∧ 64*k ≤ s ∧ 1024*k^4 ≤ s^2 ∧ 16384*k^3 ≤ 81*s^2 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hk
  ring_nf
  omega

theorem duration (s k : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s) :
    let t := 5*s/k
    let d := (s+1)/k+1
    256*(d+2) ≤ 55*t ∧ 16384*k^4*t ≤ 81*s^2*65 ∧
      16384*t ≤ 81*s^2*6 ∧ 1 ≤ k*t ∧ s+1 ≤ k*d := by
  let t := 5*s/k
  let d := (s+1)/k+1
  have sk := (size s k hk hs).2.1
  have p := Nat.mod_add_div (5*s) k
  have q := Nat.mod_lt (5*s) (show 0<k by omega)
  have r := Nat.mod_add_div (s+1) k
  have v := Nat.mod_lt (s+1) (show 0<k by omega)
  have h₁ : k*t ≤ 5*s ∧ 5*s < k*t+k := by unfold t;omega
  have h₂ : s+1 ≤ k*d ∧ k*d ≤ s+1+k := by unfold d;rw [mul_add,mul_one];omega
  change 256*(d+2) ≤ 55*t ∧ 16384*k^4*t ≤ 81*s^2*65 ∧
      16384*t ≤ 81*s^2*6 ∧ 1 ≤ k*t ∧ s+1 ≤ k*d
  refine ⟨?_,?_,?_,by omega,h₂.1⟩
  · apply Nat.le_of_mul_le_mul_left (c:=k) _ (by omega)
    ring_nf at h₁ h₂ ⊢
    omega
  · have hx := Nat.mul_le_mul_left (k^3) h₁.1
    have hy := Nat.mul_le_mul_right s hs
    ring_nf at hx hy ⊢
    omega
  · have vx := Nat.mul_le_mul_right t hk
    have vy := Nat.mul_le_mul_right s (size s k hk hs).1
    ring_nf at vx vy h₁ ⊢
    omega

theorem edge (s k z d : ℕ) (hk : 0 < k)
    (hx : 64*k^3*(z+1) ≤ 27*(s+1)^3) (hd : s+1 ≤ k*d) :
    64*(z+1) ≤ 27*d^3 := by
  apply Nat.le_of_mul_le_mul_left (c:=k^3) _ (by positivity)
  have d' := Nat.pow_le_pow_left hd 3
  ring_nf at hx d' ⊢
  omega

theorem wide (s k z : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s) :
    a (pos s k z) + (s+1) ≤ a (pos s k (z+4)) := by
  obtain ⟨h128,_,h4,h3⟩ := size s k hk hs
  have e := (height s k z (by omega) h3).2
  have f := (height s k (z+4) (by omega) h3).1
  have h5 := Nat.mul_le_mul_right s h4
  have h6 := Nat.mul_le_mul_right (s^2) h128
  by_contra! h
  have h7 := Nat.mul_le_mul_left ((1024*k)^4) h.le
  generalize a (pos s k z) = u at e h7
  generalize a (pos s k (z+4)) = v at f h7
  ring_nf at e f h4 h5 h6 h7
  omega

def band (k s c : ℕ) := 81*(1+k^4)*(12*s+c)^4
def scale (k : ℕ) := 256*12^4*k^4
def poly (k s u v : ℕ) := 12^4*81*((256*s+u)^4+k^4*(256*s+v)^4)

theorem lower_poly (s k : ℕ) (hk : 2 ≤ k) (hs : 128 ≤ s) :
    poly k s 187 8 ≤ 256^4*band k s 1 ∧
    poly k s 66 126 ≤ 256^4*band k s 6 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold poly band
  constructor <;> ring_nf <;> omega

theorem upper_poly (s k : ℕ) (hk : 2 ≤ k) (hs : 128 ≤ s) :
    256^4*(band k s 6+2*scale k) ≤ poly k s 190 130 ∧
    256^4*(band k s 11+2*scale k) ≤ poly k s 69 249 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold poly band scale
  constructor <;> ring_nf <;> omega

set_option maxRecDepth 8192 in
theorem limits (s k u v : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s) :
    let p := a (pos s k u)+a (pos s 1 v)
    256^4*scale k*p ≤ poly k s (u+1) (v+1) ∧
    poly k s u v ≤ 256^4*scale k*(p+2) := by
  obtain ⟨h128,_,_,h3⟩ := size s k hk hs
  have hm : 16384*1^3 ≤ 81*s^2 := by nlinarith only [h128]
  obtain ⟨lo,hi⟩ := height s k u (by omega) h3
  obtain ⟨lo',hi'⟩ := height s 1 v (by decide) hm
  dsimp only
  generalize a (pos s k u)=x at lo hi ⊢
  generalize a (pos s 1 v)=y at lo' hi' ⊢
  unfold scale poly
  constructor
  · have t := Nat.mul_le_mul_left (k^4) hi'
    have h := Nat.mul_le_mul_left (12^4) (Nat.add_le_add hi t)
    convert h using 1 <;> ring
  · have t := Nat.mul_le_mul_left (k^4) lo'.le
    have h := Nat.mul_le_mul_left (12^4) (Nat.add_le_add lo.le t)
    convert h using 1 <;> ring

theorem left_end (s k u v c N : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s)
    (cmp : poly k s (u+1) (v+1) ≤ 256^4*band k s c)
    (hn : band k s c ≤ scale k * N) : a (pos s k u)+a (pos s 1 v) ≤ N := by
  have e := ((limits s k u v hk hs).1.trans cmp).trans (Nat.mul_le_mul_left (256^4) hn)
  rw [← mul_assoc (256^4) (scale k) N] at e
  exact Nat.le_of_mul_le_mul_left e (by unfold scale;positivity)

theorem right_end (s k u v c N : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s)
    (cmp : 256^4*(band k s c+2*scale k) ≤ poly k s u v)
    (hn : scale k * N ≤ band k s c) : N ≤ a (pos s k u)+a (pos s 1 v) := by
  have e := cmp.trans (limits s k u v hk hs).2
  rw [mul_assoc (256^4) (scale k)] at e
  have f := Nat.le_of_mul_le_mul_left e (by positivity)
  rw [mul_add, mul_comm 2] at f
  apply Nat.le_of_mul_le_mul_left (c:=scale k) _ (by unfold scale;positivity)
  omega

theorem tilted (k s N : ℕ) (hk : 2 ≤ k) (hs : 16*k^3 ≤ s)
    (hl : band k s 1 ≤ scale k*N) (hu : scale k*N ≤ band k s 11) :
    ∃ i j, a i + a j = N := by
  let t := 5*s/k
  let d := (s+1)/k+1
  obtain ⟨h128,_,_,h3⟩ := size s k hk hs
  have hk' : 0 < k := by omega
  have hm : 16384*1^3 ≤ 81*s^2 := by nlinarith only [h128]
  obtain ⟨dt,mv,my,kt,hd⟩ := duration s k hk hs
  change 256*(d+2) ≤ 55*t at dt
  have m1 : 16384*1^4*t ≤ 81*s^2*6 := by simpa [t] using my
  have ex (z) (h : z+1+65 ≤ 256) : 64*(pos s k z+1) ≤ 27*d^3 := by
    apply edge s k _ d hk' _ hd
    exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left kt _))
      (up s k z 65 t hk' h3 mv h)
  have ey (z) (h : z+1+6 ≤ 256) : 64*pos s 1 z ≤ 27*(s+1)^3 := by
    have hh := up s 1 z 6 t (by decide) hm m1 h
    simp only [one_pow, mul_one, one_mul] at hh
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hh
  rcases le_total (scale k*N) (band k s 6) with hh | hh
  · have dd : 256*(d+2) ≤ t*((256*s+186)-(256*s+131)) := by
      rw [show (256*s+186)-(256*s+131)=55 by omega, mul_comm t]
      exact dt
    have down' := down s 1 7 6 t (by decide) hm m1 (by decide)
    exact box_forward (pos s k 186) (pos s k 190) (pos s 1 7) (pos s 1 130)
      k 1 t s d (256*s+186) (256*s+131) 256
      (order s k _ _ (by decide)) (order s 1 _ _ (by decide)) down'.1 (by decide) dd
      (slope s k 186 hk' h3).1
      (slope s 1 130 (by decide) hm).2
      (up s k 190 65 t hk' h3 mv (by decide)) down'.2
      (ex 190 (by decide)) (ey 130 (by decide)) (wide s k 186 hk hs)
      (left_end s k 186 7 1 N hk hs (lower_poly s k hk h128).1 hl)
      (right_end s k 190 130 6 N hk hs (upper_poly s k hk h128).1 hh)
  · have dd : 256*(d+2) ≤ t*((256*s+125)-(256*s+70)) := by
      rw [show (256*s+125)-(256*s+70)=55 by omega, mul_comm t]
      exact dt
    have down' := down s k 65 65 t hk' h3 mv (by decide)
    exact box_reverse (pos s k 65) (pos s k 69) (pos s 1 125) (pos s 1 249)
      k 1 t s d (256*s+125) (256*s+70) 256
      (order s k _ _ (by decide)) (order s 1 _ _ (by decide)) down'.1 (by decide) dd
      (slope s 1 125 (by decide) hm).1
      (slope s k 69 hk' h3).2
      (up s 1 249 6 t (by decide) hm m1 (by decide)) down'.2
      (ex 69 (by decide)) (ey 249 (by decide)) (wide s k 65 hk hs)
      (left_end s k 65 125 6 N hk hs (lower_poly s k hk h128).2 hh)
      (right_end s k 69 249 11 N hk hs (upper_poly s k hk h128).2 hu)
end Churchhouse.Tilt


namespace Churchhouse.Tilt

private theorem compare4 (a b u v x y : ℕ) (hy : 0 < y)
    (ht : u*y ≤ x*v) (h : a*x^4 ≤ b*y^4) : a*u^4 ≤ b*v^4 := by
  have h' : (a*u^4)*y^4 ≤ (b*v^4)*y^4 := calc
    _ = a*(u*y)^4 := by ring
    _ ≤ a*(x*v)^4 := Nat.mul_le_mul_left a (Nat.pow_le_pow_left ht 4)
    _ = (a*x^4)*v^4 := by ring
    _ ≤ (b*y^4)*v^4 := Nat.mul_le_mul_right _ h
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h' (by positivity)

/-- The ratio of two equally shifted endpoints is monotone on the interval. -/
theorem lerp4 (a b x y z r : ℕ) (hr : r ≤ z)
    (h₁ : a*x^4 ≤ b*y^4) (h₂ : a*(x+z)^4 ≤ b*(y+z)^4) :
    a*(x+r)^4 ≤ b*(y+r)^4 := by
  by_cases hxy : x ≤ y
  · by_cases hz : z = 0
    · simpa only [show r=0 by omega,Nat.add_zero] using h₁
    apply compare4 a b _ _ (x+z) (y+z) (by omega) _ h₂
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hxy
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hr
    nlinarith only [Nat.zero_le (u*v)]
  · by_cases hy : y=0
    · have hx : x ≠ 0 := by omega
      have ha : a = 0 := by simpa [hy,hx] using h₁
      simp [ha]
    apply compare4 a b _ _ x y (by omega) _ h₁
    nlinarith only [Nat.mul_le_mul_right r (show y ≤ x by omega)]

end Churchhouse.Tilt


namespace Churchhouse.Tilt

/-- Encodes num * (pos + 12*i)^4 / den at displacement i. -/
structure Endpoint where
  num : ℕ
  den : ℕ
  pos : ℕ

def value (a : Endpoint) (i : ℕ) := a.num*(a.pos+12*i)^4

def link (z : ℕ) (a b : Endpoint) : Bool :=
  value a 0 * b.den ≤ value b 0 * a.den &&
    (z == 0 || value a z * b.den ≤ value b z * a.den)

theorem link_sound {z i : ℕ} {a b : Endpoint} (hi : i ≤ z)
    (h : link z a b = true) : value a i * b.den ≤ value b i * a.den := by
  simp only [link,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h.2 with hz | hz
  · simpa only [show i=0 by omega] using h.1
  have e := lerp4 (a.num*b.den) (b.num*a.den) a.pos b.pos (12*z) (12*i) (by omega)
    (by simpa only [value,mul_zero,add_zero,mul_right_comm] using h.1)
    (by simpa only [value,mul_right_comm] using hz)
  simpa only [value,mul_right_comm] using e

theorem transfer {z i N : ℕ} {a b : Endpoint} (hi : i ≤ z)
    (h : link z a b = true) (hb : 0 < b.den)
    (hs : value b i ≤ b.den*N) : value a i ≤ a.den*N := by
  have e : value a i*b.den ≤ (a.den*N)*b.den := calc
    _ ≤ value b i*a.den := link_sound hi h
    _ ≤ (b.den*N)*a.den := Nat.mul_le_mul_right _ hs
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right e hb

theorem transferUp {z i N : ℕ} {a b : Endpoint} (hi : i ≤ z)
    (h : link z a b = true) (ha : 0 < a.den)
    (hs : a.den*N ≤ value a i) : b.den*N ≤ value b i := by
  have e : (b.den*N)*a.den ≤ value b i*a.den := calc
    _ = (a.den*N)*b.den := by ring
    _ ≤ value a i*b.den := Nat.mul_le_mul_right _ hs
    _ ≤ _ := link_sound hi h
  exact Nat.le_of_mul_le_mul_right e ha

def stage (m : ℕ) : Endpoint := ⟨81,256*12^4,12*m⟩

def boundary (special : List (ℕ × ℕ)) (p : ℕ × ℕ) (upper : Bool) : Endpoint :=
  let k := p.1
  let s := p.2
  if k = 0 then
    let interval := special.getD s (0,0)
    ⟨if upper then interval.2 else interval.1,1,1⟩
  else ⟨81*(1+k^4),256*12^4*k^4,12*s+(if upper then 11 else 1)⟩

def admissible (special : List (ℕ × ℕ)) (z : ℕ) (p : ℕ × ℕ) : Bool :=
  if p.1 = 0 then z == 0 && p.2 < special.length
  else decide ((if p.1 = 1 then 140 else 16*p.1^3) ≤ p.2)

theorem boundary_pos (special : List (ℕ × ℕ)) (p : ℕ × ℕ) (u : Bool) :
    0 < (boundary special p u).den := by
  simp only [boundary]
  split
  · exact Nat.zero_lt_one
  · have : 0 < p.1 := by omega
    change 0 < 256*12^4*p.1^4
    positivity

def chain (special : List (ℕ × ℕ)) (z : ℕ) (stop : Endpoint) :
    ℕ × ℕ → List (ℕ × ℕ) → Bool
  | p, [] => admissible special z p && link z stop (boundary special p true)
  | p, q::qs => admissible special z p &&
      link z (boundary special q false) (boundary special p true) && chain special z stop q qs

def check (m z : ℕ) (L special : List (ℕ × ℕ)) : Bool :=
  match L with
  | [] => false
  | p::ps => link z (boundary special p false) (stage m) && chain special z (stage (m+1)) p ps

theorem check_sound (P : ℕ → Prop) (special : List (ℕ × ℕ))
    (hspec : ∀ L U N, (L,U) ∈ special → L ≤ N → N ≤ U → P N)
    (bands : ∀ k s N, 0 < k → (if k=1 then 140 else 16*k^3) ≤ s →
      81*(1+k^4)*(12*s+1)^4 ≤ 256*12^4*k^4*N →
      256*12^4*k^4*N ≤ 81*(1+k^4)*(12*s+11)^4 → P N)
    (m z : ℕ) (L : List (ℕ × ℕ)) (h : check m z L special = true)
    (i N : ℕ) (hi : i ≤ z) (h₁ : 81*(m+i)^4 ≤ 256*N)
    (h₂ : 256*N ≤ 81*(m+i+1)^4) : P N := by
  have emit (p : ℕ × ℕ) (v : admissible special z p = true)
      (l : value (boundary special p false) i ≤ (boundary special p false).den*N)
      (u : (boundary special p true).den*N ≤ value (boundary special p true) i) : P N := by
    obtain ⟨k,s⟩ := p
    by_cases hk : k = 0
    · simp only [admissible,hk,if_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
      have hm : special.getD s (0,0) ∈ special := by
        rw [List.getD_eq_getElem _ _ v.2]
        exact List.getElem_mem _
      simp only [value,boundary,hk,if_true,show i=0 by omega,mul_zero,add_zero,
        Bool.false_eq_true,if_false,one_pow,mul_one,one_mul] at l u
      exact hspec _ _ N hm l u
    · simp only [admissible,hk,if_false,decide_eq_true_eq] at v
      simp only [value,boundary,hk,if_false,Bool.false_eq_true,if_true] at l u
      apply bands k (s+i) N (by omega) (by omega)
      · rwa [show 12*(s+i)+1 = 12*s+1+12*i by omega]
      · rwa [show 12*(s+i)+11 = 12*s+11+12*i by omega]
  have hl : value (stage m) i ≤ (stage m).den*N := by
    simp only [value,stage,←mul_add,mul_pow]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (12^4) h₁
  have hu : (stage (m+1)).den*N ≤ value (stage (m+1)) i := by
    simp only [value,stage,←mul_add,mul_pow,show m+1+i=m+i+1 by omega]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (12^4) h₂
  have walk (ps : List (ℕ × ℕ)) (p : ℕ × ℕ)
      (hw : chain special z (stage (m+1)) p ps = true)
      (hl' : value (boundary special p false) i ≤ (boundary special p false).den*N) : P N := by
    induction ps generalizing p with
    | nil =>
      simp only [chain,Bool.and_eq_true] at hw
      exact emit p hw.1 hl' (transferUp hi hw.2 (by simp [stage]) hu)
    | cons q qs ih =>
      simp only [chain,Bool.and_eq_true] at hw
      by_cases hupper : (boundary special p true).den*N ≤ value (boundary special p true) i
      · exact emit p hw.1.1 hl' hupper
      · exact ih q hw.2 (transfer hi hw.1.2 (boundary_pos _ _ _) (le_of_not_ge hupper))
  cases L with
  | nil => simp [check] at h
  | cons p ps =>
    simp only [check,Bool.and_eq_true] at h
    exact walk ps p h.2 (transfer hi h.1 (by simp [stage]) hl)

end Churchhouse.Tilt


namespace Churchhouse.Tilt

/-- A list of up to 16 band indices, stored least significant group first.
Each group occupies 26 bits. Its low five bits hold k, the rest hold s+1.
The zero group ends the list. -/
def decodePairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | j+1, x =>
    let g := x % 67108864
    if g = 0 then [] else (g%32,g/32-1) :: decodePairs j (x/67108864)

/-- The low 21 bits give the maximum stage displacement z. -/
def verifyBlocks (special : List (ℕ × ℕ)) (m q : ℕ) : List ℕ → Bool
  | [] => false
  | x::xs =>
    let z := x%2097152
    check m z (decodePairs 16 (x/2097152)) special &&
      (if xs.isEmpty then m+z+1 == q else verifyBlocks special (m+z+1) q xs)

/-- Adjacent fourth-power intervals meet at their common endpoint. -/
private theorem locate (m z N : ℕ) (hl : 81*m^4 ≤ 256*N) (hu : 256*N ≤ 81*(m+z+1)^4) :
    ∃ i ≤ z, 81*(m+i)^4 ≤ 256*N ∧ 256*N ≤ 81*(m+i+1)^4 := by
  induction z with
  | zero => exact ⟨0,le_rfl,hl,hu⟩
  | succ z ih =>
    by_cases h : 256*N ≤ 81*(m+z+1)^4
    · obtain ⟨i,hi,a,b⟩ := ih h
      exact ⟨i,by omega,a,b⟩
    · exact ⟨z+1,le_rfl,le_of_not_ge h,hu⟩

theorem range_solution (P : ℕ → Prop) (special : List (ℕ × ℕ))
    (hspec : ∀ L U N, (L,U) ∈ special → L ≤ N → N ≤ U → P N)
    (bands : ∀ k s N, 0 < k → (if k=1 then 140 else 16*k^3) ≤ s →
      81*(1+k^4)*(12*s+1)^4 ≤ 256*12^4*k^4*N →
      256*12^4*k^4*N ≤ 81*(1+k^4)*(12*s+11)^4 → P N)
    (m q : ℕ) (xs : List ℕ) (h : verifyBlocks special m q xs = true)
    (N : ℕ) (lo : 81*m^4 ≤ 256*N) (hi : 256*N ≤ 81*q^4) : P N := by
  induction xs generalizing m with
  | nil => simp [verifyBlocks] at h
  | cons x xs ih =>
    let z := x%2097152
    rw [verifyBlocks,Bool.and_eq_true] at h
    by_cases ht : 256*N ≤ 81*(m+z+1)^4
    · obtain ⟨i,hle,hl,hu⟩ := locate m z N lo ht
      exact check_sound P special hspec bands m z _ h.1 i N hle hl hu
    have hw := h.2
    split at hw
    · rw [beq_iff_eq] at hw
      change m+z+1 = q at hw
      rw [hw] at ht
      contradiction
    · exact ih (m+z+1) hw (le_of_not_ge ht)

end Churchhouse.Tilt


namespace Churchhouse.Tilt

private def tiling : List ℕ := [
  648659095108190209,
  44135237153403315207274496,
  234199339114465536799968628978886092259328,
  52304931826434084645634052,
  45948625900839657948577792,
  54118319920707742115823616,
  54420552037781283935354884,
  47762014639268801435140096,
  56233940114040542828953600,
  56536172249128483225075716,
  49575403377697944921702400,
  45036007281655808,
  49877635661545396477362176,
  50179867120952663802380291,
  3324546895934442770006016,
  765752674879537152,
  3468925927989730257901872576724992,
  51993255881899805358686211,
  788270685972594688,
  3570337919774048536513475606740992,
  62580800698542544595714048,
  937030209350139907,
  54713338142585317647974400,
  64394189436971690030530560,
  64696420896378944936214528,
  64998653094517280383959043,
  56526726885518060761907200,
  66509809634808088288559104,
  66812041846457222685523972,
  58340115623947204248469504,
  68625429828140889001689088,
  68927662057804421975244804,
  60153504362376347735031808,
  70741050021473689714819072,
  71043282269151621264965636,
  61966893100805491221594112,
  72856670214806490427949056,
  73158902480498820554686468,
  63780281839234634708156416,
  74972290408139291141079040,
  954903875138093059,
  65291439122760120833933312,
  5152999699296927754205480437678080,
  77087910610479291108950016,
  981925473372078082,
  66802597428884194797289472,
  4503328767284424127351522127249408,
  153122402230861824,
  67407060352202295782408192,
  67709291811609565389127683,
  10578102119866996371750912,
  1026961454877638656,
  81016919542241235174424576,
  1211749790109401092,
  70731605347054750548361216,
  83132539735574035887554560,
  83434772077827560015134724,
  72544994085483894034923520,
  85248159928906836600684544,
  85550392289174759304855556,
  74358382823913037521485824,
  87363780122239637313814528,
  87666012500521958594576387,
  75869540107438523647262720,
  89177168860668783553937408,
  89479400320076037654315008,
  89781632711869157884297219,
  77682928850371266761195520,
  91292789058505181006659584,
  91595021463809100185862148,
  79496317588800410247757824,
  93408409251837981719789568,
  93710641675156299475582980,
  81309706327229553734320128,
  95524029445170782432919552,
  95826261886503498765303812,
  83123095065658697220882432,
  238690798707671040,
  83425327741319310519304192,
  83727559200726582407725059,
  16320500042259665405345792,
  1265652236403343360,
  5720273433285155006090257073438720,
  85540947961673723964030978,
  1504483769646579712,
  86447641087613326833221632,
  101568658570265530501955584,
  101870890029672784199680000,
  1522498168357388291,
  88261029830546069947154432,
  103684278768101927552024576,
  103986511272485038936031236,
  90074418568975213433716736,
  105799898961434728265154560,
  106102131483832238225752068,
  91887807307404356920279040,
  107915519154767528978284544,
  108217751695179437515472900,
  93701196045833500406841344,
  110031139348100329691414528,
  110333371906526636805193732,
  95514584784262643893403648,
  112146759541433130404544512,
  112448992117873836094914563,
  97025742067788130019180544,
  113960148279862277449973760,
  114262379739269530745044992,
  1454803442500370435,
  98839130810720873133113344,
  116075768477698674097389568,
  116378001081160977686200324,
  6754676245681249780927575067983872,
  337769994402136064,
  100954752431976209690132480,
  101256983891383483994472451,
  22969592356384904419737600,
  1526861016267227136,
  6896653210848690923207089312497664,
  1797217749116649476,
  104279297026008303592800256,
  122422629057697076236779520,
  122724861715202575555362820,
  106092685764437447079362560,
  124538249251029876949909504,
  124840481926549774845083652,
  126351637984955424770621440,
  126653869444362677663039488,
  126956102137896974134804483,
  109417231786392076691701760,
  128467258182791821015384064,
  128769490889836916436369412,
  131801250473721141858926642,
  145392221121207253765980164,
  125435498905293117076799488,
  147205608395825781206417408,
  147507841332554453055700996,
  127248887643722260563361792,
  149321228589158576747970560,
  149623461543901652345421828,
  152957450785471808426475520,
  153259683758229277699473412,
  130573433661173290143580160,
  155073070978804609206714368,
  153552470507188793936707588,
  156886461600019872248496178,
  170175200738559131738177541,
  171988587724947282622152704,
  172290820949906330556039172,
  148405089513999874454978560,
  174104207918280077291290624,
  174406441161253529845760004,
  178042661569496967068778496,
  178344894830484812965347332,
  10182403475649706437071515850637312,
  12090217629295423145731311162884096,
  152031869202407053510836228,
  181971672726318602638065687,
  186797931411563707054948378,
  13083422011192303519593937328144389,
  29920916999252876596346880,
  168050136591524033613266944,
  168352368050931321205161987,
  30223148481178131989790720,
  2526660135154089984,
  11399348221439540140360681408954368,
  170165756811878462761467907,
  200398346616234435298721792,
  11500760273698483598600965541855232,
  201002810008208378613989380,
  172885837401728517792595968,
  205243492546854926491320320,
  205545726114087546577223684,
  207056883852617333027635251,
  220043391432670143861227524,
  221554546383190285453623296,
  221856780184610085556715524,
  190717493254555102238212096,
  223670166576523078377930752,
  223972400395957284846436356,
  228213083137547284353384448,
  228515316974995882081517573,
  230328703326376485506252800,
  230630937186343081371238404,
  232142094978916063417204787,
  244826371050022021428674564,
  246337525707808187241988096,
  246639759801961963057053700,
  211873695120329116502458368,
  248453145901140979293880320,
  248755380013309162346774532,
  253298293917068843368316928,
  253600528047251416875532293,
  255413914105898044521185280,
  255716148258598616165253124,
  257227306105214793806774323,
  269609350667373898996121604,
  271120505032426089030352896,
  271422739419313840557391876,
  233029896986103130766704640,
  273236125225758880209829888,
  273538359630661039847112708,
  278383504696590402383249408,
  18702283365310471766646264915034117,
  18823977624054639756639298325053440,
  236656678052611795797934084,
  282312517231513524196343825,
  284116461358714855750631457,
  251163788194372861061758980,
  36267779047424774841040896,
  252674945441728755029508096,
  252977176901136060002598915,
  36570010529350030234484736,
  3787668032227115008,
  17078423009593925162041115060207616,
  254790565662083201558904835,
  4463348762477068288,
  303468715476111961398181888,
  303770946935519208653455360,
  300436959459360116637171716,
  305584335669444762178420736,
  305886570403109685753282564,
  307397728357812254585913396,
  323415995774232344345444558,
  386591815500656058537345101,
  409249730160043461288394804,
  420120617123425106905792517,
  421934001078890708569423872,
  422236237334772304849141764,
  361780496824600766521016320,
  429197000738551407526805504,
  424351857546119504138862596,
  431010389472476965078302720,
  431312625764387359723356165,
  433126015448713163521916980,
  443694670907651555944562690,
  444601360214679409001496576,
  451269346759685266017878021,
  453082730422416891902427136,
  447019216952124182349479940,
  454896125240987007248760898,
  475145633102478756439654662,
  6953698685234446339,
  554623054541583625935126528,
  548266755632878891640553476,
  556436443275509169727209472,
  556738674734916407113285632,
  550382375844226090930274308,
  558552071080206815740297270,
  7228418265519751168,
  485393161916225430614966272,
  568818488207104182654599168,
  569120726286943629095206916,
  570631876941029726176149504,
  570934108400436963094560768,
  7264447063209803779,
  488717707938180058411171840,
  580926635887196331957026816,
  7286965063294910468,
  39107021059655520734709848127569920,
  39127303917175633309823264066895877,
  576374282659575558825836597,
  8935563985443356674,
  506549363791006643863420928,
  34014235332706803159623454989221888,
  8958081983848644612,
  602677864275545000656240899,
  682476414278656523428168414,
  60728704384147977270074692983587138,
  999810001738240825120260113,
  993151462912087261616013315,
  1006459079676594576175398912,
  994662620204619943634796548,
  1008272468410520119967481856,
  1008574699869927341312442368,
  996778240415967142924517380,
  1012513153521144257799258112,
  1010690334272398476458328119,
  1015214347153849301000519680,
  1015516590858684682297409540,
  1031553735189081873469931520,
  1017329979610624621845413892,
  1033367123923007417262014464,
  1033669367663871592824307717,
  1035482758640730491288813631,
  15727273820576285209,
  1218040005063126509735117566,
  1448935395339963845018910853,
  99730510987103924348308677826969862,
  103786359161104878995148918826729524,
  1584637320271126448555687937,
  106383775235211230484179515212824581,
  89648885861723461985105009111465984,
  23603788156137111556,
  89750297911555109071150284189728768,
  105145280626329091736552598870687749,
  106545400716094563280818508755107900,
  1610336439319562147141255504,
  114923937477977259067814255016283985,
  2898173022116394736491173176,
  4540205985809128429923083086,
  7272095036857537299426079673,
  16226023142723145784096806022,
  2857033500668370045580650129081683311,
  2642130914147354568978]

set_option maxRecDepth 8000 in
private theorem tiled : verifyBlocks Churchhouse.special 170 1400000 tiling = true := by
  decide +kernel

theorem finite_range (P : ℕ → Prop)
    (hspec : ∀ L U N, (L,U) ∈ Churchhouse.special → L ≤ N → N ≤ U → P N)
    (bands : ∀ k s N, 0 < k → (if k=1 then 140 else 16*k^3) ≤ s →
      81*(1+k^4)*(12*s+1)^4 ≤ 256*12^4*k^4*N →
      256*12^4*k^4*N ≤ 81*(1+k^4)*(12*s+11)^4 → P N)
    (N : ℕ) (lo : 2^28 < N) (hi : N < 2^80) : P N := by
  apply range_solution P Churchhouse.special hspec bands 170 1400000 tiling tiled N
  · norm_num at lo ⊢
    omega
  · norm_num at hi ⊢
    omega

end Churchhouse.Tilt

namespace Churchhouse.Tilt
open OMA.S_oeis_a129011

theorem bands (k s N : ℕ) (hk : 0 < k)
    (hs : (if k=1 then 140 else 16*k^3) ≤ s)
    (hl : 81*(1+k^4)*(12*s+1)^4 ≤ 256*12^4*k^4*N)
    (hu : 256*12^4*k^4*N ≤ 81*(1+k^4)*(12*s+11)^4) : ∃ i j, a i+a j=N := by
  by_cases h : k=1
  · subst k
    simp only [one_pow, mul_one, if_true] at hs hl hu
    exact diagBand s N hs hl hu
  · rw [if_neg h] at hs
    exact tilted k s N (by omega) hs hl hu

theorem middle (N : ℕ) (lo : 2^28 < N) (hi : N < 2^80) : ∃ i j, a i+a j=N :=
  finite_range (fun n => ∃ i j, a i+a j=n) special_covers bands N lo hi

end Churchhouse.Tilt

private theorem middle_checked : OMA.R_oeis_a129011_R1.H2 := by
  intro N m s lo hi _ _ _ _ _ _
  exact Churchhouse.segment_of_representation (Churchhouse.Tilt.middle N lo hi)

namespace Churchhouse.NewSmall
open OMA.S_oeis_a129011

private def value (i : ℕ) := Nat.nthRoot 3 (i^4)

/-- Encode possible second summands by offsets from b. -/
private def yBits (b j : ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => let v:=value (j+c)
           (if b≤v then 2^(v-b) else 0) ||| yBits b j c

private theorem y_sound {b j c z : ℕ} (h : (yBits b j c).testBit z=true) :
    ∃ y, a y = b+z := by
  induction c with
  | zero => simp [yBits] at h
  | succ c ih =>
    rw [yBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next bound =>
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        refine ⟨j+c,?_⟩
        rw [← Churchhouse.numeric_eq]
        change value (j+c) = b+z; omega
      next => simp at h
    · exact ih h

/-- Translate the second-summand mask by each allowed first summand. -/
private def xBits (ys : ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => (ys <<< value c) ||| xBits ys c

private theorem x_sound {b j c k z : ℕ} (h : (xBits (yBits b j c) k).testBit z=true) :
    ∃ x y, a x+a y=b+z := by
  induction k with
  | zero => simp [xBits] at h
  | succ k ih =>
    rw [xBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨y,hy⟩ := y_sound h.2
      refine ⟨k,y,?_⟩
      have v : value k = a k := Churchhouse.numeric_eq _
      omega
    · exact ih h

private def gridOK (L U b j c k : ℕ) : Bool :=
  decide (b ≤ L ∧ ((xBits (yBits b j c) k >>> (L-b)) % 2^(U-L+1)) = 2^(U-L+1)-1)

private theorem grid_sound {L U b j c k N : ℕ} (h : gridOK L U b j c k=true)
    (lo : L≤N) (hi : N≤U) : ∃ x y, a x+a y=N := by
  obtain ⟨le,e⟩ := of_decide_eq_true h
  have bit := congrArg (fun n : ℕ => n.testBit (N-L)) e
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at bit
  have lt : N-L < U-L+1 := by omega
  simp only [lt,decide_true,Bool.true_and] at bit
  obtain ⟨x,y,xy⟩ := x_sound bit
  exact ⟨x,y,by omega⟩

end Churchhouse.NewSmall

namespace Churchhouse
open OMA.S_oeis_a129011

private inductive SmallPiece where
  | box : ℕ → GapBox → SmallPiece
  | grid : ℕ → ℕ → ℕ → ℕ → ℕ → SmallPiece

private def verifySmall (L last : ℕ) : List SmallPiece → Bool
  | [] => decide (last<L)
  | .box U b :: xs => boxOK L U b && verifySmall (U+1) last xs
  | .grid U b j c k :: xs => NewSmall.gridOK L U b j c k && verifySmall (U+1) last xs

private theorem small_sound (xs : List SmallPiece) {L U N : ℕ}
    (h : verifySmall L U xs = true) (lo : L ≤ N) (hi : N ≤ U) : ∃ x y, a x+a y=N := by
  induction xs generalizing L with
  | nil => simp [verifySmall] at h; omega
  | cons z xs ih =>
    cases z with
    | box u b =>
      obtain ⟨piece,rest⟩ := (Bool.and_eq_true _ _).mp h
      by_cases hu : N ≤ u
      · exact boxOK_covers b piece lo hu
      · exact ih rest (by omega)
    | grid u b j c k =>
      obtain ⟨piece,rest⟩ := (Bool.and_eq_true _ _).mp h
      by_cases hu : N ≤ u
      · exact NewSmall.grid_sound piece lo hu
      · exact ih rest (by omega)

private def chunk00 : List SmallPiece := [
  .grid 108192 98832 5575 391 185,
  .box 112288 ⟨3439,3654,3852,51910,1,1,54,20,21,true,56281,51950,57392⟩,
  .box 116384 ⟨3668,3626,3825,56569,1,1,236,20,21,false,56569,59820,61472⟩,
  .grid 124576 115216 6254 377 179,
  .grid 132768 123408 6585 371 166,
  .box 137509 ⟨4085,4186,4405,65302,1,1,87,21,22,true,67463,65345,69338⟩,
  .box 142420 ⟨4341,4150,4378,70815,1,1,149,21,22,false,70815,71621,74073⟩,
  .grid 150612 141252 7287 359 193,
  .grid 158804 149444 7601 355 168,
  .box 164475 ⟨4687,4773,5024,78439,1,1,108,22,23,true,80363,78483,82796⟩,
  .box 170349 ⟨4968,4743,5004,84770,1,1,162,22,23,false,84770,85591,88475⟩,
  .grid 178541 169181 8342 344 187,
  .grid 186733 176534 8613 370 226,
  .box 193402 ⟨5218,5463,5746,90505,1,1,85,23,24,true,96215,90552,98215⟩,
  .box 200309 ⟨5519,5448,5741,97533,1,1,311,23,24,false,97533,102798,104928⟩,
  .box 203885 ⟨1127,9049,9178,11729,2,1,44,27,14,true,188568,11784,189791⟩,
  .grid 212077 202717 9554 329 193,
  .grid 220269 210070 9813 355 220,
  .box 228135 ⟨5924,6166,6486,107190,1,1,92,24,25,true,113068,107239,115322⟩,
  .box 236282 ⟨6252,6161,6492,115176,1,1,329,24,25,false,115176,121108,123326⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk00_ok : verifySmall 100001 236282 chunk00 = true := by
  decide +kernel

private def chunk01 : List SmallPiece := [
  .box 238391 ⟨6348,6396,6482,117540,1,1,241,24,25,false,117540,120859,123526⟩,
  .grid 246583 236384 10721 345 293,
  .grid 254775 244576 10998 343 262,
  .grid 262967 252768 11274 339 288,
  .box 267662 ⟨6642,7164,7347,124853,1,1,50,25,26,true,138105,124903,139391⟩,
  .box 277221 ⟨7047,6947,7320,135106,1,1,355,25,26,false,135106,142129,144255⟩,
  .box 282171 ⟨1451,11540,11705,16427,2,1,58,30,16,false,16427,265764,18200⟩,
  .grid 290363 281003 12205 304 192,
  .grid 298555 289195 12471 302 185,
  .box 309217 ⟨7523,7665,8068,147409,1,1,108,26,27,true,151130,147461,153975⟩,
  .box 320260 ⟨7963,7629,8047,159015,1,1,214,26,27,false,159015,161255,164737⟩,
  .box 325978 ⟨8076,7933,8148,162030,1,1,225,26,27,false,162030,163959,168076⟩,
  .grid 334170 324810 13606 293 187,
  .grid 342362 332163 13837 317 203,
  .box 348475 ⟨1659,13540,13732,19640,2,1,43,31,16,true,322720,19703,324086⟩,
  .box 360920 ⟨8420,8635,9087,171297,1,1,116,27,28,true,177154,171352,180333⟩,
  .box 373810 ⟨8894,8616,9084,184274,1,1,312,27,28,false,184274,189541,192942⟩,
  .box 377147 ⟨8955,9023,9144,185961,1,1,304,27,28,false,185961,191212,194425⟩,
  .grid 385339 375140 15159 308 269,
  .box 392220 ⟨1832,14786,14997,22417,2,1,52,32,17,true,362912,22482,364614⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk01_ok : verifySmall 236283 392220 chunk01 = true := by
  decide +kernel

private def chunk02 : List SmallPiece := [
  .box 395721 ⟨1790,15016,15124,21734,2,1,31,32,17,true,370459,21799,371478⟩,
  .grid 403913 393714 15718 304 220,
  .box 418338 ⟨9386,9666,10171,197989,1,1,118,28,29,true,205903,198046,209261⟩,
  .box 433278 ⟨9896,9665,10187,212462,1,1,391,28,29,false,212462,220832,223726⟩,
  .box 441015 ⟨1994,16148,16378,25098,2,1,49,33,17,true,408155,25165,409807⟩,
  .box 444952 ⟨1961,16394,16511,24546,2,1,32,33,17,true,416467,24613,417550⟩,
  .grid 453144 442945 17170 296 300,
  .box 461235 ⟨2085,16689,16927,26637,2,1,85,34,18,false,26637,434617,29570⟩,
  .box 477707 ⟨10423,10624,11182,227680,1,1,133,29,30,true,233553,227738,237458⟩,
  .box 494768 ⟨11039,10568,11146,245795,1,1,278,29,30,false,245795,248977,254082⟩,
  .box 499185 ⟨11109,11075,11225,247876,1,1,279,29,30,false,247876,251333,256210⟩,
  .box 501413 ⟨2166,17983,18048,28025,2,1,39,34,18,true,471140,28094,472502⟩,
  .grid 509605 498467 18760 314 334,
  .box 518705 ⟨2274,18227,18487,29904,2,1,91,35,18,false,29904,488828,33136⟩,
  .box 523336 ⟨2286,18480,18612,30114,2,1,85,35,18,false,30114,493239,33136⟩,
  .grid 531528 521329 19402 284 292,
  .box 550511 ⟨11606,11803,12424,262771,1,1,144,30,31,true,268735,262831,273114⟩,
  .box 570172 ⟨12267,11765,12409,282912,1,1,299,30,31,false,282912,287287,292143⟩,
  .box 580353 ⟨2474,19829,20111,33461,2,1,96,36,19,false,33461,546905,36966⟩,
  .box 585534 ⟨2512,20091,20235,34148,2,1,77,36,19,false,34148,551406,36966⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk02_ok : verifySmall 392221 585534 chunk02 = true := by
  decide +kernel

private def chunk03 : List SmallPiece := [
  .grid 593726 584366 21136 253 154,
  .grid 601918 591719 21335 275 259,
  .box 623415 ⟨12721,12977,13658,296958,1,1,152,31,32,true,304953,297021,309724⟩,
  .box 645679 ⟨13423,12959,13665,319007,1,1,390,31,32,false,319007,326698,331424⟩,
  .box 651444 ⟨2685,21783,21938,37319,2,1,102,37,19,false,37319,614134,41146⟩,
  .box 654352 ⟨2712,21924,22003,37820,2,1,88,37,19,false,37820,616561,41127⟩,
  .grid 662544 652345 22954 269 204,
  .grid 670736 658039 23105 333 439,
  .grid 678928 668729 23386 267 265,
  .box 703175 ⟨13987,14139,14886,337003,1,1,163,32,33,true,341895,337067,347159⟩,
  .box 715731 ⟨14233,14643,15027,344929,1,1,133,32,33,true,358240,344993,362584⟩,
  .box 728511 ⟨14650,14613,15004,358468,1,1,508,32,33,false,358468,370064,375136⟩,
  .box 735015 ⟨14904,14749,14949,366779,1,1,254,32,33,false,366779,368256,375136⟩,
  .grid 743207 733008 25052 261 261,
  .grid 751399 741200 25262 260 211,
  .box 764816 ⟨3010,24406,24753,43460,2,1,58,38,20,true,707939,43537,710182⟩,
  .box 771644 ⟨2966,24773,24950,42615,2,1,36,38,20,true,722168,42692,723567⟩,
  .box 799202 ⟨15334,15626,16447,380956,1,1,134,33,34,true,390659,381022,395131⟩,
  .box 827744 ⟨16219,15565,16416,410550,1,1,360,33,34,false,410550,417212,422744⟩,
  .grid 835936 825737 27393 253 248]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk03_ok : verifySmall 585535 835936 chunk03 = true := by
  decide +kernel

private def chunk04 : List SmallPiece := [
  .box 850863 ⟨3220,26457,26833,47549,2,1,45,39,20,true,788354,47628,790141⟩,
  .box 854661 ⟨3204,26840,26936,47235,2,1,37,39,20,true,803607,47313,805083⟩,
  .grid 862853 851715 28037 274 347,
  .box 893669 ⟨16765,16902,17796,429080,1,1,183,34,35,true,433762,429149,440034⟩,
  .box 909627 ⟨17043,17521,17980,438593,1,1,107,34,35,true,455071,438662,458779⟩,
  .box 925870 ⟨17608,17419,17887,458086,1,1,477,34,35,false,458086,467790,474705⟩,
  .box 942403 ⟨3455,28575,28981,52232,2,1,40,40,21,true,873605,52312,875235⟩,
  .box 944506 ⟨3439,28988,29040,51910,2,1,32,40,21,true,890481,51990,891791⟩,
  .grid 952698 942499 30249 246 227,
  .grid 960890 949752 30424 267 355,
  .box 978048 ⟨3652,29333,29750,56240,2,1,125,41,21,false,56240,921827,61430⟩,
  .box 995513 ⟨18185,18798,19289,478209,1,1,97,35,36,true,499823,478280,503263⟩,
  .box 1013290 ⟨18381,19096,19593,485094,1,1,90,35,36,true,510415,485164,513624⟩,
  .box 1031384 ⟨18975,19005,19512,506108,1,1,706,35,36,false,506108,525294,531369⟩,
  .box 1040592 ⟨19276,19211,19470,516840,1,1,405,35,36,false,516840,523787,531369⟩,
  .box 1042914 ⟨19378,19367,19432,520490,1,1,303,35,36,false,520490,522425,531369⟩,
  .grid 1051106 1040907 32589 239 290,
  .box 1069875 ⟨3960,31348,31794,62651,2,1,92,42,22,false,62651,1007226,66561⟩,
  .box 1079427 ⟨3925,31811,32038,61914,2,1,131,42,22,false,61914,1017546,67484⟩,
  .box 1084245 ⟨3960,32019,32134,62651,2,1,114,42,22,false,62651,1021613,67505⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk04_ok : verifySmall 835937 1084245 chunk04 = true := by
  decide +kernel

private def chunk05 : List SmallPiece := [
  .box 1122968 ⟨19889,20068,21129,538870,1,1,206,36,37,true,545346,538943,552822⟩,
  .box 1163074 ⟨21047,19971,21071,581104,1,1,288,36,37,false,581104,581988,591729⟩,
  .box 1183843 ⟨4212,33851,34332,68023,2,1,138,43,22,false,68023,1115832,74029⟩,
  .box 1194413 ⟨4285,34295,34540,69599,2,1,101,43,22,false,69599,1124855,74007⟩,
  .grid 1202605 1191467 36063 253 344,
  .grid 1210797 1200598 36271 230 255,
  .box 1254039 ⟨21587,21819,22971,601068,1,1,178,37,38,true,609696,601142,616336⟩,
  .box 1276432 ⟨22137,22427,23021,621573,1,1,1010,37,38,false,621573,654886,659669⟩,
  .box 1299225 ⟨4512,36298,36815,74558,2,1,144,44,23,false,74558,1224710,80969⟩,
  .box 1305025 ⟨4570,36785,36916,75839,2,1,115,44,23,false,75839,1229192,80969⟩,
  .box 1310851 ⟨9982,33736,33872,214927,3,2,96,86,29,false,214927,1095943,223234⟩,
  .grid 1319043 1308844 38696 226 293,
  .grid 1327235 1316097 38857 247 383,
  .grid 1335427 1324289 39038 246 354,
  .box 1359273 ⟨4608,37579,38113,76681,2,1,57,44,23,true,1258714,76769,1261259⟩,
  .box 1383545 ⟨23264,24074,24703,664119,1,1,114,38,39,true,695128,664196,699519⟩,
  .box 1408251 ⟨23725,24247,24886,681724,1,1,139,38,39,true,701796,681801,707165⟩,
  .box 1433398 ⟨24429,24185,24835,708829,1,1,594,38,39,false,708829,724579,731901⟩,
  .box 1439797 ⟨24666,24598,24764,718012,1,1,357,38,39,false,718012,721819,731901⟩,
  .grid 1447989 1437790 41522 221 239]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk05_ok : verifySmall 1084246 1447989 chunk05 = true := by
  decide +kernel

private def chunk06 : List SmallPiece := [
  .grid 1456181 1445982 41699 221 272,
  .box 1482184 ⟨4927,40095,40665,83839,2,1,60,45,23,true,1372315,83930,1375053⟩,
  .box 1495417 ⟨4886,40684,40973,82910,2,1,40,45,23,true,1399260,83001,1401093⟩,
  .box 1522120 ⟨25267,25587,26264,741433,1,1,241,39,40,true,753979,741511,763462⟩,
  .box 1549300 ⟨25388,26144,26829,746171,1,1,171,39,40,true,775943,746249,782716⟩,
  .box 1576966 ⟨26124,26098,26796,775151,1,1,874,39,40,false,775151,801851,809920⟩,
  .box 1591046 ⟨26497,26423,26778,789943,1,1,501,39,40,false,789943,801133,809920⟩,
  .box 1619457 ⟨5260,42852,43460,91478,2,1,63,46,24,true,1499552,91571,1502491⟩,
  .box 1633916 ⟨5303,43438,43747,92476,2,1,53,46,24,true,1526956,92569,1529440⟩,
  .grid 1642108 1630970 45639 234 323,
  .box 1645773 ⟨11848,40088,40169,270102,3,2,104,91,31,false,270102,1375693,279626⟩,
  .box 1675161 ⟨27254,27389,28117,820176,1,1,254,40,41,true,825598,820257,835821⟩,
  .box 1705074 ⟨27127,28242,28977,815084,1,1,99,40,41,true,860058,815165,864079⟩,
  .box 1735521 ⟨27896,28216,28964,846037,1,1,1178,40,41,false,846037,889498,894004⟩,
  .box 1766512 ⟨5585,45753,46402,99091,2,1,54,47,24,true,1636413,99185,1638988⟩,
  .box 1774398 ⟨5563,46412,46578,98571,2,1,43,47,24,true,1667915,98665,1669974⟩,
  .box 1778358 ⟨5697,46510,46594,101749,2,1,62,47,24,true,1672612,101844,1675585⟩,
  .grid 1786550 1775412 48638 229 336,
  .box 1794525 ⟨12645,42689,42861,294595,3,2,108,93,32,false,294595,1499972,304702⟩,
  .box 1826570 ⟨5855,46851,47517,105529,2,1,172,48,25,false,105529,1721071,113875⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk06_ok : verifySmall 1447990 1826570 chunk06 = true := by
  decide +kernel

private def chunk07 : List SmallPiece := [
  .box 1859187 ⟨29210,29874,30660,899585,1,1,133,41,42,true,926954,899667,932459⟩,
  .box 1892386 ⟨29612,30262,31058,916130,1,1,197,41,42,true,943041,916213,951234⟩,
  .box 1926178 ⟨30427,30248,31059,949903,1,1,826,41,42,false,949903,976301,984439⟩,
  .box 1934777 ⟨30702,30784,30991,961367,1,1,551,41,42,false,961367,973452,984439⟩,
  .box 1939095 ⟨30840,30852,30956,967133,1,1,413,41,42,false,967133,971986,984439⟩,
  .box 1941259 ⟨30978,30817,30870,972907,1,1,275,41,42,false,972907,968387,984439⟩,
  .box 1949925 ⟨13476,45420,45603,320687,3,2,103,95,32,false,320687,1629264,330528⟩,
  .box 1984745 ⟨6228,49864,50572,114586,2,1,179,49,25,false,114586,1870167,123451⟩,
  .box 2002465 ⟨6276,50547,50907,115765,2,1,155,49,25,false,115765,1886703,123451⟩,
  .box 2038223 ⟨31536,31767,32611,996343,1,1,280,42,43,true,1006086,996428,1017926⟩,
  .box 2074619 ⟨31677,32471,33324,1002287,1,1,218,42,43,true,1035924,1002372,1045206⟩,
  .box 2111665 ⟨32529,32478,33346,1038392,1,1,1011,42,43,false,1038392,1073310,1081643⟩,
  .box 2149373 ⟨6617,52932,53684,124227,2,1,187,50,26,false,124227,2025163,133675⟩,
  .box 2168563 ⟨6642,53671,54053,124853,2,1,174,50,26,false,124853,2043744,133650⟩,
  .box 2178244 ⟨6742,54002,54195,127366,2,1,124,50,26,false,127366,2050906,133650⟩,
  .box 2180675 ⟨6792,54169,54218,128627,2,1,99,50,26,false,128627,2052066,133650⟩,
  .grid 2188867 2177729 56690 217 314,
  .grid 2197059 2185921 56850 217 380,
  .box 2236292 ⟨33836,34027,34932,1094390,1,1,293,43,44,true,1102635,1094477,1115311⟩,
  .box 2276225 ⟨33983,34786,35700,1100734,1,1,237,43,44,true,1135550,1100821,1145876⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk07_ok : verifySmall 1826571 2276225 chunk07 = true := by
  decide +kernel

private def chunk08 : List SmallPiece := [
  .box 2316871 ⟨34876,34813,35744,1139469,1,1,1059,43,44,false,1139469,1177437,1185833⟩,
  .box 2358243 ⟨7177,56703,57510,138439,2,1,116,51,26,false,138439,2219855,144437⟩,
  .box 2360874 ⟨7204,57495,57547,139134,2,1,103,51,26,false,139134,2221759,144463⟩,
  .grid 2369066 2357928 60173 213 389,
  .box 2411370 ⟨7204,57705,58525,139134,2,1,104,51,26,true,2229896,139237,2235256⟩,
  .box 2454430 ⟨36245,36525,37495,1199493,1,1,308,44,45,true,1211864,1199581,1225507⟩,
  .box 2498259 ⟨36399,37341,38322,1206293,1,1,121,44,45,true,1248096,1206381,1253491⟩,
  .box 2542870 ⟨37491,37237,38235,1254786,1,1,950,44,45,false,1254786,1288096,1297357⟩,
  .box 2554222 ⟨37807,37919,38174,1268907,1,1,634,44,45,false,1268907,1285357,1297357⟩,
  .box 2559923 ⟨37965,38015,38143,1275982,1,1,476,44,45,false,1275982,1283965,1297357⟩,
  .box 2605635 ⟨7604,61173,62042,149529,2,1,94,52,27,true,2410348,149633,2415287⟩,
  .box 2628899 ⟨7523,62082,62523,147409,2,1,54,52,27,true,2458222,147513,2461072⟩,
  .box 2675843 ⟨38765,38875,39911,1311958,1,1,321,45,46,true,1316924,1312048,1331442⟩,
  .box 2723625 ⟨38765,39910,40955,1311958,1,1,108,45,46,true,1363879,1312048,1368801⟩,
  .box 2772261 ⟨39904,39825,40889,1363605,1,1,1157,45,46,false,1363605,1408669,1416574⟩,
  .box 2821765 ⟨7991,64981,65904,159761,2,1,70,53,27,true,2612454,159867,2616206⟩,
  .box 2846959 ⟨7963,65917,66385,159015,2,1,45,53,27,true,2662748,159121,2665171⟩,
  .box 2859668 ⟨17799,60637,60880,464723,3,2,74,104,35,true,2382230,464932,2389985⟩,
  .box 2862859 ⟨17863,60837,60898,466953,3,2,74,104,35,true,2392712,467162,2400476⟩,
  .grid 2871051 2859913 69545 203 376]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk08_ok : verifySmall 2276226 2871051 chunk08 = true := by
  decide +kernel

private def chunk09 : List SmallPiece := [
  .box 2922319 ⟨41400,41544,42650,1432190,1,1,336,46,47,true,1438836,1432282,1454372⟩,
  .box 2974503 ⟨41568,42483,43601,1439944,1,1,199,46,47,true,1482360,1440037,1491625⟩,
  .box 3027619 ⟨42761,42414,43553,1495308,1,1,1037,46,47,false,1495308,1532349,1543852⟩,
  .box 3054651 ⟨8420,69479,69972,171297,2,1,58,54,28,true,2856307,171406,2859485⟩,
  .box 3068287 ⟨8685,69840,70089,178523,2,1,100,54,28,true,2876111,178633,2881603⟩,
  .box 3081984 ⟨18842,64129,64386,501383,3,2,77,106,36,true,2566883,501596,2575104⟩,
  .box 3085423 ⟨18775,64430,64495,499007,3,2,53,106,36,true,2582959,499220,2588626⟩,
  .box 3112971 ⟨8804,70340,70841,181792,2,1,150,55,28,false,181792,2931206,190097⟩,
  .box 3168559 ⟨8834,70825,71831,182618,2,1,211,55,28,false,182618,2985951,194341⟩,
  .box 3225140 ⟨43976,45331,46517,1552224,1,1,139,47,48,true,1616319,1552318,1622930⟩,
  .box 3282731 ⟨45214,45290,46497,1610760,1,1,1440,47,48,false,1610760,1671989,1679520⟩,
  .box 3312041 ⟨45931,45782,46396,1644907,1,1,723,47,48,false,1644907,1667148,1679520⟩,
  .box 3319433 ⟨46112,46215,46370,1653555,1,1,542,47,48,false,1653555,1665903,1679520⟩,
  .box 3378708 ⟨9293,74308,75364,195378,2,1,220,56,29,false,195378,3183357,207808⟩,
  .box 3408875 ⟨9355,75332,75868,197118,2,1,203,56,29,false,197118,3211774,208605⟩,
  .box 3469747 ⟨46839,47504,48760,1688406,1,1,183,48,49,true,1720443,1688502,1729285⟩,
  .box 3531706 ⟨47574,48030,49304,1723824,1,1,329,48,49,true,1745890,1723921,1761853⟩,
  .box 3594772 ⟨48878,48003,49299,1787110,1,1,753,48,49,false,1787110,1807664,1823912⟩,
  .box 3658964 ⟨9863,78886,80007,211518,2,1,211,57,29,false,211518,3447498,223668⟩,
  .box 3675298 ⟨9993,79941,80226,215243,2,1,146,57,29,false,215243,3460086,223668⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk09_ok : verifySmall 2871052 3675298 chunk09 = true := by
  decide +kernel

private def chunk10 : List SmallPiece := [
  .box 3740928 ⟨10026,80208,81348,216191,2,1,129,57,29,true,3459051,216306,3466470⟩,
  .box 3807730 ⟨50014,51140,52484,1842704,1,1,250,49,50,true,1898225,1842802,1910607⟩,
  .box 3875725 ⟨51363,51144,52513,1909270,1,1,1369,49,50,false,1909270,1966479,1977420⟩,
  .box 3910329 ⟨52144,51733,52429,1948076,1,1,588,49,50,false,1948076,1962286,1977420⟩,
  .box 3927785 ⟨10457,84049,84348,228671,2,1,184,58,30,false,228671,3699132,239462⟩,
  .box 3936552 ⟨10490,84331,84482,229633,2,1,168,58,30,false,229633,3706969,239491⟩,
  .box 3938748 ⟨10524,84464,84502,230626,2,1,151,58,30,false,230626,3708139,239491⟩,
  .box 4009082 ⟨10524,84501,85701,230626,2,1,117,58,30,true,3708081,230743,3714927⟩,
  .box 4080672 ⟨52933,53613,55031,1987477,1,1,198,50,51,true,2021592,1987577,2031552⟩,
  .box 4153541 ⟨53730,54240,55678,2027477,1,1,284,50,51,true,2053177,2027577,2067522⟩,
  .box 4227711 ⟨55144,54268,55732,2098929,1,1,816,50,51,false,2098929,2128823,2140442⟩,
  .box 4303205 ⟨11004,89156,90422,244757,2,1,86,59,30,true,3982913,244876,3988035⟩,
  .box 4341626 ⟨11004,90421,91063,244757,2,1,62,59,30,true,4058440,244876,4062150⟩,
  .box 4419155 ⟨56169,56939,58444,2151109,1,1,206,51,52,true,2190517,2151211,2201089⟩,
  .box 4498068 ⟨57206,57414,58942,2204223,1,1,377,51,52,true,2214916,2204326,2234328⟩,
  .box 4578390 ⟨58680,57469,59025,2280273,1,1,637,51,52,false,2280273,2298166,2313337⟩,
  .box 4619268 ⟨11498,94738,95411,259516,2,1,53,60,31,true,4318826,259636,4322046⟩,
  .box 4639889 ⟨11606,95357,95696,262771,2,1,61,60,31,true,4356491,262892,4360206⟩,
  .box 4650245 ⟨25795,87384,87560,762163,3,2,176,118,40,false,762163,3888133,783033⟩,
  .box 4655435 ⟨25877,87504,87593,765395,3,2,149,118,40,false,765395,3890086,783073⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk10_ok : verifySmall 3675299 4655435 chunk10 = true := by
  decide +kernel

private def chunk11 : List SmallPiece := [
  .grid 4663627 4650930 100151 205 430,
  .grid 4671819 4659122 100284 205 438,
  .box 4755244 ⟨12007,96019,97383,274946,2,1,261,61,31,false,274946,4480339,290997⟩,
  .box 4840159 ⟨60179,60918,62530,2358269,1,1,277,52,53,true,2396961,2358374,2411503⟩,
  .box 4926590 ⟨61923,60791,62433,2449831,1,1,882,52,53,false,2449831,2476770,2496465⟩,
  .box 4948583 ⟨12081,100125,100481,277207,2,1,55,61,31,true,4649327,277330,4652731⟩,
  .box 4970674 ⟨27085,91700,92068,813402,3,2,196,120,41,false,813402,4157303,837031⟩,
  .box 4976221 ⟨27170,92010,92104,816808,3,2,168,120,41,false,816808,4159470,837071⟩,
  .box 4978997 ⟨27254,92047,92094,820176,3,2,140,120,41,false,820176,4158868,837071⟩,
  .box 5001224 ⟨12607,100710,101069,293416,2,1,165,62,32,false,293416,4707865,303699⟩,
  .box 5090531 ⟨12607,101068,102503,293416,2,1,287,62,32,false,293416,4797137,311361⟩,
  .box 5181433 ⟨63030,64414,66108,2508398,1,1,222,53,54,true,2582104,2508504,2593976⟩,
  .box 5273958 ⟨64829,64320,66046,2604309,1,1,1512,53,54,false,2604309,2669698,2685608⟩,
  .box 5321046 ⟨65741,65134,66011,2653272,1,1,687,53,54,false,2653272,2667812,2690305⟩,
  .box 5416064 ⟨13226,105868,107372,312780,2,1,297,63,32,false,312780,5103343,331648⟩,
  .box 5464421 ⟨13384,107292,108055,317772,2,1,218,63,32,false,317772,5146672,331648⟩,
  .box 5561999 ⟨66662,67741,69530,2702949,1,1,231,54,55,true,2761440,2703057,2774001⟩,
  .box 5661320 ⟨68528,67672,69493,2804298,1,1,1241,54,55,false,2804298,2857074,2872213⟩,
  .box 5762415 ⟨13865,110901,112476,333089,2,1,306,64,33,false,333089,5429334,352834⟩,
  .box 5813865 ⟨14028,112394,113194,338321,2,1,225,64,33,false,338321,5475594,352867⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk11_ok : verifySmall 4655436 5813865 chunk11 = true := by
  decide +kernel

private def chunk12 : List SmallPiece := [
  .box 5917684 ⟨14069,113172,114779,339640,2,1,122,64,33,true,5474175,339768,5482044⟩,
  .box 6023356 ⟨70670,72010,73908,2921776,1,1,180,55,56,true,2995876,2921886,3005864⟩,
  .box 6130915 ⟨72610,71978,73910,3029205,1,1,1476,55,56,false,3029205,3101732,3111584⟩,
  .box 6185655 ⟨14693,117744,118582,359872,2,1,231,65,33,false,359872,5825838,375037⟩,
  .box 6296113 ⟨14693,118581,120264,359872,2,1,105,65,33,true,5825772,360003,5832651⟩,
  .box 6408543 ⟨74337,75135,77125,3125648,1,1,249,56,57,true,3170466,3125760,3184482⟩,
  .box 6522981 ⟨76597,74869,76898,3252988,1,1,781,56,57,false,3252988,3270043,3297286⟩,
  .box 6581221 ⟨76597,76897,77923,3252988,1,1,1529,56,57,false,3252988,3328288,3339853⟩,
  .box 6698742 ⟨15378,124231,125994,382414,2,1,108,66,34,true,6198786,382547,6205972⟩,
  .box 6758552 ⟨15640,125863,126758,391126,2,1,126,66,34,true,6307600,391259,6316020⟩,
  .box 6879240 ⟨78386,79246,81345,3354682,1,1,257,57,58,true,3403846,3354796,3418571⟩,
  .box 7002083 ⟨80727,79009,81148,3488926,1,1,880,57,58,false,3488926,3513208,3539727⟩,
  .box 7127120 ⟨16039,130178,132025,404486,2,1,89,67,34,true,6597562,404621,6603576⟩,
  .box 7158937 ⟨15995,132046,132515,403007,2,1,67,67,34,true,6724093,403142,6728641⟩,
  .box 7174916 ⟨16491,132268,132504,419756,2,1,147,67,34,true,6739170,419891,6749157⟩,
  .box 7182923 ⟨47574,112813,112939,1723824,4,3,136,193,49,false,1723824,5459153,1750155⟩,
  .grid 7191115 7176110 138650 217 571,
  .grid 7199307 7184302 138768 218 590,
  .grid 7207499 7194802 138920 184 477,
  .box 7271851 ⟨16628,132913,133859,424412,2,1,262,68,35,false,424412,6847470,442336⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk12_ok : verifySmall 5813866 7271851 chunk12 = true := by
  decide +kernel

private def chunk13 : List SmallPiece := [
  .box 7401705 ⟨82580,83947,86163,3596112,1,1,267,58,59,true,3675702,3596228,3691297⟩,
  .box 7533878 ⟨84732,84022,86276,3721603,1,1,1709,58,59,false,3721603,3812297,3822020⟩,
  .box 7601144 ⟨86095,84913,86059,3801637,1,1,547,58,59,false,3801637,3799518,3833875⟩,
  .box 7605385 ⟨86095,86058,86131,3801637,1,1,547,58,59,false,3801637,3803757,3833875⟩,
  .box 7609629 ⟨37438,126541,126605,1252421,3,2,139,133,45,true,6352944,1252689,6371559⟩,
  .grid 7617821 7602816 144788 214 596,
  .grid 7626013 7613316 144938 181 473,
  .box 7634524 ⟨49729,118146,118277,1828717,4,3,164,196,50,false,1828717,5805867,1860951⟩,
  .box 7651565 ⟨17371,138772,139020,449884,2,1,182,69,35,false,449884,7201723,462496⟩,
  .box 7788200 ⟨17371,139019,140993,449884,2,1,356,69,35,false,449884,7338322,474635⟩,
  .box 7927275 ⟨86920,88399,90731,3850286,1,1,275,59,60,true,3937886,3850404,3954228⟩,
  .box 8068833 ⟨89428,88235,90610,3999123,1,1,1590,59,60,false,3999123,4069755,4094206⟩,
  .box 8104854 ⟨89991,90047,90650,4032727,1,1,1132,59,60,false,4032727,4072150,4100505⟩,
  .box 8249583 ⟨18137,145151,147213,476527,2,1,366,70,36,false,476527,7773112,502340⟩,
  .box 8323240 ⟨18430,147066,148112,486819,2,1,220,70,36,false,486819,7836468,502376⟩,
  .box 8471869 ⟨91411,92866,95318,4117794,1,1,286,60,61,true,4205417,4117915,4222693⟩,
  .box 8623152 ⟨94003,92737,95234,4274208,1,1,1612,60,61,false,4274208,4349000,4372213⟩,
  .box 8777136 ⟨19025,152046,154206,507886,2,1,327,71,36,false,507886,8269293,531297⟩,
  .box 8933870 ⟨19125,154155,156343,511449,2,1,125,71,36,true,8265647,511592,8274584⟩,
  .box 9093403 ⟨96644,97683,100271,4435064,1,1,273,61,62,true,4498752,4435187,4515522⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk13_ok : verifySmall 7271852 9093403 chunk13 = true := by
  decide +kernel

private def chunk14 : List SmallPiece := [
  .box 9255785 ⟨99334,97589,100223,4600418,1,1,1208,61,62,false,4600418,4655395,4675162⟩,
  .box 9421066 ⟨19993,160373,162650,542631,2,1,155,72,37,true,8713147,542775,8724376⟩,
  .box 9505182 ⟨19838,162726,163881,537029,2,1,77,72,37,true,8884015,537173,8889620⟩,
  .box 9674917 ⟨101154,102421,105131,4713145,1,1,357,62,63,true,4792021,4713269,4814304⟩,
  .box 9847683 ⟨103927,102368,105126,4886200,1,1,1559,62,63,false,4886200,4961506,4984172⟩,
  .box 10023534 ⟨20727,168113,170498,569354,2,1,106,73,37,true,9278300,569500,9286100⟩,
  .box 10045907 ⟨20621,170549,170853,565475,2,1,53,73,37,true,9457992,565621,9461910⟩,
  .box 10225298 ⟨106118,106083,108914,5024029,1,1,629,63,64,true,5021820,5024155,5061559⟩,
  .box 10316595 ⟨106118,108913,110345,5024029,1,1,247,63,64,true,5201233,5024155,5216966⟩,
  .box 10500819 ⟨109302,107170,110067,5226017,1,1,1288,63,64,false,5226017,5274843,5308288⟩,
  .box 10594576 ⟨21533,176516,177769,599064,2,1,81,74,38,true,9901754,599212,9907812⟩,
  .box 10641873 ⟨6792,184006,184631,128627,3,1,66,75,26,true,10465886,128778,10470891⟩,
  .box 10689381 ⟨47944,162947,163600,1741723,3,2,103,145,49,true,8900106,1742014,8915110⟩,
  .box 10880262 ⟨22303,178648,181185,627795,2,1,421,75,38,false,627795,10252498,659593⟩,
  .box 11074552 ⟨22639,181017,183587,640437,2,1,195,75,38,true,10239824,640588,10254534⟩,
  .box 11173431 ⟨114195,114103,115629,5540252,1,1,1660,64,65,false,5540252,5633207,5647891⟩,
  .box 11223312 ⟨7030,191509,192159,134671,3,1,57,76,26,true,11038726,134825,11043106⟩,
  .box 11273416 ⟨50078,169458,170138,1845849,3,2,148,147,50,true,9377408,1846144,9399253⟩,
  .box 11474727 ⟨23207,185922,188562,661951,2,1,431,76,39,false,661951,10812819,694934⟩,
  .box 11679632 ⟨116528,117928,121049,5691679,1,1,238,65,66,true,5783037,5691810,5798603⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk14_ok : verifySmall 9093404 11679632 chunk14 = true := by
  decide +kernel

private def chunk15 : List SmallPiece := [
  .box 11888196 ⟨119915,117672,120851,5913320,1,1,1370,65,66,false,5913320,5974942,6003568⟩,
  .box 12100485 ⟨24193,193454,196201,699713,2,1,414,77,39,false,699713,11400791,731823⟩,
  .box 12316565 ⟨121978,122005,125259,6049350,1,1,690,66,67,true,6051135,6049482,6096807⟩,
  .box 12536503 ⟨125118,122119,125430,6257868,1,1,831,66,67,false,6257868,6278684,6313346⟩,
  .box 12760369 ⟨25267,201268,204127,741433,2,1,364,78,40,false,741433,12018971,770051⟩,
  .box 12988232 ⟨25267,204126,207023,741433,2,1,120,78,40,true,12018893,741589,12028313⟩,
  .box 13104198 ⟨127240,130043,131757,6399778,1,1,355,67,68,true,6588441,6399912,6612432⟩,
  .box 13338201 ⟨130831,128173,131640,6641725,1,1,1288,67,68,false,6641725,6696541,6729049⟩,
  .box 13457292 ⟨26373,210894,212394,785018,2,1,311,79,40,false,785018,12672326,809800⟩,
  .box 13697600 ⟨26248,212455,215470,780061,2,1,123,79,40,true,12677179,780220,12686965⟩,
  .box 13942200 ⟨133018,134737,138300,6790169,1,1,289,68,69,true,6907420,6790305,6927181⟩,
  .box 14191167 ⟨136716,134616,138244,7043024,1,1,1871,68,69,false,7043024,7148174,7171830⟩,
  .box 14317873 ⟨27191,221148,222719,817649,2,1,95,80,41,true,13373468,817810,13381127⟩,
  .box 14381792 ⟨27127,222749,223541,815084,2,1,63,80,41,true,13502713,815245,13507804⟩,
  .box 14445996 ⟨27638,223286,224080,835620,2,1,121,80,41,true,13546133,835782,13555921⟩,
  .box 14703960 ⟨139345,139310,143027,7224180,1,1,755,69,70,true,7221761,7224318,7273992⟩,
  .box 14966530 ⟨143159,139211,142994,7489019,1,1,621,69,70,false,7489019,7477512,7532364⟩,
  .box 15100159 ⟨28221,230188,231822,859205,2,1,97,81,41,true,14107290,859367,14115216⟩,
  .box 15167570 ⟨28482,231692,232515,869816,2,1,93,81,41,true,14230322,869979,14237938⟩,
  .box 15184498 ⟨8754,240873,241078,180417,3,1,46,82,28,true,14987097,180582,14990912⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk15_ok : verifySmall 11679633 15184498 chunk15 = true := by
  decide +kernel

private def chunk16 : List SmallPiece := [
  .box 15218391 ⟨62882,212540,212966,2500548,3,2,282,159,54,false,2500548,12717851,2545503⟩,
  .box 15354269 ⟨8955,241419,243055,185961,3,1,100,83,28,false,185961,15168388,194313⟩,
  .box 15628452 ⟨145092,146601,150485,7624148,1,1,388,70,71,true,7730055,7624288,7757345⟩,
  .box 15907531 ⟨149009,146580,150533,7899811,1,1,1876,70,71,false,7899811,8007722,8032697⟩,
  .box 15978546 ⟨150198,149344,150348,7983970,1,1,793,70,71,false,7983970,7994603,8040222⟩,
  .box 16121211 ⟨9324,250396,252092,196247,3,1,88,84,29,false,196247,15924975,203690⟩,
  .box 16409089 ⟨30702,242952,246405,961367,2,1,274,83,42,false,961367,15447779,984313⟩,
  .box 16555598 ⟨151393,155198,157239,8068778,1,1,225,71,72,true,8340297,8068920,8356422⟩,
  .box 16851233 ⟨155830,152815,156944,8385612,1,1,1632,71,72,false,8385612,8465637,8502912⟩,
  .box 17152147 ⟨31536,251259,254828,996343,2,1,422,84,43,false,996343,16155840,1032054⟩,
  .box 17458435 ⟨157875,159078,163300,8532661,1,1,411,72,73,true,8619463,8532805,8649167⟩,
  .box 17770192 ⟨162437,158745,163045,8862984,1,1,1281,72,73,false,8862984,8907244,8956298⟩,
  .box 17928854 ⟨32529,261611,263470,1038392,2,1,504,85,43,false,1038392,16890464,1081514⟩,
  .box 18249012 ⟨32673,263398,267136,1044525,2,1,143,85,43,true,16884310,1044696,16896532⟩,
  .box 18411949 ⟨164539,167494,169707,9016234,1,1,422,73,74,true,9232777,9016380,9263805⟩,
  .box 18740733 ⟨169228,165021,169498,9360441,1,1,904,73,74,false,9360441,9380359,9427170⟩,
  .box 19075388 ⟨33909,272228,276092,1097540,2,1,183,86,44,true,17643188,1097712,17659003⟩,
  .box 19160545 ⟨33689,276200,277182,1088055,2,1,73,86,44,true,17987256,1088228,17993594⟩,
  .box 19502697 ⟨171388,173010,177597,9520079,1,1,381,74,75,true,9640398,9520228,9668714⟩,
  .box 19850959 ⟨176205,172791,177461,9878500,1,1,1771,74,75,false,9878500,9972497,10011102⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk16_ok : verifySmall 15184499 19850959 chunk16 = true := by
  decide +kernel

private def chunk17 : List SmallPiece := [
  .box 20028199 ⟨34951,284462,286481,1142737,2,1,112,87,44,true,18708215,1142911,18718036⟩,
  .box 20117610 ⟨35177,286368,287386,1152600,2,1,110,87,44,true,18875537,1152775,18885204⟩,
  .box 20297231 ⟨11039,297631,299647,245795,3,1,115,89,30,false,245795,20051487,256090⟩,
  .box 20659681 ⟨36322,288854,292957,1202892,2,1,425,88,45,false,1202892,19456820,1240569⟩,
  .box 21028603 ⟨36168,293033,297190,1196096,2,1,115,88,45,true,19463550,1196273,19473734⟩,
  .box 21216358 ⟨11415,307682,309766,257021,3,1,117,90,31,false,257021,20959376,267611⟩,
  .box 21595221 ⟨37491,298638,302880,1254786,2,1,474,89,45,false,1254786,20340462,1297267⟩,
  .box 21980849 ⟨37412,302919,307216,1251261,2,1,117,89,45,true,20343954,1251440,20354431⟩,
  .box 22177106 ⟨11799,318074,320229,268613,3,1,120,91,31,false,268613,21908580,279595⟩,
  .box 22573125 ⟨38765,308720,313106,1311958,2,1,485,90,46,false,1311958,21261237,1355910⟩,
  .box 22976216 ⟨38685,313145,317587,1308349,2,1,120,90,46,true,21264768,1308529,21275633⟩,
  .box 23181360 ⟨197328,197325,199963,11488191,1,1,2871,77,78,false,11488191,11693187,11711590⟩,
  .box 23595312 ⟨40150,319109,323643,1374825,2,1,454,91,46,false,1374825,22220558,1416436⟩,
  .box 24016656 ⟨200684,201918,207282,11749436,1,1,482,78,79,true,11845864,11749592,11883581⟩,
  .box 24445524 ⟨206524,201448,206911,12207518,1,1,1246,78,79,false,12207518,12238028,12305817⟩,
  .box 24663787 ⟨41484,332223,334584,1436066,2,1,464,92,47,false,1436066,23227737,1479057⟩,
  .box 24883999 ⟨41316,334667,337044,1428317,2,1,126,92,47,true,23235420,1428501,23247084⟩,
  .box 25328356 ⟨209486,209498,215085,12441518,1,1,915,79,80,true,12442468,12441676,12514978⟩,
  .box 25780648 ⟨214990,209581,215267,12879264,1,1,1008,79,80,false,12879264,12901394,12959840⟩,
  .box 26010832 ⟨42675,345988,348445,1491299,2,1,128,93,47,true,24289285,1491486,24301266⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk17_ok : verifySmall 19850960 26010832 chunk17 = true := by
  decide +kernel

private def chunk18 : List SmallPiece := [
  .box 26126951 ⟨42589,348487,349725,1487294,2,1,85,93,47,true,24523481,1487480,24531456⟩,
  .box 26593503 ⟨217015,217569,223362,13041264,1,1,839,80,81,true,13085672,13041424,13152997⟩,
  .box 27068387 ⟨222649,217733,223628,13494631,1,1,1550,80,81,false,13494631,13573804,13620035⟩,
  .box 27310069 ⟨43976,359014,361562,1552224,2,1,87,94,48,true,25516152,1552412,25524396⟩,
  .box 27431988 ⟨13852,374326,375595,332673,3,1,134,96,33,false,332673,27099404,345606⟩,
  .box 27921844 ⟨224722,226042,232048,13662415,1,1,520,81,82,true,13769522,13662577,13811772⟩,
  .box 28420448 ⟨231017,225761,231876,14175072,1,1,1559,81,82,false,14175072,14245392,14302760⟩,
  .box 28674202 ⟨14316,385668,388281,347613,3,1,128,97,33,false,347613,28326627,360099⟩,
  .box 29186241 ⟨47022,374321,379638,1697207,2,1,551,96,49,false,1697207,27489040,1750446⟩,
  .box 29446832 ⟨234743,237470,240620,14480722,1,1,602,82,83,true,14705451,14480886,14755177⟩,
  .box 29709750 ⟨237968,237406,240585,14746584,1,1,3252,82,83,false,14746584,14963209,15015890⟩,
  .box 29842382 ⟨239592,238962,240564,14880919,1,1,1628,82,83,false,14880919,14961468,15015890⟩,
  .box 30375281 ⟨48409,385723,391201,1764283,2,1,610,97,49,false,1764283,28611016,1823814⟩,
  .box 30917696 ⟨48409,391200,396751,1764283,2,1,139,97,49,true,28610919,1764477,28624473⟩,
  .box 31193746 ⟨246714,246360,249657,15473613,1,1,3331,83,84,false,15473613,15720210,15752793⟩,
  .box 31750777 ⟨50301,398621,404285,1856816,2,1,431,98,50,false,1856816,29893964,1899363⟩,
  .box 32034266 ⟨250606,252399,255756,15799935,1,1,559,84,85,true,15950839,15800103,15997958⟩,
  .box 32320286 ⟨251165,255200,258575,15846943,1,1,508,84,85,true,16187293,15847112,16230270⟩,
  .box 32608859 ⟨254539,255218,258624,16131415,1,1,4542,84,85,false,16131415,16477517,16516350⟩,
  .box 32900009 ⟨51266,412477,415408,1904464,2,1,732,99,50,false,1904464,30995583,1977320⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk18_ok : verifySmall 26010833 32900009 chunk18 = true := by
  decide +kernel

private def chunk19 : List SmallPiece := [
  .box 33487509 ⟨51460,415310,421203,1914079,2,1,145,99,50,true,30985834,1914277,31000258⟩,
  .box 33786504 ⟨259656,263841,267331,16565244,1,1,572,85,86,true,16922183,16565414,16971116⟩,
  .box 34389834 ⟨53330,423259,429272,2007377,2,1,499,100,51,false,2007377,32382479,2057618⟩,
  .box 34696886 ⟨53032,429420,432470,1992435,2,1,148,100,51,true,32397366,1992635,32412253⟩,
  .box 35006679 ⟨16612,447934,450968,423867,3,1,151,102,35,false,423867,34582865,439347⟩,
  .box 35319238 ⟨268922,272290,275900,17358084,1,1,585,86,87,true,17648546,17358256,17699119⟩,
  .box 35634588 ⟨271272,273562,277198,17560625,1,1,607,86,87,true,17758558,17560798,17811115⟩,
  .box 36270919 ⟨54636,440940,447197,2073188,2,1,151,101,51,true,33561343,2073390,33576667⟩,
  .box 36432842 ⟨17105,463112,464682,440722,3,1,155,103,35,false,440722,35992151,456768⟩,
  .box 37083428 ⟨279006,278663,286102,18231318,1,1,1200,87,88,true,18201440,18231492,18306022⟩,
  .box 37745632 ⟨286273,278832,286402,18867189,1,1,1026,87,88,false,18867189,18878526,18957401⟩,
  .box 37914139 ⟨17704,477137,478755,461419,3,1,125,104,35,false,461419,37452812,474495⟩,
  .box 38591177 ⟨58362,461368,467925,2263812,2,1,373,103,52,false,2263812,36327458,2302475⟩,
  .box 38935741 ⟨289338,292927,296810,19137005,1,1,598,88,89,true,19454163,19137182,19507133⟩,
  .box 39283381 ⟨293045,293118,297035,19464613,1,1,4361,88,89,false,19464613,19818777,19851788⟩,
  .box 39458753 ⟨295534,294550,296525,19685356,1,1,1872,88,89,false,19685356,19773419,19851788⟩,
  .box 40163373 ⟨59856,475535,482290,2341408,2,1,593,104,53,false,2341408,37821988,2403467⟩,
  .box 40521974 ⟨298036,301930,305931,19907878,1,1,627,89,90,true,20255441,19908057,20311544⟩,
  .box 40883777 ⟨301185,302798,306831,20188829,1,1,715,89,90,true,20333120,20189008,20397161⟩,
  .box 41248810 ⟨304992,303030,307098,20529795,1,1,2552,89,90,false,20529795,20719026,20759155⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk19_ok : verifySmall 32900010 41248810 chunk19 = true := by
  decide +kernel

private def chunk20 : List SmallPiece := [
  .box 41617102 ⟨61265,491933,495428,2415183,2,1,769,105,53,false,2415183,39201926,2496359⟩,
  .box 42360264 ⟨61813,495154,502184,2444030,2,1,275,105,53,true,39173021,2444241,39202030⟩,
  .box 42738480 ⟨311408,313010,317180,21107641,1,1,732,90,91,true,21252546,21107822,21318838⟩,
  .box 43120073 ⟨315300,313295,317500,21460111,1,1,2610,90,91,false,21460111,21659993,21697294⟩,
  .box 43890074 ⟨63142,508675,515893,2514343,2,1,167,106,54,true,40605718,2514555,40623493⟩,
  .box 44281949 ⟨318569,322683,326960,21757285,1,1,656,91,92,true,22132720,21757467,22192732⟩,
  .box 45072698 ⟨65398,518428,525794,2634831,2,1,514,107,54,false,2634831,42437928,2690197⟩,
  .box 45475132 ⟨64829,526077,529812,2604309,2,1,113,107,54,true,42468386,2604523,42480548⟩,
  .box 45678145 ⟨65741,529357,531239,2653272,2,1,202,107,54,true,42821797,2653488,42843585⟩,
  .box 46085985 ⟨329179,331572,335982,22728782,1,1,670,92,93,true,22949355,22728967,23011205⟩,
  .box 46497467 ⟨330522,334646,339082,22852506,1,1,256,92,93,true,23233476,22852691,23257176⟩,
  .box 47327778 ⟨66777,538292,545931,2709168,2,1,173,108,55,true,43788215,2709384,43806979⟩,
  .box 47539062 ⟨147565,498533,500531,7797903,3,2,261,211,71,true,39529855,7798326,39585051⟩,
  .box 47963517 ⟨340709,340131,344682,23796412,1,1,1370,93,94,true,23742601,23796598,23870195⟩,
  .box 48391762 ⟨340023,345364,349933,23732550,1,1,469,93,94,true,24230894,23732736,24274776⟩,
  .box 48823831 ⟨344841,345138,349748,24181981,1,1,5559,93,94,false,24181981,24641870,24703138⟩,
  .box 49041794 ⟨346920,347674,349997,24376562,1,1,3480,93,94,false,24376562,24665264,24703138⟩,
  .box 49260730 ⟨151927,511766,513818,8106747,3,2,399,213,72,false,8106747,41154035,8192020⟩,
  .box 49480643 ⟨151526,514084,516143,8078230,3,2,177,213,72,true,41182444,8078657,41220259⟩,
  .box 50364225 ⟨71272,563338,571344,2955008,2,1,422,110,56,false,2955008,47409302,3001756⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk20_ok : verifySmall 41248811 50364225 chunk20 = true := by
  decide +kernel

private def chunk21 : List SmallPiece := [
  .box 50813905 ⟨354614,356351,361099,25100046,1,1,606,94,95,true,25264109,25100234,25321409⟩,
  .box 51267600 ⟨359568,356151,360942,25568665,1,1,2135,94,95,false,25568665,25699020,25771289⟩,
  .box 52183092 ⟨73101,578575,586797,3056548,2,1,491,111,56,false,3056548,49126654,3111416⟩,
  .box 52649012 ⟨362420,367711,372579,25839427,1,1,669,95,96,true,26343623,25839617,26407546⟩,
  .box 53119092 ⟨367447,367574,372486,26318408,1,1,5799,95,96,false,26318408,26800729,26873664⟩,
  .box 54067647 ⟨74960,594233,602676,3160624,2,1,563,112,57,false,3160624,50907121,3224083⟩,
  .box 54550393 ⟨373978,375847,380854,26943959,1,1,730,96,97,true,27123650,26944151,27193914⟩,
  .box 55037450 ⟨375440,379398,384434,27084494,1,1,599,96,97,true,27465872,27084687,27523704⟩,
  .box 56020261 ⟨76978,610258,618929,3274580,2,1,573,113,57,false,3274580,52745787,3339739⟩,
  .box 56520441 ⟨76344,619244,623641,3238669,2,1,126,113,57,true,52781583,3238896,52795902⟩,
  .box 57025087 ⟨385779,389414,394586,28083514,1,1,745,97,98,true,28436889,28083708,28509450⟩,
  .box 58043392 ⟨79161,626660,635565,3398979,2,1,518,114,58,false,3398979,54644522,3458418⟩,
  .box 58561636 ⟨78386,635950,640465,3354682,2,1,128,114,58,true,54688662,3354911,54703338⟩,
  .box 58692353 ⟨78515,640400,641538,3362045,2,1,81,114,58,true,55199495,3362274,55208803⟩,
  .box 59216391 ⟨397826,399605,404930,29258871,1,1,760,98,99,true,29433454,29259067,29508115⟩,
  .box 59745108 ⟨399349,403413,408769,29408315,1,1,575,98,99,true,29808024,29408511,29864686⟩,
  .box 60278546 ⟨404711,403424,408827,29935971,1,1,4631,98,99,false,29935971,30342598,30393571⟩,
  .box 60547646 ⟨407797,405743,408467,30240714,1,1,1545,98,99,false,30240714,30306979,30393571⟩,
  .box 60682796 ⟨80465,656640,657807,3473837,2,1,131,115,58,true,57073755,3474067,57088937⟩,
  .box 60818248 ⟨82048,657017,658187,3565256,2,1,316,115,58,true,57117450,3565488,57154081⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk21_ok : verifySmall 50364226 60818248 chunk21 = true := by
  decide +kernel

private def chunk22 : List SmallPiece := [
  .box 60954003 ⟨178127,601687,602894,10022430,3,2,504,225,76,false,10022430,50931674,10136021⟩,
  .box 61498235 ⟨82580,659090,663775,3596112,2,1,587,116,59,false,3596112,57902128,3664438⟩,
  .box 62047326 ⟨410121,415728,421235,30470718,1,1,640,99,100,true,31027423,30470916,31091126⟩,
  .box 62601319 ⟨415579,415801,421356,31012597,1,1,6294,99,100,false,31012597,31588736,31640425⟩,
  .box 62880789 ⟨418719,418222,421023,31325420,1,1,3154,99,100,false,31325420,31555454,31640425⟩,
  .box 63021147 ⟨420295,419447,420853,31482724,1,1,1578,99,100,false,31482724,31538467,31640425⟩,
  .box 63161819 ⟨182918,617977,619216,10383456,3,2,569,227,76,false,10383456,52778401,10512855⟩,
  .box 64289708 ⟨85275,676683,686297,3753436,2,1,682,117,59,false,3753436,60536337,3833698⟩,
  .box 64863723 ⟨425843,427970,433671,32038046,1,1,987,100,101,true,32251588,32038247,32350799⟩,
  .box 65442863 ⟨431439,428084,433836,32600621,1,1,3217,100,101,false,32600621,32842342,32925135⟩,
  .box 66611485 ⟨87890,694772,704646,3907683,2,1,485,118,60,false,3907683,62703915,3965291⟩,
  .box 67206230 ⟨435466,441365,447212,33006971,1,1,485,101,102,true,33604481,33007173,33653725⟩,
  .box 67806285 ⟨441146,441557,447455,33582251,1,1,6549,101,102,false,33582251,34224136,34248613⟩,
  .box 68411698 ⟨89006,714135,719209,3973981,2,1,1057,119,60,false,3973981,64437718,4100325⟩,
  .box 69022516 ⟨89287,719068,724177,3990718,2,1,210,119,60,true,64420875,3990956,64445960⟩,
  .box 69638788 ⟨448521,452011,458022,34332892,1,1,823,102,103,true,34689551,34333096,34773790⟩,
  .box 70260562 ⟨452654,453904,459959,34755363,1,1,1035,102,103,true,34883390,34755567,34989485⟩,
  .box 70887888 ⟨458482,454137,460245,35353281,1,1,2510,102,103,false,35353281,35534656,35611575⟩,
  .box 71520815 ⟨91411,738646,743892,4117794,2,1,143,120,61,true,66770066,4118035,66787301⟩,
  .box 72159393 ⟨461834,463038,469216,35698328,1,1,839,103,104,true,35822469,35698534,35909039⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk22_ok : verifySmall 60818249 72159393 chunk22 = true := by
  decide +kernel

private def chunk23 : List SmallPiece := [
  .box 72803673 ⟨463517,467539,473752,35871887,1,1,800,103,104,true,36287507,35872094,36370318⟩,
  .box 73453705 ⟨469438,467848,474115,36484158,1,1,5112,103,104,false,36484158,36969615,37014848⟩,
  .box 74109541 ⟨93712,758692,764080,4256575,2,1,144,121,61,true,69197012,4256818,69214523⟩,
  .box 74440387 ⟨205869,698312,701108,12155923,3,2,163,236,79,true,61953523,12156396,61992089⟩,
  .box 75105033 ⟨475409,477636,484000,37104211,1,1,857,104,105,true,37336139,37104419,37425486⟩,
  .box 75775613 ⟨477983,481436,487839,37372310,1,1,534,104,105,true,37732718,37372518,37788530⟩,
  .box 76452180 ⟨484893,480942,487406,38094408,1,1,3478,104,105,false,38094408,38357872,38459162⟩,
  .box 76793484 ⟨96053,782060,784837,4398939,2,1,147,122,62,true,72053227,4399183,72071284⟩,
  .box 76964898 ⟨211144,717389,718826,12572983,3,2,166,238,80,true,64220392,12573460,64260022⟩,
  .box 77050796 ⟨210977,718936,719656,12559726,3,2,110,238,80,true,64405108,12560202,64431386⟩,
  .box 77738749 ⟨98432,785742,791328,4544804,2,1,688,123,62,false,4544804,73193983,4629710⟩,
  .box 78432844 ⟨489246,495293,501859,38551065,1,1,600,105,106,true,39187684,38551275,39250991⟩,
  .box 79133137 ⟨496265,494865,501491,39290257,1,1,6192,105,106,false,39290257,39842893,39945255⟩,
  .box 79486409 ⟨499799,497960,501300,39663757,1,1,2658,105,106,false,39663757,39822661,39945255⟩,
  .box 79663834 ⟨216338,736398,737872,12987048,3,2,112,240,81,true,66499259,12987528,66526230⟩,
  .box 81086402 ⟨101613,805299,816741,4741682,2,1,689,124,63,false,4741682,76344745,4827612⟩,
  .box 81810387 ⟨506917,509257,516042,40418713,1,1,773,106,107,true,40667675,40418926,40750001⟩,
  .box 82540836 ⟨514103,508864,515712,41184474,1,1,2710,106,107,false,41184474,41356425,41474189⟩,
  .box 83277807 ⟨103152,827616,833497,4837678,2,1,1166,125,63,false,4837678,78440206,4984046⟩,
  .box 84021358 ⟨517722,518980,525906,41571481,1,1,906,107,108,true,41706220,41571695,41803325⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk23_ok : verifySmall 72159394 84021358 chunk23 = true := by
  decide +kernel

private def chunk24 : List SmallPiece := [
  .box 84771548 ⟨519537,524097,531061,41765913,1,1,380,107,108,true,42255402,41766128,42296256⟩,
  .box 85528436 ⟨526842,523775,530802,42550747,1,1,4597,107,108,false,42550747,42977723,43046505⟩,
  .box 86292082 ⟨106276,849814,855855,5034005,2,1,870,126,64,false,5034005,81258149,5144195⟩,
  .box 87062547 ⟨105803,856090,862169,5004154,2,1,157,126,64,true,81287900,5004406,81307776⟩,
  .box 87839891 ⟨533289,538549,545700,43246421,1,1,640,108,109,true,43816092,43246637,43885531⟩,
  .box 88624175 ⟨540721,538290,545506,44051867,1,1,5617,108,109,false,44051867,44572403,44663067⟩,
  .box 89415462 ⟨108500,873105,879308,5174952,2,1,239,127,64,true,83449160,5175207,83479618⟩,
  .box 89814638 ⟨108340,879387,882511,5164780,2,1,159,127,64,true,84250675,5165034,84270986⟩,
  .box 90616554 ⟨547281,549872,557198,44765884,1,1,940,109,110,true,45048688,44766102,45151396⟩,
  .box 91425630 ⟨551053,553439,560815,45177740,1,1,700,109,110,true,45438747,45177958,45515392⟩,
  .box 92241930 ⟨558650,553227,560669,46010089,1,1,2863,109,110,false,46010089,46231934,46324750⟩,
  .box 92653724 ⟨110917,900144,903342,5329227,2,1,162,128,65,true,86912583,5329483,86933438⟩,
  .box 92860540 ⟨110755,903422,905027,5318851,2,1,81,128,65,true,87334845,5319107,87345284⟩,
  .box 93275095 ⟨244874,826317,829629,15319935,3,2,734,250,84,false,15319935,77955226,15503892⟩,
  .box 94940721 ⟨114526,906357,919236,5561674,2,1,663,129,65,false,5561674,89379112,5647696⟩,
  .box 95788406 ⟨113534,919730,926260,5497534,2,1,164,129,65,true,89443161,5497793,89464426⟩,
  .box 96216032 ⟨250420,845929,849319,15784301,3,2,869,252,85,false,15784301,80431800,16003776⟩,
  .box 97934175 ⟨117200,927718,940901,5735486,2,1,673,130,66,false,5735486,92198794,5823479⟩,
  .box 98808587 ⟨586771,583961,591791,49123752,1,1,5931,111,112,false,49123752,49684907,49786912⟩,
  .box 99249696 ⟨591713,586848,590796,49676175,1,1,989,111,112,false,49676175,49573555,49786912⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk24_ok : verifySmall 84021359 99249696 chunk24 = true := by
  decide +kernel

private def chunk25 : List SmallPiece := [
  .box 101022012 ⟨120086,949508,963001,5924566,2,1,598,131,66,false,5924566,95097475,6003370⟩,
  .box 101923994 ⟨598678,599632,607638,50457346,1,1,1084,112,113,true,50564580,50457571,50686495⟩,
  .box 102834029 ⟨606705,599614,607691,51361390,1,1,2015,112,113,false,51361390,51472715,51588958⟩,
  .box 103752189 ⟨121978,975786,982722,6049350,2,1,1041,132,67,false,6049350,97702927,6187412⟩,
  .box 104678547 ⟨609733,612784,620946,51703460,1,1,1010,113,114,true,52048701,51703686,52163115⟩,
  .box 105613176 ⟨617858,612834,621069,52624127,1,1,4111,113,114,false,52624127,52989092,53091498⟩,
  .box 106556150 ⟨124240,995600,1002675,6199385,2,1,1320,133,67,false,6199385,100356826,6375646⟩,
  .box 107507544 ⟨124591,1002499,1009621,6222749,2,1,263,133,67,true,100333339,6223015,100368436⟩,
  .box 108467432 ⟨626055,629501,637883,53557051,1,1,1028,114,115,true,53950470,53557279,54067972⟩,
  .box 109435891 ⟨634325,629628,638084,54502419,1,1,4601,114,115,false,54502419,54933484,55030156⟩,
  .box 111390103 ⟨127596,1022507,1037022,6423663,2,1,355,134,68,true,103012135,6423932,103059823⟩,
  .box 112384657 ⟨642666,646746,655353,55460073,1,1,1046,115,116,true,55930024,55460303,56050665⟩,
  .box 113388091 ⟨651081,646955,655638,56430431,1,1,5335,115,116,false,56430431,56957663,57047796⟩,
  .box 114400484 ⟨130108,1050543,1058004,6592832,2,1,180,135,68,true,106795211,6593103,106819609⟩,
  .box 114911200 ⟨132104,1057008,1060767,6728031,2,1,441,135,68,true,107672394,6728303,107732294⟩,
  .box 115937192 ⟨40564,1099757,1107204,1393760,3,1,128,137,46,true,113517369,1394034,113534984⟩,
  .box 116972345 ⟨662770,665921,674793,57785267,1,1,887,116,117,true,58151861,57785500,58255160⟩,
  .box 118016740 ⟨671359,666218,675167,58785889,1,1,4319,116,117,false,58785889,59230893,59290671⟩,
  .box 118280170 ⟨133752,1082704,1084629,6840173,2,1,160,136,69,true,111176498,6840446,111198404⟩,
  .box 119336242 ⟨41456,1123850,1131461,1434773,3,1,130,138,47,true,116845270,1435050,116863290⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk25_ok : verifySmall 99249697 119336242 chunk25 = true := by
  decide +kernel

private def chunk26 : List SmallPiece := [
  .box 120401744 ⟨676764,681036,690100,59417768,1,1,1083,117,118,true,59918385,59418002,60045462⟩,
  .box 121476759 ⟨685473,681410,690553,60439446,1,1,5729,117,118,false,60439446,61037400,61113897⟩,
  .box 122019065 ⟨688758,687270,691874,60825947,1,1,4394,117,118,false,60825947,61193132,61343889⟩,
  .box 122563792 ⟨42247,1150453,1154351,1471391,3,1,94,139,47,true,120547584,1471669,120560716⟩,
  .box 123658111 ⟨138967,1113160,1121070,7198062,2,1,1326,138,70,false,7198062,116460051,7381795⟩,
  .box 124762201 ⟨694257,700257,709563,61474314,1,1,1102,118,119,true,62183708,61474550,62314220⟩,
  .box 125876149 ⟨703115,700731,710117,62522330,1,1,7576,118,119,false,62522330,63353880,63422168⟩,
  .box 127000043 ⟨141816,1135626,1143697,7395491,2,1,1441,139,70,false,7395491,119604626,7596555⟩,
  .box 128133971 ⟨142199,1143505,1151629,7422133,2,1,287,139,70,true,119577855,7422412,119617872⟩,
  .box 129278024 ⟨713170,719032,728590,63717309,1,1,410,119,120,true,64416575,63717547,64465553⟩,
  .box 130432292 ⟨723320,718464,728109,64929287,1,1,5678,119,120,false,64929287,65503102,65609760⟩,
  .box 131596866 ⟨145286,1166498,1174787,7637743,2,1,291,140,71,true,122794430,7638024,122835274⟩,
  .box 132771838 ⟨730140,730999,740761,65746836,1,1,1140,120,121,true,65849990,65747076,65986950⟩,
  .box 133957300 ⟨734711,736201,746027,66296214,1,1,1350,120,121,true,66475540,66296454,66638120⟩,
  .box 135153347 ⟨745064,735677,745593,67544726,1,1,2311,120,121,false,67544726,67608676,67824211⟩,
  .box 136360073 ⟨148220,1198519,1207030,7844088,2,1,196,141,71,true,127309232,7844370,127336991⟩,
  .box 137577573 ⟨748537,752089,762108,67964851,1,1,1159,121,122,true,68395204,67965093,68535773⟩,
  .box 138805944 ⟨759019,751640,761751,69236781,1,1,4262,121,122,false,69236781,69569259,69755630⟩,
  .box 140045282 ⟨151393,1222641,1231325,8068778,2,1,199,142,72,true,130737028,8069062,130765400⟩,
  .box 141295686 ⟨47083,1275624,1284263,1700144,3,1,142,144,49,true,138345035,1700433,138365568⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk26_ok : verifySmall 119336243 141295686 chunk26 = true := by
  decide +kernel

private def chunk27 : List SmallPiece := [
  .box 142557254 ⟨767239,773939,784222,70238339,1,1,831,122,123,true,71057345,70238583,71159091⟩,
  .box 143830086 ⟨777895,773594,783971,71542038,1,1,7156,122,123,false,71542038,72288076,72420885⟩,
  .box 145114283 ⟨48192,1301341,1310154,1753746,3,1,185,145,49,true,142076250,1754037,142103180⟩,
  .box 146409946 ⟨157670,1263512,1272491,8517892,2,1,1546,144,73,false,8517892,137892177,8741337⟩,
  .box 147717177 ⟨789850,792983,803553,73011763,1,1,804,123,124,true,73398160,73012009,73497400⟩,
  .box 149036080 ⟨800714,792701,803366,74353811,1,1,3641,123,124,false,74353811,74682343,74804953⟩,
  .box 150366759 ⟨160976,1288976,1298137,8756856,2,1,1568,145,73,false,8756856,141610038,8985049⟩,
  .box 151709319 ⟨805574,809234,820016,74956148,1,1,1217,124,125,true,75410560,74956396,75561809⟩,
  .box 153063866 ⟨816582,809023,819902,76324929,1,1,4666,124,125,false,76324929,76738964,76906981⟩,
  .box 154430507 ⟨164328,1314965,1324311,9000821,2,1,1589,146,74,false,9000821,145429770,9233658⟩,
  .box 155809350 ⟨164750,1324099,1333507,9031653,2,1,316,146,74,true,145398729,9031946,145444997⟩,
  .box 157200504 ⟨826450,831997,843067,77557199,1,1,841,125,126,true,78252043,77557449,78357525⟩,
  .box 158604079 ⟨837646,831895,843063,78961252,1,1,6260,125,126,false,78961252,79642835,79749034⟩,
  .box 160020186 ⟨168154,1350810,1360408,9281317,2,1,321,147,74,true,149322651,9281612,149369964⟩,
  .box 161448937 ⟨845166,846787,858090,79907834,1,1,1257,126,127,true,80112247,79908086,80270847⟩,
  .box 162890445 ⟨856530,846732,858135,81343610,1,1,2823,126,127,false,81343610,81546906,81701267⟩,
  .box 164344823 ⟨171605,1378072,1387863,9536154,2,1,325,148,75,true,153354272,9536451,153402495⟩,
  .box 165078505 ⟨171388,1387970,1392901,9520079,2,1,217,148,75,true,154824650,9520376,154856924⟩,
  .box 166552420 ⟨865439,866471,878041,82473663,1,1,1277,127,128,true,82604818,82473917,82767180⟩,
  .box 168039495 ⟨175103,1400936,1410893,9796211,2,1,1435,149,75,false,9796211,158243340,10010877⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk27_ok : verifySmall 141295687 168039495 chunk27 = true := by
  decide +kernel

private def chunk28 : List SmallPiece := [
  .box 169539847 ⟨174883,1411002,1421024,9779804,2,1,220,149,75,true,158259640,9780102,158292541⟩,
  .box 170296721 ⟨54131,1472298,1477286,2047677,3,1,111,151,51,true,167492088,2047980,167508924⟩,
  .box 171056974 ⟨386028,1302115,1307334,28107685,3,2,994,291,98,false,28107685,142949314,28397559⟩,
  .box 172584268 ⟨886033,892705,904576,85100713,1,1,1058,128,129,true,85956217,85100969,86092072⟩,
  .box 174125198 ⟨897760,892878,904854,86605805,1,1,7872,128,129,false,86605805,87519471,87619817⟩,
  .box 174902542 ⟨55212,1502067,1507156,2102381,3,1,113,152,51,true,172022693,2102686,172039947⟩,
  .box 175683356 ⟨394035,1328304,1333629,28887707,3,2,918,293,98,false,28887707,146795714,29157223⟩,
  .box 177251957 ⟨182240,1458161,1468524,10332172,2,1,1474,151,76,false,10332172,166919881,10555621⟩,
  .box 178834563 ⟨182014,1468636,1479067,10315091,2,1,226,151,76,true,166936855,10315394,166971107⟩,
  .box 179632931 ⟨918862,920198,926348,89330629,1,1,7995,129,130,false,89330629,90302317,90368480⟩,
  .box 180434863 ⟨185422,1482619,1487892,10573409,2,1,1075,152,77,false,10573409,169861601,10737191⟩,
  .box 182045888 ⟨186109,1487547,1498120,10625675,2,1,1379,152,77,false,10625675,171420255,10836144⟩,
  .box 183671297 ⟨928197,935571,948009,90542723,1,1,404,130,131,true,91503071,90542983,91555758⟩,
  .box 185311219 ⟨941643,934592,947145,92295752,1,1,6768,130,131,false,92295752,93015494,93181302⟩,
  .box 186965783 ⟨189800,1517632,1528419,10907577,2,1,1397,153,77,false,10907577,176058327,11122190⟩,
  .box 188635120 ⟨949772,951652,964353,93359636,1,1,1358,131,132,true,93606115,93359899,93784257⟩,
  .box 190319362 ⟨962053,952081,964894,94972674,1,1,3667,131,132,false,94972674,95346805,95455648⟩,
  .box 192018642 ⟨193775,1548220,1559225,11213220,2,1,1298,154,78,false,11213220,180805535,11413963⟩,
  .box 193733094 ⟨193070,1559575,1570651,11158858,2,1,235,154,78,true,180859651,11159166,180895987⟩,
  .box 195462853 ⟨974440,978370,991410,96606602,1,1,1108,132,133,true,97126448,96606866,97273135⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk28_ok : verifySmall 168039496 195462853 chunk28 = true := by
  decide +kernel

private def chunk29 : List SmallPiece := [
  .box 197208057 ⟨988327,977537,990697,98446636,1,1,4189,132,133,false,98446636,98761528,99003380⟩,
  .box 198088450 ⟨196852,1591140,1596794,11451256,2,1,237,155,78,true,185756717,11451566,185793608⟩,
  .box 198972773 ⟨60829,1654576,1660181,2392293,3,1,120,157,53,true,195696156,2392607,195715079⟩,
  .box 200749315 ⟨993919,998370,1011673,99190023,1,1,1400,133,134,true,99782726,99190289,99969334⟩,
  .box 202541719 ⟨1006577,999035,1012453,100877894,1,1,6516,133,134,false,100877894,101663837,101749531⟩,
  .box 204350127 ⟨62144,1682298,1693690,2461495,3,1,171,158,53,true,200080105,2461812,200107221⟩,
  .box 204806265 ⟨585786,1391408,1394472,49013832,4,3,246,446,112,true,155336195,49014724,155446057⟩,
  .box 206634892 ⟨1016497,1019442,1033039,102205626,1,1,1421,134,135,true,102600631,102205894,102791361⟩,
  .box 208479846 ⟨1030780,1018766,1032488,104124912,1,1,3690,134,135,false,104124912,104355022,104622204⟩,
  .box 209410559 ⟨1033652,1029614,1036520,104511914,1,1,4316,134,135,false,104511914,104898735,105094168⟩,
  .box 209877993 ⟨63776,1724889,1727813,2548061,3,1,187,159,54,true,206862390,2548380,206892291⟩,
  .box 211751903 ⟨208248,1666218,1678060,12343580,2,1,1861,158,80,false,12343580,199408338,12638606⟩,
  .box 213642545 ⟨1040857,1046647,1060583,105484365,1,1,625,135,136,true,106267463,105484635,106352080⟩,
  .box 215550067 ⟨1055367,1046096,1060159,107449570,1,1,5839,135,136,false,107449570,108100576,108242944⟩,
  .box 217474621 ⟨212226,1699993,1712074,12658963,2,1,1885,159,80,false,12658963,204815763,12959680⟩,
  .box 219416358 ⟨1062672,1067004,1081225,108442366,1,1,1464,136,137,true,109032189,108442638,109231700⟩,
  .box 221375432 ⟨1077384,1066530,1080880,110448723,1,1,5322,136,137,false,110448723,110926840,111176771⟩,
  .box 223351998 ⟨217015,1734084,1746410,13041264,2,1,1528,160,81,false,13041264,210310819,13286698⟩,
  .box 225346212 ⟨216507,1746662,1759068,13000576,2,1,253,160,81,true,210351282,13000897,210391907⟩,
  .box 226352221 ⟨1086275,1100942,1108242,111665680,1,1,475,137,138,true,113680486,111665954,113745886⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk29_ok : verifySmall 195462854 226352221 chunk29 = true := by
  decide +kernel

private def chunk30 : List SmallPiece := [
  .box 228373222 ⟨1101203,1093345,1108026,113716421,1,1,7512,137,138,false,113716421,114656832,114751903⟩,
  .box 230412268 ⟨220589,1775810,1788425,13328414,2,1,256,161,81,true,215044661,13328737,215085995⟩,
  .box 232469520 ⟨1110225,1113783,1128636,114960331,1,1,1507,138,139,true,115451819,114960607,115660148⟩,
  .box 234545140 ⟨1125372,1113503,1128490,117056304,1,1,4785,138,139,false,117056304,117488932,117720393⟩,
  .box 236639293 ⟨224722,1811846,1824715,13662415,2,1,260,162,82,true,220882704,13662739,220924966⟩,
  .box 237632923 ⟨493918,1666612,1672894,39042697,3,2,1270,316,106,false,39042697,198590239,39444770⟩,
  .box 239558081 ⟨1134525,1141551,1155339,118327429,1,1,1529,139,140,true,119305489,118327707,119518601⟩,
  .box 241362916 ⟨1146807,1143087,1156010,120038469,1,1,10091,139,140,false,120038469,121324578,121448855⟩,
  .box 243054949 ⟨70509,1918880,1929085,2912904,3,1,106,165,56,true,238449870,2913234,238467432⟩,
  .box 243848089 ⟨503943,1700376,1705359,40102849,3,2,1088,318,107,false,40102849,203745374,40449546⟩,
  .box 246921509 ⟨234208,1864065,1882765,14436735,2,1,1338,164,83,false,14436735,232484939,14657086⟩,
  .box 248266130 ⟨1170073,1172410,1181962,123296461,1,1,12533,140,141,false,123296461,124969689,125060483⟩,
  .box 249526712 ⟨1181037,1171000,1179960,124839304,1,1,1569,140,141,false,124839304,124687538,125060483⟩,
  .box 251890305 ⟨237159,1897093,1911396,14679778,2,1,1977,165,83,false,14679778,237210676,15007009⟩,
  .box 253958448 ⟨1185757,1191989,1206590,125504972,1,1,1359,141,142,true,126385233,125505254,126577392⟩,
  .box 255768074 ⟨1198405,1193969,1206741,127293087,1,1,9542,141,142,false,127293087,128475039,128646262⟩,
  .box 258934919 ⟨242588,1932074,1951114,15129541,2,1,1508,166,84,false,15129541,243805516,15380858⟩,
  .box 261310053 ⟨1211143,1216306,1232957,129100294,1,1,692,142,143,true,129834607,129100579,129933105⟩,
  .box 263091403 ⟨1223970,1220160,1232643,130926543,1,1,9677,142,143,false,130926543,132164988,132308539⟩,
  .box 265763429 ⟨248099,1973257,1989214,15589542,2,1,972,167,84,false,15589542,250173907,15752625⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk30_ok : verifySmall 226352222 265763429 chunk30 = true := by
  decide +kernel

private def chunk31 : List SmallPiece := [
  .box 268435456 ⟨1235269,1240035,1258643,132540537,1,1,1069,143,144,true,133222811,132540823,133375962⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem chunk31_ok : verifySmall 265763430 268435456 chunk31 = true := by
  decide +kernel

private theorem small_range {N : ℕ} (lo : 100001 ≤ N) (hi : N ≤ 268435456) : ∃ x y, a x+a y=N := by
  by_cases hchunk00 : N ≤ 236282
  · exact small_sound chunk00 chunk00_ok (by omega) hchunk00
  by_cases hchunk01 : N ≤ 392220
  · exact small_sound chunk01 chunk01_ok (by omega) hchunk01
  by_cases hchunk02 : N ≤ 585534
  · exact small_sound chunk02 chunk02_ok (by omega) hchunk02
  by_cases hchunk03 : N ≤ 835936
  · exact small_sound chunk03 chunk03_ok (by omega) hchunk03
  by_cases hchunk04 : N ≤ 1084245
  · exact small_sound chunk04 chunk04_ok (by omega) hchunk04
  by_cases hchunk05 : N ≤ 1447989
  · exact small_sound chunk05 chunk05_ok (by omega) hchunk05
  by_cases hchunk06 : N ≤ 1826570
  · exact small_sound chunk06 chunk06_ok (by omega) hchunk06
  by_cases hchunk07 : N ≤ 2276225
  · exact small_sound chunk07 chunk07_ok (by omega) hchunk07
  by_cases hchunk08 : N ≤ 2871051
  · exact small_sound chunk08 chunk08_ok (by omega) hchunk08
  by_cases hchunk09 : N ≤ 3675298
  · exact small_sound chunk09 chunk09_ok (by omega) hchunk09
  by_cases hchunk10 : N ≤ 4655435
  · exact small_sound chunk10 chunk10_ok (by omega) hchunk10
  by_cases hchunk11 : N ≤ 5813865
  · exact small_sound chunk11 chunk11_ok (by omega) hchunk11
  by_cases hchunk12 : N ≤ 7271851
  · exact small_sound chunk12 chunk12_ok (by omega) hchunk12
  by_cases hchunk13 : N ≤ 9093403
  · exact small_sound chunk13 chunk13_ok (by omega) hchunk13
  by_cases hchunk14 : N ≤ 11679632
  · exact small_sound chunk14 chunk14_ok (by omega) hchunk14
  by_cases hchunk15 : N ≤ 15184498
  · exact small_sound chunk15 chunk15_ok (by omega) hchunk15
  by_cases hchunk16 : N ≤ 19850959
  · exact small_sound chunk16 chunk16_ok (by omega) hchunk16
  by_cases hchunk17 : N ≤ 26010832
  · exact small_sound chunk17 chunk17_ok (by omega) hchunk17
  by_cases hchunk18 : N ≤ 32900009
  · exact small_sound chunk18 chunk18_ok (by omega) hchunk18
  by_cases hchunk19 : N ≤ 41248810
  · exact small_sound chunk19 chunk19_ok (by omega) hchunk19
  by_cases hchunk20 : N ≤ 50364225
  · exact small_sound chunk20 chunk20_ok (by omega) hchunk20
  by_cases hchunk21 : N ≤ 60818248
  · exact small_sound chunk21 chunk21_ok (by omega) hchunk21
  by_cases hchunk22 : N ≤ 72159393
  · exact small_sound chunk22 chunk22_ok (by omega) hchunk22
  by_cases hchunk23 : N ≤ 84021358
  · exact small_sound chunk23 chunk23_ok (by omega) hchunk23
  by_cases hchunk24 : N ≤ 99249696
  · exact small_sound chunk24 chunk24_ok (by omega) hchunk24
  by_cases hchunk25 : N ≤ 119336242
  · exact small_sound chunk25 chunk25_ok (by omega) hchunk25
  by_cases hchunk26 : N ≤ 141295686
  · exact small_sound chunk26 chunk26_ok (by omega) hchunk26
  by_cases hchunk27 : N ≤ 168039495
  · exact small_sound chunk27 chunk27_ok (by omega) hchunk27
  by_cases hchunk28 : N ≤ 195462853
  · exact small_sound chunk28 chunk28_ok (by omega) hchunk28
  by_cases hchunk29 : N ≤ 226352221
  · exact small_sound chunk29 chunk29_ok (by omega) hchunk29
  by_cases hchunk30 : N ≤ 265763429
  · exact small_sound chunk30 chunk30_ok (by omega) hchunk30
  exact small_sound chunk31 chunk31_ok (by omega) hi

end Churchhouse

theorem OMA.solution : type_of% @OMA.S_oeis_a129011.main := by
  apply OMA.R_oeis_a129011_R1.main _ middle_checked
  intro N lo hi
  exact Churchhouse.probe_of_representation (Churchhouse.small_range lo hi)
