import OMAReductions.R_oeis_a375204_R2_H2_R2

/-!
# Excluding tight three-square representations at norm 2 modulo 3
Credit: @billylubanski

If all coordinates in all representations have magnitude at least h
and the norm is below 12h², two denominator-three reflections force
the coordinate divisible by three to be large. A further rotation and
its version with the small coordinates switched amplify divisibility
of their difference by three. This gives the axis (3t,t,t), up to
signs and order, for every representation. A quaternion rotation then
contradicts this rigidity whenever t is odd and larger than one.
-/

namespace Axis11

/-- Exclusion of the three coordinate bands. -/
structure Tight (N h : ℤ) : Prop where
  pos : 0 < h
  mod3 : N % 3 = 2
  size : N < 12*h^2
  band : ∀ x y z : ℤ, x^2+y^2+z^2=N → h ≤ |x|

variable {N h u v w : ℤ}

private lemma one_zero (H : Tight N h) (eq : u^2+v^2+w^2=N) :
    u%3=0 ∨ v%3=0 ∨ w%3=0 := by
  have hh := congrArg (fun x : ℤ => (x : ZMod 3)) eq
  have hn : (N : ZMod 3) = 2 := by
    exact (ZMod.intCast_eq_intCast_iff' N 2 3).mpr (by simpa using H.mod3)
  push_cast at hh
  rw [hn] at hh
  have rule : ∀ x y z : ZMod 3, x^2+y^2+z^2=2 → x=0 ∨ y=0 ∨ z=0 := by decide
  have zero (a : ℤ) (ha : (a : ZMod 3)=0) : a%3=0 := by
    have t := (ZMod.intCast_eq_intCast_iff' a 0 3).mp (by simpa using ha)
    exact t
  rcases rule _ _ _ hh with r | r | r
  · exact .inl (zero _ r)
  · exact .inr (.inl (zero _ r))
  · exact .inr (.inr (zero _ r))

private lemma both (H : Tight N h) (eq : u^2+v^2+w^2=N) :
    h ≤ |u| ∧ h ≤ |v| ∧ h ≤ |w| :=
  ⟨H.band _ _ _ eq,H.band v u w (by linarith),H.band w u v (by linarith)⟩

private lemma limits (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    h ≤ u ∧ h ≤ v ∧ h ≤ w ∧ u+v+w < 6*h ∧
      5*u < 16*h ∧ 5*v < 16*h ∧ 5*w < 16*h := by
  have t := both H eq
  rw [abs_of_pos hu, abs_of_pos hv, abs_of_pos hw] at t
  have hh := H.pos
  have hh2 := H.size
  have sb : (u+v+w)^2 < (6*h)^2 := by
    nlinarith [sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (w-u)]
  refine ⟨t.1,t.2.1,t.2.2,by nlinarith,?_,?_,?_⟩
  · nlinarith [sq_le_sq₀ hh.le hv.le |>.mpr t.2.1, sq_le_sq₀ hh.le hw.le |>.mpr t.2.2]
  · nlinarith [sq_le_sq₀ hh.le hu.le |>.mpr t.1, sq_le_sq₀ hh.le hw.le |>.mpr t.2.2]
  · nlinarith [sq_le_sq₀ hh.le hu.le |>.mpr t.1, sq_le_sq₀ hh.le hv.le |>.mpr t.2.1]

private lemma turn (eq : u^2+v^2+w^2=N) (hd : (u+v+w)%3=0) :
    ∃ x y z : ℤ, x^2+y^2+z^2=N ∧ 3*x = 2*v+2*w-u ∧
      3*y = 2*w+2*u-v ∧ 3*z = 2*u+2*v-w := by
  let t := (u+v+w)/3
  have ht : u+v+w=3*t := by dsimp [t]; omega
  refine ⟨2*t-u,2*t-v,2*t-w,?_,by omega,by omega,by omega⟩
  nlinarith only [eq,congrArg (fun a : ℤ => 4*t*a) ht]

private lemma same (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hd : u%3=0) (he : (u+v+w)%3=0) :
    3*h ≤ 2*u+v-2*w ∧ 3*h ≤ 2*u+w-2*v ∧ 2*h < u ∧ v < 2*h ∧ w < 2*h := by
  have hl := limits H eq hu hv hw
  obtain ⟨x,y,z,ex,hx,hy,hz⟩ := turn (u:= -u) (v:=v) (w:=w)
    (N:=N) (by simpa using eq) (by omega)
  have ha := both H ex
  have hh := H.pos
  have t := abs_cases y
  have t' := abs_cases z
  obtain ⟨a,b,c,ea,ha',hb',hc'⟩ := turn eq he
  have hp := both H ea
  have t1 := abs_cases a
  have t2 := abs_cases b
  have t3 := abs_cases c
  omega

private lemma no_same (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hd : u%3=0) (he : (u+v+w)%3=0) : False := by
  have hl := limits H eq hu hv hw
  have high := same H eq hu hv hw hd he
  obtain ⟨x,y,z,ex,hx,hy,hz⟩ := turn eq he
  have hh := H.pos
  have hxyz : 0 < x ∧ 0 < y ∧ 0 < z := by omega
  have hs : (x+y+z)%3=0 := by omega
  rcases one_zero H ex with h0 | h0 | h0
  · have r := same H ex hxyz.1 hxyz.2.1 hxyz.2.2 h0 hs
    omega
  · have r := same H (u:=y) (v:=x) (w:=z) (by linarith)
      hxyz.2.1 hxyz.1 hxyz.2.2 h0 (by omega)
    omega
  · have r := same H (u:=z) (v:=x) (w:=y) (by linarith)
      hxyz.2.2 hxyz.1 hxyz.2.1 h0 (by omega)
    omega


private lemma opp (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hd : u%3=0) :
    (v-w)%3=0 := by
  have ev : N%3=2 := H.mod3
  rw [← eq, Int.add_emod, Int.add_emod (u^2) (v^2), sq, sq, sq, Int.mul_emod u,
    Int.mul_emod v, Int.mul_emod w, hd] at ev
  have alt : (v-w)%3=0 ∨ (u+v+w)%3=0 := by
    have hvm := Int.emod_nonneg v (by decide : (3:ℤ) ≠ 0)
    have hwm := Int.emod_nonneg w (by decide : (3:ℤ) ≠ 0)
    have hvb := Int.emod_lt_of_pos v (by decide : (0:ℤ) < 3)
    have hwb := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 3)
    have hx : v%3=0 ∨ v%3=1 ∨ v%3=2 := by omega
    have hy : w%3=0 ∨ w%3=1 ∨ w%3=2 := by omega
    rcases hx with a|a|a <;> rcases hy with b|b|b <;> rw [a,b] at ev <;> omega
  exact alt.resolve_right (no_same H eq hu hv hw hd)

private lemma high (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hd : u%3=0) :
    3*h ≤ u ∨ 3*h ≤ v ∨ 3*h ≤ w := by
  have hvw := opp H eq hu hv hw hd
  obtain ⟨x,y,z,ex,hx,hy,hz⟩ := turn (u:=u) (v:=v) (w:=-w)
    (N:=N) (by simpa using eq) (by omega)
  obtain ⟨a,b,c,ea,ha,hb,hc⟩ := turn (u:=u) (v:=-v) (w:=w)
    (N:=N) (by simpa using eq) (by omega)
  have hx' := H.band _ _ _ ex
  have ha' := H.band _ _ _ ea
  have tx := abs_cases x
  have ta := abs_cases a
  have hl := limits H eq hu hv hw
  omega

private lemma high_any (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    3*h ≤ u ∨ 3*h ≤ v ∨ 3*h ≤ w := by
  rcases one_zero H eq with h0 | h0 | h0
  · exact high H eq hu hv hw h0
  · have := high H (u:=v) (v:=u) (w:=w) (by linarith) hv hu hw h0
    omega
  · have := high H (u:=w) (v:=v) (w:=u) (by linarith) hw hv hu h0
    omega

private lemma not_big_last (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hd : u%3=0) :
    w < 3*h := by
  have hvw := opp H eq hu hv hw hd
  have hl := limits H eq hu hv hw
  have hh := H.pos
  by_contra! hbad
  obtain ⟨x,y,z,ex,hx,hy,hz⟩ := turn (u:=u) (v:=v) (w:=-w)
    (N:=N) (by simpa using eq) (by omega)
  have high' := high_any H (u:=-x) (v:=-y) (w:=z) (by simpa using ex)
    (by omega) (by omega) (by omega)
  omega

private lemma big (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hd : u%3=0) :
    3*h ≤ u := by
  have lw := not_big_last H eq hu hv hw hd
  have lv := not_big_last H (u:=u) (v:=w) (w:=v) (by linarith) hu hw hv hd
  have ht := high H eq hu hv hw hd
  omega

private lemma step (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hd : u%3=0) :
    ∃ x y z : ℤ, x^2+y^2+z^2=N ∧ 0<x ∧ 0<y ∧ 0<z ∧ x%3=0 ∧
      3*(y-z) = -u-v+4*w := by
  have hvw := opp H eq hu hv hw hd
  have hl := limits H eq hu hv hw
  have hh := H.pos
  have hb := big H eq hu hv hw hd
  obtain ⟨i,j,l,ex,hi,hj,hl'⟩ := turn (u:=u) (v:=v) (w:=-w)
    (N:=N) (by simpa using eq) (by omega)
  have he : l^2+(-i)^2+j^2=N := by nlinarith
  have hg : 0 < l ∧ 0 < -i ∧ 0 < j := by omega
  refine ⟨l,-i,j,he,hg.1,hg.2.1,hg.2.2,?_,by omega⟩
  rcases one_zero H he with h0 | h0 | h0
  · exact h0
  · have := big H (u:=-i) (v:=l) (w:=j) (by linarith) hg.2.1 hg.1 hg.2.2 h0
    omega
  · have := big H (u:=j) (v:=l) (w:=-i) (by linarith) hg.2.2 hg.1 hg.2.1 h0
    omega


private lemma deep (H : Tight N h) (k : ℕ) :
    ∀ u v w : ℤ, u^2+v^2+w^2=N → 0<u → 0<v → 0<w → u%3=0 →
      (3:ℤ)^k ∣ v-w := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro u v w eq hu hv hw hd
    obtain ⟨t,ht⟩ := ih u v w eq hu hv hw hd
    obtain ⟨x,y,z,ex,hx,hy,hz,h3,he⟩ := step H eq hu hv hw hd
    obtain ⟨a,b,c,ea,ha,hb,hc,h3',he'⟩ := step H (u:=u) (v:=w) (w:=v)
      (by linarith) hu hw hv hd
    obtain ⟨r,hr⟩ := ih x y z ex hx hy hz h3
    obtain ⟨s,hs⟩ := ih a b c ea ha hb hc h3'
    have hmul : (3:ℤ)^k * (3*(s-r)) = 3^k * (5*t) := by
      nlinarith only [he,he',ht,hr,hs]
    have eqt : 3*(s-r) = 5*t := mul_left_cancel₀ (by positivity : (3:ℤ)^k ≠ 0) hmul
    refine ⟨t/3,?_⟩
    rw [ht,pow_succ,mul_assoc,show 3*(t/3)=t by omega]

private lemma axis_pos (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hd : u%3=0) :
    v=w := by
  let k := (v-w).natAbs
  have hle : k < 3^k := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
  have hdv := Int.natAbs_dvd_natAbs.mpr (deep H k u v w eq hu hv hw hd)
  rw [Int.natAbs_pow] at hdv
  by_contra hne
  exact hle.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hdv)

private lemma axis_first (H : Tight N h) (eq : u^2+v^2+w^2=N)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hd : u%3=0) :
    N=11*v^2 ∧ v∣u ∧ v∣w := by
  have h1 := axis_pos H eq hu hv hw hd
  obtain ⟨x,y,z,ex,hx,hy,hz,h3,he⟩ := step H eq hu hv hw hd
  have h2 := axis_pos H ex hx hy hz h3
  have h3' : u = 3*v := by omega
  exact ⟨by rw [h3',←h1] at eq; nlinarith only [eq],⟨3,by omega⟩,by rw [h1]⟩

private lemma strip_abs {t x : ℤ} (hd : t ∣ |x|) : t ∣ x := by
  rcases le_total 0 x with hx | hx
  · rwa [abs_of_nonneg hx] at hd
  · rwa [abs_of_nonpos hx, dvd_neg] at hd

theorem axis (N h : ℤ) (H : Tight N h) :
    ∀ x y z : ℤ, x^2+y^2+z^2=N → ∃ t : ℤ, 0<t ∧ N=11*t^2 ∧ t∣x ∧ t∣y ∧ t∣z := by
  intro x y z eq
  have hh := H.pos
  have hx := both H eq
  have hp : 0 < |x| ∧ 0 < |y| ∧ 0 < |z| := by omega
  have e : |x|^2+|y|^2+|z|^2=N := by simpa only [sq_abs] using eq
  rcases one_zero H e with h0 | h0 | h0
  · obtain ⟨ht,hu,hw⟩ := axis_first H e hp.1 hp.2.1 hp.2.2 h0
    exact ⟨|y|,hp.2.1,ht,strip_abs hu,strip_abs dvd_rfl,strip_abs hw⟩
  · obtain ⟨ht,hu,hw⟩ := axis_first H (u:= |y|) (v:= |x|) (w:= |z|)
      (by linarith) hp.2.1 hp.1 hp.2.2 h0
    exact ⟨|x|,hp.1,ht,strip_abs dvd_rfl,strip_abs hu,strip_abs hw⟩
  · obtain ⟨ht,hu,hw⟩ := axis_first H (u:= |z|) (v:= |x|) (w:= |y|)
      (by linarith) hp.2.2 hp.1 hp.2.1 h0
    exact ⟨|x|,hp.1,ht,strip_abs dvd_rfl,strip_abs hw,strip_abs hu⟩

end Axis11

namespace NonAxial

private lemma split_four {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, a^2+b^2+c^2+d^2 = p ∧ 0 < a^2+b^2 ∧ a^2+b^2 < p := by
  obtain ⟨a,b,c,d,h⟩ := hp.sum_four_squares
  have ne (t : ℕ) : t^2 ≠ p := fun e => hp.not_isSquare ⟨t,by rw [← e,sq]⟩
  by_cases h1 : 0 < a^2+b^2 ∧ a^2+b^2 < p
  · exact ⟨a,b,c,d,h,h1⟩
  exact ⟨a,c,b,d,by omega, by have := ne b; have := ne d; omega,
    by have := ne a; have := ne c; omega⟩

private lemma prime_case {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ A B C : ℤ, A^2+B^2+C^2 = 11*(p:ℤ)^2 ∧ ¬ (p:ℤ) ∣ A := by
  obtain ⟨a,b,c,d,h,lo,hi⟩ := split_four hp
  have eq : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2 = p := by exact_mod_cast h
  let X := (a:ℤ)^2+(b:ℤ)^2-(c:ℤ)^2-(d:ℤ)^2
  let Y := 6*((b:ℤ)*c-(a:ℤ)*d)+2*((b:ℤ)*d+(a:ℤ)*c)
  have good : ¬ (p:ℤ) ∣ X+Y ∨ ¬ (p:ℤ) ∣ -X+Y := by
    by_contra! both
    have dv : (p:ℤ) ∣ 4*((a:ℤ)^2+(b:ℤ)^2) := by
      have e : 4*((a:ℤ)^2+(b:ℤ)^2) = X+Y-(-X+Y)+2*p := by
        dsimp only [X]
        linear_combination 2*eq
      rw [e]
      exact dvd_add (dvd_sub both.1 both.2) (dvd_mul_left _ _)
    have dv' : p ∣ 2^2*(a^2+b^2) := by
      norm_num
      exact_mod_cast dv
    have hno : ¬p ∣ 2^2 := fun hd => by
      have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
      rw [h2] at ho
      exact (by decide : ¬ Odd (2:ℕ)) ho
    exact hi.not_ge (Nat.le_of_dvd lo ((hp.dvd_mul.mp dv').resolve_left hno))
  obtain ⟨t,ht,hnd⟩ : ∃ t : ℤ, t^2=1 ∧ ¬ (p:ℤ) ∣ t*X+Y := by
    rcases good with h|h
    · exact ⟨1,by norm_num,by simpa using h⟩
    · exact ⟨-1,by norm_num,by simpa using h⟩
  let B := 2*((b:ℤ)*c+(a:ℤ)*d)*t + 3*((a:ℤ)^2-(b:ℤ)^2+(c:ℤ)^2-(d:ℤ)^2) +
    2*((c:ℤ)*d-(a:ℤ)*b)
  let C := 2*((b:ℤ)*d-(a:ℤ)*c)*t + 6*((c:ℤ)*d+(a:ℤ)*b) +
    ((a:ℤ)^2-(b:ℤ)^2-(c:ℤ)^2+(d:ℤ)^2)
  refine ⟨t*X+Y,B,C,?_,hnd⟩
  calc
    _ = (t^2+10)*((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2)^2 := by dsimp only [X,Y,B,C]; ring
    _ = _ := by rw [eq,ht];norm_num

theorem exists_nonaxial (x : ℕ) (hx : 1 < x) (ho : Odd x) :
    ∃ A B C : ℤ, A^2+B^2+C^2 = 11*(x:ℤ)^2 ∧ ¬ (x:ℤ) ∣ A := by
  obtain ⟨p,hp,y,hy⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  have hpodd : Odd p := by
    rw [hy] at ho
    exact (Nat.odd_mul.mp ho).1
  have hypos : 0 < y := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hy;omega)
  obtain ⟨A,B,C,he,hd⟩ := prime_case hp hpodd
  refine ⟨A*y,B*y,C*y,?_,?_⟩
  · rw [hy,Nat.cast_mul]
    linear_combination (y:ℤ)^2*he
  · intro h
    obtain ⟨z,hz⟩ := h
    rw [hy,Nat.cast_mul] at hz
    exact hd ⟨z,mul_right_cancel₀ (by positivity : (y:ℤ) ≠ 0) (by rw [hz];ring)⟩

end NonAxial

namespace Axis11
open OMA.S_oeis_a375204

theorem upper_mod_three
    (axis : ∀ (N h : ℤ), Tight N h → ∀ x y z : ℤ, x^2+y^2+z^2=N →
      ∃ t : ℤ, 0<t ∧ N=11*t^2 ∧ t∣x ∧ t∣y ∧ t∣z)
    (n : ℕ) (hn : 11<n) (h4 : ¬4∣n) (h3 : n%3=2) :
    12*(a n).toNat^2 ≤ n := by
  classical
  by_cases hs : ∃ x : ℕ, ∃ y z : ℤ, (n : ℤ) = (x : ℤ)^2+y^2+z^2
  · simp only [a,dif_pos hs,Int.toNat_natCast]
    by_contra! hlt
    let h := Nat.find hs
    have hp : 0 < h := by
      by_contra! he
      have hz : Nat.find hs = 0 := le_antisymm he (Nat.zero_le _)
      rw [hz] at hlt
      norm_num at hlt
    have tight : Tight (n : ℤ) (h : ℤ) := by
      refine ⟨by exact_mod_cast hp,by omega,by exact_mod_cast hlt,?_⟩
      intro x y z hx
      have hm : h ≤ x.natAbs := Nat.find_min' hs ⟨y,z,by
        rw [Int.natCast_natAbs,sq_abs]; exact hx.symm⟩
      rw [← Int.natCast_natAbs]
      exact_mod_cast hm
    obtain ⟨y,z,hy⟩ := Nat.find_spec hs
    obtain ⟨u,hu,he,-⟩ := axis n h tight h y z hy.symm
    let T := u.toNat
    have hT : (T:ℤ)=u := Int.toNat_of_nonneg hu.le
    have hnT : n=11*T^2 := by
      have : (n:ℤ)=11*(T:ℤ)^2 := by rw [hT];exact he
      exact_mod_cast this
    have ht : 1 < T := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    have oddT : Odd T := by
      rcases Nat.even_or_odd T with ⟨w,hw⟩ | ho
      · apply False.elim
        apply h4
        exact ⟨11*w^2,by rw [hnT,hw];ring⟩
      · exact ho
    obtain ⟨x',y',z',hr,hnd⟩ := NonAxial.exists_nonaxial T ht oddT
    have he' : x'^2+y'^2+z'^2=(n:ℤ) := by rw [hr,hT];exact he.symm
    obtain ⟨v,hv,hv2,dv,-⟩ := axis n h tight x' y' z' he'
    have ve : v=u := by nlinarith
    rw [ve] at dv
    exact hnd (hT.symm ▸ dv)
  · simp [a,hs]

end Axis11

theorem OMA.solution : OMA.R_oeis_a375204_R2_H2_R2.H3 :=
  Axis11.upper_mod_three Axis11.axis
