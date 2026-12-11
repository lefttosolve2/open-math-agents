import OMAStatements.S_mo_395954
import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring

open OMA.S_mo_395954

namespace OMA.P_mo_395954

lemma amgm (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27*x*y*z ≤ (x+y+z)^3 ∧ (27*x*y*z = (x+y+z)^3 ↔ x=y ∧ y=z) := by
  let m := min x (min y z)
  have hm : 0 < m := lt_min hx (lt_min hy hz)
  have hmx : m ≤ x := min_le_left ..
  have hmy : m ≤ y := (min_le_right ..).trans (min_le_left ..)
  have hmz : m ≤ z := (min_le_right ..).trans (min_le_right ..)
  have hzero : (x-m)*(y-m)*(z-m)=0 := by
    rcases min_choice x (min y z) with h | h
    · change m = x at h; simp [h]
    · change m = min y z at h
      rcases min_choice y z with h' | h' <;> simp [h.trans h']
  have hsum : 0 ≤ x+y+z-3*m := by linarith
  have h₁ : 0 ≤ (x+y+z-3*m)^3 := by positivity
  have h₂ : 0 ≤ (x-y)^2+(y-z)^2+(z-x)^2 := by positivity
  have h₃ := mul_nonneg hm.le h₂
  have hid : 2*((x+y+z)^3-27*x*y*z) =
      2*(x+y+z-3*m)^3 + 9*(m*((x-y)^2+(y-z)^2+(z-x)^2)) := by
    linear_combination -54*hzero
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have hh : m*((x-y)^2+(y-z)^2+(z-x)^2)=0 := by linarith
    have he := (mul_eq_zero.mp hh).resolve_left hm.ne'
    constructor <;> nlinarith only [he, sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
  · rintro ⟨rfl,rfl⟩; ring

lemma box (a b c A : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hA : 0<A)
    (hS : boxSurface a b c ≤ A) :
    (boxVolume a b c)^2 ≤ (A/6)^3 ∧ ((boxVolume a b c)^2 = (A/6)^3 ↔
      a=Real.sqrt (A/6) ∧ b=Real.sqrt (A/6) ∧ c=Real.sqrt (A/6)) := by
  unfold boxSurface at hS
  unfold boxVolume
  have h := amgm (a*b) (b*c) (c*a) (by positivity) (by positivity) (by positivity)
  have ht : (a*b+b*c+c*a)/3 ≤ A/6 := by linarith
  have ht0 : 0 ≤ (a*b+b*c+c*a)/3 := by positivity
  have hp := pow_le_pow_left₀ ht0 ht 3
  have hv : (a*b*c)^2 ≤ ((a*b+b*c+c*a)/3)^3 := by nlinarith only [h.1]
  refine ⟨hv.trans hp, ?_⟩
  constructor
  · intro he
    have he' : (a*b*c)^2 = ((a*b+b*c+c*a)/3)^3 := by linarith
    have ⟨h₁,h₂⟩ := h.2.mp (by nlinarith only [he'])
    have hac : a=c := mul_right_cancel₀ hb.ne' (by linarith only [h₁])
    have hba : b=a := mul_right_cancel₀ hc.ne' (by linarith only [h₂])
    have hq := (pow_left_inj₀ ht0 (by positivity : 0 ≤ A/6) (by decide : (3:ℕ) ≠ 0)).mp (by linarith only [he,he'])
    have haa : a^2=A/6 := by rw [← hac,hba] at hq; nlinarith only [hq]
    have hs : a=Real.sqrt (A/6) := (sq_eq_sq₀ ha.le (Real.sqrt_nonneg _)).mp (haa.trans (Real.sq_sqrt (by positivity : 0 ≤ A/6)).symm)
    exact ⟨hs,hba.trans hs,hac.symm.trans hs⟩
  · rintro ⟨rfl,rfl,rfl⟩
    calc
      _ = ((Real.sqrt (A/6))^2)^3 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ A/6)]

lemma strip (a b c ε : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hε : 0<ε) :
    ∃ (w : ℝ) (N M : ℕ), 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧ c ≤ (N:ℝ)*w ∧ a ≤ (M:ℝ)*w ∧
      stripWrapArea a b w N M < boxSurface a b c + ε := by
  let k := 4*(a+b)+3
  have hk : 0 < k := by dsimp [k]; positivity
  let w := min 1 (ε/k)
  have hw : 0 < w := lt_min (by norm_num) (div_pos hε hk)
  have hw1 : w ≤ 1 := min_le_left ..
  have hwε : w*k ≤ ε := (le_div_iff₀ hk).mp (min_le_right ..)
  let N := ⌈c/w⌉₊
  let M := ⌈a/w⌉₊
  have hn : c ≤ (N:ℝ)*w := (div_le_iff₀ hw).mp (Nat.le_ceil _)
  have hm : a ≤ (M:ℝ)*w := (div_le_iff₀ hw).mp (Nat.le_ceil _)
  have hn' : (N:ℝ)*w < c+w := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hc.le hw.le)) hw
    rwa [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h
  have hm' : (M:ℝ)*w < a+w := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ha.le hw.le)) hw
    rwa [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h
  refine ⟨w,N,M,hw,Nat.one_le_ceil_iff.mpr (div_pos hc hw),Nat.one_le_ceil_iff.mpr (div_pos ha hw),hn,hm,?_⟩
  have h₁ := mul_lt_mul_of_pos_left hn' (show 0 < 2*(a+b) by positivity)
  have h₂ := mul_lt_mul_of_pos_left hm' (show 0 < 2*(b+w) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hw1 hw.le
  dsimp [k] at hwε
  unfold stripWrapArea boxSurface
  nlinarith only [h₁,h₂,h₃,hwε,hw]

lemma cube (A ε : ℝ) (hA : 0<A) (hε : 0<ε) :
    ∃ (s w : ℝ) (N M : ℕ), 0 < s ∧ 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
      s ≤ (N:ℝ)*w ∧ s ≤ (M:ℝ)*w ∧ stripWrapArea s s w N M ≤ A ∧
      (A/6)*Real.sqrt (A/6)-ε < boxVolume s s s := by
  let t := Real.sqrt (A/6)
  have ht : 0<t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t^2=A/6 := Real.sq_sqrt (by positivity)
  let k := 3*t^2+1
  have hk : 0<k := by dsimp [k]; positivity
  let d := min (t/2) (ε/k)
  have hd : 0<d := lt_min (by positivity) (div_pos hε hk)
  have hd1 : d ≤ t/2 := min_le_left ..
  have hd2 : d*k ≤ ε := (le_div_iff₀ hk).mp (min_le_right ..)
  let s := t-d
  have hs : 0<s := by dsimp [s]; linarith
  have hst : s<t := by dsimp [s]; linarith
  have hsurf : boxSurface s s s < A := by
    have h := pow_lt_pow_left₀ hst hs.le (by decide : (2:ℕ) ≠ 0)
    unfold boxSurface; nlinarith only [h,ht2]
  obtain ⟨w,N,M,hw,hN,hM,hn,hm,harea⟩ := strip s s s (A-boxSurface s s s) hs hs hs (sub_pos.mpr hsurf)
  refine ⟨s,w,N,M,hs,hw,hN,hM,hn,hm,by linarith,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hst.le ht.le
  have h₂ := pow_le_pow_left₀ hs.le hst.le 2
  have h₃ := mul_le_mul_of_nonneg_left (show t^2+t*s+s^2 ≤ 3*t^2 by nlinarith only [h₁,h₂]) hd.le
  have hid : t^3-s^3 = d*(t^2+t*s+s^2) := by dsimp [s]; ring
  change (A/6)*t-ε < s*s*s
  dsimp [k] at hd2
  rw [← ht2]
  nlinarith only [h₃,hid,hd2,hd]

lemma center (a b c u v w : ℝ) (h : IsTriangle a b c)
    (he : a*u+b*v+c*w = 2*heronArea a b c) :
    min u (min v w) ≤ inradius a b c ∧ (min u (min v w)=inradius a b c ↔
      u=inradius a b c ∧ v=inradius a b c ∧ w=inradius a b c) := by
  rcases h with ⟨ha,hb,hc,_,_,_⟩
  let r := inradius a b c
  have hr : a*r+b*r+c*r = 2*heronArea a b c := by
    dsimp [r,inradius,semiperimeter]; field_simp
  let m := min u (min v w)
  have hu : m ≤ u := min_le_left ..
  have hv : m ≤ v := (min_le_right ..).trans (min_le_left ..)
  have hw : m ≤ w := (min_le_right ..).trans (min_le_right ..)
  have h₁ := mul_le_mul_of_nonneg_left hu ha.le
  have h₂ := mul_le_mul_of_nonneg_left hv hb.le
  have h₃ := mul_le_mul_of_nonneg_left hw hc.le
  have hmr : m ≤ r := by
    by_contra! h
    have h₄ := mul_pos (show 0<a+b+c by positivity) (sub_pos.mpr h)
    nlinarith only [h₁,h₂,h₃,he,hr,h₄]
  refine ⟨hmr,?_⟩
  constructor
  · intro h
    change m=r at h
    rw [h] at h₁ h₂ h₃
    have h₄ : a*u=a*r := by linarith only [h₁,h₂,h₃,he,hr]
    have h₅ : b*v=b*r := by linarith only [h₁,h₂,h₃,he,hr]
    have h₆ : c*w=c*r := by linarith only [h₁,h₂,h₃,he,hr]
    exact ⟨mul_left_cancel₀ ha.ne' h₄,mul_left_cancel₀ hb.ne' h₅,mul_left_cancel₀ hc.ne' h₆⟩
  · rintro ⟨hu,hv,hw⟩; rw [hu,hv,hw,min_self,min_self]

lemma triData (a b c : ℝ) (h : IsTriangle a b c) :
    0 < semiperimeter a b c ∧ 0 < heronArea a b c ∧
    (heronArea a b c)^2 = semiperimeter a b c*(semiperimeter a b c-a)*(semiperimeter a b c-b)*(semiperimeter a b c-c) := by
  rcases h with ⟨ha,hb,hc,h₁,h₂,h₃⟩
  have hs : 0 < semiperimeter a b c := by unfold semiperimeter; positivity
  have hx : 0 < semiperimeter a b c-a := by unfold semiperimeter; linarith
  have hy : 0 < semiperimeter a b c-b := by unfold semiperimeter; linarith
  have hz : 0 < semiperimeter a b c-c := by unfold semiperimeter; linarith
  exact ⟨hs,Real.sqrt_pos.2 (by positivity),Real.sq_sqrt (by positivity)⟩

lemma gap (a b c : ℝ) (h : IsTriangle a b c) :
    3*Real.sqrt 3*(inradius a b c)^2 ≤ heronArea a b c ∧
      (3*Real.sqrt 3*(inradius a b c)^2 = heronArea a b c ↔ a=b ∧ b=c) := by
  obtain ⟨hs,hD,hD2⟩ := triData a b c h
  set s := semiperimeter a b c
  set D := heronArea a b c
  have hsdef : s=(a+b+c)/2 := rfl
  rcases h with ⟨ha,hb,hc,h₁,h₂,h₃⟩
  have hsxyz : (s-a)+(s-b)+(s-c)=s := by linarith
  have hgm := amgm (s-a) (s-b) (s-c) (by linarith) (by linarith) (by linarith)
  rw [hsxyz] at hgm
  have hgm' : 27*D^2 ≤ s^4 := by
    have hh := mul_le_mul_of_nonneg_left hgm.1 hs.le
    nlinarith only [hh,hD2]
  let k := 3*Real.sqrt 3
  have hk : 0<k := by dsimp [k]; positivity
  have hk2 : k^2=27 := by dsimp [k]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hsq : (k*D)^2 ≤ (s^2)^2 := by rw [mul_pow,hk2]; nlinarith only [hgm']
  have hbound := (sq_le_sq₀ (show 0 ≤ k*D by positivity) (sq_nonneg s)).mp hsq
  change k*(D/s)^2 ≤ D ∧ (k*(D/s)^2=D ↔ a=b ∧ b=c)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (show 0 < s^2 by positivity), div_eq_iff (show s^2 ≠ 0 by positivity)]
  refine ⟨by nlinarith only [mul_le_mul_of_nonneg_right hbound hD.le],?_⟩
  constructor
  · intro h
    have hh : k*D=s^2 := mul_right_cancel₀ hD.ne' (by nlinarith only [h])
    have hh' := congrArg (fun t : ℝ => t^2) hh
    have hpow : 27*D^2=s^4 := by rw [mul_pow,hk2] at hh'; nlinarith only [hh']
    have hrel : 27*(s-a)*(s-b)*(s-c)=s^3 := mul_left_cancel₀ hs.ne' (by nlinarith only [hpow,hD2])
    obtain ⟨hab,hbc⟩ := hgm.2.mp hrel
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hab,hbc⟩
    have hrel := hgm.2.mpr ⟨by linarith,by linarith⟩
    have hh := congrArg (fun t : ℝ => s*t) hrel
    have hpow : (k*D)^2=(s^2)^2 := by rw [mul_pow,hk2]; nlinarith only [hh,hD2]
    have h := (sq_eq_sq₀ (show 0 ≤ k*D by positivity) (sq_nonneg s)).mp hpow
    nlinarith only [congrArg (fun t : ℝ => D*t) h]

lemma skinny (M : ℝ) (hM : 0<M) : ∃ a b c : ℝ, IsTriangle a b c ∧
    M*(inradius a b c)^2 < heronArea a b c := by
  let x := 1/(M^2+1)
  have hx : 0<x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := (div_le_iff₀ (by positivity : 0 < M^2+1)).mpr (by nlinarith [sq_nonneg M])
  have hxx : x*(M^2+1)=1 := by dsimp [x]; field_simp
  have h : IsTriangle 2 (1+x) (1+x) := by unfold IsTriangle; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨2,1+x,1+x,h,?_⟩
  obtain ⟨hs,hD,hD2⟩ := triData 2 (1+x) (1+x) h
  set s := semiperimeter 2 (1+x) (1+x)
  set D := heronArea 2 (1+x) (1+x)
  have hsx : s=2+x := by dsimp [s,semiperimeter]; ring
  have hDx : D^2=(2+x)*x := by rw [hsx] at hD2; nlinarith only [hD2]
  have hmul := mul_le_mul_of_nonneg_right (show 2+x ≤ 3 by linarith) hx.le
  have hmul' := mul_le_mul_of_nonneg_left (show D^2 ≤ 3*x by linarith) (sq_nonneg M)
  have hs2 : 4 ≤ s^2 := by rw [hsx]; nlinarith [sq_nonneg x]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hs2 2
  have hb : (M*D)^2 < (s^2)^2 := by nlinarith only [hmul',hxx,hx,hpow]
  have hb' := (sq_lt_sq₀ (show 0 ≤ M*D by positivity) (sq_nonneg s)).mp hb
  change M*(D/s)^2 < D
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (show 0 < s^2 by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right hb' hD]

end OMA.P_mo_395954

open OMA.P_mo_395954

theorem OMA.solution : type_of% @OMA.S_mo_395954.main := by
  refine ⟨box,⟨?_,?_,?_⟩,⟨strip,cube⟩,?_,⟨gap,skinny⟩⟩
  · nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · intro x y h
    unfold inCubeNet at h
    unfold inTiltedSquare
    rcases h with ⟨h₁,h₂⟩ | (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩) | (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩) <;> linarith
  · intro u v hu hv
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
    rcases le_total |v| |u| with h | h
    · rcases le_total 0 u with h' | h'
      · left; unfold inCubeNet; right; right; left
        rw [abs_of_nonneg (by linarith : 0 ≤ 2-u)]
        rw [abs_of_nonneg h'] at h
        exact ⟨by linarith,by linarith,by linarith⟩
      · right; left; unfold inCubeNet; right; right; left
        rw [abs_of_nonpos (by linarith : -2-u ≤ 0)]
        rw [abs_of_nonpos h'] at h
        exact ⟨by linarith,by linarith,by linarith⟩
    · rcases le_total 0 v with h' | h'
      · right; right; left; unfold inCubeNet; right; right; right
        rw [abs_of_nonneg (by linarith : 0 ≤ 2-v)]
        rw [abs_of_nonneg h'] at h
        exact ⟨by linarith,by linarith,by linarith⟩
      · right; right; right; unfold inCubeNet; right; right; right
        rw [abs_of_nonpos (by linarith : -2-v ≤ 0)]
        rw [abs_of_nonpos h'] at h
        exact ⟨by linarith,by linarith,by linarith⟩
  · intro a b c u v w h _ _ _ he
    exact center a b c u v w h he
