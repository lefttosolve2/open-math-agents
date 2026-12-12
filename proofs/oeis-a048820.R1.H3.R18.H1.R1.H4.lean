import OMAReductions.R_oeis_a048820_R1_H3_R18_H1_R1
/-! Directed rational interval covers and quantitative fixed-point separation. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.RunGrowth
end MinkowskiSeparation.RunGrowth
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiSeparation.Strong
end MinkowskiSeparation.Strong
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit

-- CapturedTuple
namespace CapturedTuple
open Set OMA.S_oeis_a048820
lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
  have low (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]; field_simp; ring
    simpa only [he] using hf.2.2.2.2 t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hf.1
  have mx := isMaxOn_iff.mp hm'
  have hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
    suffices h : f m ≤ 1 from fun x hx => (mx x hx).trans h
    by_cases hh : m ≤ 1 / 2
    · obtain ⟨t, ht, he⟩ := low m hm.1 hh
      linarith [mx t ht]
    · obtain ⟨t, ht, he⟩ := low (1 - m) (by linarith [hm.2]) (by linarith)
      have hmst := mx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [hf.2.2.2.1 m hm, hf.2.2.2.1 t ht]
  intro x hx
  have h1 := hle1 x hx
  have h2 := hle1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := hf.2.2.2.1 x hx
  exact ⟨by linarith, h1⟩
abbrev Cell := ℕ × ℕ × ℕ × ℕ × ℕ
def left (u : Cell) : Cell := ⟨u.1,u.2.1,u.1+u.2.2.1,u.2.1+u.2.2.2.1,2*u.2.2.2.2⟩
def right (u : Cell) : Cell := ⟨u.1+u.2.2.1,u.2.1+u.2.2.2.1,u.2.2.1,u.2.2.2.1,2*u.2.2.2.2+1⟩
def encodes (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (u : Cell) : Prop :=
  0<u.2.1 ∧ 0<u.2.2.2.1 ∧ u.1≤u.2.1 ∧ u.2.2.1≤u.2.2.2.1 ∧ u.1*u.2.2.2.1≤u.2.1*u.2.2.1 ∧
  ∃ z ∈ Icc (0:ℝ) 1,
    (1-z)*((u.1:ℝ)-x*u.2.1)+z*((u.2.2.1:ℝ)-x*u.2.2.2.1)=0 ∧
    (2:ℝ)^n*f x = u.2.2.2.2 + f z
theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (∃ t ∈ Icc (0:ℝ) 1, z*(1+t)=t ∧ 2*f z=f t) ∨
    (∃ t ∈ Icc (0:ℝ) 1, z*(2-t)=1 ∧ 2*f z=1+f t) := by
  have lower (v : ℝ) (h : v ∈ Icc (0:ℝ) (1/2)) :
      ∃ t ∈ Icc (0:ℝ) 1, v*(1+t)=t ∧ 2*f v=f t := by
    have hpos : 0<1-v := by linarith [h.2]
    let t := v/(1-v)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h.1 hpos.le,
      (div_le_one hpos).2 (by linarith [h.2])⟩
    have mult : t*(1-v)=v := div_mul_cancel₀ _ hpos.ne'
    have prod : v*(1+t)=t := by nlinarith
    have back : t/(1+t)=v := (div_eq_iff (by linarith [ht.1])).2 prod.symm
    have hv := hf.2.2.2.2 t ht
    rw [back] at hv
    exact ⟨t,ht,prod,by linarith⟩
  by_cases h : z≤1/2
  · exact Or.inl (lower z ⟨hz.1,h⟩)
  · obtain ⟨t,ht,prod,value⟩ := lower (1-z) ⟨by linarith [hz.2],by linarith⟩
    exact Or.inr ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,
      by nlinarith,by linarith [hf.2.2.2.1 z hz,hf.2.2.2.1 t ht]⟩
theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} {n : ℕ} {u : Cell} (h : encodes f x n u) :
    encodes f x (n+1) (left u) ∨ encodes f x (n+1) (right u) := by
  obtain ⟨hb,hd,ha,hc,ordered,z,hz,bal,value⟩ := h
  rcases splitParam f hf z hz with ⟨t,ht,prod,out⟩|⟨t,ht,prod,out⟩
  · left
    refine ⟨hb,by dsimp [left];omega,ha,Nat.add_le_add ha hc,?_,t,ht,?_,?_⟩
    · dsimp [left]; nlinarith
    · dsimp [left]; push_cast
      linear_combination (1+t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [left]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
  · right
    refine ⟨by dsimp [right];omega,hd,Nat.add_le_add ha hc,hc,?_,t,ht,?_,?_⟩
    · dsimp [right]; nlinarith
    · dsimp [right]; push_cast
      linear_combination (2-t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [right]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
    (h : encodes f x n u) : (u.1:ℝ) ≤ x*u.2.1 ∧ x*u.2.2.2.1 ≤ u.2.2.1 := by
  obtain ⟨hb,hd,_,_,order,z,hz,eq,_⟩ := h
  have bp : 0 < (u.2.1:ℝ) := by exact_mod_cast hb
  have dp : 0 < (u.2.2.2.1:ℝ) := by exact_mod_cast hd
  have ord : (u.1:ℝ)*u.2.2.2.1 ≤ (u.2.1:ℝ)*u.2.2.1 := by exact_mod_cast order
  let l : ℝ := u.1-x*u.2.1
  let r : ℝ := u.2.2.1-x*u.2.2.2.1
  have ord' : u.2.2.2.1*l ≤ u.2.1*r := by dsimp [l,r]; nlinarith
  have avg : (1-z)*l+z*r=0 := eq
  have z0 := hz.1
  have z1 := hz.2
  constructor
  · by_contra! lt
    have lp : 0<l := sub_pos.mpr lt
    have rp : 0<r := pos_of_mul_pos_right ((mul_pos dp lp).trans_le ord') bp.le
    by_cases zero : z=0
    · subst z; simp at avg; linarith
    · nlinarith [mul_pos (lt_of_le_of_ne z0 (Ne.symm zero)) rp, mul_nonneg (sub_nonneg.mpr z1) lp.le]
  · by_contra! lt
    have rn : r<0 := sub_neg.mpr lt
    have ln : l<0 := neg_of_mul_neg_right (ord'.trans_lt (mul_neg_of_pos_of_neg bp rn)) dp.le
    by_cases one : z=1
    · subst z; simp at avg; linarith
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne z1 one)) ln,
        mul_nonpos_of_nonneg_of_nonpos z0 rn.le]
end CapturedTuple

-- DyadicMesh
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
def cell (n j : ℕ) : CapturedTuple.Cell :=
  ((vertex n j).1,(vertex n j).2,(vertex n (j+1)).1,(vertex n (j+1)).2,j)
theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
  have id : 2*j+1+1=2*(j+1) := by omega
  simp [cell,CapturedTuple.right,even_vertex,odd_vertex,id,add]
theorem cover {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,CapturedTuple.encodes f x n (cell n j) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,by
      change CapturedTuple.encodes f x 0 (0,1,1,1,0)
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨j,lt,enc⟩:=ih
    rcases CapturedTuple.refineCell hf enc with lo|hi
    · exact ⟨2*j,by rw [pow_succ];omega,left_child n j ▸ lo⟩
    · exact ⟨2*j+1,by rw [pow_succ];omega,right_child n j ▸ hi⟩
theorem positive (n j : ℕ) : 0<(vertex n j).2 := by
  induction n generalizing j with
  | zero=>simp [vertex];split <;> decide
  | succ n ih=>
    rw [vertex];split
    · exact ih _
    · exact add_pos (ih _) (ih _)
theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]
noncomputable def point (n j : ℕ) : ℝ := (vertex n j).1/(vertex n j).2
theorem width (n j : ℕ) (lt : j<2^n) :
    point n (j+1)-point n j=1/((vertex n j).2*(vertex n (j+1)).2:ℝ) := by
  have h : ((vertex n j).2:ℝ)*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by exact_mod_cast oriented n j lt
  have a : ((vertex n j).2:ℝ)≠0 := by exact_mod_cast (positive n j).ne'
  have b : ((vertex n (j+1)).2:ℝ)≠0 := by exact_mod_cast (positive n (j+1)).ne'
  unfold point
  field_simp [a,b]
  linarith
theorem locate {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,point n j≤x ∧ x≤point n (j+1) ∧ (j:ℝ)≤(2:ℝ)^n*f x ∧ (2:ℝ)^n*f x≤j+1 := by
  obtain ⟨j,lt,enc⟩:=cover hf hx n
  obtain ⟨lo,hi⟩:=CapturedTuple.bounds enc
  obtain ⟨_,_,_,_,_,w,hw,_,e⟩:=enc
  obtain ⟨wl,wr⟩:=CapturedTuple.minkRange hf w hw
  change (2:ℝ)^n*f x=j+f w at e
  have bp : 0<((vertex n j).2:ℝ) := by exact_mod_cast positive n j
  have dp : 0<((vertex n (j+1)).2:ℝ) := by exact_mod_cast positive n (j+1)
  exact ⟨j,lt,(div_le_iff₀ bp).mpr lo,(le_div_iff₀ dp).mpr hi,by linarith,by linarith⟩
end MinkowskiLocalSlopes.Mesh

-- DyadicFiber
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem den_sum (n j : ℕ) (jb : j<2^n) : n+2≤(vertex n j).2+(vertex n (j+1)).2 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using jb
          subst j;decide
  | succ n ih=>
    have under : j/2<2^n := by rw [pow_succ] at jb;omega
    have prev:=ih (j/2) under
    have pl:=positive n (j/2)
    have pr:=positive n (j/2+1)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have z : j=2*(j/2) := by omega
      have z' : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) z').trans (odd_vertex n _),(congrArg (vertex (n+1)) z).trans (even_vertex n _)]
      dsimp [add];omega
    · have z : j=2*(j/2)+1 := by omega
      have z' : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) z').trans (even_vertex n _),(congrArg (vertex (n+1)) z).trans (odd_vertex n _)]
      dsimp [add];omega
theorem narrow (n j : ℕ) (jb : j<2^n) : point n (j+1)-point n j≤1/((n:ℝ)+1) := by
  have a:=positive n j
  have b:=positive n (j+1)
  have s:=den_sum n j jb
  have h : n+1≤(vertex n j).2*(vertex n (j+1)).2 := by
    have p:=Nat.zero_le (((vertex n j).2-1)*((vertex n (j+1)).2-1))
    have eq1 : (vertex n j).2=(vertex n j).2-1+1 := by omega
    have eq2 : (vertex n (j+1)).2=(vertex n (j+1)).2-1+1 := by omega
    calc
      n+1 ≤ ((vertex n j).2-1)+((vertex n (j+1)).2-1)+1 := by omega
      _ ≤ ((vertex n j).2-1+1)*((vertex n (j+1)).2-1+1) := by nlinarith only [p]
      _ = _ := congrArg₂ Nat.mul eq1.symm eq2.symm
  rw [width n j jb]
  gcongr
  exact_mod_cast h
theorem inherited (m k t : ℕ) : point (m+t) (2^t*k)=point m k := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have eq : 2^(t+1)*k=2*(2^t*k) := by ring
    change point (m+t+1) (2^(t+1)*k)=_
    rw [eq]
    simpa only [point,even_vertex] using ih
theorem dyadic_fiber {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (m k : ℕ) (val : f x=(k:ℝ)/2^m) : x=point m k := by
  have all (s : ℕ) : |x-point m k|≤1/((m+s:ℕ)+1:ℝ) := by
    obtain ⟨j,jb,low,hi,yl,yr⟩:=locate hf hx (m+s)
    have scale : (2:ℝ)^(m+s)*f x=(2^s*k:ℕ) := by rw [val,pow_add];push_cast;field_simp
    rw [scale] at yl yr
    have p : j≤2^s*k := by exact_mod_cast yl
    have q : 2^s*k≤j+1 := by exact_mod_cast yr
    have w:=narrow (m+s) j jb
    rw [←inherited m k s]
    rcases (show 2^s*k=j ∨ 2^s*k=j+1 by omega) with eq|eq
    · rw [eq,abs_of_nonneg (sub_nonneg.mpr low)];linarith
    · rw [eq,abs_of_nonpos (sub_nonpos.mpr hi)];linarith
  by_contra ne
  have pos : 0 < |x-point m k| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨s,lt⟩:=exists_nat_gt (1 / |x-point m k|)
  have sep:=(div_lt_iff₀ pos).mp lt
  have den : 0<((m+s:ℕ):ℝ)+1 := by positivity
  have small:=(le_div_iff₀ den).mp (all s)
  push_cast at small
  nlinarith only [small,sep,mul_nonneg (Nat.cast_nonneg m) pos.le,pos]
theorem small_denom (n j : ℕ) (lim : j≤2^(n+2)) : (vertex (n+2) j).2<2^(n+2) := by
  induction n generalizing j with
  | zero=>have hj : j≤4 := lim
          interval_cases j <;> decide
  | succ n ih=>
    have lim' : j≤2^(n+2)*2 := by simpa only [show n+1+2=n+2+1 by omega,pow_succ (n:=n+2)] using lim
    have a:=ih (j/2) (by omega)
    change (vertex (n+2+1) j).2<2^(n+2+1)
    rw [vertex,pow_succ]
    split
    · omega
    · rename_i h
      have b:=ih (j/2+1) (by omega)
      dsimp [add];omega
theorem no_dyadic_fixed {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ} (two : 2 ≤ m)
    (odd : k%2=1) (lim : k≤2^m) : f ((k:ℝ)/2^m)≠(k:ℝ)/2^m := by
  intro fixed
  have den : (0:ℝ)<2^m := by positivity
  have mem : (k:ℝ)/2^m∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one den).mpr (by exact_mod_cast lim)⟩
  have eq:=dyadic_fiber hf mem m k fixed
  have vp : (0:ℝ)<(vertex m k).2 := by exact_mod_cast positive m k
  have cross:= (div_eq_div_iff den.ne' vp.ne').mp eq
  have integral : k*(vertex m k).2=(vertex m k).1*2^m := by exact_mod_cast cross
  have cop : Nat.Coprime (2^m) k := (Nat.coprime_two_left.mpr (by exact Nat.odd_iff.mpr odd)).pow_left m
  have dvd : 2^m∣k*(vertex m k).2 := integral ▸ dvd_mul_left _ _
  have lead := Nat.le_of_dvd (positive m k) (cop.dvd_of_dvd_mul_left dvd)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le two
  have hi:=small_denom n k (by simpa only [Nat.add_comm n 2] using lim)
  rw [Nat.add_comm n 2] at hi
  omega
end MinkowskiLocalSlopes.Mesh.Orbit

-- SeparationMesh
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving Repr, DecidableEq
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
end MinkowskiSeparation

-- RationalOrbit
open private OMA.R_oeis_a048820_R1.right_branch from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
/-- Integer numerator and binary denominator exponent of the image of p/q. -/
def question (p q : ℕ) : ℕ×ℕ :=
  if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let d:=question p (q-p)
    (d.1,d.2+1)
  else
    let d:=question (2*p-q) p
    (2^d.2+d.1,d.2+1)
termination_by q
decreasing_by all_goals omega
noncomputable def dyad (v : ℕ×ℕ) : ℝ := (v.1:ℝ)/2^v.2
theorem question_eq {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (p q : ℕ) (qp : 0<q) (le : p≤q) :
    f ((p:ℝ)/q)=dyad (question p q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question]
    split
    · rename_i z;subst p
      simp [dyad,hf.2.1]
    split
    · rename_i l
      have e : p=q := by omega
      subst p
      simp [dyad,Nat.ne_of_gt qp,hf.2.2.1]
    rename_i pq
    have ppos : 0<p := by omega
    have pR : (0:ℝ)<p := by exact_mod_cast ppos
    have qR : (0:ℝ)<q := by exact_mod_cast qp
    split
    · rename_i lower
      have less : q-p<q := by omega
      have pos : 0<q-p := by omega
      have cast : ((q-p:ℕ):ℝ)=(q:ℝ)-p := Nat.cast_sub le
      have pqr : (0:ℝ)<q-p := sub_pos.mpr (by exact_mod_cast (show p<q by omega))
      let v:=(p:ℝ)/(q-p:ℕ)
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast (show p≤q-p by omega))⟩
      have domain : v/(1+v)=(p:ℝ)/q := by
        dsimp [v];rw [cast];field_simp [pqr.ne'];ring
      have left:=hf.2.2.2.2 v in_
      rw [domain] at left
      have u:=ih (q-p) less p pos (by omega)
      change f v=_ at u
      rw [left,u]
      dsimp [dyad]
      rw [pow_succ,div_div]
    · have other : 2*p-q≤p := by omega
      have fit : q≤2*p := by omega
      let v:=((2*p-q:ℕ):ℝ)/p
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one pR).mpr (by exact_mod_cast other)⟩
      have domain : 1/(2-v)=(p:ℝ)/q := by
        dsimp [v];rw [Nat.cast_sub fit,Nat.cast_mul,Nat.cast_ofNat]
        field_simp [pR.ne',qR.ne'] <;> ring <;> simp [qR.ne']
      have right:=(OMA.R_oeis_a048820_R1.right_branch hf in_).2
      rw [domain] at right
      have u:=ih p (by omega) _ ppos other
      change f v=_ at u
      rw [right,u]
      dsimp [dyad];push_cast
      rw [pow_succ]
      field_simp
end MinkowskiLocalSlopes.Mesh.Orbit

-- FareyHeightSeparation
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh
def insideFarey (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ (s.c:ℝ)
end MinkowskiSeparation.Bisection

-- MixedFareyGrowth
namespace MinkowskiSeparation.MixedGrowth
def pair (bits:ℕ→Bool):ℕ→ℕ×ℕ
  | 0=>(1,1)
  | n+1=>let p:=pair bits n
         if bits n then (p.1+p.2,p.2) else (p.1,p.1+p.2)
def height (bits:ℕ→Bool) (n:ℕ):=min (pair bits n).1 (pair bits n).2
theorem grow_coordinates (bits:ℕ→Bool):Monotone (fun n=>(pair bits n).1) ∧ Monotone (fun n=>(pair bits n).2):=by
  constructor <;> apply monotone_nat_of_le_succ <;> intro n <;> rw [pair] <;> split <;> simp
theorem height_mono (bits:ℕ→Bool):Monotone (height bits):=by
  obtain ⟨a,b⟩:=grow_coordinates bits
  intro x y le;exact min_le_min (a le) (b le)
theorem sum_growth (bits:ℕ→Bool) (n t:ℕ):
    (pair bits n).1+(pair bits n).2+t*height bits n≤(pair bits (n+t)).1+(pair bits (n+t)).2:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have low:=height_mono bits (show n≤n+t by omega)
    have a:=low.trans (min_le_left (pair bits (n+t)).1 (pair bits (n+t)).2)
    have b:=low.trans (min_le_right (pair bits (n+t)).1 (pair bits (n+t)).2)
    rw [←Nat.add_assoc,pair.eq_2,Nat.succ_mul]
    split <;> dsimp only <;> omega
def Mixed (bits:ℕ→Bool) (a b:ℕ):Prop:=∀ dir:Bool,∃ j:ℕ,a≤j ∧ j<b ∧ bits j=dir
theorem mixed_height {bits:ℕ→Bool} {a b:ℕ} (both:Mixed bits a b):
    max (pair bits a).1 (pair bits a).2 ≤ height bits b:=by
  obtain ⟨j,hj,jb,r⟩:=both true
  obtain ⟨k,hk,kb,l⟩:=both false
  obtain ⟨am,bm⟩:=grow_coordinates bits
  have aj:=am hj;have bj:=bm hj
  have ak:=am hk;have bk:=bm hk
  have ej:=am (show j+1≤b by omega)
  have ek:=bm (show k+1≤b by omega)
  change (pair bits (j+1)).1 ≤ (pair bits b).1 at ej
  change (pair bits (k+1)).2 ≤ (pair bits b).2 at ek
  rw [pair,if_pos r] at ej
  rw [pair,if_neg (by simp [l])] at ek
  dsimp only at *
  unfold height;omega
end MinkowskiSeparation.MixedGrowth

-- DyadicMixing
namespace MinkowskiSeparation.MixedGrowth
noncomputable def address (y:ℝ) (n:ℕ):ℕ:=⌊(2:ℝ)^n*y⌋₊
noncomputable def bit (y:ℝ) (n:ℕ):Bool:=decide (address y (n+1)≠2*address y n)
theorem cell_address {y:ℝ} (yp:0≤y) (n:ℕ):
    (address y n:ℝ)≤(2:ℝ)^n*y ∧ (2:ℝ)^n*y<(address y n:ℝ)+1:=
  ⟨Nat.floor_le (mul_nonneg (by positivity) yp),Nat.lt_floor_add_one _⟩
theorem address_succ {y:ℝ} (yp:0≤y) (n:ℕ):
    address y (n+1)=2*address y n+(if bit y n then 1 else 0):=by
  obtain ⟨l,r⟩:=cell_address yp n
  obtain ⟨a,b⟩:=cell_address yp (n+1)
  rw [pow_succ] at a b
  have lo:2*(address y n:ℝ)<(address y (n+1):ℝ)+1:=by linarith only [l,b]
  have hi:(address y (n+1):ℝ)<2*((address y n:ℝ)+1):=by linarith only [a,r]
  have x:2*address y n<address y (n+1)+1:=by exact_mod_cast lo
  have z:address y (n+1)<2*(address y n+1):=by exact_mod_cast hi
  unfold bit;split <;> simp only [decide_eq_true_eq,ne_eq,not_not] at * <;> omega
def sideIndex (i:ℕ) (side:Bool):ℕ:=if side then i+1 else i
theorem constant_word {y:ℝ} (yp:0≤y) (side:Bool) (n t:ℕ)
    (h:∀ j<t,bit y (n+j)=side):
    sideIndex (address y (n+t)) side=2^t*sideIndex (address y n) side:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have rec_:=address_succ yp (n+t)
    rw [h t (by omega)] at rec_
    have old:=ih (fun j less=>h j (by omega))
    rw [←Nat.add_assoc,rec_,pow_succ]
    cases side <;> simp only [sideIndex,Bool.false_eq_true,if_false,if_true,Nat.add_zero] at * <;> nlinarith only [old]
theorem near_edge {y:ℝ} (yp:0≤y) (n:ℕ) (side:Bool):
    |y-(sideIndex (address y n) side:ℝ)/2^n| ≤ 1/(2:ℝ)^n:=by
  have pp:0<(2:ℝ)^n:=by positivity
  have abs_(u:ℝ):|u*2^n|=|u| *(2:ℝ)^n:=by rw [abs_mul,abs_of_pos pp]
  rw [←mul_le_mul_iff_of_pos_right pp,←abs_,div_mul_cancel₀ _ pp.ne',
    sub_mul,div_mul_cancel₀ _ pp.ne',abs_le]
  obtain ⟨l,r⟩:=cell_address yp n
  cases side <;> simp only [sideIndex,Bool.false_eq_true,if_true,if_false,Nat.cast_add,Nat.cast_one] <;>
    constructor <;> linarith only [l,r]
def Nondyadic (y:ℝ):Prop:=∀ n j:ℕ,y≠(j:ℝ)/2^n
end MinkowskiSeparation.MixedGrowth

-- QuestionImageHeight
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set
theorem pair_address {y:ℝ} (yp:0≤y) (yu:y<1) (n:ℕ):
    pair (bit y) n=((mesh n (address y n)).b,(mesh n (address y n)).d):=by
  induction n with
  | zero=>
    have zero:address y 0=0:=by
      unfold address;rw [pow_zero,one_mul];have z:=(Nat.floor_lt_one yp).mpr yu;omega
    rw [zero];rfl
  | succ n ih=>
    rw [pair,address_succ yp n]
    cases digit:bit y n
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero,mesh_left,Box.left,ih]
    · simp only [if_true,mesh_right,Box.right,ih]
theorem located_address {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yp:0≤f x) (nd:Nondyadic (f x)) (n:ℕ):
    address (f x) n<2^n ∧ insideFarey (mesh n (address (f x) n)) x:=by
  obtain ⟨i,sz,lo,hi,l,r⟩:=locate hf hx n
  have strict:(2:ℝ)^n*f x<(i:ℝ)+1:=by
    apply lt_of_le_of_ne r
    intro eq
    apply nd n (i+1)
    apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm,Nat.cast_add,Nat.cast_one];exact eq
  have idx:address (f x) n=i:=(Nat.floor_eq_iff (mul_nonneg (by positivity) yp)).mpr ⟨l,strict⟩
  rw [idx]
  exact ⟨sz,(div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mp lo,
    (le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mp hi⟩
end MinkowskiSeparation.MixedGrowth

-- NontrivialFixedIrrational
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem no_left_dyadic {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) (m k : ℕ) : x≠(k:ℝ)/2^m := by
  induction m generalizing k with
  | zero=>
    intro h
    have eq : x=(k:ℝ):=by simpa using h
    have a : (0:ℝ)<k:=eq ▸ hx.1
    have b : (k:ℝ)<1:=by linarith [hx.2]
    have a' : 0<k:=by exact_mod_cast a
    have b' : k<1:=by exact_mod_cast b
    omega
  | succ m ih=>
    intro h
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · apply ih (k/2)
      have twice : k=2*(k/2):=by omega
      have cast : (k:ℝ)=2*(k/2:ℕ):=by exact_mod_cast twice
      rw [h,cast,pow_succ]
      field_simp
    · have lim : k≤2^(m+1) := by
        have less : (k:ℝ)/2^(m+1)<1 := h ▸ (show x<1 by linarith [hx.2])
        exact_mod_cast ((div_lt_one (by positivity)).mp less).le
      have two : 2 ≤ m+1 := by
        by_contra! bad
        have z : m=0:=by omega
        rw [z] at h
        norm_num at h
        have low : (0:ℝ)<k:=by linarith [hx.1]
        have high : (k:ℝ)<1:=by linarith [hx.2]
        have low' : 0<k:=by exact_mod_cast low
        have high' : k<1:=by exact_mod_cast high
        omega
      exact no_dyadic_fixed hf two odd lim (h ▸ fx)
theorem left_irrational {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) : Irrational x := by
  rintro ⟨q,rfl⟩
  have qp : (0:ℚ)<q:=by exact_mod_cast hx.1
  have z : 0≤q.num:=(Rat.num_nonneg.mpr qp.le)
  have v : (q:ℝ)=(q.num.toNat:ℝ)/q.den:=by
    have num : (q.num.toNat:ℝ)=(q.num:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg z)
    rw [num,Rat.cast_def]
  have small : q.num.toNat≤q.den:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (div_le_one (by exact_mod_cast q.den_pos : (0:ℝ)<q.den)).mp
    rw [←v]
    linarith [hx.2]
  have im:=question_eq hf q.num.toNat q.den q.den_pos small
  rw [←v,fx] at im
  exact no_left_dyadic hf hx fx _ _ im
end MinkowskiLocalSlopes.Mesh.Orbit

-- OrbitBracket
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set Filter OMA.S_oeis_a048820
open scoped Topology
theorem endpoint_signs {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    f (5/12)<5/12 ∧ 3/7<f (3/7) := by
  have lo:=OMA.R_oeis_a048820_R1.branch_value hf (t:=0) (by norm_num)
  have hi:=OMA.R_oeis_a048820_R1.branch_value hf (t:=1) (by norm_num)
  rw [hf.2.1] at lo
  rw [hf.2.2.1] at hi
  norm_num at lo hi
  constructor <;> linarith
end MinkowskiLocalSlopes.Mesh.Orbit

-- NativeTwoContacts
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace TwoLowerContacts
open OMA.S_oeis_a048820 Set
open scoped Topology
theorem middle {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (a0:0≤a) (b1:b≤1) (ab:a < b) (change_:(f a < a ∧ b < f b) ∨ (a < f a ∧ f b < b)):
    ∃ t∈Ioo a b,f t=t:=by
  let g:=fun z=>f z-z
  have sub_:Icc a b⊆Icc (0:ℝ) 1:=fun _ h=>⟨a0.trans h.1,h.2.trans b1⟩
  have cont:ContinuousOn g (Icc a b):=(hf.1.mono sub_).sub continuousOn_id
  have ex:∃ z∈Icc a b,g z=0:=by
    rcases change_ with ⟨l,r⟩|⟨l,r⟩
    · exact intermediate_value_Icc ab.le cont (show (0:ℝ)∈Icc (g a) (g b) from ⟨sub_nonpos.mpr l.le,sub_nonneg.mpr r.le⟩)
    · exact intermediate_value_Icc' ab.le cont (show (0:ℝ)∈Icc (g b) (g a) from ⟨sub_nonpos.mpr r.le,sub_nonneg.mpr l.le⟩)
  obtain ⟨t,ht,zero⟩:=ex
  have ft:f t=t:=sub_eq_zero.mp zero
  have la:a≠t:=by rintro rfl;rcases change_ with h|h <;> linarith [h.1]
  have rb:t≠b:=by rintro rfl;rcases change_ with h|h <;> linarith [h.2]
  exact ⟨t,⟨ht.1.lt_of_ne la,ht.2.lt_of_ne rb⟩,ft⟩
end TwoLowerContacts

-- ContactOrReversal
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Bisection
open scoped Topology
def twoLower (f:ℝ→ℝ):Prop:=∃ a∈Ioo (5/12:ℝ) (3/7),∃ b∈Ioo (5/12:ℝ) (3/7),a < b ∧ f a=a ∧ f b=b
end MinkowskiSeparation.MixedGrowth.Chords

-- ThinReversalExceptional
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
theorem coprime_endpoints {a b c d:ℕ} (det:b*c=a*d+1) : a.Coprime b ∧ c.Coprime d := by
  have one {k:ℕ} (left:k ∣ b*c) (right:k ∣ a*d) : k=1 := by
    have h:k ∣ (b*c-a*d):=Nat.dvd_sub left right
    rw [det] at h
    simpa using h
  constructor
  · exact one (Nat.dvd_trans (Nat.gcd_dvd_right a b) (dvd_mul_right b c))
      (Nat.dvd_trans (Nat.gcd_dvd_left a b) (dvd_mul_right a d))
  · exact one (Nat.dvd_trans (Nat.gcd_dvd_left c d) (dvd_mul_left c b))
      (Nat.dvd_trans (Nat.gcd_dvd_right c d) (dvd_mul_left d a))
end MinkowskiSeparation.MixedGrowth.Chords

-- DescendingApproximationLaw
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem good_approximants_eventually_inside {x a b:ℝ} (inside:x∈Ioo a b):
    ∃ Q:ℕ,∀ p q:ℕ,Q < q → (q:ℝ)^2*|x-(p:ℝ)/q|≤1 → (p:ℝ)/q∈Ioo a b := by
  let ε:=min (x-a) (b-x)
  have ep:0<ε:=lt_min (sub_pos.mpr inside.1) (sub_pos.mpr inside.2)
  obtain ⟨Q,large⟩:=exists_nat_gt (1/ε)
  refine ⟨Q,?_⟩
  intro p q tall close
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have qt:(Q:ℝ)<q:=by exact_mod_cast tall
  have one:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have e:1<(q:ℝ)*ε:=(div_lt_iff₀ ep).mp (large.trans qt)
  have small:= (le_div_iff₀ (sq_pos_of_pos qp)).mpr (by linarith only [close] : |x-(p:ℝ)/q| * (q:ℝ)^2≤1)
  have sq: (q:ℝ)≤(q:ℝ)^2:=by nlinarith only [mul_le_mul_of_nonneg_left one qp.le]
  have smaller:1/(q:ℝ)^2≤1/(q:ℝ):=one_div_le_one_div_of_le qp sq
  have eps:1/(q:ℝ)<ε:=(div_lt_iff₀ qp).mpr (by linarith only [e])
  have near:=abs_lt.mp (small.trans_lt (smaller.trans_lt eps))
  have l:ε≤x-a:=min_le_left ..;have r:ε≤b-x:=min_le_right ..
  constructor <;> linarith only [near.1,near.2,l,r]
end MinkowskiSeparation.MixedGrowth.Chords

-- OneSidedFareyApproximants
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem nondyadic_late_bit {x:ℝ} (xp:0≤x) (nd:Nondyadic x) (N:ℕ) (dir:Bool):
    ∃ k≥N,bit x k=dir := by
  by_contra! absent
  let side:=!dir
  let j:=sideIndex (address x N) side
  let δ:=|x-(j:ℝ)/2^N|
  have pos:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (nd N j))
  obtain ⟨k,large⟩:=pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  have same (a:ℕ) : bit x (N+a)=side:=by
    have no:=absent (N+a) (by omega)
    cases dir <;> simpa [side] using no
  have eq:=constant_word xp side N k (fun a _=>same a)
  have near:=MinkowskiSeparation.MixedGrowth.near_edge xp (N+k) side
  rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at near
  change |x-(2^k*(j:ℝ))/((2:ℝ)^N*2^k)|≤_ at near
  have cancel:(2:ℝ)^k*j/(2^N*2^k)=j/(2:ℝ)^N:=by field_simp
  rw [cancel] at near
  change δ≤_ at near
  have A:1<(2:ℝ)^k*δ:=(div_lt_iff₀ pos).mp large
  have B:= (le_div_iff₀ (show 0<(2:ℝ)^N*2^k by positivity)).mp near
  have power:1≤(2:ℝ)^N:=one_le_pow₀ (by norm_num)
  nlinarith only [A,B,mul_nonneg (sub_nonneg.mpr power) (mul_pos (show 0<(2:ℝ)^k by positivity) pos).le]
theorem eventual_height_of_late_bits (s:ℕ→Bool) (late:∀ N dir,∃ k≥N,s k=dir) (Q:ℕ):
    ∃ N:ℕ,∀ k≥N,Q < height s k:=by
  let a:=2*(Q+1)
  obtain ⟨i,ai,l⟩:=late a false
  obtain ⟨j,aj,r⟩:=late a true
  let N:=max i j+1
  have both:Mixed s a N:=by
    intro dir;cases dir
    · exact ⟨i,ai,by dsimp[N];omega,l⟩
    · exact ⟨j,aj,by dsimp[N];omega,r⟩
  have sum:=sum_growth s 0 a
  simp only [Nat.zero_add,show height s 0=1 by rfl,show pair s 0=(1,1) by rfl,Nat.mul_one] at sum
  have H:=mixed_height both
  have strong:Q < height s N:=by dsimp[a] at sum H;omega
  exact ⟨N,fun k tall=>strong.trans_le (height_mono s tall)⟩
theorem matched_endpoint_approx {x y:ℝ} (unit:y∈Ico (0:ℝ) 1)
    (all_:∀ n,let i:=address y n;i < 2^n ∧ point n i < x ∧ x < point n (i+1)) (n:ℕ):
    let i:=address y (n+1)
    let j:=if bit y n then i+1 else i
    let v:=vertex (n+1) j
    v.1.Coprime v.2 ∧ (v.2:ℝ)^2*|x-point (n+1) j| < 1 ∧
      (if bit y n then x < point (n+1) j else point (n+1) j < x) := by
  let m:=n+1;let i:=address y m
  obtain ⟨fit,L,R⟩:=all_ m
  have det:=coprime_endpoints (oriented m i fit)
  have W:=width m i fit
  let b:ℝ:=(vertex m i).2;let d:ℝ:=(vertex m (i+1)).2
  have bp:0<b:=by dsimp[b];exact_mod_cast positive m i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive m (i+1)
  have span:(point m (i+1)-point m i)*(b*d)=1:=(eq_div_iff (mul_pos bp dp).ne').mp W
  have order:=address_succ unit.1 n
  cases dir:bit y n
  · rw [dir] at order
    simp only [Bool.false_eq_true,if_false,Nat.add_zero] at order ⊢
    have bd:b≤d:=by
      change ((mesh (n+1) (address y (n+1))).b:ℝ)≤(mesh (n+1) (address y (n+1))).d
      rw [order,mesh_left];simp [Box.left]
    have gap:0<x-point m i:=sub_pos.mpr L
    have sq:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bd bp.le) gap.le
    have rest:=mul_pos (sub_pos.mpr R) (mul_pos bp dp)
    refine ⟨det.1,?_,L⟩
    change b^2*|x-point m i| < 1
    rw [abs_of_pos gap];nlinarith only [span,sq,rest]
  · rw [dir] at order
    simp only [Bool.true_eq,if_true] at order ⊢
    have db:d≤b:=by
      change ((mesh (n+1) (address y (n+1))).d:ℝ)≤(mesh (n+1) (address y (n+1))).b
      rw [order,mesh_right];simp [Box.right]
    have gap:0<point m (i+1)-x:=sub_pos.mpr R
    have sq:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left db dp.le) gap.le
    have rest:=mul_pos (sub_pos.mpr L) (mul_pos bp dp)
    refine ⟨det.2,?_,R⟩
    change d^2*|x-point m (i+1)| < 1
    rw [abs_of_neg (sub_neg.mpr R)];nlinarith only [span,sq,rest]
end MinkowskiSeparation.MixedGrowth.Chords

-- IrrationalFareyNeighbors
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem irrational_neighbors {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (domain:x∈Icc (0:ℝ) 1) (irr:Irrational x) (Q:ℕ) (dir:Bool):
    ∃ p q:ℕ,Q < q ∧ p.Coprime q ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < 1 ∧
      (if dir then x < (p:ℝ)/q else (p:ℝ)/q < x) := by
  let y:=f x
  have different (n j:ℕ):x≠point n j:=by
    intro eq;apply irr
    refine ⟨((vertex n j).1:ℚ)/(vertex n j).2,?_⟩
    rw [eq];push_cast;rfl
  have nd:Nondyadic y:=fun n j h=>different n j (Orbit.dyadic_fiber hf domain _ _ h)
  obtain ⟨i,fit,_,_,low,high⟩:=locate hf domain 0
  have i0:i=0:=by simpa using fit
  rw [i0] at low high
  have yp:0≤y:=by simpa [y] using low
  have top:y≤1:=by simpa [y] using high
  have yu:y<1:=top.lt_of_ne (by simpa using nd 0 1)
  have all_ (n:ℕ):let i:=address y n;i<2^n ∧ point n i < x ∧ x < point n (i+1):=by
    obtain ⟨sz,L,R⟩:=located_address hf domain yp nd n
    let i:=address y n
    have B:0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
    have D:0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
    have l:point n i≤x:=(div_le_iff₀ B).mpr L
    have r:x≤point n (i+1):=(le_div_iff₀ D).mpr R
    exact ⟨sz,l.lt_of_ne (different n i).symm,r.lt_of_ne (different n (i+1))⟩
  obtain ⟨N,size⟩:=eventual_height_of_late_bits (bit y) (nondyadic_late_bit yp nd) Q
  obtain ⟨n,late,digit⟩:=nondyadic_late_bit yp nd N dir
  let i:=address y (n+1)
  let j:=if dir then i+1 else i
  have hit:=matched_endpoint_approx (x:=x) (y:=y) ⟨yp,yu⟩ all_ n
  rw [digit] at hit
  obtain ⟨cop,near,side⟩:=hit
  have h:=size (n+1) (by omega)
  unfold height at h;rw [pair_address yp yu] at h
  change Q < min (vertex (n+1) i).2 (vertex (n+1) (i+1)).2 at h
  have large:Q < (vertex (n+1) j).2:=by
    cases dir
    · exact h.trans_le (min_le_left ..)
    · exact h.trans_le (min_le_right ..)
  exact ⟨_,_,large,cop,near,side⟩
theorem neighbors_near {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x a b:ℝ}
    (domain:x∈Icc (0:ℝ) 1) (irr:Irrational x) (loc:x∈Ioo a b) (Q:ℕ) (dir:Bool):
    ∃ p q:ℕ,Q < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo a b ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < 1 ∧
      (if dir then x < (p:ℝ)/q else (p:ℝ)/q < x) := by
  obtain ⟨T,stay⟩:=good_approximants_eventually_inside loc
  obtain ⟨p,q,large,cop,small,side⟩:=irrational_neighbors hf domain irr (max Q T) dir
  exact ⟨p,q,by omega,cop,stay p q (by omega) small.le,small,side⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- RationalDriftArcs
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology
noncomputable def driftArc (f:ℝ→ℝ) (r:ℚ):Set ℝ:=
  if (r:ℝ)∈Icc (0:ℝ) 1 then Ioo (r:ℝ) (f r) ∪ Ioo (f r) (r:ℝ) else ∅
theorem open_drift (f:ℝ→ℝ) (r:ℚ):IsOpen (driftArc f r):=by
  unfold driftArc;split
  · exact isOpen_Ioo.union isOpen_Ioo
  · exact isOpen_empty
theorem drift_covers_nonfixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (u:x∈Ioo (0:ℝ) 1) (ne:f x≠x):∃ r:ℚ,x∈driftArc f r:=by
  have con:ContinuousAt f x:=hf.1.continuousAt (Icc_mem_nhds u.1 u.2)
  rcases lt_or_gt_of_ne ne with down|up
  · have nh:{t:ℝ | f t<x}∈𝓝 x:=con.eventually_lt continuousAt_const down
    obtain ⟨e,ep,ball⟩:=Metric.mem_nhds_iff.mp nh
    have span:x < min (x+e) 1:=lt_min (by linarith only [ep]) u.2
    obtain ⟨r,gt,lt⟩:=exists_rat_btwn span
    have H:=lt_min_iff.mp lt
    have inside:(r:ℝ)∈Metric.ball x e:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr gt)];linarith only [H.1]
    have unit:(r:ℝ)∈Icc (0:ℝ) 1:=⟨(u.1.trans gt).le,H.2.le⟩
    exact ⟨r,by rw [driftArc,if_pos unit];exact Or.inr ⟨ball inside,gt⟩⟩
  · have nh:{t:ℝ | x<f t}∈𝓝 x:=continuousAt_const.eventually_lt con up
    obtain ⟨e,ep,ball⟩:=Metric.mem_nhds_iff.mp nh
    have span:max (x-e) 0 < x:=max_lt (by linarith only [ep]) u.1
    obtain ⟨r,gt,lt⟩:=exists_rat_btwn span
    have H:=max_lt_iff.mp gt
    have inside:(r:ℝ)∈Metric.ball x e:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr lt)];linarith only [H.1]
    have unit:(r:ℝ)∈Icc (0:ℝ) 1:=⟨H.2.le,(lt.trans u.2).le⟩
    exact ⟨r,by rw [driftArc,if_pos unit];exact Or.inl ⟨lt,ball inside⟩⟩
noncomputable def signedArc (f:ℝ→ℝ) (Q:ℕ) (right:Bool) (v:ℕ×ℕ):Set ℝ:=
  let r:=(v.1:ℝ)/v.2
  let w:=1/(v.2:ℝ)^2
  if Q < v.2 ∧ v.1≤v.2 then
    if right then (if r<f r then Ioo (r-w) r else ∅)
    else (if f r<r then Ioo r (r+w) else ∅)
  else ∅
noncomputable def sidedArc (f:ℝ→ℝ) (Q:ℕ) (right:Bool):ℚ⊕(ℕ×ℕ)→Set ℝ
  | .inl r=>driftArc f r
  | .inr v=>signedArc f Q right v
theorem open_sided (f:ℝ→ℝ) (Q:ℕ) (right:Bool) (v:ℚ⊕(ℕ×ℕ)):IsOpen (sidedArc f Q right v):=by
  cases v with
  | inl r=>exact open_drift f r
  | inr v=>change IsOpen (signedArc f Q right v);unfold signedArc;dsimp only;split
           · cases right <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split <;> first | exact isOpen_Ioo | exact isOpen_empty
           · exact isOpen_empty
end MinkowskiSeparation.MixedGrowth.Chords

-- OutwardRationalCovers
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem unique_outward {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (unique:¬twoLower f) {x t:ℝ}
    (wx:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (wt:t∈Ioo (5/12:ℝ) (3/7)):
    (t < x → f t < t) ∧ (x < t → t < f t):=by
  obtain ⟨left,right⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  constructor
  · intro lt
    by_contra! wrong
    rcases wrong.lt_or_eq with pos|eq
    · obtain ⟨z,w,fz⟩:=TwoLowerContacts.middle hf (by norm_num) (by linarith only [wt.2]) wt.1 (Or.inl ⟨left,pos⟩)
      exact unique ⟨z,⟨w.1,w.2.trans wt.2⟩,x,wx,w.2.trans lt,fz,fx⟩
    · exact unique ⟨t,wt,x,wx,lt,eq.symm,fx⟩
  · intro lt
    by_contra! wrong
    rcases wrong.lt_or_eq with neg|eq
    · obtain ⟨z,w,fz⟩:=TwoLowerContacts.middle hf (by linarith only [wt.1]) (by norm_num) wt.2 (Or.inl ⟨neg,right⟩)
      exact unique ⟨x,wx,z,⟨wt.1.trans w.1,w.2⟩,lt.trans w.1,fx,fz⟩
    · exact unique ⟨x,wx,t,wt,lt,fx,eq⟩
theorem signed_conditions {f:ℝ→ℝ} {x:ℝ} {Q p q:ℕ} {dir:Bool}:
    x∈signedArc f Q dir (p,q) ↔
    Q < q ∧ p≤q ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < 1 ∧
    (if dir then x < (p:ℝ)/q ∧ (p:ℝ)/q < f ((p:ℝ)/q)
     else (p:ℝ)/q < x ∧ f ((p:ℝ)/q) < (p:ℝ)/q) := by
  by_cases eligible:Q < q ∧ p≤q
  · have pos:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    have radius (t:ℝ):t<1/(q:ℝ)^2 ↔ (q:ℝ)^2*t<1:=by rw [lt_div_iff₀ (sq_pos_of_pos pos),mul_comm]
    cases dir with
    | false=>
      by_cases h:f ((p:ℝ)/q)<(p:ℝ)/q
      · simp only [signedArc,eligible.1,eligible.2,h,Bool.false_eq_true,if_false,if_true,true_and,and_true,mem_Ioo]
        constructor
        · rintro ⟨a,b⟩;refine ⟨?_,a⟩
          rw [abs_of_pos (sub_pos.mpr a),←radius];linarith only [b]
        · rintro ⟨close,a⟩
          rw [abs_of_pos (sub_pos.mpr a),←radius] at close
          exact ⟨a,by linarith only [close]⟩
      · simp [signedArc,eligible.1,eligible.2,h]
    | true=>
      by_cases h:(p:ℝ)/q<f ((p:ℝ)/q)
      · simp only [signedArc,eligible.1,eligible.2,h,if_true,true_and,and_true,mem_Ioo]
        constructor
        · rintro ⟨a,b⟩;refine ⟨?_,b⟩
          rw [abs_of_neg (sub_neg.mpr b),←radius];linarith only [a]
        · rintro ⟨close,b⟩
          rw [abs_of_neg (sub_neg.mpr b),←radius] at close
          exact ⟨by linarith only [close],b⟩
      · simp [signedArc,eligible.1,eligible.2,h]
  · simp only [signedArc,if_neg eligible,mem_empty_iff_false,false_iff]
    exact fun h=>eligible ⟨h.1,h.2.1⟩
theorem cover_if_unique {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (unique:¬twoLower f)
    (Q:ℕ) (dir:Bool) {x:ℝ} (seed:x∈Icc (5/12:ℝ) (3/7)):
    ∃ v:ℚ⊕(ℕ×ℕ),x∈sidedArc f Q dir v:=by
  have u:x∈Ioo (0:ℝ) (1/2):=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have unit:x∈Icc (0:ℝ) 1:=⟨u.1.le,by linarith only [u.2]⟩
  by_cases fx:f x=x
  · obtain ⟨lo,hi⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
    have wx:x∈Ioo (5/12:ℝ) (3/7):=⟨seed.1.lt_of_ne (fun eq=>by rw [←eq] at fx;linarith only [lo,fx]),seed.2.lt_of_ne (fun eq=>by rw [eq] at fx;linarith only [hi,fx])⟩
    obtain ⟨p,q,large,_,wt,good,side⟩:=neighbors_near hf unit (Orbit.left_irrational hf u fx) wx Q dir
    have pos:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    have fit:p≤q:=by exact_mod_cast (div_le_one pos).mp (wt.2.le.trans (by norm_num))
    obtain ⟨left,right⟩:=unique_outward hf unique wx fx wt
    refine ⟨.inr (p,q),signed_conditions.mpr ⟨large,fit,good,?_⟩⟩
    cases dir with
    | false=>exact ⟨side,left side⟩
    | true=>exact ⟨side,right side⟩
  · obtain ⟨r,hit⟩:=drift_covers_nonfixed hf ⟨u.1,by linarith only [u.2]⟩ fx
    exact ⟨.inl r,hit⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- TwoSidedFiniteCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def signedCover (f:ℝ→ℝ) (Q:ℕ) (dir:Bool):Prop:=
  ∃ S:Finset (ℚ⊕(ℕ×ℕ)),Icc (5/12:ℝ) (3/7) ⊆ ⋃ v∈S,sidedArc f Q dir v
theorem signed_cover_iff (f:ℝ→ℝ) (Q:ℕ) (dir:Bool):
    signedCover f Q dir ↔ ∀ x∈Icc (5/12:ℝ) (3/7),∃ v,x∈sidedArc f Q dir v:=by
  constructor
  · rintro ⟨S,cover_⟩ x wx
    obtain ⟨v,hit⟩:=mem_iUnion.mp (cover_ wx)
    obtain ⟨_,ok⟩:=mem_iUnion.mp hit
    exact ⟨v,ok⟩
  · intro cover_
    apply isCompact_Icc.elim_finite_subcover (sidedArc f Q dir) (open_sided f Q dir)
    intro x wx
    exact mem_iUnion.mpr (cover_ x wx)
end MinkowskiSeparation.MixedGrowth.Chords

-- RationalArcBoundaries
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def rationalBoundary (U:Set ℝ):Prop:=∀ x:ℝ,Irrational x → x∈closure U → x∈U
theorem rational_open_interval (a b:ℚ):rationalBoundary (Ioo (a:ℝ) (b:ℝ)):=by
  intro x irr near
  have h:=closure_minimal (Ioo_subset_Icc_self (a:=(a:ℝ)) (b:=(b:ℝ))) isClosed_Icc near
  exact ⟨h.1.lt_of_ne (fun eq=>irr ⟨a,eq⟩),h.2.lt_of_ne (fun eq=>irr ⟨b,eq.symm⟩)⟩
theorem boundary_union {U V:Set ℝ} (a:rationalBoundary U) (b:rationalBoundary V):rationalBoundary (U∪V):=by
  intro x irr hit;rw [closure_union] at hit
  exact hit.elim (fun h=>Or.inl (a x irr h)) (fun h=>Or.inr (b x irr h))
theorem boundary_empty:rationalBoundary ∅:=by simp [rationalBoundary]
theorem rational_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {r:ℚ} (unit:(r:ℝ)∈Icc (0:ℝ) 1):
    ∃ s:ℚ,(s:ℝ)=f (r:ℝ):=by
  let a:=r.num.toNat
  let b:=r.den
  have rat:0≤r:=by exact_mod_cast unit.1
  have num:0≤r.num:=Rat.num_nonneg.mpr rat
  have B:0<(b:ℝ):=by exact_mod_cast r.pos
  have same:(r:ℝ)=(a:ℝ)/b:=by
    have ca:(r.num.toNat:ℝ)=(r.num:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg num)
    rw [Rat.cast_def];dsimp[a,b];rw [ca]
  have fit:a≤b:=by exact_mod_cast (div_le_one B).mp (same ▸ unit.2)
  rw [same,Orbit.question_eq hf a b r.pos fit]
  exact ⟨((Orbit.question a b).1:ℚ)/2^(Orbit.question a b).2,by push_cast;rfl⟩
theorem sided_rational_boundary {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ)):
    rationalBoundary (sidedArc f Q dir v):=by
  cases v with
  | inl r=>
    change rationalBoundary (driftArc f r)
    unfold driftArc
    split <;> rename_i ok
    · obtain ⟨s,eq⟩:=rational_value hf ok
      rw [←eq];exact boundary_union (rational_open_interval r s) (rational_open_interval s r)
    · exact boundary_empty
  | inr v=>
    obtain ⟨p,q⟩:=v
    change rationalBoundary (signedArc f Q dir (p,q))
    unfold signedArc;dsimp only;split
    · cases dir with
      | false=>
        simp only [Bool.false_eq_true,if_false]
        split
        · have I:=rational_open_interval ((p:ℚ)/q) ((p:ℚ)/q+1/(q:ℚ)^2)
          push_cast at I
          exact I
        · exact boundary_empty
      | true=>
        simp only [if_true]
        split
        · have I:=rational_open_interval ((p:ℚ)/q-1/(q:ℚ)^2) ((p:ℚ)/q)
          push_cast at I
          exact I
        · exact boundary_empty
    · exact boundary_empty
end MinkowskiSeparation.MixedGrowth.Chords

-- RationalOnlySignedCovers
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem rational_lifts_finite {ι:Type*} (U:ι→Set ℝ) (S:Finset ι) (bound:∀ v∈S,rationalBoundary (U v))
    {a b:ℚ} (test:∀ r∈Icc a b,∃ v∈S,(r:ℝ)∈U v):
    Icc (a:ℝ) (b:ℝ) ⊆ ⋃ v∈S,U v:=by
  intro x wx
  by_cases irr:Irrational x
  · have high:x < (b:ℝ):=wx.2.lt_of_ne (fun eq=>irr ⟨b,eq.symm⟩)
    have near:x∈closure (⋃ v∈S,U v):=by
      apply Metric.mem_closure_iff.mpr
      intro e ep
      have span:x < min (b:ℝ) (x+e):=lt_min high (by linarith only [ep])
      obtain ⟨r,xr,up⟩:=exists_rat_btwn span
      obtain ⟨rb,re⟩:=lt_min_iff.mp up
      have wr:r∈Icc a b:=⟨by exact_mod_cast wx.1.trans xr.le,by exact_mod_cast rb.le⟩
      obtain ⟨v,in_,hit⟩:=test r wr
      exact ⟨r,mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨in_,hit⟩⟩,by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr xr)];linarith only [re]⟩
    change x∈closure (⋃ v∈(↑S:Set ι),U v) at near
    rw [S.finite_toSet.closure_biUnion U] at near
    obtain ⟨v,h⟩:=mem_iUnion.mp near
    obtain ⟨in_,hit⟩:=mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨in_,bound v in_ x irr hit⟩⟩
  · obtain ⟨r,eq⟩:=Classical.not_not.mp irr
    rw [←eq] at wx ⊢
    obtain ⟨v,in_,hit⟩:=test r ⟨by exact_mod_cast wx.1,by exact_mod_cast wx.2⟩
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨in_,hit⟩⟩
def rationalSignedCover (f:ℝ→ℝ) (Q:ℕ) (dir:Bool):Prop:=
  ∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Icc (5/12:ℚ) (3/7),∃ v∈S,(x:ℝ)∈sidedArc f Q dir v
theorem rational_signed_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (Q:ℕ) (dir:Bool):
    rationalSignedCover f Q dir ↔ signedCover f Q dir:=by
  constructor
  · rintro ⟨S,test⟩;refine ⟨S,?_⟩
    simpa only [Rat.cast_div,Rat.cast_ofNat] using rational_lifts_finite _ S (fun v _=>sided_rational_boundary hf Q dir v) test
  · rintro ⟨S,cover_⟩;refine ⟨S,?_⟩
    intro x w
    have wx:(x:ℝ)∈Icc (5/12:ℝ) (3/7):=by
      have l:((5/12:ℚ):ℝ)≤x:=Rat.cast_le.mpr w.1
      have r:(x:ℝ)≤((3/7:ℚ):ℝ):=Rat.cast_le.mpr w.2
      push_cast at l r;exact ⟨l,r⟩
    obtain ⟨v,h⟩:=mem_iUnion.mp (cover_ wx)
    obtain ⟨in_,hit⟩:=mem_iUnion.mp h
    exact ⟨v,in_,hit⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- ExactTailCutoff
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem unique_rational_covers {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (unique:¬twoLower f):
    ∀ Q:ℕ,∀ dir:Bool,rationalSignedCover f Q dir:=by
  intro Q dir
  exact (rational_signed_iff hf Q dir).mpr ((signed_cover_iff f Q dir).mpr (fun _=>cover_if_unique hf unique Q dir))
end MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R18_H1_R1.H4 := by
  exact fun _ hf unique=>unique_rational_covers hf unique
