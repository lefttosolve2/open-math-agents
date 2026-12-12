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

-- DyadicOrbit
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
  induction k with
  | zero=>have h : j=0 := by omega
          simp [h]
  | succ k ih=>
    rcases Nat.eq_or_lt_of_le jk with rfl|lt
    · rfl
    · have pos : 0<(1:ℝ)/((vertex n k).2*(vertex n (k+1)).2:ℝ) := by
        have a : (0:ℝ)<(vertex n k).2 := by exact_mod_cast positive n k
        have b : (0:ℝ)<(vertex n (k+1)).2 := by exact_mod_cast positive n (k+1)
        exact div_pos zero_lt_one (mul_pos a b)
      have w:=width n k (by omega)
      exact (ih (by omega) (by omega)).trans (by linarith)
theorem increasing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) : MonotoneOn f (Icc (0:ℝ) 1) := by
  intro a ha b hb le
  rcases le.eq_or_lt with rfl|lt
  · rfl
  by_contra! down
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (2/(f a-f b)) (show (1:ℝ)<2 by norm_num)
  have gap:= (div_lt_iff₀ (sub_pos.mpr down)).mp hn
  obtain ⟨j,jb,aj,_,_,high⟩:=locate hf ha n
  obtain ⟨k,_,_,bk,low,_⟩:=locate hf hb n
  have ranks : (k:ℝ)+1<j := by linarith
  have ord : k+1≤j := by exact_mod_cast ranks.le
  exact (not_le.mpr lt) (bk.trans ((ordered n ord jb.le).trans aj))
end MinkowskiLocalSlopes.Mesh.Orbit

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
end MinkowskiLocalSlopes.Mesh.Orbit

-- SeparationMesh
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
theorem mesh_value {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ} (hi : i≤2^n) :
    point n i∈Icc (0:ℝ) 1 ∧ f (point n i)=(i:ℝ)/2^n := by
  have bound : (i:ℝ)≤2^n:=by exact_mod_cast hi
  have ordinate : (i:ℝ)/2^n∈Icc (f 0) (f 1):=by
    rw [hf.2.1,hf.2.2.1]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr bound⟩
  obtain ⟨z,hz,h⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hf.1 ordinate
  have e:=Orbit.dyadic_fiber hf hz n i h
  rw [e] at hz h
  exact ⟨hz,h⟩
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

-- FareyChordCoordinates
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
def weights : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (1,0) else (0,1)
  | n+1,j=>if j%2=0 then weights n (j/2) else add (weights n (j/2)) (weights n (j/2+1))
def combine (P Q w:Frac):Frac:=(w.1*P.1+w.2*Q.1,w.1*P.2+w.2*Q.2)
theorem vertex_coordinates (m i N j:ℕ) (fit:j≤2^N):vertex (m+N) (2^N*i+j)=
    combine (vertex m i) (vertex m (i+1)) (weights N j):=by
  induction N generalizing j with
  | zero=>
    have e:j=0 ∨ j=1:=by simpa using (Nat.le_one_iff_eq_zero_or_eq_one.mp fit)
    rcases e with rfl|rfl <;> simp [weights,combine]
  | succ n ih=>
    let k:=j/2
    have lim:j≤2^n*2:=by simpa only [pow_succ] using fit
    have le:k≤2^n:=by dsimp [k];omega
    have adv:2^(n+1)*i=2*(2^n*i):=by ring
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have ix:j=2*k:=by dsimp [k];omega
      rw [show m+(n+1)=m+n+1 by omega,adv,show 2*(2^n*i)+j=2*(2^n*i+k) by omega,even_vertex,ih _ le]
      simp only [weights,if_pos even,k]
    · have ix:j=2*k+1:=by dsimp [k];omega
      rw [show m+(n+1)=m+n+1 by omega,adv,show 2*(2^n*i)+j=2*(2^n*i+k)+1 by omega,odd_vertex,
        show 2^n*i+k+1=2^n*i+(k+1) by omega,ih _ le,ih _ (by omega)]
      simp only [weights,if_neg (show j%2≠0 by omega),k,combine,add,Nat.add_mul]
      congr 1 <;> omega
def det (p q:Frac):ℤ:=(p.1:ℤ)*q.2-(p.2:ℤ)*q.1
theorem cross_displacement (P Q L R:Frac) (unit:P.2*Q.1=P.1*Q.2+1):
    ((combine P Q L).2:ℤ)*(combine P Q R).1-((combine P Q L).1:ℤ)*(combine P Q R).2=det L R:=by
  have eq:(P.2:ℤ)*Q.1=P.1*Q.2+1:=by exact_mod_cast unit
  simp only [combine,det,Nat.cast_add,Nat.cast_mul]
  linear_combination ((L.1:ℤ)*R.2-L.2*R.1)*eq
theorem point_coordinates {m i N l j:ℕ} (fit:i < 2^m) (hl:l≤2^N) (hj:j≤2^N):
    let U:=2^N*i; let a:=vertex (m+N) (U+l); let b:=vertex (m+N) (U+j)
    (point (m+N) (U+j)-point (m+N) (U+l))*(a.2*b.2:ℝ)=(det (weights N l) (weights N j):ℝ):=by
  dsimp only
  let a:=vertex (m+N) (2^N*i+l)
  let b:=vertex (m+N) (2^N*i+j)
  have ap:0 < (a.2:ℝ):=by exact_mod_cast positive (m+N) (2^N*i+l)
  have bp:0 < (b.2:ℝ):=by exact_mod_cast positive (m+N) (2^N*i+j)
  have h:=cross_displacement (vertex m i) (vertex m (i+1)) (weights N l) (weights N j) (oriented m i fit)
  rw [←vertex_coordinates _ _ _ _ hl,←vertex_coordinates _ _ _ _ hj] at h
  have hr:(a.2:ℝ)*b.1-(a.1:ℝ)*b.2=(det (weights N l) (weights N j):ℝ):=by exact_mod_cast h
  change ((b.1:ℝ)/b.2-(a.1:ℝ)/a.2)*(a.2*b.2)=_
  calc _=(a.2:ℝ)*b.1-(a.1:ℝ)*b.2:=by field_simp
       _ = _:=hr
end MinkowskiSeparation.MixedGrowth.Chords

-- RationalArcBoundaries
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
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
end MinkowskiSeparation.MixedGrowth.Chords

-- QuarterGapRigidity
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem quarter_gap_comparison {B D u v w:ℝ} (bp:0<B) (dp:0<D)
    (left:u*(B*(2*B+D))=1) (mid:v*((2*B+D)*(B+2*D))=3) (right:w*((B+2*D)*D)=1):
    v≤u ∨ v≤w:=by
  have L:0<B*(2*B+D):=by positivity
  have M:0<(2*B+D)*(B+2*D):=by positivity
  have R:0<(B+2*D)*D:=by positivity
  rw [(eq_div_iff L.ne').mpr left,(eq_div_iff M.ne').mpr mid,(eq_div_iff R.ne').mpr right]
  rcases le_total B D with bd|db
  · left;apply (div_le_div_iff₀ M L).mpr
    nlinarith only [mul_le_mul_of_nonneg_left bd (by positivity : 0≤2*(2*B+D))]
  · right;apply (div_le_div_iff₀ M R).mpr
    nlinarith only [mul_le_mul_of_nonneg_left db (by positivity : 0≤2*(B+2*D))]
theorem quarter_spatial_shape (n i:ℕ) (fit:i < 2^n):
    let t:=fun j:ℕ=>point (n+2) (4*i+j)
    t 3-t 1≤t 1-t 0 ∨ t 3-t 1≤t 4-t 3:=by
  let t:=fun j:ℕ=>point (n+2) (4*i+j)
  let B:ℝ:=(vertex n i).2
  let D:ℝ:=(vertex n (i+1)).2
  have bp:0<B:=by dsimp[B];exact_mod_cast positive n i
  have dp:0<D:=by dsimp[D];exact_mod_cast positive n (i+1)
  apply quarter_gap_comparison (B:=B) (D:=D) bp dp
  · have h:=point_coordinates (N:=2) (l:=0) (j:=1) fit (by decide) (by decide)
    dsimp only at h
    rw [vertex_coordinates n i 2 0 (by decide),vertex_coordinates n i 2 1 (by decide)] at h
    norm_num [weights,combine,det,add] at h
    dsimp [t,B,D]
    convert h using 1 <;> ring
  · have h:=point_coordinates (N:=2) (l:=1) (j:=3) fit (by decide) (by decide)
    dsimp only at h
    rw [vertex_coordinates n i 2 1 (by decide),vertex_coordinates n i 2 3 (by decide)] at h
    norm_num [weights,combine,det,add] at h
    dsimp [t,B,D]
    convert h using 1 <;> ring
  · have h:=point_coordinates (N:=2) (l:=3) (j:=4) fit (by decide) (by decide)
    dsimp only at h
    rw [vertex_coordinates n i 2 3 (by decide),vertex_coordinates n i 2 4 (by decide)] at h
    norm_num [weights,combine,det,add] at h
    dsimp [t,B,D]
    convert h using 1 <;> ring
theorem quarter_drift_test {u v w z h y:ℝ} (pos:0<h) (shape:w-v≤v-u ∨ w-v≤z-w):
    h/16≤|y-u| ∨ h/16≤|y+h/4-v| ∨ h/16≤|y+3*h/4-w| ∨ h/16≤|y+h-z|:=by
  by_contra! tiny
  obtain ⟨a,b,c,d⟩:=tiny
  obtain ⟨a1,a2⟩:=abs_lt.mp a
  obtain ⟨b1,b2⟩:=abs_lt.mp b
  obtain ⟨c1,c2⟩:=abs_lt.mp c
  obtain ⟨d1,d2⟩:=abs_lt.mp d
  rcases shape with left|right <;> linarith
end MinkowskiSeparation.MixedGrowth.Chords

-- DyadicInteriorScale
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set
theorem dyadic_inner_interval {a b:ℝ} (a0:0≤a) (b1:b≤1) (ab:a<b):
    ∃ n i:ℕ,i < 2^n ∧ a < (i:ℝ)/2^n ∧ ((i:ℝ)+1)/2^n < b ∧ b-a≤4/(2:ℝ)^n:=by
  let δ:=b-a
  have dp:0<δ:=sub_pos.mpr ab
  have small:δ/2≤1:=by dsimp[δ];linarith only [a0,b1]
  obtain ⟨k,lt_,le_⟩:=exists_nat_pow_near_of_lt_one (by positivity : 0<δ/2) small (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  let H:ℝ:=(2:ℝ)^(k+1)
  have hp:0<H:=by dsimp[H];positivity
  have pk:0<(2:ℝ)^k:=by positivity
  have calc1:2 < δ*H:=by
    rw [div_pow,one_pow] at lt_
    have z:1<δ/2*H:=(div_lt_iff₀ hp).mp lt_
    linarith only [z]
  have calc2:δ*H≤4:=by
    rw [div_pow,one_pow] at le_
    have z:= (le_div_iff₀ pk).mp le_
    dsimp[H];rw [pow_succ];linarith only [z]
  let i:=⌊H*a⌋₊+1
  have left : H*a < (i:ℝ):=by dsimp[i];push_cast;exact Nat.lt_floor_add_one _
  have right:(i:ℝ)≤H*a+1:=by dsimp[i];push_cast;linarith only [Nat.floor_le (mul_nonneg hp.le a0)]
  have endpoint:((i:ℝ)+1)/H < b:=by
    apply (div_lt_iff₀ hp).mpr
    dsimp[δ] at calc1
    linarith only [calc1,right]
  have sz:(i:ℝ)<H:=by
    have bound:((i:ℝ)+1)/H < 1:=endpoint.trans_le b1
    linarith only [(div_lt_one hp).mp bound]
  exact ⟨k+1,i,by dsimp[H] at sz;exact_mod_cast sz,
    (lt_div_iff₀ hp).mpr (by linarith only [left]),endpoint,(le_div_iff₀ hp).mpr calc2⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- UniformFixedSetHoles
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem quarter_drift_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i:ℕ) (fit:i < 2^n):
    ∃ j:ℕ,j≤4 ∧ 1/(16*(2:ℝ)^n)≤|f (point (n+2) (4*i+j))-point (n+2) (4*i+j)|:=by
  let t:=fun j:ℕ=>point (n+2) (4*i+j)
  let H:ℝ:=(2:ℝ)^n
  have hp:0<H:=by dsimp[H];positivity
  have images (j:ℕ) (cap:j≤4):f (t j)=(i:ℝ)/H+j/(4*H):=by
    have sz:4*i+j≤2^(n+2):=by rw [pow_add];norm_num;omega
    rw [(mesh_value hf sz).2,pow_add]
    change (↑(4*i+j):ℝ)/((2:ℝ)^n*2^2)=(i:ℝ)/(2:ℝ)^n+j/(4*(2:ℝ)^n)
    push_cast;ring
  have test:=quarter_drift_test (u:=t 0) (v:=t 1) (w:=t 3) (z:=t 4) (y:=(i:ℝ)/H) (one_div_pos.mpr hp) (quarter_spatial_shape n i fit)
  change ∃ j:ℕ,j≤4 ∧ 1/(16*H)≤|f (t j)-t j|
  rcases test with a|a|a|a
  · refine ⟨0,by decide,?_⟩;rw [images 0 (by decide)];norm_num
    convert a using 2 <;> ring
  · refine ⟨1,by decide,?_⟩;rw [images 1 (by decide)];norm_num
    convert a using 2 <;> ring
  · refine ⟨3,by decide,?_⟩;rw [images 3 (by decide)];norm_num
    convert a using 2 <;> ring
  · refine ⟨4,by decide,?_⟩;rw [images 4 (by decide)];norm_num
    convert a using 2 <;> field_simp <;> ring
theorem fixed_interval_drift {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ua:a∈Icc (0:ℝ) 1) (ub:b∈Icc (0:ℝ) 1) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ r:ℚ,(r:ℝ)∈Ioo a b ∧ f (r:ℝ)∈Ioo a b ∧ (b-a)/64≤|f (r:ℝ)-(r:ℝ)|:=by
  obtain ⟨n,i,fit,lo,hi,wide⟩:=dyadic_inner_interval ua.1 ub.2 ab
  obtain ⟨j,cap,disp⟩:=quarter_drift_vertex hf n i fit
  have sz:4*i+j≤2^(n+2):=by rw [pow_add];norm_num;omega
  let t:=point (n+2) (4*i+j)
  obtain ⟨unit,val_⟩:=mesh_value hf sz
  have H:0<(2:ℝ)^n:=by positivity
  have inside:f t∈Ioo a b:=by
    rw [show f t= _ from val_,pow_add]
    push_cast
    have J:0≤(j:ℝ):=by positivity
    have C:(j:ℝ)≤4:=by exact_mod_cast cap
    have L: a*(2:ℝ)^n < (i:ℝ) :=(lt_div_iff₀ H).mp lo
    have R:(i:ℝ)+1 < b*2^n :=(div_lt_iff₀ H).mp hi
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith only [J,L]),(div_lt_iff₀ (by positivity)).mpr (by linarith only [C,R])⟩
  have w:t∈Ioo a b:=by
    constructor
    · by_contra! order_
      have h:=Orbit.increasing hf unit ua order_
      rw [fa] at h;exact (not_le_of_gt inside.1) h
    · by_contra! order_
      have h:=Orbit.increasing hf ub unit order_
      rw [fb] at h;exact (not_le_of_gt inside.2) h
  let v:=vertex (n+2) (4*i+j)
  let q:ℚ:=(v.1:ℚ)/v.2
  have eq:(q:ℝ)=t:=by dsimp[q,t,v,point];push_cast;rfl
  refine ⟨q,eq ▸ w,eq ▸ inside,?_⟩
  rw [eq]
  apply le_trans _ disp
  calc (b-a)/64≤(4/(2:ℝ)^n)/64:=by gcongr
       _ = 1/(16*(2:ℝ)^n):=by ring
end MinkowskiSeparation.MixedGrowth.Chords

-- DirectedRationalTails
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem pair_has_rational_drift {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ua:a∈Icc (0:ℝ) 1) (ub:b∈Icc (0:ℝ) 1) (ab:a < b) (fa:f a=a) (fb:f b=b):
    ∃ r y:ℚ,(r:ℝ)∈Ioo a b ∧ (y:ℝ)∈Ioo a b ∧ (y:ℝ)=f (r:ℝ) ∧ (b-a)/64≤|(y:ℝ)-r|:=by
  obtain ⟨r,w,h,drift⟩:=fixed_interval_drift hf ua ub ab fa fb
  obtain ⟨y,eq⟩:=rational_value hf ⟨ua.1.trans w.1.le,w.2.le.trans ub.2⟩
  exact ⟨r,y,w,eq ▸ h,eq,eq ▸ drift⟩
end MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R18_H1_R1.H2 := by
  exact fun _ hf _ ua _ ub ab fa fb=>pair_has_rational_drift hf ua ub ab fa fb
