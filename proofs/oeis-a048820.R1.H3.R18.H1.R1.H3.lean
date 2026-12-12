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

-- RationalDriftArcs
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology
noncomputable def driftArc (f:ℝ→ℝ) (r:ℚ):Set ℝ:=
  if (r:ℝ)∈Icc (0:ℝ) 1 then Ioo (r:ℝ) (f r) ∪ Ioo (f r) (r:ℝ) else ∅
theorem fixed_outside_drift {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Icc (0:ℝ) 1) (fx:f x=x) (r:ℚ):x∉driftArc f r:=by
  intro hit;unfold driftArc at hit
  split at hit <;> rename_i ok
  · rcases hit with ⟨a,b⟩|⟨a,b⟩
    · have h:=Orbit.increasing hf ok unit a.le;rw [fx] at h;exact (not_lt_of_ge h) b
    · have h:=Orbit.increasing hf unit ok b.le;rw [fx] at h;exact (not_lt_of_ge h) a
  · exact hit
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
end MinkowskiSeparation.MixedGrowth.Chords

-- OutwardRationalCovers
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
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
end MinkowskiSeparation.MixedGrowth.Chords

-- NearestFixedSigns
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set
theorem compact_zeros {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (az:0≤a) (bo:b≤1):IsCompact (Icc a b ∩ {x:ℝ | f x=x}):=by
  have dom:Icc a b⊆Icc (0:ℝ) 1:=fun _ m=>⟨az.trans m.1,m.2.trans bo⟩
  have cont:ContinuousOn (fun x=>f x-x) (Icc a b):=(hf.1.mono dom).sub continuousOn_id
  have eq:Icc a b ∩ {x:ℝ | f x=x}=Icc a b ∩ (fun x=>f x-x) ⁻¹' ({0}:Set ℝ):=by ext; simp [sub_eq_zero]
  rw [eq]
  exact isCompact_Icc.of_isClosed_subset (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
theorem next_positive_zero {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {r b:ℝ}
    (rz:0≤r) (bo:b≤1) (rb:r≤b) (pos:r < f r) (fb:f b=b):
    ∃ z∈Icc r b,f z=z ∧ ∀ t∈Ioo r z,t≤f t:=by
  obtain ⟨z,hz,least⟩:=(compact_zeros hf rz bo).exists_isLeast
    (show (Icc r b ∩ {x:ℝ|f x=x}).Nonempty from ⟨b,⟨rb,le_rfl⟩,fb⟩)
  refine ⟨z,hz.1,hz.2,?_⟩
  intro t wt;by_contra! neg
  obtain ⟨v,w,fv⟩:=TwoLowerContacts.middle hf rz (wt.2.le.trans (hz.1.2.trans bo)) wt.1 (Or.inr ⟨pos,neg⟩)
  have h:=least (show v∈Icc r b ∩ {x:ℝ | f x=x} from ⟨⟨w.1.le,w.2.le.trans (wt.2.le.trans hz.1.2)⟩,fv⟩)
  exact (not_le_of_gt (w.2.trans wt.2)) h
theorem previous_negative_zero {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a r:ℝ}
    (az:0≤a) (ro:r≤1) (ar:a≤r) (neg:f r < r) (fa:f a=a):
    ∃ z∈Icc a r,f z=z ∧ ∀ t∈Ioo z r,f t≤t:=by
  obtain ⟨z,hz,greatest⟩:=(compact_zeros hf az ro).exists_isGreatest
    (show (Icc a r ∩ {x:ℝ|f x=x}).Nonempty from ⟨a,⟨le_rfl,ar⟩,fa⟩)
  refine ⟨z,hz.1,hz.2,?_⟩
  intro t wt;by_contra! pos
  obtain ⟨v,w,fv⟩:=TwoLowerContacts.middle hf (az.trans (hz.1.1.trans wt.1.le)) ro wt.2 (Or.inr ⟨pos,neg⟩)
  have h:=greatest (show v∈Icc a r ∩ {x:ℝ | f x=x} from ⟨⟨hz.1.1.trans (wt.1.le.trans w.1.le),w.2.le⟩,fv⟩)
  exact (not_le_of_gt (wt.1.trans w.1)) h
end MinkowskiSeparation.MixedGrowth.Chords

-- SignedCoverDiameter
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem sided_witness_of_hit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Icc (0:ℝ) 1) (fx:f x=x) {Q:ℕ} {dir:Bool} (covered:∃ v,x∈sidedArc f Q dir v):
    ∃ r:ℝ,|x-r| < 1/((Q:ℝ)+1)^2 ∧ (if dir then x < r ∧ r < f r else r < x ∧ f r < r):=by
  obtain ⟨v,hit⟩:=covered
  cases v with
  | inl u=>exact False.elim (fixed_outside_drift hf unit fx u hit)
  | inr v=>
    obtain ⟨p,q⟩:=v
    obtain ⟨large,_,good,side⟩:=signed_conditions.mp hit
    have bound:(Q:ℝ)+1≤(q:ℝ):=by exact_mod_cast large
    have pos:0<(Q:ℝ)+1:=by positivity
    have qp:0<(q:ℝ):=pos.trans_le bound
    refine ⟨(p:ℝ)/q,lt_of_lt_of_le ?_ (one_div_le_one_div_of_le (sq_pos_of_pos pos) (pow_le_pow_left₀ pos.le bound 2)),side⟩
    apply (lt_div_iff₀ (sq_pos_of_pos qp)).mpr
    rwa [mul_comm]
theorem directed_drift_bound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b r e:ℝ}
    (az:0≤a) (bo:b≤1) (ar:a≤r) (rb:r≤b) (fa:f a=a) (fb:f b=b) (ep:0<e)
    (left:r < f r → ∀ z∈Icc (f r) b,f z=z → ∃ s:ℝ,|z-s| < e ∧ s < z ∧ f s < s)
    (right:f r < r → ∀ z∈Icc a (f r),f z=z → ∃ s:ℝ,|z-s| < e ∧ z < s ∧ s < f s):
    |f r-r| < e:=by
  have ur:r∈Icc (0:ℝ) 1:=⟨az.trans ar,rb.trans bo⟩
  rcases lt_trichotomy r (f r) with up|eq|dn
  · obtain ⟨z,wz,fz,sgn⟩:=next_positive_zero hf ur.1 bo rb up fb
    have edge:=Orbit.increasing hf ur ⟨ur.1.trans wz.1,wz.2.trans bo⟩ wz.1
    rw [fz] at edge
    obtain ⟨s,close,side⟩:=left up z ⟨edge,wz.2⟩ fz
    have sr:s ≤ r :=by by_contra! gt;exact (not_lt_of_ge (sgn s ⟨gt,side.1⟩)) side.2
    rw [abs_of_pos (sub_pos.mpr up)]
    rw [abs_of_pos (sub_pos.mpr side.1)] at close
    linarith only [sr,edge,close]
  · rwa [eq.symm,sub_self,abs_zero]
  · obtain ⟨z,wz,fz,sgn⟩:=previous_negative_zero hf az ur.2 ar dn fa
    have edge:=Orbit.increasing hf ⟨az.trans wz.1,wz.2.trans ur.2⟩ ur wz.2
    rw [fz] at edge
    obtain ⟨s,close,side⟩:=right dn z ⟨wz.1,edge⟩ fz
    have rs:r ≤ s :=by by_contra! lt;exact (not_lt_of_ge (sgn s ⟨side.1,lt⟩)) side.2
    rw [abs_of_neg (sub_neg.mpr dn),neg_sub]
    rw [abs_of_neg (sub_neg.mpr side.1),neg_sub] at close
    linarith only [rs,edge,close]
end MinkowskiSeparation.MixedGrowth.Chords

-- DirectedRationalTails
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def rationalTail (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (l h:ℚ):Prop:=
  ∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Icc l h,∃ v∈S,(x:ℝ)∈sidedArc f Q dir v
def effectiveTail (f:ℝ→ℝ) (r y:ℚ):Prop:=
  ∃ Q:ℕ,1/((Q:ℝ)+1)^2≤|(y:ℝ)-r| ∧
    if r < y then rationalTail f Q false y (3/7) else rationalTail f Q true (5/12) y
theorem tail_at_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l h:ℚ} {Q:ℕ} {dir:Bool}
    (cover_:rationalTail f Q dir l h) {z:ℝ} (w:z∈Icc (l:ℝ) (h:ℝ)) (unit:z∈Icc (0:ℝ) 1) (fz:f z=z):
    ∃ s:ℝ,|z-s| < 1/((Q:ℝ)+1)^2 ∧ (if dir then z < s ∧ s < f s else s < z ∧ f s < s):=by
  obtain ⟨S,test⟩:=cover_
  have covered:=rational_lifts_finite _ S (fun v _=>sided_rational_boundary hf Q dir v) test w
  obtain ⟨v,hit⟩:=mem_iUnion.mp covered
  obtain ⟨_,in_⟩:=mem_iUnion.mp hit
  exact sided_witness_of_hit hf unit fz ⟨v,in_⟩
theorem fixed_pair_rejects_tail {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (a0:5/12≤a) (b1:b≤3/7) (fa:f a=a) (fb:f b=b) {r y:ℚ}
    (w:(r:ℝ)∈Ioo a b) (eq:(y:ℝ)=f (r:ℝ)):¬effectiveTail f r y:=by
  rintro ⟨Q,scale,test⟩
  have az:0≤a:=by linarith only [a0]
  have bo:b≤1:=by linarith only [b1]
  apply (not_lt_of_ge scale)
  rw [eq]
  apply directed_drift_bound hf az bo w.1.le w.2.le fa fb (by positivity)
  · intro up z wz fz
    have sg:r < y:=Rat.cast_lt.mp (eq ▸ up)
    rw [if_pos sg] at test
    apply tail_at_fixed hf test _ _ fz
    · exact ⟨eq ▸ wz.1,by push_cast;exact wz.2.trans b1⟩
    · exact ⟨by linarith only [az,w.1,up,wz.1],wz.2.trans bo⟩
  · intro down z wz fz
    have sg:y < r:=Rat.cast_lt.mp (eq ▸ down)
    rw [if_neg (not_lt_of_gt sg)] at test
    apply tail_at_fixed hf test _ _ fz
    · exact ⟨by push_cast;exact a0.trans wz.1,eq ▸ wz.2⟩
    · exact ⟨az.trans wz.1,by linarith only [wz.2,down,w.2,bo]⟩
end MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R18_H1_R1.H3 := by
  exact fun _ hf _ _ a0 b1 fa fb _ _ w eq=>fixed_pair_rejects_tail hf a0 b1 fa fb w eq
