import OMAReductions.R_oeis_a048820_R1_H3_R18
/-! Finite signed rational interval certificates for lower fixed-point uniqueness. Credit: @Oceanswave. -/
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

-- OneSidedFixedBound
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
def Inward (f:ℝ→ℝ) (z:ℝ) := ∃ δ:ℝ,0<δ ∧
    ((∀ t:ℝ,z-δ<t → t<z → t≤f t) ∨ (∀ t:ℝ,z<t → t<z+δ → f t≤t))
theorem inward_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b) :
    ∃ z∈Icc a b,f z=z ∧ Inward f z := by
  let h:=fun t=>f t-t
  have domain : Icc a b⊆Icc (0:ℝ) 1:=fun t m=>⟨ha.1.le.trans m.1,by linarith [m.2,hb.2]⟩
  have cont : ContinuousOn h (Icc a b):=(hf.1.mono domain).sub continuousOn_id
  by_cases peak : ∃ r∈Icc a b,0<h r
  · obtain ⟨r,hr,pos⟩:=peak
    let zeros:=Icc r b ∩ h ⁻¹' ({0}:Set ℝ)
    have sub : Icc r b⊆Icc a b:=fun _ m=>⟨hr.1.trans m.1,m.2⟩
    have closed : IsClosed zeros:=(cont.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have compact:=isCompact_Icc.of_isClosed_subset closed inter_subset_left
    obtain ⟨z,hz,minimal⟩:=compact.exists_isLeast ⟨b,⟨⟨hr.2,le_rfl⟩,by simp [h,fb]⟩⟩
    have fz : f z=z:=sub_eq_zero.mp (show h z=0 from hz.2)
    have rz : r<z:=lt_of_le_of_ne hz.1.1 (by rintro rfl;exact (ne_of_gt pos) (by simp [h,fz]))
    refine ⟨z,sub hz.1,fz,z-r,sub_pos.mpr rz,Or.inl ?_⟩
    intro t lo up
    have rt : r<t:=by linarith
    by_contra! neg
    have rt' : Icc r t⊆Icc a b:=fun u hu=>⟨hr.1.trans hu.1,hu.2.trans (up.le.trans hz.1.2)⟩
    obtain ⟨u,hu,zero⟩:=intermediate_value_Icc' rt.le (cont.mono rt') (show (0:ℝ)∈Icc (h t) (h r) from ⟨sub_nonpos.mpr neg.le,pos.le⟩)
    exact (not_le.mpr up) ((minimal (show u∈zeros from ⟨⟨hu.1,hu.2.trans (up.le.trans hz.1.2)⟩,zero⟩)).trans hu.2)
  · refine ⟨a,⟨le_rfl,ab.le⟩,fa,b-a,sub_pos.mpr ab,Or.inr ?_⟩
    intro t lo up
    exact sub_nonpos.mp (le_of_not_gt fun pos=>peak ⟨t,⟨lo.le,by linarith⟩,pos⟩)
end MinkowskiSeparation

-- ContactOrReversal
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Bisection
open scoped Topology
def twoLower (f:ℝ→ℝ):Prop:=∃ a∈Ioo (5/12:ℝ) (3/7),∃ b∈Ioo (5/12:ℝ) (3/7),a < b ∧ f a=a ∧ f b=b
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
theorem missing_side_of_two {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (two:twoLower f):
    ∃ Q:ℕ,∃ dir:Bool,¬signedCover f Q dir:=by
  obtain ⟨a,wa,b,wb,ab,fa,fb⟩:=two
  have half {z:ℝ} (w:z∈Ioo (5/12:ℝ) (3/7)):z∈Ioo (0:ℝ) (1/2):=⟨by linarith only [w.1],by linarith only [w.2]⟩
  obtain ⟨x,wx,fx,e,ep,side⟩:=MinkowskiSeparation.inward_fixed hf (half wa) (half wb) ab fa fb
  have seed:x∈Icc (5/12:ℝ) (3/7):=⟨wa.1.le.trans wx.1,wx.2.trans wb.2.le⟩
  have unit:x∈Icc (0:ℝ) 1:=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  obtain ⟨Q,near⟩:=good_approximants_eventually_inside (x:=x) (a:=x-e) (b:=x+e) ⟨by linarith only [ep],by linarith only [ep]⟩
  have test (dir:Bool) (w:if dir then ∀ t:ℝ,x < t → t < x+e → f t≤t else ∀ t:ℝ,x-e < t → t < x → t≤f t):¬signedCover f Q dir:=by
    intro cover_
    obtain ⟨v,hit⟩:=(signed_cover_iff f Q dir).mp cover_ x seed
    cases v with
    | inl r=>exact fixed_outside_drift hf unit fx r hit
    | inr v=>
      obtain ⟨p,q⟩:=v
      obtain ⟨big,_,close,sgn⟩:=signed_conditions.mp hit
      have both:=near p q big close.le
      cases dir with
      | false=>exact (not_lt_of_ge (w _ both.1 sgn.1)) sgn.2
      | true=>exact (not_lt_of_ge (w _ sgn.1 both.2)) sgn.2
  rcases side with L|R
  · exact ⟨Q,false,test false L⟩
  · exact ⟨Q,true,test true R⟩
end MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R18.H3 := by
  intro f hf a wa b wb lt fa fb
  exact missing_side_of_two hf ⟨a,wa,b,wb,lt,fa,fb⟩
