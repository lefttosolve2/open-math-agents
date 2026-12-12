import OMAReductions.R_oeis_a048820_R1_H3_R12
open private OMA.R_oeis_a048820_R1.right_branch OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
-- Credit: @Oceanswave.
-- The compactness argument for the range comes from the project's proof of R1.H2.
namespace CapturedTuple
open Set OMA.S_oeis_a048820
private lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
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
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.2.2.2.2*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) ∧
    2^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1))

def live : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Nat.rec [(0,1,1,1,0)] fun n prev =>
      (prev.flatMap fun (a,b,c,d,j) =>
        [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]).filter fun (a,b,c,d,j) =>
        decide (j*(12*d-5*c) ≤ 2^(n+1)*(4*d+c) ∧
          2^(n+1)*(4*b+a) ≤ (j+1)*(12*b-5*a))

def encodes (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (u : Cell) : Prop :=
  0<u.2.1 ∧ 0<u.2.2.2.1 ∧ u.1≤u.2.1 ∧ u.2.2.1≤u.2.2.2.1 ∧ u.1*u.2.2.2.1≤u.2.1*u.2.2.1 ∧
  ∃ z ∈ Icc (0:ℝ) 1,
    (1-z)*((u.1:ℝ)-x*u.2.1)+z*((u.2.2.1:ℝ)-x*u.2.2.2.1)=0 ∧
    (2:ℝ)^n*f x = u.2.2.2.2 + f z

private theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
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

private theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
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

private theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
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

private theorem checkPossible {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x))
    {n : ℕ} {u : Cell} (h : encodes f x n u) : possible n u = true := by
  obtain ⟨blo,dhi⟩ := bounds h
  obtain ⟨hb,hd,ha,hc,_,z,hz,_,val⟩ := h
  have pos := (minkRange hf x hx).1
  obtain ⟨flo,fhi⟩ := minkRange hf z hz
  have eq : f x*(12-5*x) = 4+x := (eq_div_iff (show (12:ℝ)-5*x ≠ 0 by linarith [hx.2])).mp cross
  have lb : 4*u.2.1+(u.1:ℝ) ≤ f x*(12*u.2.1-5*u.1) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr blo),congrArg (· * (u.2.1:ℝ)) eq]
  have ub : f x*(12*u.2.2.2.1-5*u.2.2.1) ≤ 4*u.2.2.2.1+(u.2.2.1:ℝ) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr dhi),congrArg (· * (u.2.2.2.1:ℝ)) eq]
  have ba : 5*u.1 ≤ 12*u.2.1 := by omega
  have dc : 5*u.2.2.1 ≤ 12*u.2.2.2.1 := by omega
  have ba' : (0:ℝ) ≤ 12*u.2.1-5*u.1 := sub_nonneg.mpr (by exact_mod_cast ba)
  have dc' : (0:ℝ) ≤ 12*u.2.2.2.1-5*u.2.2.1 := sub_nonneg.mpr (by exact_mod_cast dc)
  have p : (0:ℝ) ≤ 2^n := by positivity
  have low : (u.2.2.2.2:ℝ)*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) := calc
    _ ≤ (2^n*f x)*(12*u.2.2.2.1-5*u.2.2.1) := mul_le_mul_of_nonneg_right (by linarith) dc'
    _ = 2^n*(f x*(12*u.2.2.2.1-5*u.2.2.1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ub p
  have high : (2:ℝ)^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1) := calc
    _ ≤ 2^n*(f x*(12*u.2.1-5*u.1)) := mul_le_mul_of_nonneg_left lb p
    _ = (2^n*f x)*(12*u.2.1-5*u.1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ba'
  unfold possible
  apply decide_eq_true
  constructor
  · exact_mod_cast (show (u.2.2.2.2:ℝ)*((12*u.2.2.2.1-5*u.2.2.1 : ℕ):ℝ) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) by
      push_cast [Nat.cast_sub dc];exact low)
  · exact_mod_cast (show (2:ℝ)^n*(4*u.2.1+u.1) ≤ ((u.2.2.2.2:ℝ)+1)*((12*u.2.1-5*u.1 : ℕ):ℝ) by
      push_cast [Nat.cast_sub ba];exact high)

theorem crossing_survives {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x)) (n : ℕ) :
    ∃ u ∈ live n, encodes f x n u := by
  induction n with
  | zero =>
    exact ⟨⟨0,1,1,1,0⟩,by simp [live],by
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    rcases u with ⟨a,b,c,d,j⟩
    rcases refineCell hf h with hl|hr
    · exact ⟨left (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hl⟩,hl⟩
    · exact ⟨right (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hr⟩,hr⟩

end CapturedTuple

open CapturedTuple OMA.S_oeis_a048820

theorem CapturedTuple.cover {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Set.Icc 0 1) (hit : f x=(4+x)/(12-5*x)) (n : ℕ) :
    ∃ u∈live n,(u.2.2.2.2:ℝ)≤2^n*f x ∧ 2^n*f x≤u.2.2.2.2+1 := by
  change ∃ u ∈ live n, (u.2.2.2.2:ℝ) ≤ 2^n*f x ∧ 2^n*f x ≤ u.2.2.2.2+1
  obtain ⟨u,hu,_,_,_,_,_,z,hz,_,eq⟩ := crossing_survives hf hx hit n
  have bound := minkRange hf z hz
  exact ⟨u,hu,by linarith [bound.1],by linarith [bound.2]⟩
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
private theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
private theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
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
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

private theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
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
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

private theorem den_sum (n j : ℕ) (jb : j<2^n) : n+2≤(vertex n j).2+(vertex n (j+1)).2 := by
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

private theorem narrow (n j : ℕ) (jb : j<2^n) : point n (j+1)-point n j≤1/((n:ℝ)+1) := by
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

private theorem inherited (m k t : ℕ) : point (m+t) (2^t*k)=point m k := by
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

def root : Box := ⟨0,1,1,1,0,1⟩
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_zero : mesh 0 0=root := rfl
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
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

def Centered (n i:ℕ) (z:ℝ) := 4*(i:ℝ)+1≤4*(2:ℝ)^n*z ∧ 4*(2:ℝ)^n*z≤4*i+3

theorem inward_centered_bound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ}
    (mem:z∈Icc (0:ℝ) 1) (fz:f z=z) (slow:Inward f z) :
    ∃ N:ℕ,∀ n i:ℕ,N≤n → i<2^n → Centered n i z → (vertex n i).2*(vertex n (i+1)).2≤4*2^n := by
  obtain ⟨δ,dp,side⟩:=slow
  obtain ⟨N,hiN⟩:=exists_nat_gt (1/δ)
  refine ⟨N,?_⟩
  intro n i large hi center
  have dn : 0<(n:ℝ)+1:=by positivity
  have width_ : point n (i+1)-point n i<δ:=by
    apply (MinkowskiLocalSlopes.Mesh.Orbit.narrow n i hi).trans_lt
    apply (div_lt_iff₀ dn).mpr
    have nbig : (N:ℝ)≤n:=by exact_mod_cast large
    have t:=(div_lt_iff₀ dp).mp hiN
    nlinarith only [mul_le_mul_of_nonneg_right nbig dp.le,t,dp]
  obtain ⟨lo,up⟩:=center
  obtain ⟨lm,lv⟩:=mesh_value hf hi.le
  obtain ⟨rm,rv⟩:=mesh_value hf (show i+1≤2^n by omega)
  push_cast at rv
  have mp:0<(2:ℝ)^n:=by positivity
  have yl : (i:ℝ)/2^n<z:=(div_lt_iff₀ mp).mpr (by nlinarith only [lo])
  have yr : z<((i:ℝ)+1)/2^n:=(lt_div_iff₀ mp).mpr (by nlinarith only [up])
  have xl : point n i<z:=by
    by_contra! h
    have le:=Orbit.increasing hf mem lm h
    rw [fz,lv] at le;linarith
  have xr : z<point n (i+1):=by
    by_contra! h
    have le:=Orbit.increasing hf rm mem h
    rw [fz,rv] at le;linarith
  have error : 1/(4*(2:ℝ)^n)≤point n (i+1)-point n i:=by
    rcases side with left|right
    · have hh:=left _ (by linarith only [xr,width_]) xl
      rw [lv] at hh
      have gap : 1/(4*(2:ℝ)^n)≤z-(i:ℝ)/2^n:=by field_simp;nlinarith only [lo]
      linarith only [gap,hh,xr]
    · have hh:=right _ xr (by linarith only [xl,width_])
      rw [rv] at hh
      have gap : 1/(4*(2:ℝ)^n)≤((i:ℝ)+1)/2^n-z:=by field_simp;nlinarith only [up]
      linarith only [gap,hh,xl]
  rw [width n i hi] at error
  have bp : 0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have cp : 0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have bound:=(div_le_div_iff₀ (by positivity : 0<4*(2:ℝ)^n) (mul_pos bp cp)).mp error
  simpa only [one_mul] using (show (vertex n i).2*(vertex n (i+1)).2≤4*2^n by exact_mod_cast (by simpa only [one_mul] using bound : ((vertex n i).2:ℝ)*(vertex n (i+1)).2≤4*(2:ℝ)^n))
end MinkowskiSeparation
namespace MinkowskiSeparation.Jump
structure Word where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving DecidableEq

def Word.act (w:Word) (s:Box) : Box :=
  ⟨s.a*w.a+s.c*w.b,s.b*w.a+s.d*w.b,s.a*w.c+s.c*w.d,s.b*w.c+s.d*w.d,s.j*w.m+w.j,s.m*w.m⟩
def Word.merge (u w:Word) : Word :=
  ⟨u.a*w.a+u.c*w.b,u.b*w.a+u.d*w.b,u.a*w.c+u.c*w.d,u.b*w.c+u.d*w.d,u.j*w.m+w.j,u.m*w.m⟩
private theorem composition (u w:Word) (s:Box) : (u.merge w).act s=w.act (u.act s) := by
  unfold Word.act Word.merge
  congr 1 <;> ring

def unit : Word := ⟨1,0,0,1,0,1⟩
def lbit : Word := ⟨1,0,1,1,0,2⟩
def rbit : Word := ⟨1,1,0,1,1,2⟩
def short : ℕ→ℕ→Word
  | 0,_=>unit
  | n+1,k=>(short n (k/2)).merge (if k%2=0 then lbit else rbit)

end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def weight (w:Word) := max (w.a+w.b) (w.c+w.d)
def denMax (s:Box) := max s.b s.d

private theorem act_l (s:Box) : lbit.act s=s.left := by simp [lbit,Word.act,Box.left,Nat.mul_comm]
private theorem act_r (s:Box) : rbit.act s=s.right := by simp [rbit,Word.act,Box.right,Nat.mul_comm]
theorem mesh_word (m I n j:ℕ) (hi:j<2^n) : mesh (m+n) (I*2^n+j)=(short n j).act (mesh m I) := by
  induction n generalizing j with
  | zero=>
    have : j=0:=by simpa using hi
    subst j;simp [short,unit,Word.act,mesh]
  | succ n ih=>
    have prev : j/2<2^n:=by rw [pow_succ] at hi;omega
    rw [short,MinkowskiSeparation.Jump.composition]
    split
    next even=>
      rw [act_l,←ih _ prev]
      have id : I*2^(n+1)+j=2*(I*2^n+j/2):=by rw [pow_succ,←Nat.mul_assoc];omega
      rw [id]
      exact mesh_left _ _
    next odd=>
      rw [act_r,←ih _ prev]
      have id : I*2^(n+1)+j=2*(I*2^n+j/2)+1:=by rw [pow_succ,←Nat.mul_assoc];omega
      rw [id]
      exact mesh_right _ _

theorem weight_bound (n k:ℕ) : weight (short n k)≤2^n := by
  induction n generalizing k with
  | zero=>change 1≤1; exact le_rfl
  | succ n ih=>
    have prev:=ih (k/2)
    unfold weight at prev
    have x:=((le_max_left ..).trans prev)
    have y:=((le_max_right ..).trans prev)
    rw [short,pow_succ]
    split <;> simp [weight,Word.merge,lbit,rbit] <;> omega

theorem act_bound (w:Word) (s:Box) : denMax (w.act s)≤weight w*denMax s := by
  unfold denMax weight
  apply max_le
  · calc
      _ ≤ max s.b s.d*w.a+max s.b s.d*w.b:=
        Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left ..)) (Nat.mul_le_mul_right _ (le_max_right ..))
      _=(w.a+w.b)*max s.b s.d:=by ring
      _≤_:=Nat.mul_le_mul_right _ (le_max_left ..)
  · calc
      _ ≤ max s.b s.d*w.c+max s.b s.d*w.d:=
        Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left ..)) (Nat.mul_le_mul_right _ (le_max_right ..))
      _=(w.c+w.d)*max s.b s.d:=by ring
      _≤_:=Nat.mul_le_mul_right _ (le_max_right ..)

def Positive (w:Word) := 0<w.a ∧ 0<w.b ∧ 0<w.c ∧ 0<w.d
theorem act_lower {w:Word} (h:Positive w) (s:Box) :
    denMax s≤(w.act s).b ∧ denMax s≤(w.act s).d := by
  obtain ⟨a,b,c,d⟩:=h
  have A:=Nat.mul_le_mul_left s.b a
  have B:=Nat.mul_le_mul_left s.d b
  have C:=Nat.mul_le_mul_left s.b c
  have D:=Nat.mul_le_mul_left s.d d
  change max s.b s.d ≤ s.b*w.a+s.d*w.b ∧ max s.b s.d ≤ s.b*w.c+s.d*w.d
  simp only [Nat.mul_one] at A B C D
  constructor <;> apply max_le <;> omega

def Test (w k:ℕ) := let t:=2^(11-k)
  Positive (short k (w/t)) ∧ t≤4*(w%t) ∧ 4*(w%t+1)≤3*t
instance {w k} : Decidable (Test w k) := by unfold Test Positive;infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem certificate : ∀ w:Fin 2048, (weight (short 11 w.val))^2≤2048 ∨ ∃ k:Fin 10,Test w.val k.val := by
  decide +kernel

theorem global_cap {n i:ℕ} (hi:i<2^n) : denMax (mesh n i)≤2^n := by
  have word:=mesh_word 0 0 n i hi
  simp only [Nat.zero_add,Nat.zero_mul] at word
  rw [word]
  have h:=act_bound (short n i) (mesh 0 0)
  have one : denMax (mesh 0 0)=1:=rfl
  rw [one,Nat.mul_one] at h
  exact h.trans (weight_bound ..)
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1

private theorem parent_data {n t J r:ℕ} {z:ℝ}
    (h:Located (n+t) (J*2^t+r) z) :
    (J:ℝ)*(2:ℝ)^t+r ≤ ((2:ℝ)^n*z)*(2:ℝ)^t ∧
    ((2:ℝ)^n*z)*(2:ℝ)^t ≤ (J:ℝ)*(2:ℝ)^t+r+1 := by
  unfold Located at h
  push_cast at h
  rw [pow_add] at h
  constructor <;> nlinarith only [h.1,h.2]

private theorem parent_located {n t J r:ℕ} {z:ℝ}
    (hr:r<2^t) (h:Located (n+t) (J*2^t+r) z) : Located n J z := by
  obtain ⟨lo,up⟩:=parent_data h
  have rr : (r:ℝ)+1 ≤ (2:ℝ)^t:=by exact_mod_cast (show r+1 ≤ 2^t by omega)
  have pos : 0<(2:ℝ)^t:=by positivity
  constructor
  · apply le_of_mul_le_mul_right _ pos
    linarith only [lo,Nat.cast_nonneg (α:=ℝ) r]
  · apply le_of_mul_le_mul_right _ pos
    nlinarith only [up,rr]

private theorem parent_centered {n t J r:ℕ} {z:ℝ}
    (l:2^t ≤ 4*r) (u:4*(r+1) ≤ 3*2^t)
    (h:Located (n+t) (J*2^t+r) z) : Centered n J z := by
  obtain ⟨lo,up⟩:=parent_data h
  have ll : (2:ℝ)^t ≤ 4*r:=by exact_mod_cast l
  have uu : 4*((r:ℝ)+1) ≤ 3*(2:ℝ)^t:=by exact_mod_cast u
  have pos : 0<(2:ℝ)^t:=by positivity
  constructor <;> apply le_of_mul_le_mul_right _ pos <;> nlinarith only [lo,up,ll,uu]

private theorem block {z:ℝ} {N m i K:ℕ} (large:N ≤ m) (hi:i<2^(m+11))
    (loc:Located (m+11) i z)
    (center:∀ n j:ℕ,N ≤ n → j<2^n → Centered n j z → (mesh n j).b*(mesh n j).d ≤ 4*2^n)
    (prev:∀ j:ℕ,j<2^m → Located m j z → denMax (mesh m j)^2 ≤ K*2^m)
    (cap:4*2048^2 ≤ K) : denMax (mesh (m+11) i)^2 ≤ K*2^(m+11) := by
  let I:=i/2048
  let w:=i%2048
  have hw : w<2048:=Nat.mod_lt _ (by decide)
  have hi' : i<2^m*2048:=by simpa [pow_add] using hi
  have hI : I<2^m:=by dsimp [I];omega
  have eq : i=I*2^11+w:=by dsimp [I,w];omega
  have loc' : Located (m+11) (I*2^11+w) z:=eq ▸ loc
  have endbox : mesh (m+11) i=(short 11 w).act (mesh m I):=by
    rw [eq];exact mesh_word _ _ _ _ hw
  have W:=act_bound (short 11 w) (mesh m I)
  rw [endbox]
  rcases certificate ⟨w,hw⟩ with weak|⟨⟨k,hk⟩,witness⟩
  · have init:=prev I hI (parent_located (t:=11) hw loc')
    calc
      _  ≤  (weight (short 11 w)*denMax (mesh m I))^2:=Nat.pow_le_pow_left W 2
      _ = weight (short 11 w)^2*denMax (mesh m I)^2:=mul_pow .. 
      _  ≤  2048*(K*2^m):=Nat.mul_le_mul weak init
      _ = _:=by rw [pow_add];ring
  · let t:=2^(11-k)
    let j:=I*2^k+w/t
    have kt : 2^k*t=2048:=by
      dsimp [t];rw [←pow_add,show k+(11-k)=11 by omega];decide
    have tp : 0<t:=by dsimp [t];positivity
    have pre : w/t<2^k:=(Nat.div_lt_iff_lt_mul tp).mpr (by rw [kt];exact hw)
    have hj : j<2^(m+k):=by
      have e:=Nat.mul_le_mul_right (2^k) (show I+1 ≤ 2^m by omega)
      dsimp [j];rw [pow_add];rw [Nat.add_mul,Nat.one_mul] at e;omega
    have eqj : j*t+(w%t)=i:=by
      have rem : w/t*t+w%t=w:=by simpa only [Nat.mul_comm (w/t) t] using Nat.div_add_mod w t
      dsimp [j];rw [Nat.add_mul,Nat.mul_assoc,kt,Nat.add_assoc,rem];exact eq.symm
    have lv : Located ((m+k)+(11-k)) (j*2^(11-k)+w%t) z:=by
      rw [show m+k+(11-k)=m+11 by omega,show j*2^(11-k)+w%t=i from eqj];exact loc
    obtain ⟨pw,ll,uu⟩:=witness
    have middle:=center _ _ (by omega : N ≤ m+k) hj (parent_centered ll uu lv)
    have midbox : mesh (m+k) j=(short k (w/t)).act (mesh m I):=mesh_word _ _ _ _ pre
    obtain ⟨lower,upper⟩:=act_lower pw (mesh m I)
    rw [←midbox] at lower upper
    have ancestor : denMax (mesh m I)^2 ≤ 4*2^(m+k):=by
      rw [sq];exact (Nat.mul_le_mul lower upper).trans middle
    have depth : 2^(m+k) ≤ 2^(m+11):=Nat.pow_le_pow_right (by decide) (by omega)
    have maxw : weight (short 11 w) ≤ 2048:=weight_bound .. 
    calc
      _  ≤  (2048*denMax (mesh m I))^2:=Nat.pow_le_pow_left (W.trans (Nat.mul_le_mul_right _ maxw)) 2
      _ = 2048^2*denMax (mesh m I)^2:=mul_pow .. 
      _  ≤  2048^2*(4*2^(m+k)):=Nat.mul_le_mul_left _ ancestor
      _ = (4*2048^2)*2^(m+k):=by ring
      _  ≤  _:=Nat.mul_le_mul cap depth

theorem uniform_bound {z:ℝ} {N:ℕ}
    (center:∀ n j:ℕ,N ≤ n → j<2^n → Centered n j z → (mesh n j).b*(mesh n j).d ≤ 4*2^n) :
    ∃ K:ℕ,∀ n i:ℕ,i<2^n → Located n i z → denMax (mesh n i)^2 ≤ K*2^n := by
  let K:=max (2^(N+11)) (4*2048^2)
  refine ⟨K,fun n=>Nat.strong_induction_on n ?_⟩
  intro n ih i hi loc
  by_cases young : n<N+11
  · have h:=global_cap hi
    rw [sq]
    exact Nat.mul_le_mul (h.trans ((Nat.pow_le_pow_right (by decide) young.le).trans (le_max_left ..))) h
  · let m:=n-11
    have e : n=m+11:=by dsimp [m];omega
    have age : N ≤ m:=by dsimp [m];omega
    have less : m<n:=by omega
    rw [e] at hi loc ⊢
    exact block age hi loc center (ih m less) (le_max_right ..)

theorem bounded_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b) :
    ∃ z∈Icc a b,f z=z ∧ ∃ K:ℕ,∀ n i:ℕ,i<2^n → Located n i z → denMax (mesh n i)^2 ≤ K*2^n := by
  obtain ⟨z,hz,fz,slow⟩:=inward_fixed hf ha hb ab fa fb
  obtain ⟨N,center⟩:=inward_centered_bound hf (z:=z) ⟨ha.1.le.trans hz.1,by linarith [hz.2,hb.2]⟩ fz slow
  exact ⟨z,hz,fz,uniform_bound center⟩
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Witnesses
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh.Orbit
private noncomputable def pre (s : ℝ) := (5-2*s)/(12-5*s)
private theorem precell {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {s : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hit : f s=(4+s)/(12-5*s)) :
    pre s∈Ioo (0:ℝ) (1/2) ∧ f (pre s)=pre s ∧ 27549≤65536*pre s ∧ 65536*pre s≤27550 := by
  have den : 0<12-5*s:=by linarith [hs.2]
  have mem : pre s∈Ioo (0:ℝ) (1/2):=⟨div_pos (by linarith [hs.2]) den,(div_lt_iff₀ den).mpr (by linarith [hs.2])⟩
  have val_:=OMA.R_oeis_a048820_R1.branch_value hf ⟨hs.1.le,hs.2.le⟩
  change f (pre s)=(13+f s)/32 at val_
  have fixed : f (pre s)=pre s:=by
    rw [val_,hit,pre]
    apply (div_eq_div_iff (by norm_num : (32:ℝ)≠0) den.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ den.ne'];ring
  have rows : (CapturedTuple.live 20).all (fun v=>decide (925*512≤v.2.2.2.2 ∧ v.2.2.2.2+1≤926*512))=true:=by decide +kernel
  obtain ⟨v,membership,lo,hi⟩:=CapturedTuple.cover hf ⟨hs.1.le,hs.2.le⟩ hit 20
  obtain ⟨left,right⟩:=of_decide_eq_true (List.all_eq_true.mp rows v membership)
  have l : (925:ℝ)*512≤v.2.2.2.2:=by exact_mod_cast left
  have r : (v.2.2.2.2:ℝ)+1≤926*512:=by exact_mod_cast right
  rw [fixed] at val_
  norm_num at lo hi
  exact ⟨mem,fixed,by linarith only [l,lo,val_],by linarith only [r,hi,val_]⟩

end MinkowskiSeparation.Witnesses
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Witnesses MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820

private theorem natural_live {n i:ℕ} {z:ℝ} (zl:27549 ≤ 65536*z) (zu:65536*z ≤ 27550)
    (l:point n i ≤ z) (r:z ≤ point n (i+1)) (loc:Located n i z) :
    27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n ∧
    (vertex n i).1*2^n ≤ (i+1)*(vertex n i).2 ∧ i*(vertex n (i+1)).2 ≤ (vertex n (i+1)).1*2^n := by
  have m : 0<(2:ℝ)^n:=by positivity
  have b : 0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have d : 0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have low:=(div_le_iff₀ b).mp l
  have up:=(le_div_iff₀ d).mp r
  obtain ⟨il,iu⟩:=loc
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right zl m.le,iu] : (27549:ℝ)*2^n ≤ 65536*((i:ℝ)+1))
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right zu m.le,il] : (65536:ℝ)*i ≤ 27550*2^n)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right low m.le,mul_le_mul_of_nonneg_right iu b.le] :
        ((vertex n i).1:ℝ)*2^n ≤ ((i:ℝ)+1)*(vertex n i).2)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right up m.le,mul_le_mul_of_nonneg_right il d.le] :
        (i:ℝ)*(vertex n (i+1)).2 ≤ (vertex n (i+1)).1*(2:ℝ)^n)

theorem bounded_path : OMA.R_oeis_a048820_R1_H3_R12.H2 := by
  refine ⟨vertex,⟨fun i=>rfl,even_vertex,odd_vertex⟩,?_⟩
  intro f hf s hs fs t ht ft lt
  obtain ⟨as_,fa,aL,_⟩:=MinkowskiSeparation.Witnesses.precell hf hs fs
  obtain ⟨at_,fb,_,bR⟩:=MinkowskiSeparation.Witnesses.precell hf ht ft
  have ord : MinkowskiSeparation.Witnesses.pre s<MinkowskiSeparation.Witnesses.pre t:=by
    apply (div_lt_div_iff₀ (by linarith [hs.2] : 0<12-5*s) (by linarith [ht.2] : 0<12-5*t)).mpr
    nlinarith only [lt]
  obtain ⟨z,hz,fz,K,cap⟩:=bounded_witness hf as_ at_ ord fa fb
  refine ⟨K,?_⟩
  intro n
  obtain ⟨i,hi,l,r,il,iu⟩:=locate hf (show z∈Icc (0:ℝ) 1 from ⟨as_.1.le.trans hz.1,by linarith [at_.2,hz.2]⟩) n
  rw [fz] at il iu
  have loc : Located n i z:=⟨il,iu⟩
  refine ⟨i,hi,natural_live (by linarith only [hz.1,aL]) (by linarith only [hz.2,bR]) l r loc,?_⟩
  intro k hk
  let t:=n-k
  have e : k+t=n:=by dsimp [t];omega
  have big : i<2^k*2^t:=by rwa [←pow_add,e]
  have pp : 0<2^t:=by positivity
  have ji : i/2^t<2^k:=(Nat.div_lt_iff_lt_mul pp).mpr big
  apply cap k (i/2^t) ji
  apply MinkowskiSeparation.CenterGrowth.parent_located (r:=i%2^t) (Nat.mod_lt _ pp)
  rwa [e,Nat.mul_comm (i/2^t) (2^t),Nat.div_add_mod]
end MinkowskiSeparation.CenterGrowth
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R12.H2 := MinkowskiSeparation.CenterGrowth.bounded_path
