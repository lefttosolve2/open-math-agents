import OMAReductions.R_oeis_a048820_R1_H3_R10
open private OMA.R_oeis_a048820_R1.crossing_preimage OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1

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

namespace MinkowskiLocalSlopes
open Set OMA.S_oeis_a048820

private theorem adverse_point {h : ℝ → ℝ} {x y : ℝ} (ord : x<y) (cont : ContinuousOn h (Icc x y))
    (hx : h x=0) (hy : h y=0) :
    ∃ z∈Icc x y,h z=0 ∧ ∀ δ>0,∃ t∈Icc x y,0 < |t-z| ∧ |t-z| < δ ∧ (t-z)*h t≤0 := by
  by_cases peak : ∃ p∈Icc x y,0<h p
  · obtain ⟨p,hp,pos⟩:=peak
    let zeros:=Icc p y ∩ h ⁻¹' ({0} : Set ℝ)
    have sub : Icc p y ⊆ Icc x y := fun _ ht=>⟨hp.1.trans ht.1,ht.2⟩
    have closed : IsClosed zeros := (cont.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have co : IsCompact zeros := isCompact_Icc.of_isClosed_subset closed (inter_subset_left)
    obtain ⟨z,hz,hmin⟩:=co.exists_isLeast ⟨y,⟨⟨hp.2,le_rfl⟩,hy⟩⟩
    have zz : h z=0 := hz.2
    have pz : p<z := lt_of_le_of_ne hz.1.1 (by rintro rfl;linarith)
    refine ⟨z,sub hz.1,zz,?_⟩
    intro δ positive
    let step:=min δ (z-p)/2
    have a : 0 < min δ (z-p) := lt_min positive (sub_pos.mpr pz)
    have b:=min_le_left δ (z-p)
    have c:=min_le_right δ (z-p)
    let t:=z-step
    have pt : p≤t := by dsimp [t,step];linarith
    have tz : t<z := by dsimp [t,step];linarith
    have ht : t∈Icc p y := ⟨pt,tz.le.trans hz.1.2⟩
    have good : 0<h t := by
      by_contra! nonpos
      obtain ⟨u,hu,zero⟩:=intermediate_value_Icc' pt (cont.mono (fun v hv=>sub ⟨hv.1,hv.2.trans ht.2⟩)) (show (0:ℝ)∈Icc (h t) (h p) from ⟨nonpos,pos.le⟩)
      have minimal:=hmin (show u∈zeros from ⟨⟨hu.1,hu.2.trans ht.2⟩,zero⟩)
      linarith [hu.2]
    refine ⟨t,sub ht,abs_pos.mpr (sub_ne_zero.mpr tz.ne),?_,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr tz.le) good.le⟩
    rw [abs_of_neg (sub_neg.mpr tz)]
    dsimp [t,step];linarith
  · refine ⟨x,⟨le_rfl,ord.le⟩,hx,?_⟩
    intro δ positive
    let t:=x+min δ (y-x)/2
    have a:=lt_min positive (sub_pos.mpr ord)
    have b:=min_le_left δ (y-x)
    have c:=min_le_right δ (y-x)
    have xt : x<t := by dsimp [t];linarith
    have mem : t∈Icc x y := ⟨xt.le,by dsimp [t];linarith⟩
    have neg : h t≤0 := le_of_not_gt (fun gt=>peak ⟨t,mem,gt⟩)
    refine ⟨t,mem,abs_pos.mpr (sub_ne_zero.mpr xt.ne'),?_,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xt.le) neg⟩
    rw [abs_of_pos (sub_pos.mpr xt)]
    dsimp [t];linarith

noncomputable def curve (t : ℝ) := (4+t)/(12-5*t)

theorem crossing_nine {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (eq : f x=curve x) : x∈Icc (24/55:ℝ) (7/16) := by
  obtain ⟨u,mem,enc⟩:=CapturedTuple.crossing_survives hf ⟨hx.1.le,hx.2.le⟩ eq 9
  have first : CapturedTuple.live 9=[(24,55,7,16,231)] := by decide +kernel
  rw [first,List.mem_singleton] at mem
  subst u
  obtain ⟨l,r⟩:=CapturedTuple.bounds enc
  norm_num at l r
  constructor <;> linarith

private theorem curve_secant {z t : ℝ} (hz : z∈Icc (24/55:ℝ) (7/16)) (ht : t∈Icc (24/55:ℝ) (7/16)) :
    (curve t-curve z)*(t-z) ≤ (1/3)*(t-z)^2 := by
  have a : 157/16≤12-5*t := by linarith [ht.2]
  have b : 157/16≤12-5*z := by linarith [hz.2]
  have pos : 0<(12-5*t)*(12-5*z) := mul_pos (by linarith) (by linarith)
  have lb : 96≤(12-5*t)*(12-5*z) := by nlinarith only [mul_le_mul a b (by norm_num) (by linarith)]
  have id : (curve t-curve z)*((12-5*t)*(12-5*z))=32*(t-z) := by
    have et : curve t*(12-5*t)=4+t := div_mul_cancel₀ _ (by linarith)
    have ez : curve z*(12-5*z)=4+z := div_mul_cancel₀ _ (by linarith)
    linear_combination (12-5*z)*et-(12-5*t)*ez
  apply (mul_le_mul_iff_left₀ pos).mp
  have scale:=mul_le_mul_of_nonneg_right lb (sq_nonneg (t-z))
  linear_combination (t-z)*id + (1/3)*scale

/-- Two crossings force a single crossing with arbitrarily short secants
whose slopes are bounded above by the explicit slope bound of the curve. -/
theorem slow_at_crossing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (ord : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc x y,f z=curve z ∧ ∀ δ>0,∃ t∈Icc x y,0 < |t-z| ∧ |t-z| < δ ∧
      (f t-f z)*(t-z)≤(1/3)*(t-z)^2 := by
  have sub : Icc x y ⊆ Icc (0:ℝ) 1 := fun _ p=>⟨hx.1.le.trans p.1,p.2.trans hy.2.le⟩
  have cont : ContinuousOn curve (Icc x y) := by
    unfold curve
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht;linarith [(sub ht).2]
  obtain ⟨z,mem,eq,all⟩:=adverse_point ord ((hf.1.mono sub).sub cont) (sub_eq_zero.mpr cx) (sub_eq_zero.mpr cy)
  have eqz : f z=curve z := sub_eq_zero.mp eq
  refine ⟨z,mem,eqz,?_⟩
  intro δ dp
  obtain ⟨t,tm,d1,d2,sign⟩:=all δ dp
  refine ⟨t,tm,d1,d2,?_⟩
  change (t-z)*(f t-curve t)≤0 at sign
  rw [eqz]
  have low:=crossing_nine hf hx cx
  have high:=crossing_nine hf hy cy
  have contained : Icc x y ⊆ Icc (24/55:ℝ) (7/16) := fun _ p=>⟨low.1.trans p.1,p.2.trans high.2⟩
  linarith only [sign,curve_secant (contained mem) (contained tm)]
end MinkowskiLocalSlopes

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

namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820

private theorem ordered {n i j : ℕ} (h : i ≤ j) (cap : j ≤ 2^n) : point n i ≤ point n j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    apply (ih (by omega)).trans
    have w:=width n m (by omega)
    have pos : (0:ℝ) ≤ 1/((vertex n m).2*(vertex n (m+1)).2:ℝ) := by positivity
    linarith

theorem nearby_wide {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (uv : u < v)
    (slow : 3*(f v-f u) ≤ v-u) (n : ℕ)
    (low : 3 ≤ (2:ℝ)^n*(v-u)) (high : (2:ℝ)^n*(v-u) < 6) :
    ∃ i < 2^n,(vertex n i).2*(vertex n (i+1)).2 ≤ 2^n ∧
      |(i:ℝ)-2^n*f u| ≤ 3 ∧ |(i:ℝ)-2^n*f v| ≤ 3 := by
  obtain ⟨j,jb,ju,uj,jh,hj⟩:=locate hf hu n
  obtain ⟨k,kb,kv,vk,kh,hk⟩:=locate hf hv n
  have jk : j ≤ k := by
    by_contra! bad
    have h:=ordered (n:=n) (i:=k+1) (j:=j) (by omega) jb.le
    linarith
  have fact:=(mul_le_mul_of_nonneg_left slow (show (0:ℝ) ≤ 2^n by positivity))
  have dist : (k:ℝ) < j+3 := by linarith only [fact,high,kh,hj]
  have kd' : k < j+3 := by exact_mod_cast dist
  have kd : k ≤ j+2 := by omega
  have exists_ : ∃ i, j ≤ i ∧ i ≤ k ∧ (vertex n i).2*(vertex n (i+1)).2 ≤ 2^n := by
    by_contra! none
    have narrow (i : ℕ) (ji : j ≤ i) (ik : i ≤ k) :
        (2:ℝ)^n*(point n (i+1)-point n i) < 1 := by
      rw [width n i (by omega),mul_one_div]
      have pos : 0 < ((vertex n i).2*(vertex n (i+1)).2:ℝ) := by
        exact_mod_cast Nat.mul_pos (positive n i) (positive n (i+1))
      apply (div_lt_iff₀ pos).mpr
      rw [one_mul]
      exact_mod_cast none i ji ik
    have endpts:=mul_le_mul_of_nonneg_left (sub_le_sub vk ju) (show (0:ℝ) ≤ 2^n by positivity)
    have w0:=narrow j le_rfl jk
    rcases (show k=j ∨ k=j+1 ∨ k=j+2 by omega) with h|h|h
    · subst k;linarith only [w0,endpts,low]
    · subst k;have w1:=narrow (j+1) (by omega) le_rfl
      linarith only [w0,w1,endpts,low]
    · subst k;have w1:=narrow (j+1) (by omega) (by omega)
      have w2:=narrow (j+2) (by omega) le_rfl
      linarith only [w0,w1,w2,endpts,low]
  obtain ⟨i,ji,ik,room⟩:=exists_
  have a : (j:ℝ) ≤ i := by exact_mod_cast ji
  have b : (i:ℝ) ≤ k := by exact_mod_cast ik
  refine ⟨i,by omega,room,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
end MinkowskiLocalSlopes.Mesh

namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820

private theorem choose_level {v : ℝ} (pos : 0 < v) (base : ℕ) (small : v < 3/2^base) :
    ∃ n>base,3≤(2:ℝ)^n*v ∧ (2:ℝ)^n*v<6 := by
  classical
  have found : ∃ n : ℕ,3≤(2:ℝ)^n*v := by
    obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (3/v) (show (1:ℝ)<2 by norm_num)
    exact ⟨n,((div_lt_iff₀ pos).mp h).le⟩
  let n:=Nat.find found
  have lo : 3≤(2:ℝ)^n*v := Nat.find_spec found
  have tooSmall:= (lt_div_iff₀ (show 0<(2:ℝ)^base by positivity)).mp small
  have late : base<n := by
    by_contra! early
    have z:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) early) pos.le
    linarith
  refine ⟨n,late,lo,?_⟩
  have prev : ¬3≤(2:ℝ)^(n-1)*v := Nat.find_min found (show n-1<n by omega)
  have same : (2:ℝ)^n=2^(n-1)*2 := by rw [←pow_succ,show n-1+1=n by omega]
  rw [same]
  linarith

theorem recurring_wide {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (xy : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc (24/55:ℝ) (7/16), f z=curve z ∧ ∀ base : ℕ, ∃ n>base,∃ j<2^n,
      (vertex n j).2*(vertex n (j+1)).2≤2^n ∧ |(j:ℝ)-2^n*curve z|≤3 := by
  obtain ⟨z,mem,eq,slow⟩:=slow_at_crossing hf hx hy xy cx cy
  have all : Icc x y ⊆ Icc (0:ℝ) 1 := fun _ h=>⟨hx.1.le.trans h.1,h.2.trans hy.2.le⟩
  have lx:=crossing_nine hf hx cx
  have ry:=crossing_nine hf hy cy
  refine ⟨z,⟨lx.1.trans mem.1,mem.2.trans ry.2⟩,eq,?_⟩
  intro base
  obtain ⟨t,ht,ne,small,slope⟩:=slow (3/(2:ℝ)^base) (by positivity)
  obtain ⟨n,late,lo,hi⟩:=choose_level ne base small
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp ne)) with before|after
  · have abs : |t-z|=z-t := by rw [abs_of_neg (sub_neg.mpr before)];ring
    rw [abs] at lo hi
    have cheap : 3*(f z-f t)≤z-t := by
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr before)).mp
      linarith only [slope]
    obtain ⟨j,jb,room,_,close⟩:=nearby_wide hf (all ht) (all mem) before cheap n lo hi
    exact ⟨n,late,j,jb,room,eq ▸ close⟩
  · have abs := abs_of_pos (sub_pos.mpr after)
    rw [abs] at lo hi
    have cheap : 3*(f t-f z)≤t-z := by
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr after)).mp
      linarith only [slope]
    obtain ⟨j,jb,room,close,_⟩:=nearby_wide hf (all mem) (all ht) after cheap n lo hi
    exact ⟨n,late,j,jb,room,eq ▸ close⟩
end MinkowskiLocalSlopes.Mesh

namespace MinkowskiLocalSlopes.Mesh

def den (n j : ℕ) := (vertex n j).2

theorem ratio (n j : ℕ) (valid : j<2^n) :
    den n (j+1) ≤ (n+1)*den n j ∧ den n j ≤ (n+1)*den n (j+1) := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using valid
          subst j;decide
  | succ n ih=>
    have limit : j/2<2^n := by rw [pow_succ] at valid;omega
    obtain ⟨a,b⟩:=ih _ limit
    have stay (u v : ℕ) : u ≤ (n+1+1)*(u+v) := by
      exact (Nat.le_add_right u v).trans (Nat.le_mul_of_pos_left _ (by omega))
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have x : j=2*(j/2) := by omega
      have y : j+1=2*(j/2)+1 := by omega
      change _ ∧ _
      simp only [den] at *
      rw [(congrArg (vertex (n+1)) y).trans (odd_vertex n _),(congrArg (vertex (n+1)) x).trans (even_vertex n _)]
      simp only [add]
      constructor
      · rw [Nat.add_mul,Nat.one_mul];omega
      · exact stay _ _
    · have x : j=2*(j/2)+1 := by omega
      have y : j+1=2*(j/2+1) := by omega
      simp only [den] at *
      rw [(congrArg (vertex (n+1)) y).trans (even_vertex n _),(congrArg (vertex (n+1)) x).trans (odd_vertex n _)]
      simp only [add]
      constructor
      · simpa [Nat.add_comm (vertex n (j/2)).2] using stay (vertex n (j/2+1)).2 (vertex n (j/2)).2
      · rw [Nat.add_mul,Nat.one_mul];omega

theorem walk (n j d : ℕ) (limit : j+d ≤ 2^n) :
    den n (j+d) ≤ (n+1)^d*den n j ∧ den n j ≤ (n+1)^d*den n (j+d) := by
  induction d with
  | zero=>simp
  | succ d ih=>
    obtain ⟨a,b⟩:=ih (by omega)
    obtain ⟨l,r⟩:=ratio n (j+d) (by omega)
    rw [Nat.add_succ,pow_succ]
    constructor
    · calc
        _  ≤  (n+1)*den n (j+d) := l
        _  ≤  (n+1)*((n+1)^d*den n j) := Nat.mul_le_mul_left _ a
        _ = _ := by ring
    · calc
        _  ≤  (n+1)^d*den n (j+d) := b
        _  ≤  (n+1)^d*((n+1)*den n (j+d+1)) := Nat.mul_le_mul_left _ r
        _ = _ := by ring

theorem close_four {n i j : ℕ} (ic : i ≤ 2^n) (jc : j ≤ 2^n) (il : i ≤ j+4) (jl : j ≤ i+4) :
    den n i ≤ (n+1)^4*den n j := by
  rcases le_total i j with le|le
  · have id : i+(j-i)=j := by omega
    have bound:=(walk n i (j-i) (by omega)).2
    rw [id] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  · have id : j+(i-j)=i := by omega
    have bound:=(walk n j (i-j) (by omega)).1
    rw [id] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

end MinkowskiLocalSlopes.Mesh

namespace MinkowskiLocalSlopes.Mesh.Blocks
structure Mtx where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq
def Mtx.act (m : Mtx) (x : ℕ×ℕ) := (m.a*x.1+m.b*x.2,m.c*x.1+m.d*x.2)
def Mtx.goL (m : Mtx) : Mtx := ⟨m.a,m.b,m.a+m.c,m.b+m.d⟩
def Mtx.goR (m : Mtx) : Mtx := ⟨m.a+m.c,m.b+m.d,m.c,m.d⟩
def mat : ℕ→ℕ→Mtx
  | 0,_=>⟨1,0,0,1⟩
  | n+1,i=>let m:=mat n (i/2); if i%2=0 then m.goL else m.goR

theorem det (n i : ℕ) : (mat n i).a*(mat n i).d=(mat n i).b*(mat n i).c+1 := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    have v:=ih (i/2)
    rw [mat];split <;> simp only [Mtx.goL,Mtx.goR] <;> nlinarith only [v]

def gain (n i : ℕ) := 4*(mat n i).b*(mat n i).c+1

theorem gain_le (n i p q : ℕ) : gain n i*(p*q)≤((mat n i).act (p,q)).1*((mat n i).act (p,q)).2 := by
  let m:=mat n i
  have eq : m.a*m.d=m.b*m.c+1:=det n i
  have aux : (m.b*m.c*p*q)^2≤(m.a*m.c*p^2)*(m.b*m.d*q^2) := by
    calc
      _ = (m.b*m.c)*(m.b*m.c*p^2*q^2) := by ring
      _ ≤ (m.a*m.d)*(m.b*m.c*p^2*q^2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have z:=two_mul_le_add_of_sq_le_mul (Nat.zero_le (m.a*m.c*p^2)) (Nat.zero_le (m.b*m.d*q^2)) aux
  have rep:=congrArg (fun e=>e*(p*q)) eq
  change (4*m.b*m.c+1)*(p*q)≤(m.a*p+m.b*q)*(m.c*p+m.d*q)
  nlinarith only [z,rep]

def ds (n j : ℕ) := (den n j,den n (j+1))
private theorem pairL (n j : ℕ) : ds (n+1) (2*j)=((ds n j).1,(ds n j).1+(ds n j).2) := by
  simp [ds,den,even_vertex,odd_vertex,add]
private theorem pairR (n j : ℕ) : ds (n+1) (2*j+1)=((ds n j).1+(ds n j).2,(ds n j).2) := by
  simp [ds,den,show 2*j+1+1=2*(j+1) by omega,even_vertex,odd_vertex,add]

theorem at_block (w n j i : ℕ) (lim : i<2^w) :
    ds (n+w) (2^w*j+i)=(mat w i).act (ds n j) := by
  induction w generalizing i with
  | zero=>have z : i=0 := by simpa using lim
          subst i;simp [mat,Mtx.act]
  | succ w ih=>
    have bound : i/2<2^w := by rw [pow_succ] at lim;omega
    have step:=ih (i/2) bound
    have mult : 2^(w+1)*j=2*(2^w*j) := by rw [pow_succ];ring
    rcases Nat.mod_two_eq_zero_or_one i with e|e
    · have id : 2^(w+1)*j+i=2*(2^w*j+i/2) := by rw [mult];omega
      rw [id,Nat.add_succ,pairL,step,mat,if_pos e]
      simp [Mtx.act,Mtx.goL];ring
    · have id : 2^(w+1)*j+i=2*(2^w*j+i/2)+1 := by rw [mult];omega
      rw [id,Nat.add_succ,pairR,step,mat,if_neg (by omega)]
      simp [Mtx.act,Mtx.goR];ring

theorem expand6 (n j i : ℕ) (h : i<64) :
    gain 6 i*(den n j*den n (j+1))≤den (n+6) (64*j+i)*den (n+6) (64*j+i+1) := by
  have small : i<2^6 := h
  have eq:=at_block 6 n j i small
  change _≤(ds (n+6) (2^6*j+i)).1*(ds (n+6) (2^6*j+i)).2
  rw [eq]
  exact gain_le _ _ _ _

theorem uniform_product : 2^400≤((List.range 64).map (gain 6)).prod := by decide +kernel
end MinkowskiLocalSlopes.Mesh.Blocks

namespace MinkowskiLocalSlopes.Mesh.Blocks
open Finset

def digits : ℕ→ℕ→List ℕ
  | 0,_=>[]
  | m+1,j=>(j%64)::digits m (j/64)

def area (n j : ℕ) := den n j*den n (j+1)

theorem total_gain (m j : ℕ) : ((digits m j).map (gain 6)).prod≤area (6*m) j := by
  induction m generalizing j with
  | zero=>simp only [digits,List.map_nil,List.prod_nil,Nat.mul_zero]
          exact Nat.mul_pos (positive _ _) (positive _ _)
  | succ m ih=>
    have rem : j%64<64:=Nat.mod_lt _ (by decide)
    have eq : 64*(j/64)+j%64=j := Nat.div_add_mod j 64
    have step:=expand6 (6*m) (j/64) (j%64) rem
    rw [eq] at step
    simp only [digits,List.map_cons,List.prod_cons,Nat.mul_succ,area] at *
    exact (Nat.mul_le_mul_left _ (ih (j/64))).trans step

theorem bounded_digit (m j : ℕ) : ∀ a∈digits m j,a<64 := by
  induction m generalizing j with
  | zero=>simp [digits]
  | succ m ih=>
    intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ _ h

theorem frequency_growth {m j v : ℕ} (freq : ∀ i<64,v≤(digits m j).count i) :
    2^(400*v)≤area (6*m) j := by
  let xs:=digits m j
  have sub : xs.toFinset⊆range 64 := fun a h=>mem_range.mpr (bounded_digit m j a (List.mem_toFinset.mp h))
  have eq : (xs.map (gain 6)).prod=∏ i∈range 64,(gain 6 i)^xs.count i := by
    rw [prod_list_map_count]
    apply prod_subset sub
    intro i _ off
    simp [List.count_eq_zero_of_not_mem (fun h=>off (List.mem_toFinset.mpr h))]
  have val : 2^400≤∏ i∈range 64,gain 6 i := by decide +kernel
  calc
    2^(400*v) = (2^400)^v := pow_mul _ _ _
    _ ≤ (∏ i∈range 64,gain 6 i)^v := Nat.pow_le_pow_left val v
    _ = ∏ i∈range 64,(gain 6 i)^v := by rw [Finset.prod_pow]
    _ ≤ ∏ i∈range 64,(gain 6 i)^xs.count i := by
      apply Finset.prod_le_prod'
      intro i hi
      apply Nat.pow_le_pow_right _ (freq i (mem_range.mp hi))
      simp [gain]
    _ = _ := eq.symm
    _ ≤ area (6*m) j := total_gain m j
end MinkowskiLocalSlopes.Mesh.Blocks

namespace MinkowskiLocalSlopes.Mesh.Blocks

theorem area_ancestor (n r j : ℕ) : area n (j/2^r)≤area (n+r) j := by
  let d:=j%2^r
  have room : d<2^r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have eq : 2^r*(j/2^r)+d=j := Nat.div_add_mod j _
  have h:=at_block r n (j/2^r) d room
  rw [eq] at h
  have grow:=gain_le r d (den n (j/2^r)) (den n (j/2^r+1))
  have one : 0<gain r d := by simp [gain]
  change _ ≤ ((mat r d).act (ds n (j/2^r))).1*((mat r d).act (ds n (j/2^r))).2 at grow
  rw [←h] at grow
  exact (Nat.le_mul_of_pos_left _ one).trans grow

private theorem scale_next {k : ℕ} (hk : 2≤k) :
    (k+2)^8≤16*(k+1)^8 := by
  have b : 3*(k+2)≤4*(k+1) := by omega
  have exp:=Nat.pow_le_pow_left b 8
  rw [Nat.mul_pow,Nat.mul_pow] at exp
  have scaled : 3^8*(k+2)^8≤3^8*(16*(k+1)^8) := calc
    _ ≤ 4^8*(k+1)^8 := exp
    _ ≤ (3^8*16)*(k+1)^8 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left scaled (by decide)

theorem scale_bound (k : ℕ) (big : 256≤k) : (396*(k+1))^8*2^395<2^(4*k) := by
  induction k,big using Nat.le_induction with
  | base=>decide +kernel
  | succ k prev ih=>
    rw [show 4*(k+1)=4*k+4 by omega,pow_add]
    have f:=scale_next (show 2≤k by omega)
    calc
      (396*(k+1+1))^8*2^395 ≤ 396^8*(16*(k+1)^8)*2^395 := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f)
      _ = ((396*(k+1))^8*2^395)*2^4 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem frequent_expands {n j : ℕ} (large : 101376≤n)
    (freq : ∀ i<64,n/396≤(digits (n/6) (j/2^(n%6))).count i) :
    (n+1)^8*2^n<area n j := by
  let k:=n/396
  have lo : 256≤k := by dsimp [k];omega
  have nh : n≤396*k+395 := by dsimp [k];omega
  have ub : n+1≤396*(k+1) := by omega
  have count:=frequency_growth freq
  have step:=area_ancestor (6*(n/6)) (n%6) j
  rw [Nat.div_add_mod] at step
  apply lt_of_lt_of_le _ (count.trans step)
  change _<2^(400*k)
  calc
    _ ≤ (396*(k+1))^8*2^(396*k+395) := Nat.mul_le_mul (Nat.pow_le_pow_left ub 8) (Nat.pow_le_pow_right (by decide) nh)
    _ = ((396*(k+1))^8*2^395)*2^(396*k) := by rw [pow_add];ring
    _ < 2^(4*k)*2^(396*k) := Nat.mul_lt_mul_of_pos_right (scale_bound _ lo) (Nat.two_pow_pos _)
    _ = _ := by rw [←pow_add];congr 1;omega
end MinkowskiLocalSlopes.Mesh.Blocks

namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset OMA.S_oeis_a048820

noncomputable def indexAt (y : ℝ) (n : ℕ) : ℕ := ⌊(2:ℝ)^n*y⌋₊
noncomputable def wordFrequency (y : ℝ) (n i : ℕ) : ℕ :=
  (digits (n/6) (indexAt y n/2^(n%6))).count i

private theorem local_area {n j : ℕ} {y : ℝ} (nonneg : 0≤y) (ltOne : y<1)
    (jb : j<2^n) (near : |(j:ℝ)-2^n*y|≤3) (cheap : area n j≤2^n) :
    area n (indexAt y n)≤(n+1)^8*2^n := by
  let i:=indexAt y n
  have zpos : 0≤(2:ℝ)^n*y := mul_nonneg (by positivity) nonneg
  have bot : (i:ℝ)≤2^n*y := Nat.floor_le zpos
  have top : (2:ℝ)^n*y < i+1 := Nat.lt_floor_add_one _
  have ib : i<2^n := by
    apply (Nat.floor_lt zpos).mpr
    push_cast
    simpa using mul_lt_mul_of_pos_left ltOne (show (0:ℝ)<2^n by positivity)
  obtain ⟨left,right⟩:=abs_le.mp near
  have ij : i≤j+4 := by exact_mod_cast (show (i:ℝ)≤j+4 by linarith)
  have ji : j ≤ i+4 := by exact_mod_cast (show (j:ℝ) ≤ i+4 by linarith)
  have a:=close_four ib.le jb.le ij ji
  have b:=close_four (n:=n) (i:=i+1) (j:=j+1) (by omega) (by omega) (by omega) (by omega)
  calc
    area n (indexAt y n) ≤ (n+1)^4*den n j*((n+1)^4*den n (j+1)) := Nat.mul_le_mul a b
    _ = (n+1)^8*area n j := by unfold area;ring
    _ ≤ _ := Nat.mul_le_mul_left _ cheap

/-- Two distinct crossings force a fixed six-bit word to be underrepresented infinitely often
in the binary expansion of the ordinate of one crossing. The blocks are aligned at its first digit. -/
theorem recurring_rare_word {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (xy : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc (24/55:ℝ) (7/16), f z=curve z ∧ ∃ i : Fin 64,∀ base : ℕ,
      ∃ n>base,wordFrequency (curve z) n i<n/396 := by
  classical
  obtain ⟨z,hz,eq,wide⟩:=recurring_wide hf hx hy xy cx cy
  have yp : 0≤curve z := by unfold curve;exact div_nonneg (by linarith [hz.1]) (by linarith [hz.2])
  have ylt : curve z<1 := by unfold curve;apply (div_lt_one (by linarith [hz.2])).mpr;linarith [hz.2]
  refine ⟨z,hz,eq,?_⟩
  have bad (base : ℕ) : ∃ n>base,∃ i : Fin 64,wordFrequency (curve z) n i<n/396 := by
    obtain ⟨n,late,j,jb,cheap,near⟩:=wide (max base 101376)
    have big : 101376≤n := by omega
    have small:=local_area yp ylt jb near cheap
    refine ⟨n,by omega,?_⟩
    by_contra! every
    apply (not_lt_of_ge small)
    apply frequent_expands big
    intro i hi
    exact every ⟨i,hi⟩
  by_contra! ends
  choose cutoff no using ends
  let B:=Finset.univ.sup cutoff
  obtain ⟨n,late,i,low⟩:=bad B
  have ub : cutoff i≤B:=Finset.le_sup (Finset.mem_univ i)
  exact (not_lt_of_ge (no i n (lt_of_le_of_lt ub late))) low
end MinkowskiLocalSlopes.Mesh.Blocks

/-! Exclusion of fixed points of Minkowski's question mark function on `(0, 5/12]` and `[3/7, 1/2)`. -/

namespace OMA.P_oeis_a048820_R1_H2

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

private lemma iter_left {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (b : ℝ) (hb : 1 ≤ b) (n : ℕ) :
    f (1 / (b + n)) = f (1 / b) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : 0 < b + n := by positivity
    have ht : 1 / (b + n) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_iff₀ hd).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hh := hf.2.2.2.2 _ ht
    have he : (1 / (b + n)) / (1 + 1 / (b + n)) = 1 / (b + (n + 1 : ℕ)) := by
      push_cast; field_simp; ring
    rw [he, ih] at hh
    rw [hh, pow_succ]; ring

private lemma minkSmall {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1 / 4) : f x < x := by
  have hfour : 4 ≤ 1 / x := (le_div_iff₀ hx).2 (by linarith)
  let n := ⌊1 / x - 1⌋₊
  let b : ℝ := 1 / x - n
  have hn : 3 ≤ n := Nat.le_floor (by change (3 : ℝ) ≤ 1 / x - 1; linarith)
  have hb : 1 ≤ b := by dsimp [b, n]; linarith [Nat.floor_le (by linarith : 0 ≤ 1 / x - 1)]
  have hb' : b < 2 := by dsimp [b, n]; linarith [Nat.lt_floor_add_one (1 / x - 1)]
  have he : b + n = 1 / x := by dsimp [b]; ring
  have hfb := (minkRange hf (1 / b) ⟨by positivity, (div_le_iff₀ (by linarith : 0 < b)).2 (by linarith)⟩).2
  have hv := iter_left hf b hb n
  rw [he, one_div_one_div] at hv
  have hpow : ∀ k : ℕ, 3 ≤ k → (k : ℝ) + 2 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => push_cast; rw [pow_succ]; linarith
  have h2 : (1 / x) < 2 ^ n := by linarith [hpow n hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  calc f x = f (1 / b) / 2 ^ n := hv
    _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right hfb h2pos.le
    _ < x := by
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hx).mp h2
      linarith

private lemma minkHigh {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (x : ℝ) (hx1 : 4 / 9 ≤ x) (hx2 : x < 1 / 2) : x < f x := by
  have h1x : 0 < 1 - x := by linarith
  let v := (1 - 2 * x) / (1 - x)
  have hv_pos : 0 < v := div_pos (by linarith) h1x
  have hv_le : v ≤ 1 / 5 := by
    dsimp [v]; rw [div_le_iff₀ h1x]; linarith
  have hfive : 5 ≤ 1 / v := (le_div_iff₀ hv_pos).2 (by linarith)
  let n := ⌊1 / v - 1⌋₊
  let b : ℝ := 1 / v - n
  have hn : 4 ≤ n := Nat.le_floor (by change (4 : ℝ) ≤ 1 / v - 1; linarith)
  have hb : 1 ≤ b := by dsimp [b, n]; linarith [Nat.floor_le (by linarith : 0 ≤ 1 / v - 1)]
  have hb' : b < 2 := by dsimp [b, n]; linarith [Nat.lt_floor_add_one (1 / v - 1)]
  have he : b + n = 1 / v := by dsimp [b]; ring
  have hfb := (minkRange hf (1 / b) ⟨by positivity, (div_le_iff₀ (by linarith : 0 < b)).2 (by linarith)⟩).2
  have hv_eq := iter_left hf b hb n
  rw [he, one_div_one_div] at hv_eq
  have hpow : ∀ k : ℕ, 4 ≤ k → 2 * (k : ℝ) + 3 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => push_cast; rw [pow_succ]; linarith
  have h2 : 2 * (1 / v) - 1 < 2 ^ n := by linarith [hpow n hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hfv_lt : f v < v / (2 - v) := by
    have h2v : 0 < 2 - v := by linarith
    calc f v = f (1 / b) / 2 ^ n := hv_eq
      _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right hfb h2pos.le
      _ < v / (2 - v) := by
        rw [div_lt_div_iff₀ h2pos h2v]
        have hmul2 : (2 - v) / v < 2 ^ n := by
          have : (2 - v) / v = 2 * (1 / v) - 1 := by field_simp [hv_pos.ne']
          linarith
        have := (div_lt_iff₀ hv_pos).mp hmul2
        linarith
  have h1v_mem : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hL : (1 - v) / (1 + (1 - v)) = x := by
    dsimp [v]; field_simp [h1x.ne']; ring
  have hfx : f x = (1 - f v) / 2 := by
    rw [← hL, hf.2.2.2.2 _ h1v_mem, hf.2.2.2.1 v ⟨by linarith, by linarith⟩]
  have hxv : x = (1 - v) / (2 - v) := by
    dsimp [v]; field_simp [h1x.ne']; ring
  have h2v : 0 < 2 - v := by linarith
  rw [hfx, hxv]
  have h1 : (1 - v / (2 - v)) / 2 = (1 - v) / (2 - v) := by field_simp [h2v.ne']; ring
  linarith

private lemma of_L {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {a b lo hi : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : ∀ t ∈ Icc a b, f t ∈ Icc lo hi) :
    ∀ x ∈ Icc (a / (1 + a)) (b / (1 + b)), f x ∈ Icc (lo / 2) (hi / 2) := by
  intro x hx
  have hx1 : x < 1 := by
    have : b / (1 + b) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith [hb.1]) (by norm_num)]; linarith [hb.2]
    linarith [hx.2]
  have h1x : 0 < 1 - x := by linarith
  let t := x / (1 - x)
  have hta : a ≤ t := by
    dsimp [t]; rw [le_div_iff₀ h1x]
    have h1 := (div_le_iff₀ (by linarith [ha.1] : 0 < 1 + a)).mp hx.1
    linarith
  have htb : t ≤ b := by
    dsimp [t]; rw [div_le_iff₀ h1x]
    have h2 := (le_div_iff₀ (by linarith [hb.1] : 0 < 1 + b)).mp hx.2
    linarith
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have hLt : t / (1 + t) = x := by
    apply (div_eq_iff (by linarith [ht01.1] : 1 + t ≠ 0)).2
    dsimp [t]; field_simp; ring
  have hft := h t ⟨hta, htb⟩
  rw [← hLt, hf.2.2.2.2 t ht01]
  exact ⟨by linarith [hft.1], by linarith [hft.2]⟩

private lemma of_R {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {a b lo hi : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : ∀ t ∈ Icc a b, f t ∈ Icc lo hi) :
    ∀ x ∈ Icc (1 / (2 - a)) (1 / (2 - b)), f x ∈ Icc ((1 + lo) / 2) ((1 + hi) / 2) := by
  intro x hx
  have h2a : 0 < 2 - a := by linarith [ha.2]
  have h2b : 0 < 2 - b := by linarith [hb.2]
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  let t := 2 - 1 / x
  have hta : a ≤ t := by
    dsimp [t]
    have h1 := (div_le_iff₀ h2a).mp hx.1
    have : 1 / x ≤ 2 - a := (div_le_iff₀ hxpos).mpr (by linarith)
    linarith
  have htb : t ≤ b := by
    dsimp [t]
    have h2 := (le_div_iff₀ h2b).mp hx.2
    have : 2 - b ≤ 1 / x := (le_div_iff₀ hxpos).mpr (by linarith)
    linarith
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hL1t : (1 - t) / (1 + (1 - t)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h1t.1 (by linarith [h1t.1]), (div_le_one (by linarith [h1t.1])).mpr (by linarith)⟩
  have hRt : 1 - (1 - t) / (1 + (1 - t)) = x := by
    dsimp [t]; field_simp [hxpos.ne']; ring
  have hft := h t ⟨hta, htb⟩
  have hfx : f x = (1 + f t) / 2 := by
    rw [← hRt, hf.2.2.2.1 _ hL1t, hf.2.2.2.2 _ h1t, hf.2.2.2.1 t ht01]; ring
  rw [hfx]
  exact ⟨by linarith [hft.1], by linarith [hft.2]⟩

private lemma band_le {f : ℝ → ℝ} {a b lo hi : ℝ}
    (h : ∀ x ∈ Icc a b, f x ∈ Icc lo hi) (hgap : hi < a) :
    ∀ x ∈ Icc a b, f x ≠ x := fun x hx hfx => by
  have := (h x hx).2; linarith [hx.1]

private lemma band_ge {f : ℝ → ℝ} {a b lo hi : ℝ}
    (h : ∀ x ∈ Icc a b, f x ∈ Icc lo hi) (hgap : b < lo) :
    ∀ x ∈ Icc a b, f x ≠ x := fun x hx hfx => by
  have := (h x hx).1; linarith [hx.2]

end OMA.P_oeis_a048820_R1_H2

theorem OMA.half_localization : OMA.R_oeis_a048820_R1.H2 := by
  intro f hf x hx hfx
  have h01 := OMA.P_oeis_a048820_R1_H2.minkRange hf
  have hL := fun {a b lo hi} ha hb h => OMA.P_oeis_a048820_R1_H2.of_L hf (a := a) (b := b) (lo := lo) (hi := hi) ha hb h
  have hR := fun {a b lo hi} ha hb h => OMA.P_oeis_a048820_R1_H2.of_R hf (a := a) (b := b) (lo := lo) (hi := hi) ha hb h
  -- Build needed Stern-Brocot intervals
  have iL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), f t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (0 : ℝ) / 2 = 0 by norm_num] using
      hL (by norm_num) (by norm_num) h01
  have iR : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, f t ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num] using
      hR (by norm_num) (by norm_num) h01
  have iLL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), f t ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
      show (0 : ℝ) / 2 = 0 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      hL (by norm_num) (by norm_num) iL
  have iRL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (2 / 3), f t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
      hR (by norm_num) (by norm_num) iL
  have iRR : ∀ t ∈ Set.Icc (2 / 3 : ℝ) 1, f t ∈ Set.Icc (3 / 4 : ℝ) 1 := by
    simpa only [show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num] using
      hR (by norm_num) (by norm_num) iR
  have iLRL : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 5), f t ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num] using
      hL (by norm_num) (by norm_num) iRL
  have iLRR : ∀ t ∈ Set.Icc (2 / 5 : ℝ) (1 / 2), f t ∈ Set.Icc (3 / 8 : ℝ) (1 / 2) := by
    simpa only [show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
      hL (by norm_num) (by norm_num) iRR
  -- [1/4, 2/7] = LLRL
  have b1 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (2 / 7), f t ∈ Set.Icc (1 / 8 : ℝ) (3 / 16) := by
    simpa only [show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num, show (2 / 5 : ℝ) / (1 + 2 / 5) = 2 / 7 by norm_num,
      show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num] using
      hL (by norm_num) (by norm_num) iLRL
  -- [2/7, 1/3] = LLRR
  have b2 : ∀ t ∈ Set.Icc (2 / 7 : ℝ) (1 / 3), f t ∈ Set.Icc (3 / 16 : ℝ) (1 / 4) := by
    simpa only [show (2 / 5 : ℝ) / (1 + 2 / 5) = 2 / 7 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
      show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      hL (by norm_num) (by norm_num) iLRR
  -- [1/3, 3/8] = LRLL
  have iRLL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 5), f t ∈ Set.Icc (1 / 2 : ℝ) (5 / 8) := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num] using
      hR (by norm_num) (by norm_num) iLL
  have b3 : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (3 / 8), f t ∈ Set.Icc (1 / 4 : ℝ) (5 / 16) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (3 / 5 : ℝ) / (1 + 3 / 5) = 3 / 8 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (5 / 8 : ℝ) / 2 = 5 / 16 by norm_num] using
      hL (by norm_num) (by norm_num) iRLL
  -- [3/8, 5/13] = LRLRL and [5/13, 2/5] = LRLRR
  have iRLRL : ∀ t ∈ Set.Icc (3 / 5 : ℝ) (5 / 8), f t ∈ Set.Icc (5 / 8 : ℝ) (11 / 16) := by
    simpa only [show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num, show (1 : ℝ) / (2 - 2 / 5) = 5 / 8 by norm_num,
      show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num, show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iLRL
  have iRLRR : ∀ t ∈ Set.Icc (5 / 8 : ℝ) (2 / 3), f t ∈ Set.Icc (11 / 16 : ℝ) (3 / 4) := by
    simpa only [show (1 : ℝ) / (2 - 2 / 5) = 5 / 8 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
      show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
      hR (by norm_num) (by norm_num) iLRR
  have b4 : ∀ t ∈ Set.Icc (3 / 8 : ℝ) (5 / 13), f t ∈ Set.Icc (5 / 16 : ℝ) (11 / 32) := by
    simpa only [show (3 / 5 : ℝ) / (1 + 3 / 5) = 3 / 8 by norm_num, show (5 / 8 : ℝ) / (1 + 5 / 8) = 5 / 13 by norm_num,
      show (5 / 8 : ℝ) / 2 = 5 / 16 by norm_num, show (11 / 16 : ℝ) / 2 = 11 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRLRL
  have b5 : ∀ t ∈ Set.Icc (5 / 13 : ℝ) (2 / 5), f t ∈ Set.Icc (11 / 32 : ℝ) (3 / 8) := by
    simpa only [show (5 / 8 : ℝ) / (1 + 5 / 8) = 5 / 13 by norm_num, show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num,
      show (11 / 16 : ℝ) / 2 = 11 / 32 by norm_num, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num] using
      hL (by norm_num) (by norm_num) iRLRR
  -- [2/5, 7/17] = LRRLLL and [7/17, 5/12] = LRRLLR
  have iRRLLL : ∀ t ∈ Set.Icc (2 / 3 : ℝ) (7 / 10), f t ∈ Set.Icc (3 / 4 : ℝ) (25 / 32) := by
    have iRLLL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (4 / 7), f t ∈ Set.Icc (1 / 2 : ℝ) (9 / 16) := by
      have iLLL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), f t ∈ Set.Icc (0 : ℝ) (1 / 8) := by
        simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num,
          show (0 : ℝ) / 2 = 0 by norm_num, show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using
          hL (by norm_num) (by norm_num) iLL
      simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 4) = 4 / 7 by norm_num,
        show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 8 : ℝ)) / 2 = 9 / 16 by norm_num] using
        hR (by norm_num) (by norm_num) iLLL
    simpa only [show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num, show (1 : ℝ) / (2 - 4 / 7) = 7 / 10 by norm_num,
      show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, show (1 + (9 / 16 : ℝ)) / 2 = 25 / 32 by norm_num] using
      hR (by norm_num) (by norm_num) iRLLL
  have iLR : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), f t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
      hL (by norm_num) (by norm_num) iR
  have iRRLLR : ∀ t ∈ Set.Icc (7 / 10 : ℝ) (5 / 7), f t ∈ Set.Icc (25 / 32 : ℝ) (13 / 16) := by
    have iRLLR : ∀ t ∈ Set.Icc (4 / 7 : ℝ) (3 / 5), f t ∈ Set.Icc (9 / 16 : ℝ) (5 / 8) := by
      have iLLR : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 3), f t ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := by
        simpa only [show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
          show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
          hL (by norm_num) (by norm_num) iLR
      simpa only [show (1 : ℝ) / (2 - 1 / 4) = 4 / 7 by norm_num, show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num,
        show (1 + (1 / 8 : ℝ)) / 2 = 9 / 16 by norm_num, show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num] using
        hR (by norm_num) (by norm_num) iLLR
    simpa only [show (1 : ℝ) / (2 - 4 / 7) = 7 / 10 by norm_num, show (1 : ℝ) / (2 - 3 / 5) = 5 / 7 by norm_num,
      show (1 + (9 / 16 : ℝ)) / 2 = 25 / 32 by norm_num, show (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iRLLR
  have b6 : ∀ t ∈ Set.Icc (2 / 5 : ℝ) (7 / 17), f t ∈ Set.Icc (3 / 8 : ℝ) (25 / 64) := by
    simpa only [show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num, show (7 / 10 : ℝ) / (1 + 7 / 10) = 7 / 17 by norm_num,
      show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num, show (25 / 32 : ℝ) / 2 = 25 / 64 by norm_num] using
      hL (by norm_num) (by norm_num) iRRLLL
  have b7 : ∀ t ∈ Set.Icc (7 / 17 : ℝ) (5 / 12), f t ∈ Set.Icc (25 / 64 : ℝ) (13 / 32) := by
    simpa only [show (7 / 10 : ℝ) / (1 + 7 / 10) = 7 / 17 by norm_num, show (5 / 7 : ℝ) / (1 + 5 / 7) = 5 / 12 by norm_num,
      show (25 / 32 : ℝ) / 2 = 25 / 64 by norm_num, show (13 / 16 : ℝ) / 2 = 13 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRRLLR
  -- [3/7, 10/23] = LRRRLLL, [10/23, 7/16] = LRRRLLR, [7/16, 4/9] = LRRRLR
  have iRRRLLL : ∀ t ∈ Set.Icc (3 / 4 : ℝ) (10 / 13), f t ∈ Set.Icc (7 / 8 : ℝ) (57 / 64) := by
    simpa only [show (1 : ℝ) / (2 - 2 / 3) = 3 / 4 by norm_num, show (1 : ℝ) / (2 - 7 / 10) = 10 / 13 by norm_num,
      show (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 by norm_num, show (1 + (25 / 32 : ℝ)) / 2 = 57 / 64 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLLL
  have iRRRLLR : ∀ t ∈ Set.Icc (10 / 13 : ℝ) (7 / 9), f t ∈ Set.Icc (57 / 64 : ℝ) (29 / 32) := by
    simpa only [show (1 : ℝ) / (2 - 7 / 10) = 10 / 13 by norm_num, show (1 : ℝ) / (2 - 5 / 7) = 7 / 9 by norm_num,
      show (1 + (25 / 32 : ℝ)) / 2 = 57 / 64 by norm_num, show (1 + (13 / 16 : ℝ)) / 2 = 29 / 32 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLLR
  have iRRRLR : ∀ t ∈ Set.Icc (7 / 9 : ℝ) (4 / 5), f t ∈ Set.Icc (29 / 32 : ℝ) (15 / 16) := by
    have iRRLR : ∀ t ∈ Set.Icc (5 / 7 : ℝ) (3 / 4), f t ∈ Set.Icc (13 / 16 : ℝ) (7 / 8) := by
      have iRLR : ∀ t ∈ Set.Icc (3 / 5 : ℝ) (2 / 3), f t ∈ Set.Icc (5 / 8 : ℝ) (3 / 4) := by
        simpa only [show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
          show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
          hR (by norm_num) (by norm_num) iLR
      simpa only [show (1 : ℝ) / (2 - 3 / 5) = 5 / 7 by norm_num, show (1 : ℝ) / (2 - 2 / 3) = 3 / 4 by norm_num,
        show (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 by norm_num, show (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 by norm_num] using
        hR (by norm_num) (by norm_num) iRLR
    simpa only [show (1 : ℝ) / (2 - 5 / 7) = 7 / 9 by norm_num, show (1 : ℝ) / (2 - 3 / 4) = 4 / 5 by norm_num,
      show (1 + (13 / 16 : ℝ)) / 2 = 29 / 32 by norm_num, show (1 + (7 / 8 : ℝ)) / 2 = 15 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLR
  have b8 : ∀ t ∈ Set.Icc (3 / 7 : ℝ) (10 / 23), f t ∈ Set.Icc (7 / 16 : ℝ) (57 / 128) := by
    simpa only [show (3 / 4 : ℝ) / (1 + 3 / 4) = 3 / 7 by norm_num, show (10 / 13 : ℝ) / (1 + 10 / 13) = 10 / 23 by norm_num,
      show (7 / 8 : ℝ) / 2 = 7 / 16 by norm_num, show (57 / 64 : ℝ) / 2 = 57 / 128 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLLL
  have b9 : ∀ t ∈ Set.Icc (10 / 23 : ℝ) (7 / 16), f t ∈ Set.Icc (57 / 128 : ℝ) (29 / 64) := by
    simpa only [show (10 / 13 : ℝ) / (1 + 10 / 13) = 10 / 23 by norm_num, show (7 / 9 : ℝ) / (1 + 7 / 9) = 7 / 16 by norm_num,
      show (57 / 64 : ℝ) / 2 = 57 / 128 by norm_num, show (29 / 32 : ℝ) / 2 = 29 / 64 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLLR
  have b10 : ∀ t ∈ Set.Icc (7 / 16 : ℝ) (4 / 9), f t ∈ Set.Icc (29 / 64 : ℝ) (15 / 32) := by
    simpa only [show (7 / 9 : ℝ) / (1 + 7 / 9) = 7 / 16 by norm_num, show (4 / 5 : ℝ) / (1 + 4 / 5) = 4 / 9 by norm_num,
      show (29 / 32 : ℝ) / 2 = 29 / 64 by norm_num, show (15 / 16 : ℝ) / 2 = 15 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLR
  -- Exclude all outside (5/12, 3/7)
  constructor
  · by_contra hle; push Not at hle
    by_cases h1 : x ≤ 1 / 4
    · exact absurd hfx (ne_of_lt (OMA.P_oeis_a048820_R1_H2.minkSmall hf x hx.1 h1))
    · by_cases h2 : x ≤ 2 / 7
      · exact OMA.P_oeis_a048820_R1_H2.band_le b1 (by norm_num) x ⟨by linarith, h2⟩ hfx
      · by_cases h3 : x ≤ 1 / 3
        · exact OMA.P_oeis_a048820_R1_H2.band_le b2 (by norm_num) x ⟨by linarith, h3⟩ hfx
        · by_cases h4 : x ≤ 3 / 8
          · exact OMA.P_oeis_a048820_R1_H2.band_le b3 (by norm_num) x ⟨by linarith, h4⟩ hfx
          · by_cases h5 : x ≤ 5 / 13
            · exact OMA.P_oeis_a048820_R1_H2.band_le b4 (by norm_num) x ⟨by linarith, h5⟩ hfx
            · by_cases h6 : x ≤ 2 / 5
              · exact OMA.P_oeis_a048820_R1_H2.band_le b5 (by norm_num) x ⟨by linarith, h6⟩ hfx
              · by_cases h7 : x ≤ 7 / 17
                · exact OMA.P_oeis_a048820_R1_H2.band_le b6 (by norm_num) x ⟨by linarith, h7⟩ hfx
                · exact OMA.P_oeis_a048820_R1_H2.band_le b7 (by norm_num) x ⟨by linarith, hle⟩ hfx
  · by_contra hge; push Not at hge
    by_cases h1 : x ≤ 10 / 23
    · exact OMA.P_oeis_a048820_R1_H2.band_ge b8 (by norm_num) x ⟨hge, h1⟩ hfx
    · by_cases h2 : x ≤ 7 / 16
      · exact OMA.P_oeis_a048820_R1_H2.band_ge b9 (by norm_num) x ⟨by linarith, h2⟩ hfx
      · by_cases h3 : x ≤ 4 / 9
        · exact OMA.P_oeis_a048820_R1_H2.band_ge b10 (by norm_num) x ⟨by linarith, h3⟩ hfx
        · exact absurd hfx (ne_of_gt (OMA.P_oeis_a048820_R1_H2.minkHigh hf x (by linarith) hx.2))
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset OMA.S_oeis_a048820

theorem index_truncate (y : ℝ) (s t : ℕ) : indexAt y (s+t)/2^t=indexAt y s := by
  unfold indexAt
  rw [←Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

end MinkowskiLocalSlopes.Mesh.Blocks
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
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset Filter OMA.S_oeis_a048820
def Slow (f : ℝ→ℝ) (z : ℝ) := ∀ δ>0,∃ t∈Icc (24/55:ℝ) (7/16),0 < |t-z| ∧ |t-z| < δ ∧
    (f t-f z)*(t-z)≤(1/3:ℝ)*(t-z)^2

end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Finset

def bisect (g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,h=>h
  | n+1,l,h=>
    let m:=(l+h)/2
    if 4096^3≤g*m^3 then bisect g n l m else bisect g n m h

private theorem bisect_valid {g n l h : ℕ} (good : 4096^3≤g*h^3) :
    4096^3≤g*(bisect g n l h)^3 := by
  induction n generalizing l h with
  | zero=>exact good
  | succ n ih=>rw [bisect];split <;> apply ih <;> assumption

def W (i : ℕ) := bisect (gain 12 i) 12 0 4096

theorem weight_valid (i : ℕ) : 4096^3≤gain 12 i*(W i)^3 := by
  apply bisect_valid
  exact Nat.le_mul_of_pos_left _ (by simp [gain])

def total : ℕ→ℕ→ℕ
  | 0,s=>W s
  | d+1,s=>total d s+total d (s+2^d)

theorem total_sum (d s : ℕ) : total d s=∑ i∈range (2^d),W (s+i) := by
  induction d generalizing s with
  | zero=>simp [total]
  | succ d ih=>
    rw [total,show 2^(d+1)=2^d+2^d by rw [pow_succ];omega,Finset.sum_range_add,ih,ih]
    simp only [Nat.add_assoc]

def mass : ℕ→ℕ→ℕ
  | 0,_=>1
  | m+1,j=>W (j%4096)*mass m (j/4096)

theorem growth (m j : ℕ) : 4096^(3*m)≤area (12*m) j*(mass m j)^3 := by
  induction m generalizing j with
  | zero=>simp [mass,area,den,vertex];split <;> decide
  | succ m ih=>
    have base:=ih (j/4096)
    have now:=weight_valid (j%4096)
    have areaStep : gain 12 (j%4096)*area (12*m) (j/4096)≤area (12*(m+1)) j := by
      obtain h:=at_block 12 (12*m) (j/4096) (j%4096) (Nat.mod_lt _ (by decide))
      have inc:=gain_le 12 (j%4096) (den (12*m) (j/4096)) (den (12*m) (j/4096+1))
      change _≤((mat 12 (j%4096)).act (ds (12*m) (j/4096))).1*((mat 12 (j%4096)).act (ds (12*m) (j/4096))).2 at inc
      rw [←h,show 2^12*(j/4096)+j%4096=j from Nat.div_add_mod j 4096] at inc
      exact (show 12*(m+1)=12*m+12 by omega) ▸ inc
    rw [Nat.mul_succ,pow_add,mass,mul_pow]
    calc
      _ ≤ (area (12*m) (j/4096)*(mass m (j/4096))^3)*(gain 12 (j%4096)*(W (j%4096))^3) := Nat.mul_le_mul base now
      _ = (gain 12 (j%4096)*area (12*m) (j/4096))*((W (j%4096))^3*(mass m (j/4096))^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ areaStep
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Finset

set_option maxRecDepth 60000 in
set_option maxHeartbeats 65000000 in
theorem alphabet : total 12 0=877270 := by decide +kernel

def poly (m : ℕ) := 16*(12*m+12)^3

def badPrefixes (m : ℕ) := (range (4096^m)).filter fun j=>256^m≤poly m*mass m j

theorem bad_of_area {n j : ℕ} (small : area n j≤(n+1)^8*2^n) :
    let m:=n/12
    256^m≤poly m*mass m (j/2^(n%12)) := by
  let m:=n/12
  let J:=j/2^(n%12)
  have id : 12*m+n%12=n:=Nat.div_add_mod _ _
  have start:=area_ancestor (12*m) (n%12) j
  rw [id] at start
  have bound:= (growth m J).trans (Nat.mul_le_mul_right _ (start.trans small))
  have a : n+1≤12*m+12:=by dsimp [m];omega
  have b : n≤12*m+12:=by omega
  have pp := Nat.mul_le_mul (Nat.pow_le_pow_left a 8) (Nat.pow_le_pow_right (by decide : 1≤2) b)
  have nine : (12*m+12)^8≤(12*m+12)^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have pp':=Nat.mul_le_mul_right (2^(12*m+12)) nine
  have result:=bound.trans (Nat.mul_le_mul_right _ (pp.trans pp'))
  have cancel : (16^m*256^m)^3≤(16^m*(poly m*mass m J))^3 := by
    calc
      _ = 4096^(3*m) := by rw [←mul_pow,show (16:ℕ)*256=4096 by decide,←pow_mul,Nat.mul_comm m 3]
      _ ≤ _ := result.trans_eq (by
        rw [pow_add,pow_mul (2:ℕ) 12 m]
        unfold poly
        rw [mul_pow,mul_pow,mul_pow,←pow_mul (16:ℕ) m 3, Nat.mul_comm m 3,pow_mul,
          ←pow_mul (12*m+12:ℕ) 3 3]
        ring)
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp cancel) (by positivity)
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Set Finset Filter OMA.S_oeis_a048820
def box (m j : ℕ) : Set ℝ:=Ico ((j:ℝ)/2^(12*m)) ((j+1:ℝ)/2^(12*m))
def covers (m : ℕ) : Set ℝ:=⋃ j∈badPrefixes m, box m j
def thin : Set ℝ:=limsup covers atTop

theorem slow_in_thin {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {z : ℝ}
    (hz : z∈Icc (24/55:ℝ) (7/16)) (slow : Slow f z) : f z∈thin := by
  have all : Icc (24/55:ℝ) (7/16) ⊆ Icc (0:ℝ) 1 := by intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have wide (base : ℕ) : ∃ n>base,∃ j<2^n, (vertex n j).2*(vertex n (j+1)).2≤2^n ∧ |(j:ℝ)-2^n*f z|≤3 := by
    obtain ⟨t,ht,ne,small,slope⟩:=slow (3/(2:ℝ)^base) (by positivity)
    obtain ⟨n,late,lo,hi⟩:=MinkowskiLocalSlopes.Mesh.choose_level ne base small
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp ne)) with before|after
    · have abs : |t-z|=z-t := by rw [abs_of_neg (sub_neg.mpr before)];ring
      rw [abs] at lo hi
      have cheap : 3*(f z-f t)≤z-t := by
        apply (mul_le_mul_iff_left₀ (sub_pos.mpr before)).mp
        linarith only [slope]
      obtain ⟨j,jb,room,_,close⟩:=nearby_wide hf (all ht) (all hz) before cheap n lo hi
      exact ⟨n,late,j,jb,room,close⟩
    · have abs := abs_of_pos (sub_pos.mpr after)
      rw [abs] at lo hi
      have cheap : 3*(f t-f z)≤t-z := by
        apply (mul_le_mul_iff_left₀ (sub_pos.mpr after)).mp
        linarith only [slope]
      obtain ⟨j,jb,room,close,_⟩:=nearby_wide hf (all hz) (all ht) after cheap n lo hi
      exact ⟨n,late,j,jb,room,close⟩
  have monotone:=MinkowskiLocalSlopes.Mesh.Orbit.increasing hf
  have yp : 0≤f z := by
    rw [←hf.2.1]
    exact monotone (by norm_num) (all hz) (all hz).1
  have ylt : f z<1 := by
    have value:=hf.2.2.2.1 (1/2) (by norm_num)
    norm_num at value
    have half : f (1/2)=1/2:=by linarith
    have le : f z≤f (1/2):=monotone (all hz) (by norm_num) (by linarith [hz.2])
    linarith
  apply Filter.mem_limsup_iff_frequently_mem.mpr
  rw [Filter.frequently_atTop]
  intro base
  obtain ⟨n,late,j,jb,cheap,near⟩:=wide (12*(base+1))
  let m:=n/12
  have depth : 12*m+n%12=n:=Nat.div_add_mod _ _
  have pref : indexAt (f z) n/2^(n%12)=indexAt (f z) (12*m) := by
    simpa only [depth] using index_truncate (f z) (12*m) (n%12)
  have small:=bad_of_area (MinkowskiLocalSlopes.Mesh.Blocks.local_area yp ylt jb near cheap)
  change 256^m≤poly m*mass m (indexAt (f z) n/2^(n%12)) at small
  rw [pref] at small
  have pos : 0≤(2:ℝ)^(12*m)*f z:=mul_nonneg (by positivity) yp
  have less : indexAt (f z) (12*m)<2^(12*m) := by
    apply (Nat.floor_lt pos).mpr
    push_cast
    simpa using mul_lt_mul_of_pos_left ylt (show (0:ℝ)<2^(12*m) by positivity)
  rw [pow_mul,show (2:ℕ)^12=4096 by decide] at less
  have mem : indexAt (f z) (12*m)∈badPrefixes m:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr less,small⟩
  refine ⟨m,by dsimp [m];omega,Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨mem,?_⟩⟩⟩
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (f z)] using Nat.floor_le pos),
    (lt_div_iff₀ (by positivity)).mpr (by simpa only [indexAt,mul_comm (f z)] using Nat.lt_floor_add_one ((2:ℝ)^(12*m)*f z))⟩
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Set Finset Filter
open scoped Topology

def atDigit (j i : ℕ) := W ((j/4096^i)%4096)
def sumWeight (m j : ℕ) := ∑ i∈range m,atDigit j i

theorem prod_weight (m j : ℕ) : ∏ i∈range m,atDigit j i=mass m j := by
  induction m generalizing j with
  | zero=>simp [mass]
  | succ m ih=>
    rw [Finset.prod_range_succ']
    have next (i : ℕ) : atDigit j (i+1)=atDigit (j/4096) i:=by
      unfold atDigit
      rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm (4096^i) 4096]
    simp_rw [next,ih]
    simp [atDigit,mass,Nat.mul_comm]

theorem mean_bound {m j : ℕ} (hm : 0 < m) :
    (mass m j:ℝ)^(m:ℝ)⁻¹ ≤ (sumWeight m j:ℝ)/m := by
  have h:=Real.geom_mean_le_arith_mean (range m) (fun _=>1) (fun i=>(atDigit j i:ℝ))
    (by intros;norm_num) (by simpa using (show (0:ℝ) < m by exact_mod_cast hm)) (by intros;positivity)
  simpa only [Real.rpow_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,one_mul,
    ←Nat.cast_prod,prod_weight,sumWeight,Nat.cast_sum] using h

private theorem eventually_poly {r : ℝ} (hr : 1<r) : ∀ᶠ m : ℕ in atTop,(poly m:ℝ)<r^m := by
  have lim:=tendsto_pow_const_div_const_pow_of_one_lt 3 hr
  have small:=lim.eventually_lt_const (show (0:ℝ)<1/(16*24^3) by norm_num)
  filter_upwards [small,eventually_ge_atTop 1] with m sm hi
  have h:=(div_lt_iff₀ (pow_pos (by linarith : 0<r) m)).mp sm
  have scale : 16*24^3*(m:ℝ)^3<r^m:=by norm_num at h ⊢;linarith only [h]
  have ge : (1:ℝ) ≤ (m:ℝ):=by exact_mod_cast hi
  have pp : (12*(m:ℝ)+12)^3≤(24*m)^3:=by gcongr <;> linarith
  unfold poly
  push_cast
  nlinarith only [pp,scale]

theorem recurrent_mean {y : ℝ} (thinY : y∈thin) {r : ℝ} (rp : 0<r) (low : r<256) :
    ∀ base : ℕ,∃ m>base,r*(m:ℝ)<(sumWeight m (indexAt y (12*m)):ℝ) := by
  have freq:=Filter.mem_limsup_iff_frequently_mem.mp thinY
  rw [Filter.frequently_atTop] at freq
  obtain ⟨cut,good⟩:=Filter.eventually_atTop.mp (eventually_poly (r:=256/r) (by rwa [one_lt_div rp]))
  intro base
  obtain ⟨m,late,mem⟩:=freq (max cut (base+1))
  obtain ⟨j,mem⟩:=Set.mem_iUnion.mp mem
  obtain ⟨bad,loc⟩:=Set.mem_iUnion.mp mem
  have hm : 0 < m:=by omega
  have den : (0:ℝ)<2^(12*m):=by positivity
  have l:=(div_le_iff₀ den).mp loc.1
  have u:=(lt_div_iff₀ den).mp loc.2
  have index : indexAt y (12*m)=j :=
    (Nat.floor_eq_iff (by nlinarith only [l,(Nat.cast_nonneg j : (0:ℝ)≤j)] : 0≤(2:ℝ)^(12*m)*y)).mpr
      ⟨by linarith only [l,mul_comm y ((2:ℝ)^(12*m))],by linarith only [u,mul_comm y ((2:ℝ)^(12*m))]⟩
  refine ⟨m,by omega,?_⟩
  rw [index]
  have small : (poly m:ℝ)<(256/r)^m:=good m (by omega)
  have base_ : (256:ℝ)^m≤(poly m:ℝ)*(mass m j:ℝ):=by exact_mod_cast (mem_filter.mp bad).2
  have root : r^m<(mass m j:ℝ) := by
    by_contra! bounded
    have prod_:=mul_le_mul_of_nonneg_left bounded (Nat.cast_nonneg (poly m))
    have strict:=mul_lt_mul_of_pos_right small (pow_pos rp m)
    rw [←mul_pow,div_mul_cancel₀ _ rp.ne'] at strict
    linarith
  have hreal : (0:ℝ) < m:=by exact_mod_cast hm
  have raised:=Real.rpow_lt_rpow (pow_nonneg rp.le m) root (inv_pos.mpr hreal)
  rw [←Real.rpow_natCast r m,←Real.rpow_mul rp.le,mul_inv_cancel₀ hreal.ne',Real.rpow_one] at raised
  exact (lt_div_iff₀ hreal).mp (raised.trans_le (mean_bound hm))
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Set OMA.S_oeis_a048820
def highMeans (w : ℝ) := ∀ r : ℝ,0<r → r<256 → ∀ base : ℕ,∃ m>base,
  r*(m:ℝ)<(sumWeight m (indexAt (32*w-13) (12*m)):ℝ)

/-- Every closed interval between distinct lower-half fixed points contains a fixed point
with recurring high averages of its aligned 12-bit weights after the first five binary digits. -/
theorem interval_witness {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : a∈Ioo (0:ℝ) (1/2)) (hb : b∈Ioo (0:ℝ) (1/2)) (ord : a<b) (fa : f a=a) (fb : f b=b) :
    ∃ w∈Icc a b, f w=w ∧ highMeans w := by
  obtain ⟨s,hs,as',fs⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf a ha fa) fa
  obtain ⟨t,ht,bt,ft⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf b hb fb) fb
  have sI : s∈Icc (0:ℝ) 1:=⟨hs.1.le,hs.2.le⟩
  have tI : t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le⟩
  have vs:=OMA.R_oeis_a048820_R1.branch_value hf sI
  have vt:=OMA.R_oeis_a048820_R1.branch_value hf tI
  rw [←as',fa] at vs
  rw [←bt,fb] at vt
  have mono_:=MinkowskiLocalSlopes.Mesh.Orbit.increasing hf
  have st : s<t:=by
    by_contra! fail
    linarith only [mono_ tI sI fail,vs,vt,ord]
  obtain ⟨z,hz,fz,slow⟩:=slow_at_crossing hf hs ht st fs ft
  have low:=crossing_nine hf hs fs
  have high:=crossing_nine hf ht ft
  have sub : Icc s t⊆Icc (24/55:ℝ) (7/16):=fun _ h=>⟨low.1.trans h.1,h.2.trans high.2⟩
  have zI : z∈Icc (0:ℝ) 1:=⟨sI.1.trans hz.1,hz.2.trans tI.2⟩
  have slows : Slow f z:=by
    intro δ pos
    obtain ⟨u,hu,ne,near,slope⟩:=slow δ pos
    exact ⟨u,sub hu,ne,near,slope⟩
  let w:=(5-2*z)/(12-5*z)
  have arg : w=(13+f z)/32:=by
    rw [fz]
    unfold w curve
    field_simp [show 12-5*z≠0 by linarith [zI.2]]
    <;> ring
  have fw : f w=w:=(OMA.R_oeis_a048820_R1.branch_value hf zI).trans arg.symm
  have lowVal:=mono_ sI zI hz.1
  have highVal:=mono_ zI tI hz.2
  refine ⟨w,⟨by linarith only [vs,arg,lowVal],by linarith only [vt,arg,highVal]⟩,fw,?_⟩
  intro r rp lt base
  rw [show 32*w-13=f z by linarith only [arg]]
  exact recurrent_mean (slow_in_thin hf (sub hz) slows) rp lt base

theorem gap_endpoint {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : a∈Ioo (0:ℝ) (1/2)) (hb : b∈Ioo (0:ℝ) (1/2)) (ord : a<b) (fa : f a=a) (fb : f b=b)
    (openGap : ∀ w∈Ioo a b,f w≠w) : highMeans a ∨ highMeans b := by
  obtain ⟨w,mem,fw,high⟩:=interval_witness hf ha hb ord fa fb
  rcases mem.1.eq_or_lt with eq|lt
  · exact Or.inl (eq ▸ high)
  rcases mem.2.eq_or_lt with eq|lt'
  · exact Or.inr (eq ▸ high)
  exact (openGap w ⟨lt,lt'⟩ fw).elim
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Finset Set OMA.S_oeis_a048820

def blockCount (m j i : ℕ) := ((range m).filter fun t=>j/4096^t%4096=i).card
def heavyWord (x : ℝ) := ∃ i : Fin 4096,∀ base : ℕ,∃ m>base,
  m < 3427*blockCount m (indexAt (32*x-13) (12*m)) i

theorem counted_weight (m j : ℕ) : ∑ i∈range 4096,W i*blockCount m j i=sumWeight m j := by
  have group (i : ℕ) : W i*blockCount m j i=∑ t∈range m,if j/4096^t%4096=i then W i else 0 := by
    rw [←Finset.sum_filter]
    simp [blockCount,Nat.mul_comm]
  simp_rw [group]
  rw [Finset.sum_comm,sumWeight]
  apply Finset.sum_congr rfl
  intro t _
  simp [atDigit,eq_comm,Nat.mod_lt _ (by decide : 0<4096)]

theorem uniform_bound {m j : ℕ} (all : ∀ i : Fin 4096,3427*blockCount m j i ≤ m) :
    3427*sumWeight m j≤877270*m := by
  have wt : ∑ i∈range 4096,W i=877270 := by
    simpa only [Nat.zero_add,show (2:ℕ)^12=4096 by decide] using (total_sum 12 0).symm.trans alphabet
  rw [←counted_weight,Finset.mul_sum]
  calc
    _ ≤ ∑ i∈range 4096,W i*m := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ = W i*(3427*blockCount m j i) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (all ⟨i,Finset.mem_range.mp hi⟩)
    _ = _ := by rw [←Finset.sum_mul,wt]

theorem heavy_of_means {x : ℝ} (high : highMeans x) : heavyWord x := by
  have existsHeavy (base : ℕ) : ∃ m>base,∃ i : Fin 4096,m < 3427*blockCount m (indexAt (32*x-13) (12*m)) i := by
    obtain ⟨m,late,h⟩:=high (877270/3427) (by norm_num) (by norm_num) base
    refine ⟨m,late,?_⟩
    by_contra! small
    have s:=uniform_bound small
    have cast : (3427:ℝ)*(sumWeight m (indexAt (32*x-13) (12*m)):ℝ)≤877270*(m:ℝ):=by exact_mod_cast s
    linarith only [cast,h]
  by_contra! no
  unfold heavyWord at no
  push Not at no
  choose cutoff bound using no
  let B:=Finset.univ.sup cutoff
  obtain ⟨m,late,i,excess⟩:=existsHeavy B
  have le : cutoff i≤B:=Finset.le_sup (Finset.mem_univ i)
  exact (not_lt_of_ge (bound i m (lt_of_le_of_lt le late))) excess

theorem heavy_in_interval {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : a∈Ioo (0:ℝ) (1/2)) (hb : b∈Ioo (0:ℝ) (1/2)) (ord : a<b) (fa : f a=a) (fb : f b=b) :
    ∃ w∈Icc a b, f w=w ∧ heavyWord w := by
  obtain ⟨w,loc,fw,means⟩:=interval_witness hf ha hb ord fa fb
  exact ⟨w,loc,fw,heavy_of_means means⟩
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R10.H2 := by
  intro f hf a ha fa b hb fb lt
  obtain ⟨w,hw,fw,i,late⟩:=MinkowskiLocalSlopes.Mesh.Blocks.Twelve.heavy_in_interval hf ha hb lt fa fb
  exact ⟨w,hw,fw,i,late⟩
