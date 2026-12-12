import OMAReductions.R_oeis_a048820_R1_H3_R6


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

namespace MinkowskiLocalSlopes
open Set
theorem required : OMA.R_oeis_a048820_R1_H3_R6.H2 := by
  intro f hf x hx fx y hy fy xy
  have lx:=crossing_nine hf hx fx
  have ry:=crossing_nine hf hy fy
  have sub : Icc x y ⊆ Icc (24/55:ℝ) (7/16) := fun _ h=>⟨lx.1.trans h.1,h.2.trans ry.2⟩
  obtain ⟨z,hz,val,near⟩:=slow_at_crossing hf hx hy xy fx fy
  refine ⟨z,sub hz,val,?_⟩
  intro δ hd
  obtain ⟨t,ht,e,dist,g⟩:=near δ hd
  exact ⟨t,sub ht,e,dist,g⟩
end MinkowskiLocalSlopes
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R6.H2 := MinkowskiLocalSlopes.required
