import OMAReductions.R_oeis_a048820_R1_H3_R17
open private OMA.R_oeis_a048820_R1.branch_value OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1

/-! Four explicitly certified families of Farey chords exclude the binary words 100, 010, 0110 and 0111111 at a one-sided fixed contact. The crossing parametrization is due to @julianibarz. Credit: @Oceanswave. -/
/-! Integer-coordinate certificates for the surviving Stern–Brocot intervals. Credit: @Oceanswave. -/


namespace MinkowskiMidpoints

structure Cell where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  deriving DecidableEq, Repr

def left (u : Cell) : Cell := ⟨u.a,u.b,u.a+u.c,u.b+u.d,2*u.j⟩
def right (u : Cell) : Cell := ⟨u.a+u.c,u.b+u.d,u.c,u.d,2*u.j+1⟩
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.j*(12*u.d-5*u.c) ≤ 2^n*(4*u.d+u.c) ∧
    2^n*(4*u.b+u.a) ≤ (u.j+1)*(12*u.b-5*u.a))

def live : ℕ → List Cell
  | 0 => [⟨0,1,1,1,0⟩]
  | n+1 => ((live n).flatMap fun u => [left u,right u]).filter (possible (n+1))


private theorem shape (n : ℕ) {u : Cell} (hu : u∈live n) :
    u.b ≤ Nat.fib (n+2) ∧ u.d ≤ Nat.fib (n+2) ∧
    u.b+u.d ≤ Nat.fib (n+3) ∧ 0<u.b ∧ 0<u.d ∧ u.a≤u.b ∧ u.c≤u.d := by
  induction n generalizing u with
  | zero =>
    simp [live] at hu
    subst u
    decide
  | succ n ih =>
    obtain ⟨v,hv,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp hu).1
    obtain ⟨hb,hd,hs,bp,dp,ab,cd⟩ := ih hv
    have fib : Nat.fib (n+1+3)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two
    have grow : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    rcases child with rfl|rfl <;> dsimp [left,right] <;> simp only [show n+1+2=n+3 by omega] <;> omega

end MinkowskiMidpoints


namespace MinkowskiMidpoints

structure Residual where
  t : ℤ
  u : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq, Repr

def coordinates (n : ℕ) (v : Cell) : Residual :=
  let t : ℤ := 12*v.b-5*v.a
  let u : ℤ := 12*v.d-5*v.c
  ⟨t,u,v.j*t-2^n*(4*v.b+v.a),v.j*u-2^n*(4*v.d+v.c)⟩

def leftR (v : Residual) : Residual := ⟨v.t,v.t+v.u,2*v.d,2*(v.d+v.e)⟩
def rightR (v : Residual) : Residual := ⟨v.t+v.u,v.u,2*(v.d+v.e)+v.t+v.u,2*v.e+v.u⟩
def keepR (v : Residual) := decide (v.e≤0 ∧ 0≤v.d+v.t)

theorem left_coords (n : ℕ) (v : Cell) : coordinates (n+1) (left v)=leftR (coordinates n v) := by
  dsimp [coordinates,left,leftR];push_cast;rw [pow_succ]
  congr 1 <;> ring

theorem right_coords (n : ℕ) (v : Cell) : coordinates (n+1) (right v)=rightR (coordinates n v) := by
  dsimp [coordinates,right,rightR];push_cast;rw [pow_succ]
  congr 1 <;> ring

theorem possible_coords (n : ℕ) (v : Cell) (ab : v.a≤v.b) (cd : v.c≤v.d) :
    possible n v=keepR (coordinates n v) := by
  dsimp [possible,coordinates,keepR]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  zify [show 5*v.c≤12*v.d by omega,show 5*v.a≤12*v.b by omega]
  constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> nlinarith

def tickR (xs : List Residual) :=
  (xs.flatMap fun v =>[leftR v,rightR v]).filter keepR

def rowsR : ℕ → List Residual
  | 0 => [⟨12,7,-4,-5⟩]
  | n+1 => tickR (rowsR n)


private theorem one_coords (n : ℕ) {v : Cell} (hv : v∈live n) :
    (([left v,right v].filter (possible (n+1))).map (coordinates (n+1)))=
    [leftR (coordinates n v),rightR (coordinates n v)].filter keepR := by
  obtain ⟨_,_,_,_,_,ab,cd⟩ := MinkowskiMidpoints.shape n hv
  have l := possible_coords (n+1) (left v) (by simpa [left] using ab)
    (by dsimp [left];omega)
  have r := possible_coords (n+1) (right v) (by dsimp [right];omega)
    (by simpa [right] using cd)
  rw [left_coords] at l;rw [right_coords] at r
  cases hl : possible (n+1) (left v) <;> cases hr : possible (n+1) (right v) <;>
    simp only [List.filter_cons,List.filter_nil,←l,←r,hl,hr,Bool.false_eq_true,if_false,if_true,
      List.map_cons,List.map_nil,left_coords,right_coords]

theorem residual_eq (n : ℕ) : (live n).map (coordinates n)=rowsR n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have push (xs : List Cell) (sub : ∀ x∈xs, x∈live n) :
        (((xs.flatMap (fun v => [left v,right v])).filter (possible (n+1))).map (coordinates (n+1)))=
          tickR (xs.map (coordinates n)) := by
      induction xs with
      | nil => rfl
      | cons v vs rest =>
        have entry := one_coords n (sub _ List.mem_cons_self)
        have tail := rest (fun t ht => sub t (List.mem_cons_of_mem _ ht))
        simpa only [tickR,List.flatMap_cons,List.filter_append,List.map_append,List.map_cons] using
          (congrArg₂ (·++·) entry tail)
    change _=tickR (rowsR n)
    rw [←ih]
    exact push (live n) (fun _ h => h)

end MinkowskiMidpoints

namespace MinkowskiMidpoints

abbrev Tup := ℕ × ℕ × ℕ × ℕ × ℕ

def pack (u : Cell) : Tup := (u.a,u.b,u.c,u.d,u.j)

theorem pack_inj : Function.Injective pack := by
  intro u v h;cases u;cases v;simp_all [pack]

def children : Tup → List Tup := fun (a,b,c,d,j) =>
  [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]
def keep (n : ℕ) : Tup → Bool := fun (a,b,c,d,j) =>
  decide (j*(12*d-5*c) ≤ 2^n*(4*d+c) ∧ 2^n*(4*b+a) ≤ (j+1)*(12*b-5*a))
def tupleLayer : ℕ → List Tup := Nat.rec [(0,1,1,1,0)]
  (fun n prev => (prev.flatMap children).filter (keep (n+1)))

private theorem map_step (n : ℕ) (xs : List Cell) :
    (((xs.flatMap fun u => [left u,right u]).filter (possible n)).map pack)=
      ((xs.map pack).flatMap children).filter (keep n) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons,List.filter_append,List.map_append,List.map_cons,ih]
    congr 1
    change ([left u,right u].filter (possible n)).map pack=[pack (left u),pack (right u)].filter (keep n)
    have eq (v : Cell) : keep n (pack v)=possible n v := rfl
    cases x : possible n (left u) <;> cases y : possible n (right u) <;>
      simp only [List.filter_cons,List.filter_nil,eq,x,y,Bool.false_eq_true,if_false,if_true,List.map_nil,List.map_cons]


theorem tuple_layer_eq (n : ℕ) : (live n).map pack=tupleLayer n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((live n).flatMap fun u => [left u,right u]).filter (possible (n+1))).map pack=
      ((tupleLayer n).flatMap children).filter (keep (n+1))
    rw [←ih,map_step]

theorem member_pack {n : ℕ} {u : Cell} : pack u∈tupleLayer n ↔ u∈live n := by
  rw [←tuple_layer_eq,List.mem_map]
  exact ⟨fun ⟨v,h,e⟩ => pack_inj e ▸ h,fun h => ⟨u,h,rfl⟩⟩

end MinkowskiMidpoints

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

theorem coarsest {a b : ℝ} (ha : 0<a) (hb : b<1) (ab : a<b) :
    ∃ m k : ℕ, k%2=1 ∧ (k:ℝ)-1≤2^m*a ∧ 2^m*a<k ∧ (k:ℝ)<2^m*b ∧ 2^m*b≤k+1 := by
  classical
  let P (n : ℕ) := ∃ k : ℕ, (2:ℝ)^n*a<k ∧ (k:ℝ)<2^n*b
  have ex : ∃ n : ℕ,P n := by
    obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (2/(b-a)) (show (1:ℝ)<2 by norm_num)
    have span:=(div_lt_iff₀ (sub_pos.mpr ab)).mp h
    have nn : 0≤(2:ℝ)^n*a := by positivity
    refine ⟨n,⌊(2:ℝ)^n*a⌋₊+1,?_,?_⟩
    · simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((2:ℝ)^n*a)
    · push_cast
      linarith [Nat.floor_le nn]
  have nonzero : Nat.find ex≠0 := by
    intro z
    obtain ⟨k,h₁,h₂⟩ := z ▸ Nat.find_spec ex
    simp only [pow_zero,one_mul] at h₁ h₂
    have lo : (0:ℝ)<k := lt_trans ha h₁
    have hi : (k:ℝ)<1 := lt_trans h₂ hb
    have lo' : 0<k := by exact_mod_cast lo
    have hi' : k<1 := by exact_mod_cast hi
    omega
  let u:=Nat.find ex-1
  have suc : u+1=Nat.find ex := by dsimp [u];omega
  have prev : ¬P u := Nat.find_min ex (by omega)
  obtain ⟨k,kl,kr⟩:=Nat.find_spec ex
  rw [←suc,pow_succ] at kl kr
  have odd : k%2=1 := by
    by_contra! h
    have same : 2*(k/2)=k := by omega
    have eq : (2:ℝ)*(k/2:ℕ)=k := by exact_mod_cast same
    apply prev
    exact ⟨k/2,by linarith,by linarith⟩
  have natEq : 2*(k/2)+1=k := by omega
  have eq : (2:ℝ)*(k/2:ℕ)+1=k := by exact_mod_cast natEq
  refine ⟨u+1,k,odd,?_,?_,?_,?_⟩ <;> rw [pow_succ]
  · by_contra! fail
    exact prev ⟨k/2,by linarith,by linarith⟩
  · exact kl
  · exact kr
  · by_contra! fail
    apply prev
    refine ⟨k/2+1,?_,?_⟩ <;> push_cast <;> linarith

theorem trapped {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : 0<a) (hb : b<1) (ab : a<b) (fa : f a=a) (fb : f b=b) :
    ∃ m k : ℕ, k%2=1 ∧ a<(k:ℝ)/2^m ∧ (k:ℝ)/2^m<b ∧
      ∀ i : ℕ, |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|≤1/2^m := by
  obtain ⟨m,k,odd,bl,kl,kr,br⟩:=coarsest ha hb ab
  have pos : (0:ℝ)<2^m := by positivity
  have ar : a<(k:ℝ)/2^m := (lt_div_iff₀ pos).mpr (by linarith)
  have rb : (k:ℝ)/2^m<b := (div_lt_iff₀ pos).mpr (by linarith)
  have maps : MapsTo f (Icc a b) (Icc a b) := by
    intro x hx
    have inside_ : Icc a b ⊆ Icc (0:ℝ) 1 := fun _ he=>⟨ha.le.trans he.1,he.2.trans hb.le⟩
    have left:=increasing hf (inside_ ⟨le_rfl,ab.le⟩) (inside_ hx) hx.1
    have right:=increasing hf (inside_ hx) (inside_ ⟨ab.le,le_rfl⟩) hx.2
    exact ⟨fa ▸ left,fb ▸ right⟩
  refine ⟨m,k,odd,ar,rb,fun i=>?_⟩
  have inside_:=maps.iterate i (show (k:ℝ)/2^m∈Icc a b from ⟨ar.le,rb.le⟩)
  obtain ⟨lo,hi⟩:=inside_
  have lower : ((k:ℝ)-1)/2^m≤a := (div_le_iff₀ pos).mpr (by linarith)
  have upper : b≤((k:ℝ)+1)/2^m := (le_div_iff₀ pos).mpr (by linarith)
  rw [sub_div] at lower
  rw [add_div] at upper
  exact abs_le.mpr ⟨by linarith,by linarith⟩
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

private theorem small_denom (n j : ℕ) (lim : j≤2^(n+2)) : (vertex (n+2) j).2<2^(n+2) := by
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

end MinkowskiLocalSlopes.Mesh.Orbit

namespace MinkowskiSeparation
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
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

def Nondyadic (y:ℝ):Prop:=∀ n j:ℕ,y≠(j:ℝ)/2^n

end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology

theorem nondyadic_reflect {x:ℝ} (xp:0≤x) (nd:Nondyadic x):Nondyadic (1-x):=by
  intro n j eq
  have P:0 < (2:ℝ)^n:=by positivity
  have id:=(eq_div_iff P.ne').mp eq
  have fit:j≤2^n:=by exact_mod_cast (by nlinarith only [id,mul_nonneg xp P.le] : (j:ℝ)≤2^n)
  apply nd n (2^n-j)
  rw [Nat.cast_sub fit,Nat.cast_pow,Nat.cast_ofNat]
  apply (eq_div_iff P.ne').mpr
  linarith only [id]

theorem reflected_address {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (nd:Nondyadic x) (n:ℕ):
    address x n+address (1-x) n+1=2^n:=by
  let M:ℝ:=2^n
  have pos:0 < M:=by dsimp [M];positivity
  obtain ⟨a,b⟩:=cell_address unit.1 n
  obtain ⟨c,d⟩:=cell_address (sub_nonneg.mpr unit.2) n
  have strict:(address x n:ℝ) < (2:ℝ)^n*x:=a.lt_of_ne (by
    intro eq;apply nd n (address x n);apply (eq_div_iff pos.ne').mpr;rw [mul_comm,←eq])
  have lo:address x n+address (1-x) n < 2^n:=by
    exact_mod_cast (by linarith only [strict,c] : (address x n:ℝ)+address (1-x) n < (2:ℝ)^n)
  have hi:2^n < address x n+address (1-x) n+2:=by
    exact_mod_cast (by linarith only [b,d] : (2:ℝ)^n < (address x n:ℝ)+address (1-x) n+2)
  omega

theorem reflected_bit {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (nd:Nondyadic x) (n:ℕ):
    bit (1-x) n=(!bit x n):=by
  have cur:=reflected_address unit nd n
  have nxt:=reflected_address unit nd (n+1)
  rw [address_succ unit.1,address_succ (sub_nonneg.mpr unit.2),pow_succ] at nxt
  cases a:bit x n <;> cases b:bit (1-x) n <;> simp_all <;> omega

theorem reflected_maximum {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (wide:x∈Icc (1/4:ℝ) (3/4)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):
    IsLocalMax (fun t=>f t-t) (1-x):=by
  have unit:x∈Icc (0:ℝ) 1:=⟨by linarith [wide.1],by linarith [wide.2]⟩
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f x-x≤f v-v}∈𝓝 x from valley)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min δ (1/4),lt_min dp (by norm_num),?_⟩
  intro y near
  rw [Real.dist_eq] at near
  have yb:|y-(1-x)| < 1/4:=near.trans_le (min_le_right ..)
  obtain ⟨lo,hi⟩:=abs_lt.mp yb
  have yu:1-y∈Icc (0:ℝ) 1:=⟨by linarith [wide.1],by linarith [wide.2]⟩
  have h:=ball (show 1-y∈Metric.ball x δ by
    rw [Metric.mem_ball,Real.dist_eq,show 1-y-x= -(y-(1-x)) by ring,abs_neg]
    exact near.trans_le (min_le_left ..))
  change f x-x≤f (1-y)-(1-y) at h
  have H:=hf.2.2.2.1 (1-y) yu
  rw [show 1-(1-y)=y by ring] at H
  change f y-y≤f (1-x)-(1-x)
  rw [hf.2.2.2.1 x unit,fx]
  linarith only [h,H,fx]

end MinkowskiSeparation.MixedGrowth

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

namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

def above (N l j k:ℕ):Prop:=
  let L:=weights N l; let J:=weights N j; let R:=weights N k
  let a:=((j:ℤ)+1-l)*det L R; let b:=((k:ℤ)-l)*det L J
  l < j ∧ j < k ∧ k≤2^N ∧ 0 < det L J ∧ 0 < det J R ∧
    a*J.1 < b*R.1 ∧ a*J.2 ≤ b*R.2

instance (N l j k:ℕ):Decidable (above N l j k):=by unfold above;infer_instance

theorem chord_slope {m i N l j k:ℕ} (fit:i < 2^m) (check_:above N l j k):
    let P:=fun v=>point (m+N) (2^N*i+v)
    P l < P j ∧ P j < P k ∧ ((j:ℝ)+1-l)*(P k-P l) < ((k:ℝ)-l)*(P j-P l):=by
  obtain ⟨lj,jk,limit,dl,dj,left_,right_⟩:=check_
  let U:=2^N*i
  let P:=fun v=>point (m+N) (U+v)
  let D:=fun v:ℕ=>((vertex (m+N) (U+v)).2:ℝ)
  let L:=weights N l;let J:=weights N j;let R:=weights N k
  let A:ℝ:=((j:ℝ)+1-l)*det L R;let B:ℝ:=((k:ℝ)-l)*det L J
  have leftR:A*J.1 < B*R.1:=by dsimp [A,B,L,J,R];exact_mod_cast left_
  have rightR:A*J.2≤B*R.2:=by dsimp [A,B,L,J,R];exact_mod_cast right_
  let p:=vertex m i;let q:=vertex m (i+1)
  have weights_ (v:ℕ) (hv:v≤2^N):D v=(weights N v).1*p.2+(weights N v).2*q.2:=by
    dsimp [D,U,p,q];rw [vertex_coordinates _ _ _ _ hv];simp [combine]
  have strict:A*D j < B*D k:=by
    rw [weights_ j (by omega),weights_ k limit]
    have g:=mul_lt_mul_of_pos_right leftR (show 0 < (p.2:ℝ) by exact_mod_cast positive m i)
    have h:=mul_le_mul_of_nonneg_right rightR (show 0≤(q.2:ℝ) by positivity)
    change A*(J.1*p.2+J.2*q.2) < B*(R.1*p.2+R.2*q.2)
    linarith only [g,h]
  have denpos (v:ℕ):0 < D v:=by dsimp [D];exact_mod_cast positive (m+N) (U+v)
  have w (a b:ℕ) (ha:a≤2^N) (hb:b≤2^N):
      (P b-P a)*(D a*D b)=(det (weights N a) (weights N b):ℝ):=point_coordinates fit ha hb
  have W:=w l j (by omega) (by omega)
  have V:=w l k (by omega) limit
  have E:=w j k (by omega) limit
  have grow {a b:ℕ} (h:0 < (P b-P a)*(D a*D b)):P a < P b:=
    sub_pos.mp ((mul_pos_iff_of_pos_right (mul_pos (denpos _) (denpos _))).mp h)
  refine ⟨grow (W ▸ (by exact_mod_cast dl)),grow (E ▸ (by exact_mod_cast dj)),?_⟩
  change ((j:ℝ)+1-l)*(P k-P l) < ((k:ℝ)-l)*(P j-P l)
  change (((j:ℝ)+1-l)*_) *D j < (((k:ℝ)-l)*_)*D k at strict
  change _=(det L J:ℝ) at W;change _=(det L R:ℝ) at V
  rw [←V,←W] at strict
  apply (mul_lt_mul_iff_left₀ (mul_pos (mul_pos (denpos l) (denpos j)) (denpos k))).mp
  linarith only [strict]

theorem chord_excludes {a b c L J K M z:ℝ} (ab:a < b) (bc:b < c)
    (left_:z+L≤M*a) (right_:z+K≤M*c) (upper:M*b < z+J+1)
    (slope:(J+1-L)*(c-a) < (K-L)*(b-a)):False:=by
  have h:=mul_le_mul_of_nonneg_right left_ (sub_nonneg.mpr bc.le)
  have g:=mul_le_mul_of_nonneg_right right_ (sub_nonneg.mpr ab.le)
  have v:=mul_lt_mul_of_pos_right upper (sub_pos.mpr (ab.trans bc))
  linarith only [h,g,v,slope]

end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords

def block (s:ℕ→Bool) (m:ℕ):ℕ→ℕ
  | 0=>0
  | t+1=>2*block s m t+if s (m+t) then 1 else 0

theorem block_lt (s:ℕ→Bool) (m n:ℕ):block s m n < 2^n:=by
  induction n with
  | zero=>simp [block]
  | succ n ih=>rw [block,pow_succ];split <;> omega

theorem block_append (s:ℕ→Bool) (m n h:ℕ):
    block s m (n+h)=2^h*block s m n+block s (m+n) h:=by
  induction h with
  | zero=>simp [block]
  | succ h ih=>
    rw [←Nat.add_assoc,block,block.eq_2 s (m+n),ih,pow_succ,←Nat.add_assoc]
    ring

theorem block_address {x:ℝ} (xp:0≤x) (m n:ℕ):
    address x (m+n)=2^n*address x m+block (bit x) m n:=by
  induction n with
  | zero=>simp [block]
  | succ n ih=>rw [←Nat.add_assoc,address_succ xp,block,ih,pow_succ];ring

theorem block_prefix_bounds {s:ℕ→Bool} {m n h j:ℕ} (prefix_:block s m n=j):
    2^h*j≤block s m (n+h) ∧ block s m (n+h) < 2^h*(j+1):=by
  rw [block_append,prefix_,Nat.mul_succ]
  have sz:=block_lt s (m+n) h
  omega

end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded0 : ∀ j:Fin 8,above 6 31 (32+j.val) 47:=by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded1 : ∀ j:Fin 16,above 7 0 (32+j.val) 59:=by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded2 : ∀ j:Fin 256,above 12 0 (1536+j.val) 1915:=by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded3 : ∀ j:Fin 16,above 11 1007 (1008+j.val) 1503:=by decide +kernel
end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set
open scoped Topology

theorem point_order {n a b:ℕ} (ab:a≤b) (bound:b≤2^n):point n a≤point n b:=by
  induction b,ab using Nat.le_induction with
  | base=>rfl
  | succ j _ ih=>
    apply (ih (by omega)).trans
    have h:=width n j (by omega)
    have zero:(0:ℝ)≤1/((vertex n j).2*(vertex n (j+1)).2:ℝ):=by positivity
    linarith only [h,zero]

theorem fixed_cell {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x n;i < 2^n ∧ point n i≤x ∧ x≤point n (i+1):=by
  obtain ⟨i,sz,lo,hi,L,R⟩:=locate hf ⟨unit.1,unit.2.le⟩ n
  rw [fx] at L R
  have strict:(2:ℝ)^n*x < (i:ℝ)+1:=R.lt_of_ne (by
    intro eq;apply nd n (i+1);apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm,Nat.cast_add,Nat.cast_one];exact eq)
  have idx:address x n=i:=(Nat.floor_eq_iff (mul_nonneg (by positivity) unit.1)).mpr ⟨L,strict⟩
  rw [idx];exact ⟨sz,lo,hi⟩

theorem supporting_blocks {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,∀ N l k:ℕ,¬above N l (block (bit x) m N) k:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v≤f x-x}∈𝓝 x from peak)
  obtain ⟨T,ht⟩:=exists_nat_gt (1/δ)
  refine ⟨T,?_⟩
  intro m late N l k test
  let i:=address x m
  let U:=2^N*i
  let j:=block (bit x) m N
  let M:ℝ:=2^(m+N)
  let P:=fun v=>point (m+N) (U+v)
  obtain ⟨fit,A,B⟩:=fixed_cell hf unit fx nd m
  change i < 2^m at fit
  change point m i≤x at A;change x≤point m (i+1) at B
  have w:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m i fit
  have small:1/((m:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have s:1 < (T:ℝ)*δ:=(div_lt_iff₀ dp).mp ht
    have tm:(T:ℝ)≤ m:=by exact_mod_cast late
    nlinarith only [s,mul_le_mul_of_nonneg_right tm dp.le,dp])
  have UB:U+2^N≤2^(m+N):=by
    rw [pow_add,mul_comm (2^m)]
    dsimp [U];rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ fit
  have endpoints (v:ℕ) (sz:v≤2^N):(U:ℝ)+v≤M*P v:=by
    have left:=point_order (n:=m+N) (show U≤U+v by omega) (by omega)
    have right_:=point_order (n:=m+N) (show U+v≤U+2^N by omega) UB
    rw [show U+2^N=2^N*(i+1) by dsimp [U];ring,MinkowskiLocalSlopes.Mesh.Orbit.inherited] at right_
    change point (m+N) (2^N*i)≤P v at left
    rw [MinkowskiLocalSlopes.Mesh.Orbit.inherited] at left
    change P v≤point m (i+1) at right_
    have ev:=ball (show P v∈Metric.ball x δ by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [A,B,left,right_,w,small])
    change f (P v)-P v≤f x-x at ev
    have fixedV:= (mesh_value hf (n:=m+N) (i:=U+v) (by omega)).2
    change f (P v)=((U+v:ℕ):ℝ)/M at fixedV
    rw [fx,fixedV] at ev
    have mp:0 < M:=by dsimp [M];positivity
    have z:((U+v:ℕ):ℝ)/M≤P v:=by linarith
    simpa only [Nat.cast_add,mul_comm] using (div_le_iff₀ mp).mp z
  have idx:address x (m+N)=U+j:=block_address unit.1 m N
  obtain ⟨_,F,_⟩:=fixed_cell hf unit fx nd (m+N)
  have dy:=(cell_address unit.1 (m+N)).2
  rw [idx] at F dy
  change P j≤x at F
  have u:M*P j < (U:ℝ)+j+1:=(mul_le_mul_of_nonneg_left F (show 0≤M by dsimp [M];positivity)).trans_lt
    (by simpa only [Nat.cast_add] using dy)
  obtain ⟨ab,bc,ch⟩:=chord_slope fit test
  exact chord_excludes ab bc (endpoints l (by exact test.1.le.trans (test.2.1.le.trans test.2.2.1)))
    (endpoints k test.2.2.1) u ch

end MinkowskiSeparation.MixedGrowth.Chords

namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def contactWords (s:ℕ→Bool):Prop:=∃ T:ℕ,∀ m≥T,
    block s m 3≠4 ∧ block s m 3≠2 ∧ block s m 4≠6 ∧ block s m 7≠63

theorem exclude_short {s:ℕ→Bool} {m k h q l r:ℕ}
    (cert:∀ a:Fin (2^h),above (k+h) l (2^h*q+a.val) r)
    (free_:∀ N l r:ℕ,¬above N l (block s m N) r):block s m k≠q:=by
  intro eq
  have chosen:=cert ⟨block s (m+k) h,block_lt ..⟩
  apply free_ (k+h) l r
  simpa only [block_append,eq] using chosen

theorem max_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    contactWords (bit x):=by
  obtain ⟨T,all_⟩:=supporting_blocks hf unit fx nd peak
  refine ⟨T,fun m late=>?_⟩
  have free_:=all_ m late
  exact ⟨exclude_short (h:=3) excluded0 free_,exclude_short (h:=4) excluded1 free_,
    exclude_short (h:=8) excluded2 free_,exclude_short (h:=4) excluded3 free_⟩

theorem min_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):
    contactWords (fun n=> !bit x n):=by
  have l:=win.1;have r:=win.2
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith,by linarith⟩
  have dom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith,by linarith⟩
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have id:(fun n=> !bit x n)=bit (1-x):=funext (fun n=>(reflected_bit dom nd n).symm)
  rw [id]
  exact max_forbidden hf ⟨by linarith [dom.2],by linarith [half.1]⟩ (by rw [hf.2.2.2.1 x dom,fx])
    (nondyadic_reflect dom.1 nd) (reflected_maximum hf wide fx valley)

end MinkowskiSeparation.MixedGrowth.Chords

open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17.H4:=by
  intro f hf y win fy
  have half:y∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  constructor
  · intro peak
    exact max_forbidden hf ⟨half.1.le,by linarith [half.2]⟩ fy (fun n j=>Orbit.no_left_dyadic hf half fy n j) peak
  · intro valley;exact min_forbidden hf win fy valley
