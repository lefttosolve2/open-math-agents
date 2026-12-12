import OMAReductions.R_oeis_a048820_R1_H3_R2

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

private theorem gap (n : ℕ) (hn : 12≤n) : 12*Nat.fib (n+3)<2^(n+1) := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n lo ih =>
    have fib : Nat.fib (n+1+3)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two
    have grow : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ
    rw [pow_succ]
    omega

/-- At the mediant of each surviving cell the dyadic midpoint differs
from the target curve, at every depth. -/
theorem no_mediant_cross (n : ℕ) {u : Cell} (hu : u∈live n) :
    (2*u.j+1)*(12*(u.b+u.d)-5*(u.a+u.c)) ≠ 2^(n+1)*(4*(u.b+u.d)+(u.a+u.c)) := by
  by_cases small : n<12
  · have check : ∀ i : Fin 12, (live i.val).all (fun z =>
        (2*z.j+1)*(12*(z.b+z.d)-5*(z.a+z.c)) !=
        2^(i.val+1)*(4*(z.b+z.d)+(z.a+z.c)))=true := by decide +kernel
    exact bne_iff_ne.mp (List.all_eq_true.mp (check ⟨n,small⟩) u hu)
  · obtain ⟨_,_,hs,bp,dp,ab,cd⟩ := shape n hu
    have pos : 0<12*(u.b+u.d)-5*(u.a+u.c) := by omega
    intro eq
    have cop : (2^(n+1)).Coprime (2*u.j+1) :=
      (Nat.coprime_two_left.mpr (show Odd (2*u.j+1) from ⟨u.j,rfl⟩)).pow_left _
    have dvd : 2^(n+1) ∣ 12*(u.b+u.d)-5*(u.a+u.c) :=
      cop.dvd_mul_left.mp (eq ▸ dvd_mul_right _ _)
    have big := Nat.le_of_dvd pos dvd
    have lt := gap n (by omega)
    omega


/-- If both cells stay alive at successively finer levels around the same
dyadic boundary, the two outer endpoint discrepancies retain opposite
signs. Both discrepancies gain the midpoint discrepancy at each step. -/
private theorem fixed_boundary_dies (L M R : ℤ) (nz : M≠0) :
    ∃ k : ℕ, ¬(0≤L+(k:ℤ)*M ∧ R+(k:ℤ)*M≤0) := by
  by_cases positive : 0<M
  · refine ⟨R.natAbs+1,?_⟩
    rintro ⟨_,hi⟩
    have size : -R≤(R.natAbs:ℤ) := by simpa only [Int.natAbs_neg] using (show -R≤((-R).natAbs:ℤ) from Int.le_natAbs)
    have step : (1:ℤ)≤M := by omega
    have le := mul_le_mul_of_nonneg_left step (show 0≤((R.natAbs+1:ℕ):ℤ) by positivity)
    push_cast at le hi size
    omega
  · refine ⟨L.natAbs+1,?_⟩
    rintro ⟨lo,_⟩
    have size : L≤(L.natAbs:ℤ) := Int.le_natAbs
    have step : M≤(-1:ℤ) := by omega
    have le := mul_le_mul_of_nonneg_left step (show 0≤((L.natAbs+1:ℕ):ℤ) by positivity)
    push_cast at le lo size
    omega

theorem central_children_separate (n : ℕ) {u : Cell} (hu : u∈live n) :
    let J : ℤ := 2*(u.j:ℤ)+1
    let S : ℤ := 2^(n+1)
    let diff (a b : ℤ) := J*(12*b-5*a)-S*(4*b+a)
    ∃ k : ℕ,
      ¬ (0≤diff ((u.a:ℤ)+k*(u.a+u.c:ℤ)) ((u.b:ℤ)+k*(u.b+u.d:ℤ)) ∧
           diff ((u.c:ℤ)+k*(u.a+u.c:ℤ)) ((u.d:ℤ)+k*(u.b+u.d:ℤ))≤0) := by
  dsimp only
  let J : ℤ := 2*(u.j:ℤ)+1
  let S : ℤ := 2^(n+1)
  let F (a b : ℤ) := J*(12*b-5*a)-S*(4*b+a)
  have ne : F (u.a+u.c) (u.b+u.d)≠0 := by
    obtain ⟨_,_,_,_,_,ab,cd⟩ := shape n hu
    have h := no_mediant_cross n hu
    have pos : 5*(u.a+u.c) ≤ 12*(u.b+u.d) := by omega
    intro z
    apply h
    dsimp [F,J,S] at z
    zify [pos]
    linarith
  obtain ⟨k,h⟩ := fixed_boundary_dies (F u.a u.b) (F (u.a+u.c) (u.b+u.d)) (F u.c u.d) ne
  refine ⟨k,?_⟩
  have add (a b : ℤ) :
      F (a+k*(u.a+u.c:ℤ)) (b+k*(u.b+u.d:ℤ)) =
        F a b+k*F (u.a+u.c) (u.b+u.d) := by dsimp [F];ring
  change ¬(0≤F _ _ ∧ F _ _ ≤0)
  rw [add,add]
  exact h


/-- Exact target ordinates at the Stern–Brocot endpoints. -/
def ordinate (a b : ℕ) : ℚ := (4*(b:ℚ)+a)/(12*b-5*a)

private theorem ordinate_le {a b c d : ℕ} (hb : 0<b) (hd : 0<d)
    (ab : a≤b) (cd : c≤d) (ac : a*d≤b*c) : ordinate a b≤ordinate c d := by
  have bd : (0:ℚ)<12*b-5*a := sub_pos.mpr (by exact_mod_cast (show 5*a<12*b by omega))
  have dd : (0:ℚ)<12*d-5*c := sub_pos.mpr (by exact_mod_cast (show 5*c<12*d by omega))
  apply (div_le_div_iff₀ bd dd).mpr
  have h : (a:ℚ)*d≤b*c := by exact_mod_cast ac
  nlinarith

private theorem ordered (n : ℕ) {u : Cell} (hu : u∈live n) : u.a*u.d≤u.b*u.c := by
  induction n generalizing u with
  | zero => simp [live] at hu;subst u;decide
  | succ n ih =>
    obtain ⟨v,hv,child⟩ := List.mem_flatMap.mp (List.mem_filter.mp hu).1
    have ord := ih hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    rcases child with rfl|rfl <;> dsimp [left,right] <;> nlinarith

def band (n : ℕ) (u : Cell) : Prop :=
  (u.j:ℚ)≤2^n*ordinate u.a u.b ∧ 2^n*ordinate u.c u.d≤u.j+1

private theorem band_possible {n : ℕ} {u : Cell} (ord : u.a*u.d≤u.b*u.c)
    (hb : 0<u.b) (hd : 0<u.d) (ab : u.a≤u.b) (cd : u.c≤u.d)
    (h : band n u) : possible n u=true := by
  have m := mul_le_mul_of_nonneg_left (ordinate_le hb hd ab cd ord) (show (0:ℚ)≤2^n by positivity)
  obtain ⟨hl,hr⟩ := h
  simp only [possible,decide_eq_true_eq]
  have d1 : (0:ℚ)<12*u.d-5*u.c := sub_pos.mpr (by exact_mod_cast (show 5*u.c<12*u.d by omega))
  have b1 : (0:ℚ)<12*u.b-5*u.a := sub_pos.mpr (by exact_mod_cast (show 5*u.a<12*u.b by omega))
  have ub := hl.trans m
  have lb := m.trans hr
  dsimp only [ordinate] at ub lb
  rw [← mul_div_assoc] at ub lb
  have ub' := (le_div_iff₀ d1).mp ub
  have lb' := (div_le_iff₀ b1).mp lb
  constructor
  · zify [show 5*u.c≤12*u.d by omega]
    exact_mod_cast ub'
  · zify [show 5*u.a≤12*u.b by omega]
    exact_mod_cast lb'

/-- At least one surviving cell encloses the curve between its bottom and top
ordinates. Select the child dictated by the target value at the mediant. -/
theorem live_has_band (n : ℕ) : ∃ u∈live n, band n u := by
  induction n with
  | zero => exact ⟨⟨0,1,1,1,0⟩,by simp [live],by norm_num [band,ordinate]⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨_,_,_,bp,dp,ab,cd⟩ := shape n hu
    have ord := ordered n hu
    have append {v : Cell} (child : v=left u ∨ v=right u) (good : band (n+1) v) : v∈live (n+1) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨u,hu,?_⟩,?_⟩
      · simpa only [List.mem_cons,List.not_mem_nil,or_false] using child
      · apply band_possible _ _ _ _ _ good
        all_goals rcases child with rfl|rfl <;> dsimp [left,right] <;> first | omega | nlinarith
    obtain ⟨hl,hr⟩ := h
    by_cases cut : 2^(n+1)*ordinate (u.a+u.c) (u.b+u.d)≤2*(u.j:ℚ)+1
    · have b : band (n+1) (left u) := by
        dsimp [band,left];push_cast
        rw [pow_succ] at cut ⊢
        constructor <;> linarith
      exact ⟨left u,append (Or.inl rfl) b,b⟩
    · have b : band (n+1) (right u) := by
        dsimp [band,right];push_cast
        rw [pow_succ] at cut ⊢
        constructor <;> linarith
      exact ⟨right u,append (Or.inr rfl) b,b⟩


/-- The descendants directly on either side of the original mediant. -/
def adjacentLeft (u : Cell) (k : ℕ) : Cell :=
  ⟨u.a+k*(u.a+u.c),u.b+k*(u.b+u.d),u.a+u.c,u.b+u.d,2^k*(2*u.j+1)-1⟩
def adjacentRight (u : Cell) (k : ℕ) : Cell :=
  ⟨u.a+u.c,u.b+u.d,u.c+k*(u.a+u.c),u.d+k*(u.b+u.d),2^k*(2*u.j+1)⟩

theorem left_zero (u : Cell) : adjacentLeft u 0=left u := by
  simp [adjacentLeft,left]
theorem right_zero (u : Cell) : adjacentRight u 0=right u := by
  simp [adjacentRight,right]

theorem next_inward (u : Cell) (k : ℕ) :
    right (adjacentLeft u k)=adjacentLeft u (k+1) ∧
    left (adjacentRight u k)=adjacentRight u (k+1) := by
  have pos : 0<2^k*(2*u.j+1) := by positivity
  have ordinal : 2*(2^k*(2*u.j+1)-1)+1=2^(k+1)*(2*u.j+1)-1 := by
    rw [pow_succ,show 2^k*2*(2*u.j+1)=2*(2^k*(2*u.j+1)) by ring];omega
  simp only [right,left,adjacentLeft,adjacentRight,Cell.mk.injEq,ordinal]
  constructor <;> repeat' apply And.intro
  all_goals first | trivial | rfl | (rw [pow_succ];ring) | ring

private theorem members_possible {n : ℕ} {z : Cell} (h : z∈live (n+1)) :
    possible (n+1) z=true := (List.mem_filter.mp h).2

/-- A split can never persist for all subsequent refinements at one and the
same boundary, regardless of how many other cells survive elsewhere. -/
theorem pair_eventually_removed (n : ℕ) {u : Cell} (hu : u∈live n) :
    ∃ k : ℕ, ¬(adjacentLeft u k∈live (n+1+k) ∧ adjacentRight u k∈live (n+1+k)) := by
  obtain ⟨k,excluded⟩ := central_children_separate n hu
  obtain ⟨_,_,_,_,_,ab,cd⟩ := shape n hu
  have subs : k*(u.a+u.c) ≤ k*(u.b+u.d) := Nat.mul_le_mul_left _ (Nat.add_le_add ab cd)
  have low : 5*(u.a+k*(u.a+u.c)) ≤ 12*(u.b+k*(u.b+u.d)) := by omega
  have high : 5*(u.c+k*(u.a+u.c)) ≤ 12*(u.d+k*(u.b+u.d)) := by omega
  have pos : 0<2^k*(2*u.j+1):=by positivity
  have scale : 0<2^k := Nat.two_pow_pos k
  refine ⟨k,?_⟩
  rintro ⟨l,r⟩
  rw [show n+1+k=n+k+1 by omega] at l r
  have hl := (members_possible l)
  have hr := (members_possible r)
  simp only [possible,adjacentLeft] at hl
  simp only [possible,adjacentRight] at hr
  have il:=(of_decide_eq_true hl).2
  have ir:=(of_decide_eq_true hr).1
  rw [Nat.sub_add_cancel pos] at il
  have scaling : (2:ℕ)^(n+k+1)=2^k*2^(n+1) := by rw [← pow_add];congr 1;omega
  rw [scaling,mul_assoc,mul_assoc] at il ir
  have kl := Nat.le_of_mul_le_mul_left il scale
  have kr := Nat.le_of_mul_le_mul_left ir scale
  zify [low] at kl
  zify [high] at kr
  apply excluded
  constructor <;> linarith



private theorem necessary {n : ℕ} {u : Cell} (h : u∈live n) (hn : 0<n) :
    (u.j:ℚ)≤2^n*ordinate u.c u.d ∧ 2^n*ordinate u.a u.b≤u.j+1 := by
  obtain ⟨_,_,_,bp,dp,ab,cd⟩ := shape n h
  have hp : possible n u=true := by
    cases n with
    | zero => omega
    | succ n => exact members_possible h
  have ret := of_decide_eq_true hp
  change _ ∧ _ at ret
  obtain ⟨lc,rc⟩ := ret
  dsimp only [ordinate]
  rw [← mul_div_assoc,← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show 5*u.c<12*u.d by omega)))).mpr
    zify [show 5*u.c≤12*u.d by omega] at lc
    exact_mod_cast lc
  · apply (div_le_iff₀ (sub_pos.mpr (by exact_mod_cast (show 5*u.a<12*u.b by omega)))).mpr
    zify [show 5*u.a≤12*u.b by omega] at rc
    exact_mod_cast rc

private theorem exterior_removed {n : ℕ} {l r : Cell} (hn : 0<n) (hl : l∈live n)
    (hr : r∈live n) (next : l.j+1=r.j)
    (thin : 2^(n+1)*(ordinate r.c r.d-ordinate l.a l.b)<1) :
    left l ∉live (n+1) ∧ right r ∉live (n+1) := by
  have low := (necessary hl hn).2
  have high := (necessary hr hn).1
  have index : (l.j:ℚ)+1=r.j := by exact_mod_cast next
  rw [pow_succ,mul_sub] at thin
  constructor
  · intro bad
    have bound := (necessary bad (by omega)).2
    dsimp only [left] at bound
    push_cast at bound
    rw [pow_succ] at bound
    linarith
  · intro bad
    have bound := (necessary bad (by omega)).1
    dsimp only [right] at bound
    push_cast at bound
    rw [pow_succ] at bound
    linarith


private theorem nonempty_front (n : ℕ) : live n≠[] := by
  obtain ⟨u,hu,_⟩ := live_has_band n
  intro e
  simp [e] at hu

private theorem two_filter {α : Type*} (a b : α) (p : α → Bool)
    (ne : [a,b].filter p≠[]) (one : ([a,b].filter p).length≠1) :
    [a,b].filter p=[a,b] := by
  cases ha : p a <;> cases hb : p b <;> simp_all

/-- The remaining infinite-depth claim follows from a local upper bound
on the target's variation across a competing pair. -/
theorem returns_of_thin (thin : ∀ m : ℕ, 90 ≤ m → ∀ l r : Cell, live m=[l,r] →
    l.j+1=r.j → 2^(m+1)*(ordinate r.c r.d-ordinate l.a l.b)<1)
    (n : ℕ) (base : 90≤n) (one : (live n).length=1) :
    ∃ m : ℕ, n < m ∧ (live m).length=1 := by
  by_contra! stuck
  obtain ⟨u,atn⟩ := List.length_eq_one_iff.mp one
  have member : u∈live n := by simp [atn]
  have start : live (n+1)=[left u,right u] := by
    have form : live (n+1)=[left u,right u].filter (possible (n+1)) := by simp [live,atn]
    apply form.trans
    apply two_filter
    · rw [←form];exact nonempty_front _
    · rw [←form];exact stuck _ (by omega)
  have fixed : ∀ k : ℕ, live (n+1+k)=[adjacentLeft u k,adjacentRight u k] := by
    intro k
    induction k with
    | zero => simpa [left_zero,right_zero] using start
    | succ k ih =>
      let m:=n+1+k
      let l:=adjacentLeft u k
      let r:=adjacentRight u k
      change live m=[l,r] at ih
      have hl : l∈live m := by simp [ih]
      have hr : r∈live m := by simp [ih]
      have next : l.j+1=r.j := by
        dsimp [l,r,adjacentLeft,adjacentRight]
        exact Nat.sub_add_cancel (show 0 < 2^k*(2*u.j+1) by positivity)
      have bound := thin m (by dsimp [m];omega) l r ih next
      obtain ⟨exl,exr⟩ := exterior_removed (by dsimp [m];omega) hl hr next bound
      have form : live (m+1)=[left l,right l,left r,right r].filter (possible (m+1)) := by
        simp [live,ih]
      have noleft : possible (m+1) (left l)=false := by
        by_contra! bad
        apply exl
        rw [form,List.mem_filter]
        exact ⟨by simp,by simpa using bad⟩
      have noright : possible (m+1) (right r)=false := by
        by_contra! bad
        apply exr
        rw [form,List.mem_filter]
        exact ⟨by simp,by simpa using bad⟩
      have middle : live (m+1)=[right l,left r].filter (possible (m+1)) := by
        rw [form]
        cases a : possible (m+1) (right l) <;> cases b : possible (m+1) (left r) <;>
          simp [noleft,noright,a,b]
      obtain ⟨le,ri⟩ := next_inward u k
      change right l=_ at le
      change left r=_ at ri
      change live (m+1)=_
      rw [←le,←ri,middle]
      apply two_filter
      · rw [←middle];exact nonempty_front _
      · rw [←middle];exact stuck _ (by dsimp [m];omega)
  obtain ⟨k,removed⟩ := pair_eventually_removed n member
  exact removed ⟨by simp [fixed],by simp [fixed]⟩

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

/-- L, M and R are signed endpoint discrepancies from the dyadic ordinate
through the parent-cell midpoint, before the later binary refinements. -/
def leftGap (v : Residual) := 2*v.d+v.t
def rightGap (v : Residual) := 2*v.e+v.u
def midGap (v : Residual) := leftGap v+rightGap v

def inwardLeft (v : Residual) (k : ℕ) : Residual :=
  let w:=v.t+v.u
  let t:=v.t+k*w
  ⟨t,w,2^k*(leftGap v+k*midGap v)-t,2^k*midGap v-w⟩

def inwardRight (v : Residual) (k : ℕ) : Residual :=
  let w:=v.t+v.u
  ⟨w,v.u+k*w,2^k*midGap v,2^k*(rightGap v+k*midGap v)⟩

theorem inward_zero (v : Residual) : inwardLeft v 0=leftR v ∧ inwardRight v 0=rightR v := by
  constructor <;> simp only [inwardLeft,inwardRight,leftR,rightR,midGap,leftGap,rightGap] <;> congr 1 <;> push_cast <;> ring

theorem inward_next (v : Residual) (k : ℕ) :
    inwardLeft v (k+1)=rightR (inwardLeft v k) ∧ inwardRight v (k+1)=leftR (inwardRight v k) := by
  constructor <;> dsimp [inwardLeft,inwardRight,leftR,rightR] <;> push_cast <;> rw [pow_succ] <;> congr 1 <;> ring

/-- The last possible inward generation is bounded by a single integer quotient. -/
def life (v : Residual) : ℕ :=
  if 0< midGap v then ((-rightGap v)/midGap v).toNat
  else (leftGap v/(-midGap v)).toNat

theorem last_inward (v : Residual) (nonzero : midGap v≠0) (k : ℕ)
    (liveL : keepR (inwardLeft v k)=true) (liveR : keepR (inwardRight v k)=true) :
    k≤life v := by
  obtain ⟨_,a⟩ := of_decide_eq_true liveL
  obtain ⟨b,_⟩ := of_decide_eq_true liveR
  change 0≤2^k*(leftGap v+k*midGap v)-(v.t+k*(v.t+v.u))+(v.t+k*(v.t+v.u)) at a
  change (2:ℤ)^k*(rightGap v+k*midGap v)≤0 at b
  have powpos : (0:ℤ)<2^k := by positivity
  have l : 0≤leftGap v+k*midGap v := nonneg_of_mul_nonneg_right (by linarith only [a]) powpos
  have r : rightGap v+k*midGap v≤0 := nonpos_of_mul_nonpos_right b powpos
  unfold life
  split
  next pos =>
    have q := (Int.le_ediv_iff_mul_le pos).mpr (show (k:ℤ)*midGap v≤ -rightGap v by linarith)
    omega
  next neg =>
    have pos : 0< -midGap v := by omega
    have q := (Int.le_ediv_iff_mul_le pos).mpr (show (k:ℤ)*(-midGap v)≤leftGap v by linarith)
    omega

/-- For generations k≥1, the scaled width of the two inward cells increases
with k. The two endpoint generations therefore control the intervening widths. -/
theorem width_step (t u k : ℚ) (tp : 0<t) (up : 0<u) (kp : 1≤k) :
    (2*k+1)/((t+k*(t+u))*(u+k*(t+u))) ≤
      2*(2*(k+1)+1)/((t+(k+1)*(t+u))*(u+(k+1)*(t+u))) := by
  have k0 : 0<k := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0≤(k-1)*(4*k^2+6*k+2)*(t+u)^2 := by positivity
  have v : 0≤(2*k+5)*t*u := by positivity
  nlinarith only [h,v,sq_nonneg (t+u),mul_nonneg (sub_nonneg.mpr kp) (sq_nonneg (t+u))]

end MinkowskiMidpoints

namespace MinkowskiMidpoints

def spread (v : Residual) (k : ℕ) : ℚ :=
  let t:ℚ:=v.t
  let u:ℚ:=v.u
  (2:ℚ)^k*((2*k+1:ℕ):ℚ)/((t+k*(t+u))*(u+k*(t+u))) *
    (2*((leftGap v:ℚ)*u-(rightGap v:ℚ)*t))

theorem outside_clear (v : Residual) (k : ℕ) (tp : 0<v.t) (up : 0<v.u)
    (liveL : keepR (inwardLeft v k)=true) (liveR : keepR (inwardRight v k)=true)
    (thin : spread v k<1) :
    keepR (leftR (inwardLeft v k))=false ∧ keepR (rightR (inwardRight v k))=false := by
  let t : ℚ := v.t
  let u : ℚ := v.u
  let l : ℚ := leftGap v
  let r : ℚ := rightGap v
  let g : ℚ := midGap v
  let a := t+k*(t+u)
  let b := u+k*(t+u)
  have pt : 0<t := by dsimp only [t]; exact_mod_cast tp
  have pu : 0<u := by dsimp only [u]; exact_mod_cast up
  have pa : 0<a := by dsimp [a];positivity
  have pb : 0<b := by dsimp [b];positivity
  have eq : g=l+r := by simp [g,l,r,midGap]
  have powPos : (0:ℚ)<2^k := by positivity
  obtain ⟨_,left⟩ := of_decide_eq_true liveL
  obtain ⟨right,_⟩ := of_decide_eq_true liveR
  have leftQ : 0≤(2:ℚ)^k*(l+k*g) := by
    change 0≤2^k*(leftGap v+k*midGap v)-(v.t+k*(v.t+v.u))+(v.t+k*(v.t+v.u)) at left
    dsimp only [l,g]; exact_mod_cast (show 0≤(2:ℤ)^k*(leftGap v+k*midGap v) by linarith only [left])
  have rightQ : (2:ℚ)^k*(r+k*g)≤0 := by
    dsimp only [r,g]; exact_mod_cast (show (2:ℤ)^k*(rightGap v+k*midGap v)≤0 from right)
  have decomp : spread v k = 2*((2:ℚ)^k*(l+k*g)/a-(2:ℚ)^k*(r+k*g)/b) := by
    change (2:ℚ)^k*((2*k+1:ℕ):ℚ)/(a*b)*(2*(l*u-r*t))=_
    push_cast
    field_simp
    dsimp only [a,b]
    rw [eq]
    ring
  rw [decomp] at thin
  have nonneg := div_nonneg leftQ pa.le
  have nonpos := div_nonpos_of_nonpos_of_nonneg rightQ pb.le
  have less : 2*((2:ℚ)^k*(l+k*g))<a := by
    have z : (2:ℚ)^k*(l+k*g)/a<1/2 := by linarith
    have := (div_lt_iff₀ pa).mp z
    linarith
  have more : -b<2*((2:ℚ)^k*(r+k*g)) := by
    have z : -(1/2:ℚ)<(2:ℚ)^k*(r+k*g)/b := by linarith
    have := (lt_div_iff₀ pb).mp z
    linarith
  have li : 2*((2:ℤ)^k*(leftGap v+k*midGap v))<v.t+k*(v.t+v.u) := by dsimp only [a,t,u,l,g] at less; exact_mod_cast less
  have ri : -(v.u+k*(v.t+v.u))<2*((2:ℤ)^k*(rightGap v+k*midGap v)) := by dsimp only [b,t,u,r,g] at more; exact_mod_cast more
  constructor
  · apply decide_eq_false; intro h; change _ ∧ 0≤2*(2^k*(leftGap v+k*midGap v)-(v.t+k*(v.t+v.u)))+(v.t+k*(v.t+v.u)) at h
    omega
  · apply decide_eq_false; intro h; change 2*(2^k*(rightGap v+k*midGap v))+(v.u+k*(v.t+v.u))≤0 ∧ _ at h
    omega

theorem spread_mono (v : Residual) (tp : 0<v.t) (up : 0<v.u)
    (sign : 0≤leftGap v*v.u-rightGap v*v.t) {k n : ℕ} (kp : 1≤k) (kn : k≤n) :
    spread v k≤ spread v n := by
  induction n,kn using Nat.le_induction with
  | base => rfl
  | succ j ge ih =>
    apply ih.trans
    let t:ℚ:=v.t
    let u:ℚ:=v.u
    have pt : 0<t := by dsimp only [t]; exact_mod_cast tp
    have pu : 0<u := by dsimp only [u]; exact_mod_cast up
    have sig : (0:ℚ)≤2*((leftGap v:ℚ)*u-(rightGap v:ℚ)*t) := by
      have h : (0:ℚ)≤(leftGap v:ℚ)*u-(rightGap v:ℚ)*t := by dsimp only [u,t]; exact_mod_cast sign
      linarith
    have step := width_step t u j pt pu (by exact_mod_cast kp.trans ge)
    have q := mul_le_mul_of_nonneg_left step (show 0≤(2:ℚ)^j by positivity)
    dsimp only [spread]
    apply mul_le_mul_of_nonneg_right _ sig
    push_cast
    rw [pow_succ]
    dsimp only [t,u] at q
    convert q using 1 <;> ring
end MinkowskiMidpoints

namespace MinkowskiMidpoints

theorem parameters {v : Residual} (hv : v∈rowsR n) : 0<v.t ∧ 0<v.u ∧ midGap v≠0 := by
  rw [←residual_eq] at hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  obtain ⟨_,_,_,bp,dp,ab,cd⟩ := MinkowskiMidpoints.shape n hc
  have pos : 5*(c.a+c.c)≤12*(c.b+c.d) := by omega
  constructor
  · dsimp [coordinates]; omega
  constructor
  · dsimp [coordinates]; omega
  · intro zero
    apply no_mediant_cross n hc
    dsimp [midGap,leftGap,rightGap,coordinates] at zero
    zify [pos]
    rw [pow_succ]
    linear_combination zero

theorem alive (n : ℕ) : rowsR n≠[] := by
  obtain ⟨u,mem,_⟩ := live_has_band n
  have h : coordinates n u∈rowsR n := by rw [←residual_eq]; exact List.mem_map_of_mem mem
  intro dead
  simp [dead] at h

private theorem pair_filter (a b : Residual) (some : [a,b].filter keepR≠[])
    (two : ([a,b].filter keepR).length≠1) :
    keepR a=true ∧ keepR b=true ∧ [a,b].filter keepR=[a,b] := by
  cases A : keepR a <;> cases B : keepR b <;> simp_all

theorem later_singleton {v : Residual} (one : rowsR n=[v])
    (guards : keepR (leftR v)=true → keepR (rightR v)=true →
      spread v 0<1 ∧ spread v (life v)<1) :
    ∃ m : ℕ, n < m ∧ (rowsR m).length=1 := by
  by_contra! stuck
  have nextRows : rowsR (n+1)=[leftR v,rightR v].filter keepR := by rw [rowsR,one];simp [tickR]
  obtain ⟨ll,rr,origin⟩ := pair_filter (leftR v) (rightR v)
    (by rw [←nextRows];exact alive _) (by rw [←nextRows];exact stuck _ (by omega))
  obtain ⟨thin0,thinLast⟩ := guards ll rr
  obtain ⟨tp,up,nz⟩ := parameters (n:=n) (v:=v) (by simp [one])
  have lsign : 0≤leftGap v := (of_decide_eq_true ll).2
  have rsign : rightGap v≤0 := (of_decide_eq_true rr).1
  have pos : 0≤leftGap v*v.u-rightGap v*v.t :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg rsign tp.le).trans (mul_nonneg lsign up.le))
  have persist (k : ℕ) : rowsR (n+1+k)=[inwardLeft v k,inwardRight v k] ∧
      keepR (inwardLeft v k)=true ∧ keepR (inwardRight v k)=true := by
    induction k with
    | zero => simp only [Nat.add_zero,(inward_zero v).1,(inward_zero v).2];exact ⟨nextRows.trans origin,ll,rr⟩
    | succ k ih =>
      obtain ⟨cells,hL,hR⟩ := ih
      have within := last_inward v nz k hL hR
      have thin : spread v k<1 := by
        by_cases z : k=0
        · simpa [z] using thin0
        · exact lt_of_le_of_lt (spread_mono v tp up pos (by omega) within) thinLast
      obtain ⟨noL,noR⟩ := outside_clear v k tp up hL hR thin
      let L:=inwardLeft v k
      let R:=inwardRight v k
      have form : rowsR (n+1+k+1)=[rightR L,leftR R].filter keepR := by
        rw [rowsR,cells]
        change [leftR L,rightR L,leftR R,rightR R].filter keepR=_
        change keepR (leftR L)=false at noL
        change keepR (rightR R)=false at noR
        cases a : keepR (rightR L) <;> cases b : keepR (leftR R) <;> simp [noL,noR,a,b]
      obtain ⟨p,q,full⟩ := pair_filter (rightR L) (leftR R)
        (by rw [←form];exact alive _) (by rw [←form];exact stuck _ (by omega))
      rw [(inward_next v k).1,(inward_next v k).2]
      exact ⟨form.trans full,p,q⟩
  obtain ⟨_,l,r⟩ := persist (life v+1)
  have := last_inward v nz _ l r
  omega
end MinkowskiMidpoints

namespace MinkowskiMidpoints
def packR (v : Residual) : ℤ×ℤ×ℤ×ℤ := (v.t,v.u,v.d,v.e)
def packedRows : ℕ → List (ℤ×ℤ×ℤ×ℤ) := Nat.rec [(12,7,-4,-5)] fun _ xs =>
    (xs.flatMap fun (t,u,d,e) => [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]).filter
      fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
theorem packed_eq (n : ℕ) : (rowsR n).map packR=packedRows n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let children : ℤ×ℤ×ℤ×ℤ → List (ℤ×ℤ×ℤ×ℤ) := fun (t,u,d,e) =>
      [(t,t+u,2*d,2*(d+e)),(t+u,u,2*(d+e)+t+u,2*e+u)]
    let keep : ℤ×ℤ×ℤ×ℤ → Bool := fun (t,_,d,e) => decide (e≤0 ∧ 0≤d+t)
    change (tickR (rowsR n)).map packR=((packedRows n).flatMap children).filter keep
    rw [←ih]
    generalize rowsR n=vs
    induction vs with
    | nil => rfl
    | cons v vs tail =>
      simp only [tickR,List.flatMap_cons,List.filter_append,List.map_append,List.map_cons] at tail ⊢
      rw [tail]
      congr 1
      let l:=leftR v
      let r:=rightR v
      have lhs : keep (packR l)=keepR l := rfl
      have rhs : keep (packR r)=keepR r := rfl
      change ([l,r].filter keepR).map packR=[packR l,packR r].filter keep
      cases a : keepR l <;> cases b : keepR r <;>
        simp only [List.filter_cons,List.filter_nil,lhs,rhs,a,b,Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil]
end MinkowskiMidpoints

namespace MinkowskiMidpoints.BirthEvidence
open OMA.R_oeis_a048820_R1_H3_R2
private theorem realguard (v : Residual) (k : ℕ) (tp : 0<v.t) (up : 0<v.u)
    (bound : (2:ℤ)^k*(2*(k:ℤ)+1)*(2*(leftGap v*v.u-rightGap v*v.t)) <
      (v.t+k*(v.t+v.u))*(v.u+k*(v.t+v.u))) : spread v k<1 := by
  let a : ℚ := v.t+k*(v.t+v.u)
  let b : ℚ := v.u+k*(v.t+v.u)
  have t : (0:ℚ)<v.t := by exact_mod_cast tp
  have u : (0:ℚ)<v.u := by exact_mod_cast up
  have pos : 0<a*b := by dsimp [a,b]; positivity
  change (2:ℚ)^k*((2*k+1:ℕ):ℚ)/(a*b)*(2*((leftGap v:ℚ)*v.u-(rightGap v:ℚ)*v.t))<1
  rw [div_mul_eq_mul_div,div_lt_iff₀ pos,one_mul]
  dsimp only [a,b]
  push_cast
  exact_mod_cast bound

theorem obstruction : H3 := by
  intro n _ t u d e atn never
  change packedRows n=[(t,u,d,e)] at atn
  change ∀ m : ℕ, n < m → (packedRows m).length≠1 at never
  let v : Residual := ⟨t,u,d,e⟩
  have one : rowsR n=[v] := by
    rw [←packed_eq] at atn
    cases h : rowsR n with
    | nil => simp [h] at atn
    | cons a rest =>
      rcases a with ⟨t',u',d',e'⟩
      cases rest <;> simp_all [packR,v]
  obtain ⟨tp,up,_⟩ := parameters (n:=n) (v:=v) (by simp [one])
  have form : rowsR (n+1)=[leftR v,rightR v].filter keepR := by rw [rowsR,one];simp [tickR]
  have two : (rowsR (n+1)).length=2 := by
    have ne := alive (n+1)
    have wrong := never (n+1) (by omega)
    rw [←packed_eq,List.length_map] at wrong
    rw [form] at ne wrong ⊢
    cases l : keepR (leftR v) <;> cases r : keepR (rightR v) <;> simp_all
  constructor
  · change (packedRows (n+1)).length=2
    rw [←packed_eq,List.length_map]; exact two
  · intro checks
    obtain ⟨m,lt,one'⟩ := later_singleton one (fun _ _ => ⟨realguard v 0 tp up (checks 0 (by simp)),
      realguard v (life v) tp up (checks (life v) (by simp [v,life,midGap,leftGap,rightGap]))⟩)
    exact never m lt (by rw [←packed_eq,List.length_map];exact one')
end MinkowskiMidpoints.BirthEvidence

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R2.H3 := MinkowskiMidpoints.BirthEvidence.obstruction
