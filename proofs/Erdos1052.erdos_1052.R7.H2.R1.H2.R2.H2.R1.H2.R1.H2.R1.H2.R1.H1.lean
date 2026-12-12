import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! TheBarLab's Euler product and a simultaneous bound on the two
other paths force the successor of 3 to be 5 or 11. In the latter case
7 and 13 must occur. If they started separate paths, the payment at
7 would freeze that path and the remaining Euler product would fall
short. This leaves two ordered products with no bound on their length. -/

/- A uniform next-denominator bound for an Euler path with one possible omission. -/

namespace ChainCover

def factor (n : ℕ) : ℚ := ((n:ℚ)+1)/n
def mass (xs : List ℕ) : ℚ := (xs.map factor).prod
abbrev Edge (a b : ℕ) : Prop := a ∣ b+1

inductive Fits : ℕ → Bool → List ℕ → Prop
  | nil (p : ℕ) (free : Bool) : Fits p free []
  | keep {p x free xs} : (p=0 ∨ Edge p x) → Fits x free xs → Fits p free (x::xs)
  | skip {p x xs} : Fits p false xs → Fits p true (x::xs)

theorem chain_of_fits {p : ℕ} {xs : List ℕ} (h : Fits p false xs) :
    (p::xs).IsChain (fun a b => a=0 ∨ Edge a b) := by
  generalize e : false = f at h
  induction h with
  | nil => simp
  | keep edge _ ih => exact List.isChain_cons_cons.mpr ⟨edge,ih e⟩
  | skip => contradiction

private theorem chain_bound {p : ℕ} (zs : List ℕ) (p2 : 2≤p)
    (ord : (p::zs).Pairwise (· < ·))
    (path : (p::zs).IsChain (fun a b => a=0 ∨ Edge a b)) :
    mass (p::zs) ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  induction zs generalizing p with
  | nil =>
    have pp : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    simp only [mass,factor,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    apply div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr pp) (by linarith)
  | cons y ys ih =>
    obtain ⟨hy,ho⟩ := List.pairwise_cons.mp ord
    have py := hy y (by simp)
    obtain ⟨rel,ht⟩ := List.isChain_cons_cons.mp path
    have dv := rel.resolve_left (by omega)
    obtain ⟨k,hk⟩ := dv
    have k2 : 2≤k := by
      by_contra! bad
      interval_cases k
      · simp_all
      · simp only [Nat.mul_one] at hk
        omega
    have size : 2*p ≤ y+1 := by nlinarith only [hk,Nat.mul_le_mul_left p k2]
    have smaller := ih (by omega : 2≤y) ho ht
    have ppos : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
    have y1 : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
    have p1 : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    have scaled : 2*(p:ℚ)≤y+1 := by exact_mod_cast size
    change factor p * mass (y::ys) ≤ _
    apply (mul_le_mul_of_nonneg_left smaller (by dsimp [factor]; positivity)).trans
    have t : ((y:ℚ)+1)/(y-1)≤p/((p:ℚ)-1) :=
      (div_le_div_iff₀ (sub_pos.mpr y1) (sub_pos.mpr p1)).mpr (by nlinarith only [scaled])
    apply (mul_le_mul_of_nonneg_left t (by dsimp [factor]; positivity : 0≤factor p)).trans
    dsimp [factor]
    exact le_of_eq (by field_simp)

private theorem common_bound (y : ℕ) (ys : List ℕ) (low : 2≤y)
    (ge : ∀ v∈ys, y≤v) (ord : ys.Pairwise (· < ·))
    (path : ys.IsChain (fun a b => a=0 ∨ Edge a b)) :
    mass ys ≤ 1+2/((y:ℚ)-1) := by
  have y1 : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
  cases ys with
  | nil => simp [mass]; positivity
  | cons x xs =>
    have yx := ge x (by simp)
    apply (chain_bound xs (by omega) ord path).trans
    have xx : (1:ℚ)<x := by exact_mod_cast (by omega : 1<x)
    have yy : (y:ℚ)≤x := by exact_mod_cast yx
    rw [show ((x:ℚ)+1)/(x-1)=1+2/(x-1) by
      field_simp [ne_of_gt (sub_pos.mpr xx)]
      ring]
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr y1)
      (sub_le_sub_right yy 1)) 1

/-- Extract the omitted element while preserving the order of the other
denominators. All keep edges still meet the previously visited chain vertex. -/
private theorem remove_one {p : ℕ} {f : Bool} {xs : List ℕ} (h : Fits p f xs) :
    Fits p false xs ∨ ∃ z ys, ys.Sublist xs ∧ z∈xs ∧ xs.Perm (z::ys) ∧ Fits p false ys := by
  induction h with
  | nil => exact Or.inl (.nil _ _)
  | @keep p x f xs e _ ih =>
    rcases ih with all|⟨z,ys,sub,mem,perm,fit⟩
    · exact Or.inl (.keep e all)
    · exact Or.inr ⟨z,x::ys,sub.cons_cons _,by simp [mem],
        (perm.cons x).trans (List.Perm.swap _ _ _),.keep e fit⟩
  | @skip p x xs h _ =>
    exact Or.inr ⟨x,xs,List.sublist_cons_self _ _,by simp,List.Perm.refl _,h⟩

theorem tail_bound {p y : ℕ} {f : Bool} {zs : List ℕ} (fit : Fits p f (y::zs))
    (ord : (y::zs).Pairwise (· < ·)) (low : 2≤y) :
    mass (y::zs) ≤ 1+(if f then 5 else 2)/((y:ℚ)-1) := by
  have ge (v : ℕ) (vm : v∈y::zs) : y≤v := by
    rcases List.mem_cons.mp vm with rfl|t
    · rfl
    · exact ((List.pairwise_cons.mp ord).1 v t).le
  have y1 : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
  cases f with
  | false =>
    exact common_bound y _ low ge ord (chain_of_fits fit).tail
  | true =>
    rcases remove_one fit with all|⟨z,ys,sub,mem,perm,ok⟩
    · have l := common_bound y _ low ge ord (chain_of_fits all).tail
      change _ ≤ 1+(5:ℚ)/_
      exact l.trans (by gcongr; norm_num)
    · have l := common_bound y ys low (fun v vm => ge v (sub.subset vm)) (ord.sublist sub)
        (chain_of_fits ok).tail
      have zy : y≤z := ge z mem
      have zpos : (0:ℚ)<z := by exact_mod_cast (by omega : 0<z)
      have zyQ : (y:ℚ)≤z := by exact_mod_cast zy
      have fpos : 0≤factor z := by unfold factor; positivity
      have fcap : factor z≤1+1/((y:ℚ)-1) := by
        dsimp [factor]
        rw [show ((z:ℚ)+1)/z=1+1/z by field_simp]
        exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr y1)
          (by linarith : (y:ℚ)-1≤z)) 1
      have eq : mass (y::zs)=factor z*mass ys := (perm.map factor).prod_eq
      rw [eq]
      refine (mul_le_mul_of_nonneg_left l fpos).trans ?_
      apply (mul_le_mul_of_nonneg_right fcap (by positivity : 0≤1+2/((y:ℚ)-1))).trans
      change _ ≤ 1+(5:ℚ)/_
      have y2 : (2:ℚ)≤y := by exact_mod_cast low
      have posD : (0:ℚ)<y-1 := sub_pos.mpr y1
      have oneD : (1:ℚ)/(y-1)≤1 := (div_le_iff₀ posD).mpr (by linarith)
      have non : (0:ℚ)≤1/(y-1) := by positivity
      simp only [div_eq_mul_inv,one_mul] at oneD non ⊢
      nlinarith only [non, mul_nonneg non (sub_nonneg.mpr oneD)]

end ChainCover

/- Finite certificate for the sorted Euler path search. -/

namespace ChainCover

def answers (n : ℕ) : Bool := n=6 || n=60 || n=90

def validNext (lo den y : ℕ) : Bool :=
  lo<y && Nat.gcd den y=1 && y.minFac^(Nat.log y.minFac y)=y

def choices (p hi : ℕ) : List ℕ :=
  if p=0 then List.range (hi+1)
  else (List.range ((hi+1)/p+1)).map fun k => k*p-1

def ceiling (free : Bool) (A B : ℕ) : ℕ :=
  1+(if free then 5 else 2)*A/(2*B-A)

def check : ℕ → ℕ → ℕ → Bool → ℕ → ℕ → Bool
  | 0,_,_,_,A,B => 2*B<A || (A=2*B && answers B)
  | fuel+1,p,lo,free,A,B =>
    if A≥2*B then A>2*B || answers B else
      let hi := ceiling free A B
      (choices p hi).all (fun y => !(validNext lo B y) ||
        check fuel y y free (A*(y+1)) (B*y)) &&
      (!free || (choices 0 hi).all (fun y => !(validNext lo B y) ||
        check fuel p y false (A*(y+1)) (B*y)))

theorem in_choices {p y hi : ℕ} (low : 1≤y) (bound : y≤hi)
    (edge : p=0 ∨ p∣y+1) : y∈choices p hi := by
  by_cases zero : p=0
  · simp [choices,zero,bound]
  · simp only [choices,if_neg zero,List.mem_map,List.mem_range]
    rcases edge.resolve_left zero with ⟨k,eq⟩
    refine ⟨k,?_,?_⟩
    · have le : k≤(hi+1)/p := (Nat.le_div_iff_mul_le (by omega)).mpr
        (by rw [Nat.mul_comm,←eq]; omega)
      omega
    · rw [Nat.mul_comm, ←eq]; omega

theorem valid_next {lo B y : ℕ} (low : lo<y) (cop : B.Coprime y) (pp : IsPrimePow y) :
    validNext lo B y=true := by
  obtain ⟨p,e,hp,ep,rfl⟩ := pp
  have pr := Nat.prime_iff.mpr hp
  simp [validNext,low,cop.gcd_eq_one,pr.pow_minFac ep.ne',Nat.log_pow pr.one_lt]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked : check 11 0 1 true 1 1=true := by decide +kernel

end ChainCover

/- Classification with one omitted denominator and otherwise one supplier path. -/

namespace ChainCover

private theorem branch_bound {A B p y : ℕ} {free : Bool} {ys : List ℕ}
    (fit : Fits p free (y::ys)) (ord : (y::ys).Pairwise (·<·)) (low : 2≤y)
    (good : A<2*B) (balance : (A:ℚ)*mass (y::ys)=2*B) : y≤ceiling free A B := by
  let c : ℕ := if free then 5 else 2
  have cQ : (c:ℚ)=(if free then 5 else 2) := by cases free <;> norm_num [c]
  have y1 : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
  have cap : (2*(B:ℚ))≤A*(1+(c:ℚ)/(y-1)) := by
    rw [←balance,cQ]
    apply mul_le_mul_of_nonneg_left (tail_bound fit ord low) (by positivity)
  have h : (2*(B:ℚ)-A)*(y-1)≤c*A := by
    have t : (2*(B:ℚ))*(y-1) ≤ (A*(1+(c:ℚ)/(y-1)))*(y-1) :=
      mul_le_mul_of_nonneg_right cap (sub_pos.mpr y1).le
    have eq : (A*(1+(c:ℚ)/(y-1)))*(y-1)=(A:ℚ)*(y-1+c) := by
      field_simp [ne_of_gt (sub_pos.mpr y1)]
    rw [eq] at t
    linarith
  have hn : (2*B-A)*(y-1)≤c*A := by
    exact_mod_cast (show (((2*B-A:ℕ):ℚ))*((y-1:ℕ):ℚ)≤c*A by
      rw [Nat.cast_sub good.le,Nat.cast_sub (by omega : 1≤y)]
      exact_mod_cast h)
  have div := (Nat.le_div_iff_mul_le (by omega : 0<2*B-A)).mpr
    (by simpa [Nat.mul_comm] using hn : (y-1)*(2*B-A)≤c*A)
  change y≤1+c*A/(2*B-A)
  omega

private theorem mass_one (xs : List ℕ) (big : ∀ y∈xs, 2≤y) : 1 ≤ mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons y ys ih =>
    have y2 := big y (by simp)
    have fy : 1≤factor y := (le_div_iff₀ (by exact_mod_cast (by omega : 0<y))).mpr (by linarith)
    have hy := ih (fun z hz => big z (by simp [hz]))
    change 1≤factor y*mass ys
    simpa using mul_le_mul fy hy (by norm_num) (by linarith : 0≤factor y)

private theorem mass_strict {y : ℕ} {ys : List ℕ} (big : ∀ v∈y::ys, 2≤v) : 1 < mass (y::ys) := by
  have y2 := big y (by simp)
  have fy : 1<factor y := (lt_div_iff₀ (by exact_mod_cast (by omega : 0<y))).mpr (by linarith)
  have hy := mass_one ys (fun z hz => big z (by simp [hz]))
  change 1<factor y*mass ys
  exact fy.trans_le (by simpa using mul_le_mul_of_nonneg_left hy (by linarith : 0≤factor y))

private theorem sound (fuel p lo A B : ℕ) (free : Bool) (xs : List ℕ)
    (ok : check fuel p lo free A B=true) (positive : 0<A)
    (balance : (A:ℚ)*mass xs = 2*B) (fit : Fits p free xs)
    (ord : xs.Pairwise (·<·)) (large : ∀y∈xs, 2≤y) (lower : ∀y∈xs, lo<y)
    (pps : ∀y∈xs, IsPrimePow y) (pair : xs.Pairwise Nat.Coprime)
    (cop : ∀y∈xs, B.Coprime y) : answers (B*xs.prod)=true := by
  induction fuel generalizing p lo free A B xs with
  | zero =>
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      simpa [check,eq] using ok
    | cons y ys =>
      have h := mass_strict large
      have l : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left h (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast l
      simp [check,lt.ne,lt.not_gt] at ok
  | succ fuel ih =>
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      simpa [check,eq] using ok
    | cons y ys =>
      have h := mass_strict large
      have l : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left h (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast l
      simp only [check, if_neg lt.not_ge] at ok
      have good := Bool.and_eq_true_iff.mp ok
      have y2 := large y (by simp)
      have cap := branch_bound fit ord y2 lt balance
      have valid := valid_next (lower y (by simp)) (cop y (by simp)) (pps y (by simp))
      have proceed (p' : ℕ) (f : Bool) (fits : Fits p' f ys)
          (next : check fuel p' y f (A*(y+1)) (B*y)=true) :
          answers (B*(y::ys).prod)=true := by
        have bp : 0<(y:ℚ) := by exact_mod_cast (by omega : 0<y)
        have updated : ((A*(y+1):ℕ):ℚ)*mass ys=2*((B*y:ℕ):ℚ) := by
          change (A:ℚ)*(factor y*mass ys)=2*B at balance
          dsimp [factor] at balance
          push_cast
          field_simp at balance
          linarith
        have r := ih p' y (A*(y+1)) (B*y) f ys next (by positivity) updated fits
          (List.pairwise_cons.mp ord).2 (fun z hz => large z (by simp [hz]))
          (List.pairwise_cons.mp ord).1 (fun z hz => pps z (by simp [hz]))
          (List.pairwise_cons.mp pair).2
          (fun z hz => (cop z (by simp [hz])).mul_left ((List.pairwise_cons.mp pair).1 z hz))
        simpa [Nat.mul_assoc] using r
      cases fit with
      | keep edge fitted =>
        apply proceed _ _ fitted
        have v := List.all_eq_true.mp good.1 y (in_choices (by omega) cap edge)
        simpa [valid] using v
      | skip fitted =>
        apply proceed _ _ fitted
        have opts : (choices 0 (ceiling true A B)).all (fun z =>
            !(validNext lo B z) || check fuel p z false (A*(z+1)) (B*z))=true :=
          by simpa only [Bool.not_true,Bool.false_or] using good.2
        have leaf := List.all_eq_true.mp opts y (in_choices (p:=0) (by omega) cap (Or.inl rfl))
        simpa [valid] using leaf

private theorem fits_path {p : ℕ} {xs : List ℕ}
    (path : (p::xs).IsChain (fun a b => a=0 ∨ Edge a b)) (f : Bool) : Fits p f xs := by
  induction xs generalizing p with
  | nil => exact .nil _ _
  | cons x xs ih =>
    obtain ⟨edge,h⟩ := List.isChain_cons_cons.mp path
    exact .keep edge (ih h)

private theorem fits_start {xs : List ℕ} (path : xs.IsChain Edge) (f : Bool) : Fits 0 f xs := by
  apply fits_path
  cases xs with
  | nil => simp
  | cons x xs =>
    exact List.isChain_cons_cons.mpr ⟨Or.inl rfl,path.imp (fun _ _ h => Or.inr h)⟩

private theorem add_omission {p z : ℕ} {xs : List ℕ} (mem : z∈xs)
    (fit : Fits p false (xs.erase z)) : Fits p true xs := by
  induction xs generalizing p with
  | nil => simp at mem
  | cons y ys ih =>
    by_cases eq : y=z
    · subst y; exact .skip (by simpa using fit)
    · rw [List.erase_cons_tail (not_beq_of_ne eq)] at fit
      cases fit with
      | keep edge ok => exact .keep edge (ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq)) ok)

private theorem mass_scaled (xs : List ℕ) (big : ∀ x∈xs, 2≤x) :
    mass xs*(xs.prod:ℚ)=(((xs.map (·+1)).prod:ℕ):ℚ) := by
  induction xs with
  | nil => simp [mass]
  | cons y ys ih =>
    have y2 := big y (by simp)
    have y0 : (y:ℚ)≠0 := by exact_mod_cast (by omega : y≠0)
    have tail := ih (fun z hz => big z (by simp [hz]))
    change factor y*mass ys*((y*ys.prod:ℕ):ℚ)=(((y+1)*(ys.map (·+1)).prod:ℕ):ℚ)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    dsimp [factor]
    rw [←tail]
    field_simp

theorem ordinary_one_outside (xs : List ℕ) (ord : xs.Pairwise (·<·))
    (primepow : ∀x∈xs, IsPrimePow x) (large : ∀x∈xs, 2≤x) (cop : xs.Pairwise Nat.Coprime)
    (perfect : (xs.map (·+1)).prod=2*xs.prod)
    (path : ∃ tail, (tail=xs ∨ ∃z, z∈xs ∧ tail=xs.erase z) ∧ tail.IsChain Edge) :
    xs.prod=6 ∨ xs.prod=60 ∨ xs.prod=90 := by
  have fits : Fits 0 true xs := by
    obtain ⟨tail,eq,form⟩ := path
    rcases eq with rfl|⟨z,mem,rfl⟩
    · exact fits_start form true
    · exact add_omission mem (fits_start form false)
  have nz : xs.prod≠0 := List.prod_ne_zero (by
    intro h
    have := large 0 h
    omega)
  have bal : mass xs=2 := by
    have c := mass_scaled xs large
    rw [perfect] at c
    simp only [Nat.cast_mul,Nat.cast_ofNat] at c
    exact mul_right_cancel₀ (by exact_mod_cast nz : (xs.prod:ℚ)≠0) c
  have r := sound 11 0 1 1 1 true xs checked (by decide) (by simpa using bal) fits ord large
    (fun z hz => by have := large z hz; omega) primepow cop (by simp)
  simpa [answers,or_assoc] using r

end ChainCover

/- Exact Euler tuples and the small cases used by unordered path descent. -/

namespace UnorderedChain
open ChainCover

abbrev Known (n : ℕ) := n=6 ∨ n=60 ∨ n=90

structure Data (xs : List ℕ) : Prop where
  power : ∀ x∈xs, IsPrimePow x
  large : ∀ x∈xs, 2≤x
  cop : xs.Pairwise Nat.Coprime
  perfect : (xs.map (·+1)).prod=2*xs.prod

theorem Data.perm {xs ys : List ℕ} (h : Data xs) (p : xs.Perm ys) : Data ys where
  power x m := h.power x (p.mem_iff.mpr m)
  large x m := h.large x (p.mem_iff.mpr m)
  cop := (p.pairwise_iff (fun h => Nat.Coprime.symm h)).mp h.cop
  perfect := (p.map (·+1)).prod_eq.symm.trans (h.perfect.trans (congrArg (2*·) p.prod_eq))

theorem Data.nodup {xs : List ℕ} (h : Data xs) : xs.Nodup :=
  h.cop.imp_of_mem (fun {a b} ha _ cp eq => by
    subst b
    rw [Nat.coprime_self] at cp
    have := h.large a ha
    omega)

def sorting (xs : List ℕ) : List ℕ := xs.mergeSort (·≤·)

theorem sorted_perm (xs : List ℕ) : (sorting xs).Perm xs := List.mergeSort_perm _ _

theorem sorted_inc {xs : List ℕ} (h : Data xs) : (sorting xs).Pairwise (·<·) := by
  have le : (sorting xs).Pairwise (·≤·) := List.pairwise_mergeSort' _ _
  have nd := (h.perm (sorted_perm xs).symm).nodup
  exact (le.and nd).imp (fun ⟨v,n⟩ => lt_of_le_of_ne v n)

private theorem triple_table : ∀ x : Fin 4, ∀ y : Fin 7, ∀ z : Fin 31,
    2≤x.val → x.val<y.val → y.val<z.val → x.val.Coprime y.val →
    x.val.Coprime z.val → y.val.Coprime z.val →
    (x.val+1)*(y.val+1)*(z.val+1)=2*(x.val*y.val*z.val) →
    Known (x.val*y.val*z.val) := by decide +kernel

private theorem triple (x y z : ℕ) (x2 : 2≤x) (xy : x<y) (yz : y<z)
    (c1 : x.Coprime y) (c2 : x.Coprime z) (c3 : y.Coprime z)
    (eq : (x+1)*(y+1)*(z+1)=2*(x*y*z)) : Known (x*y*z) := by
  have pos : 0<x*y*z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hx : x<4 := by
    by_contra! high
    have a : 4*(x+1)≤5*x := by omega
    have b : 4*(y+1)≤5*y := by omega
    have c : 4*(z+1)≤5*z := by omega
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul a b) c,eq,pos]
  have hy : y<7 := by
    by_contra! high
    have a : 2*(x+1)≤3*x := by omega
    have b : 7*(y+1)≤8*y := by omega
    have c : 7*(z+1)≤8*z := by omega
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul a b) c,eq,pos]
  have hxy : (x+1)*(y+1)<2*x*y := by
    by_contra! le
    nlinarith only [Nat.mul_le_mul_right z le,eq,show 0<(x+1)*(y+1) by positivity]
  have bnd := Nat.mul_le_mul_right z (show (x+1)*(y+1)+1≤2*x*y by omega)
  have hz : z<31 := by
    have product := Nat.mul_le_mul (show x+1≤4 by omega) (show y+1≤7 by omega)
    nlinarith only [eq,bnd,product]
  exact triple_table ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ x2 xy yz c1 c2 c3 eq

theorem tiny {xs : List ℕ} (h : Data xs) (size : xs.length≤3) : Known xs.prod := by
  let ys := sorting xs
  have p : ys.Perm xs := sorted_perm _
  have o : ys.Pairwise (·<·) := sorted_inc h
  have d := h.perm p.symm
  have b : ys.length≤3 := p.length_eq.trans_le size
  rw [←p.prod_eq]
  obtain _|⟨x,ys⟩ := ys
  · have := d.perfect; simp at this
  have x2 := d.large x (by simp)
  obtain _|⟨y,ys⟩ := ys
  · have := d.perfect; simp at this; omega
  have xy := (List.pairwise_cons.mp o).1 y (by simp)
  obtain _|⟨z,ys⟩ := ys
  · have eq := d.perfect
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one] at eq ⊢
    have hx : x≤2 := by
      by_contra! hi
      have a : 3*(x+1)≤4*x := by omega
      have b' : 3*(y+1)≤4*y := by omega
      nlinarith [Nat.mul_le_mul a b',eq,show 0<x*y by exact Nat.mul_pos (by omega) (by omega)]
    have xv : x=2 := by omega
    subst x
    have yv : y=3 := by nlinarith [eq]
    subst y
    decide
  have nil : ys=[] := by apply List.length_eq_zero_iff.mp; simp at b; omega
  subst ys
  have yz := (List.pairwise_cons.mp (List.pairwise_cons.mp o).2).1 z (by simp)
  have c := d.cop
  have eq := d.perfect
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one] at eq ⊢
  obtain ⟨cx,cy⟩ := List.pairwise_cons.mp c
  simpa [Nat.mul_assoc] using triple x y z x2 xy yz (cx y (by simp)) (cx z (by simp))
    ((List.pairwise_cons.mp cy).1 z (by simp)) (by simpa [Nat.mul_assoc] using eq)

end UnorderedChain

/- Dyadic expenditure, and descent on adjacent falling Euler denominators. -/

namespace UnorderedChain

private theorem mul_odd (xs : List ℕ) (odd : ∀ x∈xs, Odd x) : Odd xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact (odd x (by simp)).mul (ih (fun z hz => odd z (by simp [hz])))

/-- An even denominator paying for a successor leaves at most one further odd factor. -/
theorem paid_even {x y : ℕ} {zs : List ℕ} (d : Data (x::y::zs))
    (even : 2∣x) (edge : x∣y+1) : (x::y::zs).length≤3 := by
  cases zs with
  | nil => simp
  | cons a zs =>
    cases zs with
    | nil => simp
    | cons b rs =>
      have odds (v : ℕ) (mem : v∈y::a::b::rs) : Odd v :=
        Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_left even
          ((List.pairwise_cons.mp d.cop).1 v mem))
      have yo := odds y (by simp)
      have ao := odds a (by simp)
      have bo := odds b (by simp)
      have divA : 2∣a+1 := by obtain ⟨k,hk⟩ := ao; exact ⟨k+1,by omega⟩
      have divB : 2∣b+1 := by obtain ⟨k,hk⟩ := bo; exact ⟨k+1,by omega⟩
      obtain ⟨k,hk⟩ := edge
      obtain ⟨u,hu⟩ := divA
      obtain ⟨v,hv⟩ := divB
      have eq := d.perfect
      simp only [List.map_cons,List.prod_cons] at eq
      rw [hk,hu,hv] at eq
      have xp := d.large x (by simp)
      have ev : 2∣y*(a*(b*rs.prod)) := by
        refine ⟨(x+1)*k*u*v*(rs.map (·+1)).prod,?_⟩
        apply Nat.eq_of_mul_eq_mul_left (show 0<2*x by positivity)
        linear_combination -eq
      have od := yo.mul (ao.mul (bo.mul (mul_odd rs (fun z hz => odds z (by simp [hz])))))
      exact False.elim ((Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr ev))

theorem fold_power {e : ℕ} (ep : IsPrimePow e) (even : 2∣e) (gt : 2<e) :
    ∃ h, 2≤h ∧ IsPrimePow h ∧ 2∣h ∧ e=2*h := by
  obtain ⟨p,k,pr,kp,rfl⟩ := (isPrimePow_nat_iff _).mp ep
  have pp : p=2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp
    (Nat.prime_two.dvd_of_dvd_pow even) |>.symm
  subst p
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => norm_num at gt
    | succ t =>
      refine ⟨2^(t+1),?_,(isPrimePow_nat_iff _).mpr ⟨2,t+1,Nat.prime_two,by omega,rfl⟩,?_,?_⟩
      · have := Nat.pow_pos (n:=t) (by decide : 0<2)
        rw [pow_succ]
        omega
      · rw [pow_succ, Nat.mul_comm]
        exact dvd_mul_right _ _
      · rw [pow_succ _ (t+1),Nat.mul_comm]

theorem fold_data {h : ℕ} {rs : List ℕ} (d : Data ((2*h+1)::(2*h)::rs))
    (large : 2≤h) (pow : IsPrimePow h) : Data (h::rs) where
  large z mem := by
    rcases List.mem_cons.mp mem with rfl|m
    · exact large
    · exact d.large z (by simp [m])
  power z mem := by
    rcases List.mem_cons.mp mem with rfl|m
    · exact pow
    · exact d.power z (by simp [m])
  cop := by
    obtain ⟨_,c⟩ := List.pairwise_cons.mp d.cop
    obtain ⟨hx,t⟩ := List.pairwise_cons.mp c
    exact List.pairwise_cons.mpr ⟨fun z hz =>
      Nat.Coprime.coprime_dvd_left (dvd_mul_left h 2) (hx z hz),t⟩
  perfect := by
    have eq := d.perfect
    simp only [List.map_cons,List.prod_cons] at eq ⊢
    apply Nat.eq_of_mul_eq_mul_left (show 0<2*(2*h+1) by positivity)
    linear_combination eq

private theorem lift_table : ∀ h u : Fin 91,
    IsPrimePow h.val → 2∣h.val → Odd u.val → (2*h.val+1).Coprime u.val →
    Known (h.val*u.val) → Known ((2*h.val+1)*(2*h.val)*u.val) := by
  intro h u prime even odd cop known
  have test : ∀ x y : Fin 91,
      x.val.minFac^(Nat.log x.val.minFac x.val)=x.val → x.val%2=0 → y.val%2=1 →
      (2*x.val+1).gcd y.val=1 → Known (x.val*y.val) →
      Known ((2*x.val+1)*(2*x.val)*y.val) := by decide +kernel
  obtain ⟨p,k,pr,kp,hv⟩ := (isPrimePow_nat_iff _).mp prime
  have fits : h.val.minFac^(Nat.log h.val.minFac h.val)=h.val := by
    rw [←hv,pr.pow_minFac kp.ne',Nat.log_pow pr.one_lt]
  exact test h u fits (Nat.mod_eq_zero_of_dvd even) (Nat.odd_iff.mp odd) cop.gcd_eq_one known

theorem lift_known {h : ℕ} {rs : List ℕ} (d : Data ((2*h+1)::(2*h)::rs))
    (large : 2≤h) (pow : IsPrimePow h) (even : 2∣h) (known : Known (h*rs.prod)) :
    Known (((2*h+1)::(2*h)::rs).prod) := by
  have avail : h*rs.prod≤90 := by rcases known with k|k|k <;> omega
  have positive : 0<rs.prod := List.prod_pos (fun x hx => by have := d.large x (by simp [hx]); omega)
  have bh : h<91 := by have := Nat.le_mul_of_pos_right h positive; omega
  have br : rs.prod<91 := by have := Nat.le_mul_of_pos_left rs.prod (by omega : 0<h); omega
  obtain ⟨first,s⟩ := List.pairwise_cons.mp d.cop
  obtain ⟨second,_⟩ := List.pairwise_cons.mp s
  have od := mul_odd rs (fun x hx => Nat.coprime_two_left.mp
    (Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 h) (second x hx)))
  have cp : (2*h+1).Coprime rs.prod := Nat.coprime_list_prod_right_iff.mpr
    (fun x hx => first x (by simp [hx]))
  simpa [Nat.mul_assoc] using lift_table ⟨h,bh⟩ ⟨rs.prod,br⟩ pow even od cp known

theorem terminal_two {rs : List ℕ} (d : Data (3::2::rs)) : Known ((3::2::rs).prod) := by
  cases rs with
  | nil => decide
  | cons x xs =>
    have eq := d.perfect
    simp only [List.map_cons,List.prod_cons] at eq
    have gain (l : List ℕ) : l.prod ≤ (l.map (·+1)).prod := by
      induction l with
      | nil => simp
      | cons y ys ih => exact Nat.mul_le_mul (by omega : y≤y+1) ih
    have g := gain xs
    have pos : 0<xs.prod := List.prod_pos (fun y hy => by have := d.large y (by simp [hy]); omega)
    have mono := Nat.mul_le_mul_left (x+1) g
    nlinarith only [eq,mono,pos]

end UnorderedChain

namespace TwoPath
open ChainCover

inductive Fits : ℕ → ℕ → List ℕ → Prop
  | nil (p q : ℕ) : Fits p q []
  | left {p q y : ℕ} {ys : List ℕ} :
      (p=0 ∨ ChainCover.Edge p y) → Fits y q ys → Fits p q (y::ys)
  | right {p q y : ℕ} {ys : List ℕ} :
      (q=0 ∨ ChainCover.Edge q y) → Fits p y ys → Fits p q (y::ys)

private theorem split {p q : ℕ} {xs : List ℕ} (fit : Fits p q xs) :
    ∃ u v : List ℕ, u.Sublist xs ∧ v.Sublist xs ∧
      ChainCover.Fits p false u ∧ ChainCover.Fits q false v ∧ mass xs=mass u*mass v := by
  induction fit with
  | nil => exact ⟨[], [], .slnil, .slnil, .nil _ _, .nil _ _, by simp [mass]⟩
  | @left p q y ys edge _ ih =>
    obtain ⟨u,v,us,vs,up,vp,eq⟩ := ih
    refine ⟨y::u,v,us.cons_cons y,vs.cons y,.keep edge up,vp,?_⟩
    change factor y*mass ys=(factor y*mass u)*mass v
    rw [eq,mul_assoc]
  | @right p q y ys edge _ ih =>
    obtain ⟨u,v,us,vs,up,vp,eq⟩ := ih
    refine ⟨u,y::v,us.cons y,vs.cons_cons y,up,.keep edge vp,?_⟩
    change factor y*mass ys=mass u*(factor y*mass v)
    rw [eq,mul_left_comm]

theorem branch_bound {A B p q y : ℕ} {ys : List ℕ} (fit : Fits p q (y::ys))
    (ord : (y::ys).Pairwise (·<·)) (low : 2≤y) (good : A<2*B)
    (balance : (A:ℚ)*ChainCover.mass (y::ys)=2*B) : y≤1+8*A/(2*B-A) := by
  obtain ⟨u,v,us,vs,up,vp,eq⟩ := split fit
  have ge (x : ℕ) (hm : x∈y::ys) : y≤x := by
    rcases List.mem_cons.mp hm with rfl|h
    · rfl
    · exact ((List.pairwise_cons.mp ord).1 x h).le
  have ub {xs : List ℕ} {s : ℕ} (sub : xs.Sublist (y::ys)) (path : ChainCover.Fits s false xs) :
      mass xs≤1+2/((y:ℚ)-1) :=
    ChainCover.common_bound y xs low (fun x h => ge x (sub.subset h)) (ord.sublist sub)
      (chain_of_fits path).tail
  have un (xs : List ℕ) : 0 ≤ mass xs := by
    unfold mass
    apply List.prod_nonneg
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    unfold factor
    positivity
  let d : ℚ := y-1
  have y2 : (2:ℚ)≤y := by exact_mod_cast low
  have d1 : 1≤d := by dsimp [d]; linarith
  have pos : 0<d := by linarith
  have mulcap : mass (y::ys) ≤ (1+2/d)*(1+2/d) := by
    rw [eq]
    exact mul_le_mul (ub us up) (ub vs vp) (un v) (by positivity)
  have inv : 1/d≤1 := (div_le_iff₀ pos).mpr (by linarith)
  have square : (1+2/d)*(1+2/d)≤1+8/d := by
    have h := mul_nonneg (show 0≤1/d by positivity) (sub_nonneg.mpr inv)
    simp only [div_eq_mul_inv,one_mul] at h ⊢
    nlinarith
  have cap : (2*(B:ℚ))≤A*(1+8/d) := by
    rw [←balance]
    exact mul_le_mul_of_nonneg_left (mulcap.trans square) (by positivity)
  have rat : (2*(B:ℚ)-A)*d≤8*A := by
    have h := mul_le_mul_of_nonneg_right cap pos.le
    have cancel : ((A:ℚ)*(1+8/d))*d=A*(d+8) := by field_simp
    rw [cancel] at h
    linarith
  have nat : (y-1)*(2*B-A)≤8*A := by
    have z : (((2*B-A:ℕ):ℚ))*((y-1:ℕ):ℚ)≤8*A := by
      rw [Nat.cast_sub good.le,Nat.cast_sub (by omega : 1≤y)]
      simpa only [d,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using rat
    rw [Nat.mul_comm]
    exact_mod_cast z
  have bound := (Nat.le_div_iff_mul_le (by omega : 0<2*B-A)).mpr nat
  omega

end TwoPath

/- Exhaustive certification for two increasing paths. -/

namespace TwoPathClassification

def answers (n : ℕ) : Bool := n=6 || n=60 || n=90 || n=87360

def budget (A B : ℕ) : Bool := (A/A.gcd (2*B)).gcd B=1

def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, A, B => !budget A B || 2*B<A || (A=2*B && answers B)
  | fuel+1, p, q, lo, A, B =>
    if !budget A B then true else if A≥2*B then A>2*B || answers B else
      let hi := 1+8*A/(2*B-A)
      (ChainCover.choices p hi).all (fun y => !ChainCover.validNext lo B y ||
        check fuel y q y (A*(y+1)) (B*y)) &&
      (ChainCover.choices q hi).all (fun y => !ChainCover.validNext lo B y ||
        check fuel p y y (A*(y+1)) (B*y))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked : check 14 0 0 1 1 1=true := by decide +kernel

end TwoPathClassification

namespace TwoPathClassification
open ChainCover

theorem prefix_budget {A B : ℕ} {xs : List ℕ} (pos : 0<A)
    (large : ∀ x∈xs, 2≤x) (cp : ∀ x∈xs, B.Coprime x)
    (balance : (A:ℚ)*mass xs=2*B) : (A/A.gcd (2*B)).gcd B=1 := by
  have eq : A*(xs.map (·+1)).prod=2*B*xs.prod := by
    have eqQ := congrArg (fun z : ℚ => z*(xs.prod:ℚ)) balance
    change (A:ℚ)*mass xs*(xs.prod:ℚ)=(2*B)*(xs.prod:ℚ) at eqQ
    rw [mul_assoc,ChainCover.mass_scaled xs large] at eqQ
    exact_mod_cast eqQ
  let g := A.gcd (2*B)
  have gp : 0<g := Nat.gcd_pos_of_pos_left (2*B) pos
  have reduced := @Nat.coprime_div_gcd_div_gcd A (2*B) gp
  have left : A/g*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have right : (2*B)/g*g=2*B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have red : A/g*(xs.map (·+1)).prod=(2*B)/g*xs.prod := by
    apply Nat.eq_of_mul_eq_mul_right gp
    calc
      A/g*(xs.map (·+1)).prod*g = (A/g*g)*(xs.map (·+1)).prod := by ac_rfl
      _ = ((2*B)/g*g)*xs.prod := by rw [left,right,eq]
      _ = ((2*B)/g*xs.prod)*g := by ac_rfl
  have dvd : A/g ∣ xs.prod := reduced.dvd_of_dvd_mul_left ⟨_,red.symm⟩
  exact ((Nat.coprime_list_prod_right_iff.mpr cp).symm.coprime_dvd_left dvd).gcd_eq_one

end TwoPathClassification

/- Classification for two increasing paths of arbitrary lengths. -/

namespace TwoPathClassification
open ChainCover

private theorem sound (fuel p q lo A B : ℕ) (xs : List ℕ)
    (ok : check fuel p q lo A B=true) (positive : 0<A)
    (balance : (A:ℚ)*mass xs=2*B) (fit : TwoPath.Fits p q xs)
    (ord : xs.Pairwise (·<·)) (large : ∀ y∈xs, 2≤y) (lower : ∀ y∈xs, lo<y)
    (pps : ∀ y∈xs, IsPrimePow y) (pair : xs.Pairwise Nat.Coprime)
    (cop : ∀ y∈xs, B.Coprime y) : answers (B*xs.prod)=true := by
  induction fuel generalizing p q lo A B xs with
  | zero =>
    have valid : budget A B=true := by simpa [budget] using prefix_budget positive large cop balance
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      subst A
      simpa [check,valid] using ok
    | cons y ys =>
      have less : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left (ChainCover.mass_strict large)
          (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast less
      simp [check,valid,lt.ne,lt.not_gt] at ok
  | succ fuel ih =>
    have valid : budget A B=true := by simpa [budget] using prefix_budget positive large cop balance
    cases xs with
    | nil =>
      have eq : A=2*B := by
        have h : (A:ℚ)=2*B := by simpa [mass] using balance
        exact_mod_cast h
      subst A
      simpa [check,valid] using ok
    | cons y ys =>
      have less : (A:ℚ)<2*B := by
        rw [←balance]
        simpa using mul_lt_mul_of_pos_left (ChainCover.mass_strict large)
          (show 0<(A:ℚ) by exact_mod_cast positive)
      have lt : A<2*B := by exact_mod_cast less
      simp only [check,valid,Bool.not_true,Bool.false_eq_true,if_false,if_neg lt.not_ge] at ok
      have branches := Bool.and_eq_true_iff.mp ok
      have y2 := large y (by simp)
      have cap := TwoPath.branch_bound fit ord y2 lt balance
      have test := valid_next (lower y (by simp)) (cop y (by simp)) (pps y (by simp))
      have next (p' q' : ℕ) (fits : TwoPath.Fits p' q' ys)
          (child : check fuel p' q' y (A*(y+1)) (B*y)=true) : answers (B*(y::ys).prod)=true := by
        have updated : ((A*(y+1):ℕ):ℚ)*mass ys=2*((B*y:ℕ):ℚ) := by
          have yp : (0:ℚ)<y := by exact_mod_cast (by omega : 0<y)
          change (A:ℚ)*(factor y*mass ys)=2*B at balance
          dsimp [factor] at balance
          push_cast
          field_simp at balance
          linarith
        have result := ih p' q' y (A*(y+1)) (B*y) ys child (by positivity) updated fits
          (List.pairwise_cons.mp ord).2 (fun z hz => large z (by simp [hz]))
          (List.pairwise_cons.mp ord).1 (fun z hz => pps z (by simp [hz]))
          (List.pairwise_cons.mp pair).2
          (fun z hz => (cop z (by simp [hz])).mul_left ((List.pairwise_cons.mp pair).1 z hz))
        simpa [Nat.mul_assoc] using result
      cases fit with
      | left edge fitted =>
        apply next _ _ fitted
        have v := List.all_eq_true.mp branches.1 y (in_choices (by omega) cap edge)
        simpa [test] using v
      | right edge fitted =>
        apply next _ _ fitted
        have v := List.all_eq_true.mp branches.2 y (in_choices (by omega) cap edge)
        simpa [test] using v

theorem two_paths (xs : List ℕ) (ord : xs.Pairwise (·<·)) (data : UnorderedChain.Data xs)
    (fit : TwoPath.Fits 0 0 xs) : xs.prod=6 ∨ xs.prod=60 ∨ xs.prod=90 ∨ xs.prod=87360 := by
  have nz : xs.prod≠0 := List.prod_ne_zero (by
    intro h
    have := data.large 0 h
    omega)
  have bal : mass xs=2 := by
    have c := ChainCover.mass_scaled xs data.large
    rw [data.perfect] at c
    simp only [Nat.cast_mul,Nat.cast_ofNat] at c
    exact mul_right_cancel₀ (by exact_mod_cast nz : (xs.prod:ℚ)≠0) c
  have r := sound 14 0 0 1 1 1 xs checked (by decide) (by simpa using bal) fit ord data.large
    (fun z hz => by have := data.large z hz; omega) data.power data.cop (by simp)
  simpa [answers,or_assoc] using r

end TwoPathClassification

/- The sorted prime-power factors of an actual unitary-perfect integer. -/

namespace PhysicalPrimePowerInventory
open Finset

/-- The increasing list has one entry for every prime dividing the original n. -/
def denominators (n : ℕ) : List ℕ :=
  (n.primeFactors.image (fun p => p^n.factorization p)).sort

private theorem facts {n p : ℕ} (hm : p∈n.primeFactors) :
    p.Prime ∧ 0<n.factorization p := by
  obtain ⟨prime,div,non⟩ := Nat.mem_primeFactors.mp hm
  exact ⟨prime,prime.factorization_pos_of_dvd non div⟩

private theorem distinct {n p q : ℕ} (hp : p∈n.primeFactors) (hq : q∈n.primeFactors)
    (ne : p≠q) : (p^n.factorization p).Coprime (q^n.factorization q) :=
  (((Nat.coprime_primes (facts hp).1 (facts hq).1).mpr ne).pow_left _).pow_right _

private theorem injective_on (n : ℕ) :
    Set.InjOn (fun p => p^n.factorization p) (↑n.primeFactors : Set ℕ) := by
  intro p hp q hq eq
  change p^n.factorization p=q^n.factorization q at eq
  by_contra ne
  have cp := distinct hp hq ne
  rw [←eq,Nat.coprime_self] at cp
  exact (ne_of_gt (one_lt_pow₀ (facts hp).1.one_lt (facts hp).2.ne')) cp

private theorem mem_iff {x n : ℕ} :
    x∈denominators n ↔ ∃ p∈n.primeFactors, p^n.factorization p=x := by
  simp [denominators]

private theorem list_product (n : ℕ) (f : ℕ → ℕ) :
    ((denominators n).map f).prod=∏ p∈n.primeFactors, f (p^n.factorization p) := by
  have nd := (n.primeFactors.image (fun p => p^n.factorization p)).sort_nodup (· ≤ ·)
  rw [denominators,←List.prod_toFinset f nd,Finset.sort_toFinset]
  exact Finset.prod_image (fun p hp q hq eq => injective_on n hp hq eq)

theorem inventory {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let xs := denominators n
    xs.Pairwise (· < ·) ∧ (∀ x∈xs,IsPrimePow x) ∧ (∀ x∈xs,2≤x) ∧
    xs.Pairwise Nat.Coprime ∧ (xs.map (·+1)).prod=2*xs.prod ∧ xs.prod=n := by
  have values : (denominators n).prod=n := by
    simpa using (list_product n id).trans (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have pp (x) (hx : x∈denominators n) : IsPrimePow x := by
    obtain ⟨p,hp,rfl⟩ := mem_iff.mp hx
    exact (isPrimePow_nat_iff _).mpr ⟨p,_,(facts hp).1,(facts hp).2,rfl⟩
  refine ⟨(Finset.sortedLT_sort _).pairwise,pp,?_,?_,?_,values⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_iff.mp hx
    exact one_lt_pow₀ (facts hp).1.one_lt (facts hp).2.ne'
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := mem_iff.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_iff.mp hy
    exact distinct hp hq (fun e => ne (e ▸ rfl))
  · rw [list_product,values]
    simpa only [Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R7_H2_R1.prod_eq_two_mul hn

private theorem eval_form (n : ℕ) : denominators n =
    (n.primeFactorsList.toFinset.image (fun p => p^n.primeFactorsList.count p)).sort := by
  simp [denominators]

private theorem eval_sorted (n : ℕ) (xs : List ℕ) (nd : xs.Nodup) (inc : xs.Pairwise (· ≤ ·))
    (calcSet : n.primeFactorsList.toFinset.image (fun p => p^n.primeFactorsList.count p) =
      xs.toFinset) : denominators n=xs := by
  rw [eval_form,calcSet]
  exact (List.toFinset_sort (· ≤ ·) nd).mpr inc

end PhysicalPrimePowerInventory

namespace PhysicalPrimePowerInventory
open scoped BigOperators
open Finset OMA.R_Erdos1052_erdos_1052_R7_H2_R1

theorem perfect_of_product {n : ℕ} (hpos : n ≠ 0)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n) :
    Erdos1052.IsUnitaryPerfect n := by
  have relation : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) =
      ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n/d)), d := by
    rw [Finset.prod_one_add]
    exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos))
      (fun S hS => ppart_mem_udiv hpos (Finset.mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
      (fun d hd => eq_ppart_of_mem_udiv hd)).symm
  rw [relation,←Finset.sum_erase_add _ _ (self_mem_udiv hpos),←proper_eq_erase] at balance
  exact ⟨by omega,Nat.pos_of_ne_zero hpos⟩

end PhysicalPrimePowerInventory

/- Relate an unordered choice of two increasing paths to the sorted prime powers. -/

namespace TwoPathPhysical
open ChainCover PhysicalPrimePowerInventory

/-- Both colour classes inherit the increasing order of the exact prime powers of n. -/
def two_paths (n : ℕ) : Prop :=
  ∃ color : ℕ → Bool,
    ((denominators n).filter color).IsChain Edge ∧
    ((denominators n).filter (fun x => !(color x))).IsChain Edge

private abbrev From (p : ℕ) (xs : List ℕ) :=
  (p::xs).IsChain (fun a b => a=0 ∨ Edge a b)

private theorem start {xs : List ℕ} (path : xs.IsChain Edge) : From 0 xs := by
  cases xs with
  | nil => simp [From]
  | cons x xs =>
    exact List.isChain_cons_cons.mpr ⟨Or.inl rfl,path.imp (fun _ _ e => Or.inr e)⟩

private theorem fit_coloring (xs : List ℕ) (color : ℕ → Bool) (p q : ℕ)
    (left : From p (xs.filter color)) (right : From q (xs.filter (fun x => !(color x)))) :
    TwoPath.Fits p q xs := by
  induction xs generalizing p q with
  | nil => exact .nil _ _
  | cons y ys ih =>
    cases hy : color y with
    | true =>
      simp [hy] at left right
      exact .left left.1 (ih y q left.2 right)
    | false =>
      simp [hy] at left right
      exact .right right.1 (ih p y left right.2)

theorem fits {n : ℕ} (h : two_paths n) : TwoPath.Fits 0 0 (denominators n) := by
  obtain ⟨color,left,right⟩ := h
  exact fit_coloring _ color 0 0 (start left) (start right)

theorem of_paths (xs us vs : List ℕ) (perm : xs.Perm (us++vs))
    (sorted : xs.Pairwise (·<·)) (uord : us.Pairwise (·<·)) (vord : vs.Pairwise (·<·))
    (upath : us.IsChain Edge) (vpath : vs.IsChain Edge) : TwoPath.Fits 0 0 xs := by
  let color (x : ℕ) := decide (x∈us)
  have split (x : ℕ) : x∈xs ↔ x∈us ∨ x∈vs := perm.mem_iff.trans List.mem_append
  have disj := (perm.nodup_iff.mp sorted.nodup).disjoint
  have u : xs.filter color = us := by
    apply (sorted.sublist (List.filter_sublist ..)).eq_of_mem_iff uord
    intro x
    simp only [List.mem_filter, color, decide_eq_true_eq, split]
    tauto
  have v : xs.filter (fun x => !(color x)) = vs := by
    apply (sorted.sublist (List.filter_sublist ..)).eq_of_mem_iff vord
    intro x
    simp only [List.mem_filter, color, Bool.not_eq_true', decide_eq_false_iff_not, split]
    have ex : x∈us → x∈vs → False := fun hu hv => disj hu hv
    tauto
  apply fit_coloring xs color 0 0
  · rw [u]; exact start upath
  · rw [v]; exact start vpath


theorem members (n : ℕ) (h : n∈({6,60,90,87360}:Finset ℕ)) :
    Erdos1052.IsUnitaryPerfect n ∧ two_paths n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · have xs : denominators 6 = [2,3] := by apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
    refine ⟨Erdos1052.isUnitaryPerfect_6,fun _ => true,?_⟩
    rw [xs]; decide +kernel
  · have xs : denominators 60 = [3,4,5] := by apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
    refine ⟨Erdos1052.isUnitaryPerfect_60,fun x => x != 4,?_⟩
    rw [xs]; decide +kernel
  · have xs : denominators 90 = [2,5,9] := by apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
    refine ⟨Erdos1052.isUnitaryPerfect_90,fun _ => true,?_⟩
    rw [xs]; decide +kernel
  · have xs : denominators 87360 = [3,5,7,13,64] := by
      apply PhysicalPrimePowerInventory.eval_sorted <;> decide +kernel
    have exactSum : ((denominators 87360).map (fun x => 1+x)).prod = 174720 := by
      rw [xs]; decide +kernel
    rw [PhysicalPrimePowerInventory.list_product] at exactSum
    refine ⟨PhysicalPrimePowerInventory.perfect_of_product (by decide) exactSum,fun x => x ≤ 5,?_⟩
    rw [xs]; decide +kernel

end TwoPathPhysical



/- Quotients and terminal factors for a path cover of the actual prime powers. -/
namespace PathQuotientBudget
open ChainCover PhysicalPrimePowerInventory

/-- The initial predecessor is 1; all later divisors are the preceding vertices. -/
def quotients (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => (x+1)/prev :: quotients x xs

/-- An empty path has terminal factor 1 when started at 1. -/
def terminal (prev : ℕ) : List ℕ → ℕ
  | [] => prev
  | x::xs => terminal x xs

theorem chain_product (prev : ℕ) (xs : List ℕ) (chain : (prev::xs).IsChain Edge) :
    (quotients prev xs).prod * (prev*xs.prod) =
    (xs.map (·+1)).prod * terminal prev xs := by
  induction xs generalizing prev with
  | nil => simp [quotients,terminal]
  | cons x xs ih =>
    obtain ⟨dvd,tail⟩ := List.isChain_cons_cons.mp chain
    have step := ih x tail
    change ((x+1)/prev*(quotients x xs).prod)*(prev*(x*xs.prod)) =
      ((x+1)*(xs.map (·+1)).prod)*terminal x xs
    calc
      _ = ((x+1)/prev*prev) * ((quotients x xs).prod*(x*xs.prod)) := by ac_rfl
      _ = _ := by rw [Nat.div_mul_cancel dvd,step]; ac_rfl

private theorem start {xs : List ℕ} (chain : xs.IsChain Edge) : (1::xs).IsChain Edge := by
  cases xs with
  | nil => simp
  | cons x xs => exact List.isChain_cons_cons.mpr ⟨one_dvd _,chain⟩

theorem paths_product (paths : List (List ℕ)) (chains : ∀ xs∈paths, xs.IsChain Edge) :
    (paths.map (fun xs => (quotients 1 xs).prod)).prod * paths.flatten.prod =
    (paths.flatten.map (·+1)).prod * (paths.map (terminal 1)).prod := by
  induction paths with
  | nil => simp
  | cons xs rest ih =>
    have h₁ := chain_product 1 xs (start (chains xs (by simp)))
    rw [one_mul] at h₁
    have h₂ := ih (fun p hp => chains p (by simp [hp]))
    simp only [List.map_cons,List.prod_cons,List.flatten_cons,List.map_append,List.prod_append]
    calc
      _ = ((quotients 1 xs).prod*xs.prod) *
        ((rest.map (fun ys => (quotients 1 ys).prod)).prod*rest.flatten.prod) := by ac_rfl
      _ = _ := by rw [h₁,h₂]; ac_rfl

/-- Every path length and the number of paths are unrestricted. -/
theorem physical_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (paths : List (List ℕ)) (perm : (denominators n).Perm paths.flatten)
    (chains : ∀ xs∈paths, xs.IsChain Edge) :
    (paths.map (fun xs => (quotients 1 xs).prod)).prod =
      2*(paths.map (terminal 1)).prod := by
  obtain ⟨_,_,_,_,euler,prod⟩ := inventory hn
  have all := paths_product paths chains
  rw [←perm.prod_eq, ←(perm.map (·+1)).prod_eq,euler,prod] at all
  exact mul_right_cancel₀ hn.2.ne' (all.trans (by ac_rfl))

private theorem terminal_mem (start : ℕ) (xs : List ℕ) :
    terminal start xs=start ∨ terminal start xs∈xs := by
  induction xs generalizing start with
  | nil => exact Or.inl rfl
  | cons x xs ih => exact Or.inr (List.mem_cons.mpr (ih x))

/-- For a marked vertex, its actual predecessor accounts for the one full
prime power removed from the numerator before it enters the total budget. -/
private theorem marked {y : ℕ} (prev : ℕ) (xs : List ℕ)
    (chain : (prev::xs).IsChain Edge) (member : y∈xs) :
    ∃ h, (h=prev ∨ h∈xs) ∧ h ∣ y+1 ∧ (y+1)/h∈quotients prev xs := by
  induction xs generalizing prev with
  | nil => simp at member
  | cons x xs ih =>
    obtain ⟨div,tail⟩ := List.isChain_cons_cons.mp chain
    rcases List.mem_cons.mp member with rfl|mem
    · exact ⟨prev,Or.inl rfl,div,by simp [quotients]⟩
    · obtain ⟨h,source,dvd,hm⟩ := ih x tail mem
      exact ⟨h,Or.inr (List.mem_cons.mpr source),dvd,by simp [quotients,hm]⟩

theorem vertex_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (paths : List (List ℕ)) (perm : (denominators n).Perm paths.flatten)
    (chains : ∀ xs∈paths, xs.IsChain Edge) {y : ℕ} (vertex : y∈denominators n) :
    ∃ h, (h=1 ∨ h∈denominators n) ∧ h ∣ y+1 ∧
      (y+1)/h ∣ 2*(paths.map (terminal 1)).prod := by
  obtain ⟨xs,xm,ym⟩ := List.mem_flatten.mp (perm.mem_iff.mp vertex)
  obtain ⟨h,source,dvd,mem⟩ := marked 1 xs (start (chains xs xm)) ym
  refine ⟨h,source.imp_right (fun m => perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,xm,m⟩)),dvd,?_⟩
  rw [← physical_budget hn paths perm chains]
  apply (List.dvd_prod mem).trans
  apply List.dvd_prod
  exact List.mem_map.mpr ⟨xs,xm,rfl⟩

private theorem support_bound (xs : List ℕ) (powers : ∀ x∈xs, x=1 ∨ IsPrimePow x) :
    xs.prod.primeFactors.card ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun y hy => powers y (by simp [hy]))
    rcases powers x (by simp) with rfl|pp
    · simpa using rest.trans (Nat.le_succ _)
    obtain ⟨p,k,prime,pk,rfl⟩ := (isPrimePow_nat_iff _).mp pp
    by_cases zero : xs.prod=0
    · simp [zero]
    rw [List.prod_cons,Nat.primeFactors_mul (pow_ne_zero k prime.ne_zero) zero,
      Nat.primeFactors_prime_pow pk.ne' prime]
    exact (Finset.card_union_le _ _).trans (by simp; omega)

/-- Every odd marked numerator is supported on the endpoints and at most
one other actual prime power. In particular this applies to 2^a+1. -/
theorem odd_vertex {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (paths : List (List ℕ)) (perm : (denominators n).Perm paths.flatten)
    (chains : ∀ xs∈paths, xs.IsChain Edge) {y : ℕ} (vertex : y∈denominators n)
    (odd : Odd (y+1)) :
    ∃ h, (h=1 ∨ h∈denominators n) ∧ h ∣ y+1 ∧
      (y+1) ∣ h*(paths.map (terminal 1)).prod ∧
      (y+1).primeFactors.card ≤ paths.length+1 := by
  obtain ⟨h,source,dvd,quota⟩ := vertex_budget hn paths perm chains vertex
  have gross := Nat.mul_dvd_mul_left h quota
  rw [Nat.mul_div_cancel' dvd] at gross
  have cp := Nat.coprime_two_right.mpr odd
  have budget := cp.dvd_of_dvd_mul_left (show y+1 ∣ 2*(h*(paths.map (terminal 1)).prod) from
    gross.trans (dvd_of_eq (by ac_rfl)))
  refine ⟨h,source,dvd,budget,?_⟩
  obtain ⟨_,powers,large,_,_,_⟩ := inventory hn
  have factors (x : ℕ) (xm : x∈h::paths.map (terminal 1)) : x=1 ∨ IsPrimePow x := by
    rcases List.mem_cons.mp xm with rfl|rest
    · exact source.imp_right (powers _)
    · obtain ⟨xs,pathmem,rfl⟩ := List.mem_map.mp rest
      exact (terminal_mem 1 xs).imp_right (fun m =>
        powers _ (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,pathmem,m⟩)))
  have nz (x : ℕ) (xm : x∈h::paths.map (terminal 1)) : x≠0 := by
    rcases factors x xm with rfl|pr
    · decide
    · exact pr.ne_zero
  have allpos := List.prod_ne_zero (l:=h::paths.map (terminal 1)) (fun m => nz 0 m rfl)
  have sub := Nat.primeFactors_mono budget (by simpa using allpos)
  exact (Finset.card_le_card sub).trans (by simpa using support_bound _ factors)

theorem binary_vertex {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (paths : List (List ℕ)) (perm : (denominators n).Perm paths.flatten)
    (chains : ∀ xs∈paths, xs.IsChain Edge) :
    let a := n.factorization 2
    ∃ h, (h=1 ∨ h∈denominators n) ∧ h ∣ 2^a+1 ∧
      (2^a+1) ∣ h*(paths.map (terminal 1)).prod ∧
      (2^a+1).primeFactors.card ≤ paths.length+1 := by
  have mem : 2^n.factorization 2∈denominators n := by
    simp [denominators]
    exact ⟨2,⟨Nat.prime_two,two,hn.2.ne'⟩,rfl⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two
  exact odd_vertex hn paths perm chains mem (by
    rw [Nat.odd_iff]; simp [Nat.add_mod,Nat.pow_mod, pos.ne'])

theorem binary_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (u v w : List ℕ) (perm : (denominators n).Perm (u++v++w))
    (up : u.IsChain Edge) (vp : v.IsChain Edge) (wp : w.IsChain Edge) :
    let a := n.factorization 2
    ∃ h, (h=1 ∨ h∈denominators n) ∧ h ∣ 2^a+1 ∧
      (2^a+1) ∣ h*(terminal 1 u*(terminal 1 v*terminal 1 w)) ∧
      (2^a+1).primeFactors.card ≤ 4 := by
  have perms : (denominators n).Perm [u,v,w].flatten := by
    simpa [List.append_assoc] using perm
  have chains : ∀ xs∈[u,v,w], xs.IsChain Edge := by
    simpa using And.intro up (And.intro vp wp)
  simpa using binary_vertex hn two [u,v,w] perms chains

end PathQuotientBudget

/- An odd Euler denominator cannot supply two separate successor denominators. -/

namespace TwoPathPhysicalGraph
open UnorderedChain

theorem odd_unique {x y z : ℕ} {rs : List ℕ} (data : Data (x::y::z::rs))
    (odd : Odd x) (xy : x∣y+1) (xz : x∣z+1) : False := by
  obtain ⟨u,hu⟩ := xy
  obtain ⟨v,hv⟩ := xz
  have pos := data.large x (by simp)
  have cp : x.Coprime (2*(y::z::rs).prod) := odd.coprime_two_right.mul_right
    (Nat.coprime_list_prod_right_iff.mpr (List.pairwise_cons.mp data.cop).1)
  have eq := data.perfect
  simp only [List.map_cons,List.prod_cons] at eq
  rw [hu,hv] at eq
  have div : x∣2*(y::z::rs).prod := by
    refine ⟨(x+1)*u*v*(rs.map (·+1)).prod,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x)
    simp only [List.prod_cons]
    linear_combination -eq
  exact (Nat.not_coprime_of_dvd_of_dvd (by omega : 1<x) (dvd_refl x) div) cp

theorem odd_edge_increases {x y : ℕ} (large : 2≤y) (xo : Odd x) (yo : Odd y)
    (edge : x∣y+1) : x<y := by
  obtain ⟨k,hk⟩ := edge
  have xodd := Nat.odd_iff.mp xo
  have yodd := Nat.odd_iff.mp yo
  have kge : 2≤k := by
    by_contra! small
    interval_cases k
    · simp only [Nat.mul_zero] at hk
      omega
    · simp only [Nat.mul_one] at hk
      omega
  have bound := Nat.mul_le_mul_left x kge
  omega

end TwoPathPhysicalGraph

namespace PhysicalThreeSources
open UnorderedChain
private def Link (xs : List ℕ) (x y : ℕ) : Prop := x∈xs ∧ y∈xs ∧ x∣y+1

private theorem no_loop {xs : List ℕ} (d : Data xs) {x : ℕ} (m : x∈xs) : ¬x∣x+1 := by
  intro e
  have := Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_right (dvd_refl x)).mp e)
  have := d.large x m
  omega

private theorem even_dead {xs : List ℕ} (d : Data xs) (big : 3<xs.length)
    {x y : ℕ} (link : Link xs x y) (even : 2∣x) : False := by
  obtain ⟨xm,ym,e⟩ := link
  have ne : y≠x := fun h => no_loop d xm (h ▸ e)
  have ym' := (List.mem_erase_of_ne ne).mpr ym
  have perm := (List.perm_cons_erase xm).trans ((List.perm_cons_erase ym').cons x)
  have small := paid_even (d.perm perm) even e
  rw [←perm.length_eq] at small
  omega

end PhysicalThreeSources

namespace SourceFlowCount
open Finset
def outgoing (X : Finset ℕ) (x : ℕ) := (X.filter (fun y => x∣y+1)).card
theorem even_sink {xs : List ℕ} (d : UnorderedChain.Data xs) (big : 3<xs.length)
    {x : ℕ} (mem : x∈xs) (even : 2∣x) : outgoing xs.toFinset x=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y m
  have ym := Finset.mem_filter.mp m
  exact PhysicalThreeSources.even_dead d big ⟨mem,List.mem_toFinset.mp ym.1,ym.2⟩ even

end SourceFlowCount


namespace PhysicalSourceFlow
open PhysicalPrimePowerInventory
private theorem dyadic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (big : 3<(denominators n).length) :
    2∣n := by
  by_contra no
  obtain ⟨_,_,_,_,bal,prod⟩ := inventory hn
  have od (y : ℕ) (ym : y∈denominators n) : Odd y := Nat.odd_iff.mpr (by
    have yn : y∣n := prod ▸ List.dvd_prod ym
    have ev : ¬2∣y := fun h => no (h.trans yn)
    omega)
  cases e : denominators n with
  | nil => simp [e] at big
  | cons x xs =>
    cases xs with
    | nil => simp [e] at big
    | cons y ys =>
      obtain ⟨u,hu⟩ := od x (by simp [e])
      obtain ⟨v,hv⟩ := od y (by simp [e])
      rw [prod,e] at bal
      simp only [List.map_cons,List.prod_cons] at bal
      apply no
      refine ⟨(u+1)*(v+1)*(ys.map (·+1)).prod,?_⟩
      rw [hu,hv] at bal
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      linear_combination -bal

end PhysicalSourceFlow

/- The binary vertex must be a terminal when there are at least four prime powers. -/
namespace PathQuotientBudget
open ChainCover PhysicalPrimePowerInventory

private theorem sink_last (prev y : ℕ) (xs : List ℕ) (chain : xs.IsChain Edge)
    (mem : y∈xs) (sink : ∀ x∈xs, ¬Edge y x) : terminal prev xs=y := by
  induction xs generalizing prev with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|in_tail
    · cases xs with
      | nil => rfl
      | cons w ws =>
        exact False.elim (sink w (by simp) (List.isChain_cons_cons.mp chain).1)
    · exact ih x chain.tail in_tail (fun t m => sink t (by simp [m]))

/-- Remove the binary vertex from the possible endpoint factors in the
odd numerator 2^a+1, leaving one predecessor and at most k−1 endpoints. -/
theorem sharp_binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge) :
    let b := 2^n.factorization 2
    let ends := paths.map (terminal 1)
    b∈ends ∧ (∃ h, (h=1 ∨ h∈denominators n) ∧ h∣b+1 ∧ (b+1)∣h*(ends.erase b).prod) ∧
      (b+1).primeFactors.card ≤ paths.length := by
  let b := 2^n.factorization 2
  let ends := paths.map (terminal 1)
  change b∈ends ∧ (∃ h, _ ∧ h∣b+1 ∧ (b+1)∣h*(ends.erase b).prod) ∧
    (b+1).primeFactors.card ≤ paths.length
  have two := PhysicalSourceFlow.dyadic hn big
  have bm : b∈denominators n := by
    simp [b,denominators]
    exact ⟨2,⟨Nat.prime_two,two,hn.2.ne'⟩,rfl⟩
  have even : 2∣b := dvd_pow_self _ (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two).ne'
  obtain ⟨_,powers,large,cop,mass,_⟩ := inventory hn
  have dead := SourceFlowCount.even_sink ⟨powers,large,cop,mass⟩ big bm even
  have noedge (x : ℕ) (xm : x∈denominators n) : ¬Edge b x := by
    intro e
    exact Finset.notMem_empty _ ((Finset.card_eq_zero.mp dead) ▸
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr xm,e⟩))
  obtain ⟨onpath,onpaths,onvertex⟩ := List.mem_flatten.mp (perm.mem_iff.mp bm)
  have endmem : b∈ends := List.mem_map.mpr ⟨onpath,onpaths,
    sink_last 1 b onpath (chains _ onpaths) onvertex (fun x xm => noedge x
      (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨onpath,onpaths,xm⟩)))⟩
  obtain ⟨h,source,hdiv,hbudget,_⟩ := odd_vertex hn paths perm chains bm
    ((even_iff_two_dvd.mpr even).add_one)
  change b+1 ∣ h*ends.prod at hbudget
  have erase_prod := (List.perm_cons_erase endmem).prod_eq
  rw [List.prod_cons] at erase_prod
  have cp : (b+1).Coprime b := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left b)
  have refined := cp.dvd_of_dvd_mul_left (show b+1∣b*(h*(ends.erase b).prod) from
    hbudget.trans (dvd_of_eq (by rw [erase_prod]; ac_rfl)))
  refine ⟨endmem,⟨h,source,hdiv,refined⟩,?_⟩
  let budget := h::ends.erase b
  have spec (x : ℕ) (xm : x∈budget) : x=1 ∨ IsPrimePow x := by
    rcases List.mem_cons.mp xm with rfl|r
    · exact source.imp_right (powers _)
    · obtain ⟨xs,member,rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase r : x∈ends)
      exact (PathQuotientBudget.terminal_mem 1 xs).imp_right (fun m =>
        powers _ (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,member,m⟩)))
  have nonzero : budget.prod≠0 := by
    apply List.prod_ne_zero
    intro zero
    rcases spec 0 zero with eq|pr
    · omega
    · exact pr.ne_zero rfl
  have cap := Finset.card_le_card (Nat.primeFactors_mono (show b+1∣budget.prod from refined) nonzero)
  have len := (List.perm_cons_erase endmem).length_eq
  have length_eq : paths.length = (ends.erase b).length+1 := by
    simpa [ends] using len
  exact (cap.trans (PathQuotientBudget.support_bound budget spec)).trans_eq length_eq.symm

theorem sharp_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (u v w : List ℕ)
    (perm : (denominators n).Perm (u++v++w))
    (up : u.IsChain Edge) (vp : v.IsChain Edge) (wp : w.IsChain Edge) :
    (2^n.factorization 2+1).primeFactors.card ≤ 3 := by
  have perms : (denominators n).Perm [u,v,w].flatten := by
    simpa [List.append_assoc] using perm
  have chains : ∀ xs∈[u,v,w], xs.IsChain Edge := by
    simpa using And.intro up (And.intro vp wp)
  exact (sharp_binary hn big [u,v,w] perms chains).2.2

end PathQuotientBudget

/- Reconstruct the original unitary-perfect integer from its path terminals. -/
namespace PathReconstruction
open ChainCover PathQuotientBudget PhysicalPrimePowerInventory

def links (prev : ℕ) : List ℕ → List (ℕ×ℕ)
  | [] => []
  | y::ys => (prev,y)::links y ys

private def inputs (prev : ℕ) (xs : List ℕ) := ((links prev xs).map Prod.fst).prod

private theorem input_mass (prev : ℕ) (xs : List ℕ) :
    inputs prev xs * terminal prev xs=prev*xs.prod := by
  induction xs generalizing prev with
  | nil => simp [inputs,links,terminal]
  | cons y ys ih =>
    change (prev * inputs y ys) * terminal y ys = prev*(y*ys.prod)
    rw [mul_assoc,ih]

private theorem cover_input_mass (paths : List (List ℕ)) :
    (paths.map (inputs 1)).prod*(paths.map (terminal 1)).prod=paths.flatten.prod := by
  induction paths with
  | nil => simp
  | cons xs rest ih =>
    simp only [List.map_cons,List.prod_cons,List.flatten_cons,List.prod_append]
    calc
      _ = (inputs 1 xs*terminal 1 xs) * ((rest.map (inputs 1)).prod*(rest.map (terminal 1)).prod) := by ac_rfl
      _ = _ := by rw [input_mass,ih,one_mul]

private theorem link_data (prev : ℕ) (xs : List ℕ) (chain : (prev::xs).IsChain Edge)
    {h y : ℕ} (link : (h,y)∈links prev xs) :
    (h=prev ∨ h∈xs) ∧ h∣y+1 ∧ (y+1)/h∈quotients prev xs := by
  induction xs generalizing prev with
  | nil => simp [links] at link
  | cons x xs ih =>
    rcases List.mem_cons.mp link with eq|m
    · cases eq
      exact ⟨Or.inl rfl,(List.isChain_cons_cons.mp chain).1,by simp [quotients]⟩
    · obtain ⟨src,dv,qm⟩ := ih x (List.isChain_cons_cons.mp chain).2 m
      exact ⟨Or.inr (List.mem_cons.mpr src),dv,by simp [quotients,qm]⟩

/-- E denotes the product of all terminal values, with empty paths contributing one. -/
def previous (E y : ℕ) := (y+1)/((y+1).gcd (2*E))

/-- On every occurrence, the predecessor is 1 or the actual previous vertex.
The gcd also recovers the exact quotient, with its full multiplicity. -/
theorem inverse_edge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge)
    {xs : List ℕ} (path : xs∈paths) {h y : ℕ} (edge : (h,y)∈links 1 xs) :
    let E := (paths.map (terminal 1)).prod
    h.Coprime (2*E) ∧ (y+1).gcd (2*E)=(y+1)/h ∧ previous E y=h := by
  let E := (paths.map (terminal 1)).prod
  let d := denominators n
  change h.Coprime (2*E) ∧ (y+1).gcd (2*E)=(y+1)/h ∧ previous E y=h
  obtain ⟨src,hdiv,qm⟩ := link_data 1 xs (PathQuotientBudget.start (chains _ path)) edge
  have origin : h=1 ∨ h∈d := src.imp_right (fun m =>
    perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,path,m⟩))
  have quota : (y+1)/h ∣ 2*E := by
    rw [show 2*E=(paths.map (fun p => (quotients 1 p).prod)).prod from
      (physical_budget hn paths perm chains).symm]
    exact (List.dvd_prod qm).trans (List.dvd_prod (List.mem_map.mpr ⟨xs,path,rfl⟩))
  have inpath : h∣inputs 1 xs :=
    List.dvd_prod (List.mem_map.mpr ⟨(h,y),edge,rfl⟩)
  have gross := Nat.mul_dvd_mul (inpath.trans
    (List.dvd_prod (List.mem_map.mpr ⟨xs,path,rfl⟩) : inputs 1 xs ∣ (paths.map (inputs 1)).prod)) (dvd_refl E)
  change h*E∣(paths.map (inputs 1)).prod*(paths.map (terminal 1)).prod at gross
  rw [cover_input_mass,←perm.prod_eq] at gross
  obtain ⟨_,_,large,cop,_,_⟩ := inventory hn
  have cp : h.Coprime E := by
    rcases origin with rfl|hmem
    · exact Nat.coprime_one_left _
    have hperm := List.perm_cons_erase hmem
    have disjoint := (List.pairwise_cons.mp ((hperm.pairwise_iff (fun hh => Nat.Coprime.symm hh)).mp cop)).1
    have coprest := Nat.coprime_list_prod_right_iff.mpr disjoint
    rw [hperm.prod_eq,List.prod_cons] at gross
    exact coprest.coprime_dvd_right (Nat.dvd_of_mul_dvd_mul_left (by have := large h hmem; omega) gross)
  have b_end := (sharp_binary hn big paths perm chains).1
  have two := PhysicalSourceFlow.dyadic hn big
  have twoE : 2∣E := (dvd_pow_self 2 (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two).ne').trans
    (List.dvd_prod b_end)
  have cp' := (cp.coprime_dvd_right twoE).mul_right cp
  have mprod := Nat.mul_div_cancel' hdiv
  have gcd := Nat.gcd_mul_of_coprime_of_dvd cp' quota
  rw [mprod] at gcd
  have mpos : 0<(y+1)/h := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at mprod; omega)
  refine ⟨cp',gcd,?_⟩
  rw [previous,gcd]
  exact Nat.div_eq_of_eq_mul_left mpos mprod.symm

private theorem terminal_append (prev : ℕ) (xs : List ℕ) (x : ℕ) :
    terminal prev (xs++[x]) = x := by
  induction xs generalizing prev with
  | nil => rfl
  | cons y ys ih => exact ih y

private theorem links_append (prev : ℕ) (xs : List ℕ) (x : ℕ) :
    links prev (xs++[x])=links prev xs++[(terminal prev xs,x)] := by
  induction xs generalizing prev with
  | nil => rfl
  | cons y ys ih => simpa [links,terminal] using congrArg ((prev,y)::·) (ih y)

def Follows (f : ℕ → ℕ) (xs : List ℕ) : Prop :=
  ∀ h y, (h,y)∈links 1 xs → f y=h

private theorem follows_append (f : ℕ → ℕ) (xs : List ℕ) (x : ℕ) :
    Follows f (xs++[x]) ↔ Follows f xs ∧ f x=terminal 1 xs := by
  simp only [Follows,links_append,List.mem_append,List.mem_singleton]
  constructor
  · intro all
    exact ⟨fun h y m => all _ _ (Or.inl m),all _ _ (Or.inr rfl)⟩
  · rintro ⟨before,last⟩ h y (m|eq)
    · exact before _ _ m
    · cases eq; exact last

/-- An endpoint determines a path of unrestricted length, since the initial
sentinel 1 never occurs as a vertex. -/
theorem path_unique {f : ℕ → ℕ} (xs ys : List ℕ) (sx : Follows f xs) (sy : Follows f ys)
    (nx : 1∉xs) (ny : 1∉ys) (same : terminal 1 xs=terminal 1 ys) : xs=ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys using List.reverseRecOn with
    | nil => rfl
    | append_singleton ys y =>
      rw [terminal_append] at same
      change 1=y at same
      simp [←same] at ny
  | append_singleton xs x ih =>
    rw [terminal_append] at same
    obtain ⟨px,lastx⟩ := (follows_append f xs x).mp sx
    cases ys using List.reverseRecOn with
    | nil =>
      change x=1 at same
      simp [same] at nx
    | append_singleton ys y =>
      rw [terminal_append] at same
      subst y
      obtain ⟨py,lasty⟩ := (follows_append f ys x).mp sy
      have eq := ih ys px py (fun h => nx (by simp [h])) (fun h => ny (by simp [h]))
        (lastx.symm.trans lasty)
      rw [eq]

theorem physical_follows {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (paths : List (List ℕ))
    (perm : (denominators n).Perm paths.flatten) (chains : ∀ xs∈paths, xs.IsChain Edge)
    {xs : List ℕ} (mem : xs∈paths) :
    Follows (previous (paths.map (terminal 1)).prod) xs ∧ 1∉xs := by
  refine ⟨fun h y link => (inverse_edge hn big paths perm chains mem link).2.2,?_⟩
  intro one
  have good := (inventory hn).2.2.1 1
    (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨xs,mem,one⟩))
  omega

end PathReconstruction



/- Move one exception into sorted order, or contract a falling edge. -/

namespace UnorderedChain
open ChainCover

theorem sorted_path (out xs : List ℕ) (small : out.length≤1)
    (d : Data (out++xs)) (asc : xs.Pairwise (·<·)) (path : xs.IsChain Edge) :
    Known (out++xs).prod := by
  cases out with
  | nil =>
    simp only [List.nil_append] at d ⊢
    exact ordinary_one_outside xs asc d.power d.large d.cop d.perfect ⟨xs,Or.inl rfl,path⟩
  | cons z zs =>
    have eq : zs=[] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at small; omega
    subst zs
    simp only [List.singleton_append] at d ⊢
    let ys := sorting (z::xs)
    have perm : ys.Perm (z::xs) := sorted_perm _
    have inc : ys.Pairwise (·<·) := sorted_inc d
    have sorted := d.perm perm.symm
    have m : z∈ys := perm.mem_iff.mpr (by simp)
    have p : (ys.erase z).Perm xs := by simpa using perm.erase z
    have erase : ys.erase z=xs := p.eq_of_pairwise (fun _ _ _ _ u v => by omega)
      (inc.sublist List.erase_sublist) asc
    exact perm.prod_eq ▸ ordinary_one_outside ys inc sorted.power sorted.large sorted.cop
      sorted.perfect ⟨xs,Or.inr ⟨z,m,erase.symm⟩,path⟩

theorem pair_perm (p t : List ℕ) (a b : ℕ) :
    (p++a::b::t).Perm (a::b::(p++t)) :=
  List.perm_middle.trans (List.perm_middle.cons a)

theorem folded_path (p t : List ℕ) (h : ℕ) (od : ∀ v∈p, Odd v)
    (path : (p++(2*h+1)::(2*h)::t).IsChain Edge) : (p++h::t).IsChain Edge := by
  obtain ⟨left,_,right⟩ := List.isChain_append_cons_cons.mp path
  apply List.isChain_split.mpr
  constructor
  · induction p using List.reverseRecOn with
    | nil => simp
    | append_singleton p r _ =>
      rw [List.append_assoc] at left ⊢
      obtain ⟨before,edge,_⟩ := List.isChain_append_cons_cons.mp left
      apply List.isChain_append_cons_cons.mpr
      refine ⟨before,?_,List.IsChain.singleton _⟩
      have cp := (od r (by simp)).coprime_two_right
      exact cp.dvd_of_dvd_mul_left (by
        rw [show 2*(h+1)=2*h+1+1 by omega]
        exact edge)
  · cases t with
    | nil => simp
    | cons x xs =>
      obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp right
      exact List.isChain_cons_cons.mpr ⟨(dvd_mul_left h 2).trans edge,tail⟩

end UnorderedChain

/- Contract a falling edge in one path with any number of other Euler denominators. -/

namespace TwoPathUnordered
open UnorderedChain ChainCover

abbrev Four (n : ℕ) := Known n ∨ n=87360

private theorem impossible_lift {h r : ℕ} (pp : IsPrimePow h) (even : 2∣h)
    (odd : Odd r) (cop : (2*h+1).Coprime r) : h*r≠87360 := by
  intro eq
  obtain ⟨p,k,pr,_,rfl⟩ := (isPrimePow_nat_iff _).mp pp
  have peq : p=2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp
    (Nat.prime_two.dvd_of_dvd_pow even)).symm
  subst p
  have upper : k<7 := by
    by_contra! high
    have dv : 2^7 ∣ 2^k*r := (pow_dvd_pow 2 high).trans (dvd_mul_right _ _)
    rw [eq] at dv
    exact (by decide : ¬(2^7:ℕ)∣87360) dv
  have rvalue : 87360/2^k=r := by rw [←eq,Nat.mul_div_cancel_left _ (by positivity)]
  rw [←rvalue] at odd cop
  have cert : ∀ j : Fin 7, Odd (87360/2^j.val) → ¬(2*2^j.val+1).Coprime (87360/2^j.val) := by
    decide +kernel
  exact cert ⟨k,upper⟩ odd cop

private theorem lift_four {h : ℕ} {rs : List ℕ} (d : Data ((2*h+1)::(2*h)::rs))
    (large : 2≤h) (pp : IsPrimePow h) (even : 2∣h) (known : Four (h*rs.prod)) :
    Four (((2*h+1)::(2*h)::rs).prod) := by
  rcases known with three|fourth
  · exact Or.inl (lift_known d large pp even three)
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp d.cop
  have second := (List.pairwise_cons.mp rest).1
  have od := UnorderedChain.mul_odd rs (fun x hx => Nat.coprime_two_left.mp
    (Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 h) (second x hx)))
  have cp : (2*h+1).Coprime rs.prod := Nat.coprime_list_prod_right_iff.mpr
    (fun x hx => first x (by simp [hx]))
  exact False.elim (impossible_lift pp even od cp fourth)

theorem step (out xs : List ℕ) (d : Data (out++xs)) (path : xs.IsChain Edge)
    (nonasc : ¬xs.Pairwise (·<·)) :
    Four (out++xs).prod ∨ ∃ ys : List ℕ, ys.length<xs.length ∧ Data (out++ys) ∧
      ys.IsChain Edge ∧ (Four (out++ys).prod → Four (out++xs).prod) := by
  have fail : ¬xs.IsChain (·<·) := fun u => nonasc (List.isChain_iff_pairwise.mp u)
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at fail
  push Not at fail
  obtain ⟨x,y,p,t,shape,bad⟩ := fail
  subst xs
  let rs := (out++p)++t
  have perm : (out++(p++x::y::t)).Perm (x::y::rs) := by
    simpa [rs,List.append_assoc] using pair_perm (out++p) t x y
  have fd := d.perm perm
  have xy : Edge x y := (List.isChain_append_cons_cons.mp path).2.1
  by_cases even : 2∣x
  · left; rw [perm.prod_eq]; exact Or.inl (tiny fd (paid_even fd even xy))
  have odd : Odd x := Nat.odd_iff.mpr (by omega)
  have xbig := fd.large x (by simp)
  have ybig := fd.large y (by simp)
  have cxy := (List.pairwise_cons.mp fd.cop).1 y (by simp)
  have ne : x≠y := by
    rintro rfl
    rw [Nat.coprime_self] at cxy
    omega
  have eqxy : x=y+1 := by
    have le := Nat.le_of_dvd (by omega : 0<y+1) xy
    omega
  subst x
  have yeven : 2∣y := by have := Nat.odd_iff.mp odd; omega
  by_cases small : y=2
  · subst y; left; rw [perm.prod_eq]; exact Or.inl (terminal_two fd)
  obtain ⟨b,bl,bp,be,equal⟩ := fold_power (fd.power y (by simp)) yeven (by omega)
  subst y
  have reduced := fold_data fd bl bp
  have redo : (out++(p++b::t)).Perm (b::rs) := by
    simpa [rs,List.append_assoc] using (List.perm_middle :
      ((out++p)++b::t).Perm (b::((out++p)++t)))
  have rd := reduced.perm redo.symm
  have allOdd (r : ℕ) (rm : r∈p) : Odd r := by
    have mem : r∈rs := by simp [rs,rm]
    have cr := (List.pairwise_cons.mp (List.pairwise_cons.mp fd.cop).2).1 r mem
    exact Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 b) cr)
  refine Or.inr ⟨p++b::t,by simp,rd,folded_path p t b allOdd path,?_⟩
  intro found
  rw [redo.prod_eq] at found
  rw [perm.prod_eq]
  exact lift_four fd bl bp be found

end TwoPathUnordered

/- A uniform strict Euler gap for three paths avoiding 2, 3 and 4 as starts.
Each path is charged a small divisor of its own product. A simultaneous
bound uses coprimality of these divisors across the three paths. -/
namespace ThreeTerminal
open ChainCover

abbrev Safe (xs : List ℕ) := xs.IsChain (fun x _ => ¬2∣x ∧ x≠3 ∧ x≠9)

def marker (i : Fin 6) : ℕ := ![1,5,7,91,455,13] i
def cap (i : Fin 6) : ℚ := if i.val=0 then 8/7 else if i.val=1 then 4/3 else
  if i.val=2 then 24/19 else if i.val=3 then 48/37 else if i.val=4 then 4/3 else 7/6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem triple : ∀ i j k : Fin 6, (marker i).Coprime (marker j) →
    (marker i).Coprime (marker k) → (marker j).Coprime (marker k) →
    cap i * (cap j * cap k) < 2 := by decide +kernel

private theorem top {y m : ℕ} {ys : List ℕ} (low : 2 ≤ m) (ge : m ≤ y)
    (ord : (y::ys).Pairwise (·<·)) (chain : (y::ys).IsChain Edge) :
    mass (y::ys) ≤ ((m:ℚ)+1)/(m-1) := by
  have c := ChainCover.chain_bound ys (low.trans ge) ord (chain.imp (fun _ _ h=>Or.inr h))
  have l : (2:ℚ) ≤ m := by exact_mod_cast low
  have g : (m:ℚ)≤y := by exact_mod_cast ge
  exact c.trans ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith))

private theorem stop {x : ℕ} {l : List ℕ} (s : Safe (x::l)) (bad : 2∣x ∨ x=3 ∨ x=9) : l=[] := by
  cases l with
  | nil => rfl
  | cons y ys =>
    obtain ⟨⟨a,b,c⟩,_⟩ := List.isChain_cons_cons.mp s
    exact (bad.elim a (fun t => t.elim b c)).elim

private theorem small_prime_power {x : ℕ} (pp : IsPrimePow x) :
    x≠6 ∧ x≠10 ∧ x≠12 ∧ x≠14 ∧ x≠15 ∧ x≠21 := by
  have chk : x.minFac ^ (Nat.log x.minFac x) = x := by
    obtain ⟨p,e,hp,ep,rfl⟩ := pp
    have pr := Nat.prime_iff.mpr hp
    simp [pr.pow_minFac ep.ne',Nat.log_pow pr.one_lt]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rintro rfl <;> norm_num at chk

private theorem charge (xs : List ℕ) (ord : xs.Pairwise (·<·)) (path : xs.IsChain Edge)
    (s : Safe xs) (pp : ∀ y∈xs,IsPrimePow y) (large : ∀ y∈xs,5≤y) :
    ∃ i, marker i∣xs.prod ∧ mass xs≤cap i := by
  cases xs with
  | nil => exact ⟨0,one_dvd _,by norm_num [mass,cap]⟩
  | cons x xs =>
    have lo := large x (by simp)
    obtain ⟨n6,n10,n12,n14,n15,_⟩ := small_prime_power (pp x (by simp))
    by_cases h5 : x=5
    · subst x
      refine ⟨1,dvd_mul_right _ _,?_⟩
      cases xs with
      | nil => norm_num [mass,factor,cap]
      | cons y ys =>
        have yy := (List.pairwise_cons.mp ord).1 y (by simp)
        have ed : 5∣y+1 := (List.isChain_cons_cons.mp path).1
        have bad := (small_prime_power (pp y (by simp))).2.2.2.1
        by_cases eq : y=9
        · subst y
          rw [stop s.tail (by decide)]
          norm_num [mass,factor,cap]
        have bound := top (m:=19) (by decide) (by omega : 19≤y) (List.pairwise_cons.mp ord).2 path.tail
        change factor 5 * mass (y::ys) ≤ cap 1
        norm_num [factor,cap] at bound ⊢
        linarith
    by_cases h7 : x=7
    · subst x
      cases xs with
      | nil => exact ⟨2,by decide,by norm_num [mass,factor,cap]⟩
      | cons y ys =>
        have yy := (List.pairwise_cons.mp ord).1 y (by simp)
        have ed : 7∣y+1 := (List.isChain_cons_cons.mp path).1
        by_cases eq : y=13
        · subst y
          cases ys with
          | nil => exact ⟨3,by decide,by norm_num [mass,factor,cap]⟩
          | cons z zs =>
            have zz := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 z (by simp)
            have ez : 13∣z+1 := (List.isChain_cons_cons.mp path.tail).1
            by_cases z25 : z=25
            · subst z
              have bound := top (m:=7) (by decide) (by decide : 7≤7) ord path
              refine ⟨4,?_,?_⟩
              · change 455 ∣ 7*(13*(25*zs.prod))
                exact ⟨5*zs.prod,by ring⟩
              · norm_num [cap] at bound ⊢
                linarith
            have bound := top (m:=38) (by decide) (by omega : 38≤z)
              (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).2 path.tail.tail
            refine ⟨3,?_,?_⟩
            · change 91 ∣ 7*(13*(z::zs).prod)
              exact ⟨(z::zs).prod,by ring⟩
            · change factor 7*(factor 13*mass (z::zs)) ≤ cap 3
              norm_num [factor,cap] at bound ⊢
              linarith
        have bound := top (m:=20) (by decide) (by omega : 20≤y) (List.pairwise_cons.mp ord).2 path.tail
        refine ⟨2,dvd_mul_right _ _,?_⟩
        change factor 7 * mass (y::ys) ≤ cap 2
        norm_num [factor,cap] at bound ⊢
        linarith
    by_cases h13 : x=13
    · subst x
      have b := top (m:=13) (by decide) (by decide : 13≤13) ord path
      refine ⟨5,dvd_mul_right _ _,?_⟩
      norm_num [cap] at b ⊢
      linarith
    refine ⟨0,one_dvd _,?_⟩
    by_cases h8 : x=8
    · subst x; rw [stop s (by decide)]; norm_num [mass,factor,cap]
    by_cases h9 : x=9
    · subst x; rw [stop s (by decide)]; norm_num [mass,factor,cap]
    by_cases h11 : x=11
    · subst x
      cases xs with
      | nil => norm_num [mass,factor,cap]
      | cons y ys =>
        have yy := (List.pairwise_cons.mp ord).1 y (by simp)
        have ed : 11∣y+1 := (List.isChain_cons_cons.mp path).1
        have bad := (small_prime_power (pp y (by simp))).2.2.2.2.2
        by_cases eq : y=32
        · subst y
          rw [stop s.tail (by decide)]
          norm_num [mass,factor,cap]
        have bound := top (m:=43) (by decide) (by omega : 43≤y) (List.pairwise_cons.mp ord).2 path.tail
        change factor 11 * mass (y::ys) ≤ cap 0
        norm_num [factor,cap] at bound ⊢
        linarith
    have bound := top (m:=16) (by decide) (by omega : 16≤x) ord path
    norm_num [cap] at bound ⊢
    linarith

structure Good (xs : List ℕ) : Prop where
  asc : xs.Pairwise (·<·)
  path : xs.IsChain Edge
  safe : Safe xs
  power : ∀ y∈xs, IsPrimePow y
  large : ∀ y∈xs, 5≤y

theorem strict {u v w : List ℕ} (hu : Good u) (hv : Good v) (hw : Good w)
    (uv : u.prod.Coprime v.prod) (uw : u.prod.Coprime w.prod) (vw : v.prod.Coprime w.prod) :
    mass (u++v++w)<2 := by
  obtain ⟨i,idv,im⟩ := charge u hu.asc hu.path hu.safe hu.power hu.large
  obtain ⟨j,jdv,jm⟩ := charge v hv.asc hv.path hv.safe hv.power hv.large
  obtain ⟨k,kdv,km⟩ := charge w hw.asc hw.path hw.safe hw.power hw.large
  have nneg (xs : List ℕ) : 0 ≤ mass xs := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    unfold factor
    positivity
  have bound := triple i j k ((uv.coprime_dvd_left idv).coprime_dvd_right jdv)
    ((uw.coprime_dvd_left idv).coprime_dvd_right kdv)
    ((vw.coprime_dvd_left jdv).coprime_dvd_right kdv)
  have eq : mass (u++v++w) = mass u*(mass v*mass w) := by
    simp only [mass,List.map_append,List.prod_append,mul_assoc]
  rw [eq]
  exact lt_of_le_of_lt (mul_le_mul im (mul_le_mul jm km (nneg _) ((nneg _).trans jm))
    (mul_nonneg (nneg _) (nneg _)) ((nneg _).trans im)) bound

end ThreeTerminal

/- Check a singleton of size 2, 3 or 4 beside two arbitrary increasing paths. -/
namespace ThreeTerminal
open ChainCover UnorderedChain TwoPathUnordered

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checked_three : TwoPathClassification.check 12 0 0 1 4 3=true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checked_four : TwoPathClassification.check 12 0 0 1 5 4=true := by
  decide +kernel

theorem singleton (x : ℕ) (u v : List ℕ)
    (d : Data (x::(u++v))) (small : x≤4)
    (up : u.IsChain Edge) (vp : v.IsChain Edge)
    (uo : u.Pairwise (·<·)) (vo : v.Pairwise (·<·)) : Four (x::(u++v)).prod := by
  have low := d.large x (by simp)
  have table : TwoPathClassification.check 12 0 0 1 (x+1) x=true := by
    interval_cases x
    · decide +kernel
    · exact checked_three
    · exact checked_four
  let ys := sorting (u++v)
  have sortp : ys.Perm (u++v) := sorted_perm _
  have db := d.perm (sortp.symm.cons x)
  have ord : ys.Pairwise (·<·) := by
    have le : ys.Pairwise (·≤·) := List.pairwise_mergeSort' _ _
    exact (le.and (List.nodup_cons.mp db.nodup).2).imp (fun ⟨l,c⟩ => lt_of_le_of_ne l c)
  have fit := TwoPathPhysical.of_paths ys u v sortp ord uo vo up vp
  have ly (y : ℕ) (m : y∈ys) := db.large y (List.mem_cons_of_mem x m)
  have nz : ys.prod≠0 := List.prod_ne_zero (by intro z; have := ly 0 z; omega)
  have bal : (((x+1):ℕ):ℚ)*mass ys=2*(x:ℚ) := by
    apply mul_right_cancel₀ (show (ys.prod:ℚ)≠0 by exact_mod_cast nz)
    rw [mul_assoc,ChainCover.mass_scaled ys ly]
    have e := db.perfect
    simp only [List.map_cons,List.prod_cons] at e
    exact_mod_cast (e.trans (Nat.mul_assoc 2 _ _).symm)
  have pr := List.pairwise_cons.mp db.cop
  have ch := TwoPathClassification.sound 12 0 0 1 _ _ ys table (by omega) bal fit ord ly
    (fun y m => by have := ly y m; omega) (fun y m=>db.power y (List.mem_cons_of_mem x m))
    pr.2 pr.1
  rw [List.prod_cons,←sortp.prod_eq]
  simpa only [TwoPathClassification.answers,Four,Known,Bool.or_eq_true,decide_eq_true_eq,
    or_assoc] using ch

end ThreeTerminal

/- Contract descending edges while retaining the nonterminal exclusions. -/

namespace ThreeTerminal
open ChainCover UnorderedChain TwoPathUnordered

private theorem changeEnd (p : List ℕ) (x y : ℕ) (s : Safe (p++[x])) :
    Safe (p++[y]) := by
  induction p with
  | nil => exact List.IsChain.singleton _
  | cons a l ih =>
    cases l with
    | nil => exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp s).1,List.IsChain.singleton _⟩
    | cons b bs =>
      exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp s).1,ih s.tail⟩

private theorem ascend (out xs : List ℕ) (d : Data (out++xs)) (path : xs.IsChain Edge)
    (safe : Safe xs) :
    Four (out++xs).prod ∨ ∃ ys : List ℕ, Data (out++ys) ∧ ys.IsChain Edge ∧ Safe ys ∧
      ys.Pairwise (·<·) ∧ (Four (out++ys).prod → Four (out++xs).prod) := by
  generalize eq : xs.length=k
  induction k using Nat.strong_induction_on generalizing xs with
  | h k ih =>
    by_cases asc : xs.Pairwise (·<·)
    · exact Or.inr ⟨xs,d,path,safe,asc,id⟩
    have fail : ¬xs.IsChain (·<·) := fun u => asc (List.isChain_iff_pairwise.mp u)
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at fail
    push Not at fail
    obtain ⟨x,y,p,t,shape,bad⟩ := fail
    subst xs
    obtain ⟨front,⟨xe,_⟩,tail⟩ := List.isChain_append_cons_cons.mp safe
    have xy : Edge x y := (List.isChain_append_cons_cons.mp path).2.1
    have le := Nat.le_of_dvd (by omega : 0<y+1) xy
    have even : 2∣y := by
      have perm := pair_perm (out++p) t x y
      rw [List.append_assoc] at perm
      have fd := d.perm perm
      have ne : x≠y := by
        rintro rfl
        have cp := (List.pairwise_cons.mp fd.cop).1 x (by simp)
        rw [Nat.coprime_self] at cp
        have := fd.large x (by simp)
        omega
      omega
    have nil : t=[] := by
      cases t with
      | nil => rfl
      | cons z zs => exact ((List.isChain_cons_cons.mp tail).1.1 even).elim
    subst t
    have eqxy : x=y+1 := by omega
    subst x
    let rs := out++p
    have perm : (out++(p++[y+1,y])).Perm ((y+1)::y::rs) := by
      simpa [rs,List.append_assoc] using pair_perm (out++p) [] (y+1) y
    have fd := d.perm perm
    have ybig := fd.large y (by simp)
    by_cases small : y=2
    · subst y; left; rw [perm.prod_eq]; exact Or.inl (terminal_two fd)
    obtain ⟨b,bl,bp,be,equal⟩ := fold_power (fd.power y (by simp)) even (by omega)
    subst y
    have reduced := fold_data fd bl bp
    have redo : (out++(p++[b])).Perm (b::rs) := by
      simpa [rs,List.append_assoc] using (List.perm_middle :
        ((out++p)++[b]).Perm (b::((out++p)++[])))
    have rd := reduced.perm redo.symm
    have allOdd (r : ℕ) (rm : r∈p) : Odd r := by
      have mem : r∈rs := by simp [rs,rm]
      have cr := (List.pairwise_cons.mp (List.pairwise_cons.mp fd.cop).2).1 r mem
      exact Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 b) cr)
    have lift (found : Four (out++(p++[b])).prod) : Four (out++(p++[2*b+1,2*b])).prod := by
      rw [redo.prod_eq] at found
      rw [perm.prod_eq]
      exact TwoPathUnordered.lift_four fd bl bp be found
    have lt : (p++[b]).length < k := by simp at eq ⊢; omega
    rcases ih _ lt _ rd (folded_path p [] b allOdd path) (changeEnd p _ b front) rfl with
      known|⟨ys,dy,yp,ysafe,yo,back⟩
    · exact Or.inl (lift known)
    · exact Or.inr ⟨ys,dy,yp,ysafe,yo,lift ∘ back⟩

private theorem rotate (u v w : List ℕ) : (u++v++w).Perm (v++w++u) := by
  rw [List.append_assoc u v w]
  exact List.perm_append_comm

private theorem large_or_done (u v w : List ℕ) (d : Data (u++v++w))
    (up : u.IsChain Edge) (vp : v.IsChain Edge) (wp : w.IsChain Edge)
    (us : Safe u) (uo : u.Pairwise (·<·)) (vo : v.Pairwise (·<·)) (wo : w.Pairwise (·<·)) :
    Four (u++v++w).prod ∨ Good u := by
  by_cases big : ∀ y∈u,5≤y
  · exact Or.inr ⟨uo,up,us,fun y m=>d.power y (by simp [m]),big⟩
  left
  push Not at big
  obtain ⟨y,ym,ys⟩ := big
  cases u with
  | nil => simp at ym
  | cons x xs =>
    have small : x≤4 := by
      rcases List.mem_cons.mp ym with rfl|mem
      · omega
      · have := (List.pairwise_cons.mp uo).1 y mem; omega
    have xl := d.large x (by simp)
    have nil : xs=[] := by
      cases xs with
      | nil => rfl
      | cons z zs =>
        obtain ⟨e,f,_⟩ := (List.isChain_cons_cons.mp us).1
        omega
    subst xs
    rw [List.append_assoc] at d ⊢
    exact singleton x v w d small vp wp vo wo

private theorem across {u v w : List ℕ} (d : Data (u++v++w)) :
    u.prod.Coprime v.prod := by
  have cp := (List.pairwise_append.mp (List.pairwise_append.mp d.cop).1).2.2
  exact Nat.coprime_list_prod_left_iff.mpr
    (fun x m => Nat.coprime_list_prod_right_iff.mpr (cp x m))

theorem ascending (u v w : List ℕ) (d : Data (u++v++w))
    (up : u.IsChain Edge) (vp : v.IsChain Edge) (wp : w.IsChain Edge)
    (us : Safe u) (vs : Safe v) (ws : Safe w)
    (uo : u.Pairwise (·<·)) (vo : v.Pairwise (·<·)) (wo : w.Pairwise (·<·)) :
    Four (u++v++w).prod := by
  have dv := d.perm (rotate u v w)
  have dw := dv.perm (rotate v w u)
  rcases large_or_done u v w d up vp wp us uo vo wo with result|gu
  · exact result
  rcases large_or_done v w u dv vp wp up vs vo wo uo with result|gv
  · rwa [(rotate u v w).prod_eq]
  rcases large_or_done w u v dw wp up vp ws wo uo vo with result|gw
  · rwa [(rotate u v w).prod_eq,(rotate v w u).prod_eq]
  have small := strict gu gv gw (across d) (across dw).symm (across dv)
  have pos : 0 < ((u++v++w).prod:ℚ) := by
    have posNat : 0 < (u++v++w).prod := List.prod_pos fun y m => lt_of_lt_of_le (by decide : 0<2) (d.large y m)
    exact_mod_cast posNat
  have eq := ChainCover.mass_scaled _ d.large
  rw [d.perfect,Nat.cast_mul,Nat.cast_ofNat] at eq
  exact ((mul_lt_mul_of_pos_right small pos).ne eq).elim

theorem paths (u v w : List ℕ) (d : Data (u++v++w))
    (up : u.IsChain Edge) (vp : v.IsChain Edge) (wp : w.IsChain Edge)
    (us : Safe u) (vs : Safe v) (ws : Safe w) : Four (u++v++w).prod := by
  rcases ascend (u++v) w d wp ws with done|⟨w',dw,wp',ws',wo,bw⟩
  · exact done
  apply bw
  rw [(rotate u v w').prod_eq]
  rcases ascend (v++w') u (dw.perm (rotate u v w')) up us with done|⟨u',du,up',us',uo,bu⟩
  · exact done
  apply bu
  rw [(rotate v w' u').prod_eq]
  rcases ascend (w'++u') v (du.perm (rotate v w' u')) vp vs with done|⟨v',dv,vp',vs',vo,bv⟩
  · exact done
  exact bv (ascending w' u' v' dv wp' up' vp' ws' us' vs' wo uo vo)

end ThreeTerminal

/- A three-path cover outside the four small examples must use 3 or 9 as a
nonterminal vertex, with its full exact power dividing a successor plus one. -/
namespace ThreeTerminal
open ChainCover UnorderedChain TwoPathUnordered PathReconstruction PathQuotientBudget
open PhysicalPrimePowerInventory

private theorem safe_links (xs : List ℕ) (a : ℕ)
    (test : ∀ x y, (x,y)∈links a xs → ¬2∣x ∧ x≠3 ∧ x≠9) : Safe xs := by
  induction xs generalizing a with
  | nil => exact List.IsChain.nil
  | cons x xs ih =>
    have tail := ih x (fun u v m => test u v (List.mem_cons_of_mem _ m))
    cases xs with
    | nil => exact List.IsChain.singleton _
    | cons y ys =>
      exact List.isChain_cons_cons.mpr ⟨test x y (by simp [links]),tail⟩

private theorem ends {a x y : ℕ} {xs : List ℕ} (link : (x,y)∈links a xs) :
    (x=a ∨ x∈xs) ∧ y∈xs := by
  induction xs generalizing a with
  | nil => simp [links] at link
  | cons z zs ih =>
    rcases List.mem_cons.mp link with eq|tail
    · cases eq; simp
    · obtain ⟨xm,ym⟩ := ih tail
      exact ⟨Or.inr (List.mem_cons.mpr xm),List.mem_cons_of_mem _ ym⟩

theorem witness {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps,p.IsChain Edge) (outside : ¬Four n) :
    ∃ path∈ps, ∃ x y, (x,y)∈links 1 path ∧ (x=3 ∨ x=9) := by
  obtain ⟨_,pp,large,cop,bal,prod⟩ := inventory hn
  have d : Data (denominators n) := ⟨pp,large,cop,bal⟩
  have big : 3<(denominators n).length := by
    by_contra! small
    exact outside (Or.inl (prod ▸ tiny d small))
  by_contra bad
  have safe (p : List ℕ) (m : p∈ps) : Safe p := by
    apply safe_links p 1
    intro x y e
    have cp := (inverse_edge hn big ps perm chains m e).1
    have odd := cp.coprime_dvd_right (dvd_mul_right 2 _)
    refine ⟨fun dv => (by decide : ¬Nat.Coprime 2 2) (odd.coprime_dvd_left dv),?_,?_⟩
    · exact fun t => bad ⟨p,m,x,y,e,Or.inl t⟩
    · exact fun t => bad ⟨p,m,x,y,e,Or.inr t⟩
  obtain _|⟨u,ps⟩ := ps
  · simp at len
  obtain _|⟨v,ps⟩ := ps
  · simp at len
  obtain _|⟨w,ps⟩ := ps
  · simp at len
  have nil : ps=[] := by simpa using len
  subst ps
  have p : (denominators n).Perm (u++v++w) := by simpa [List.append_assoc] using perm
  have found := paths u v w (d.perm p) (chains u (by simp)) (chains v (by simp))
    (chains w (by simp)) (safe u (by simp)) (safe v (by simp)) (safe w (by simp))
  rw [←p.prod_eq,prod] at found
  exact outside found

theorem exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps,p.IsChain Edge) (outside : ¬Four n) :
    (n.factorization 3=1 ∨ n.factorization 3=2) ∧
    ¬3∣(ps.map (terminal 1)).prod ∧
    ∃ y∈denominators n, 3^n.factorization 3 ∣ y+1 := by
  obtain ⟨path,pm,x,y,link,val⟩ := witness hn ps len perm chains outside
  have big : 3<(denominators n).length := by
    by_contra! small
    obtain ⟨_,pp,large,cop,bal,prod⟩ := inventory hn
    have d : Data (denominators n) := ⟨pp,large,cop,bal⟩
    exact outside (Or.inl (prod ▸ tiny d small))
  have cp := (inverse_edge hn big ps perm chains pm link).1
  have dv : 3 ∣ x := by rcases val with rfl|rfl <;> decide
  obtain ⟨xm,ym⟩ := ends link
  have inc (u : ℕ) (m : u∈path) := perm.mem_iff.mpr (List.mem_flatten.mpr ⟨path,pm,m⟩)
  have xm' := inc x (xm.resolve_left (by omega))
  obtain ⟨p,pr,ep⟩ := PhysicalPrimePowerInventory.mem_iff.mp xm'
  have eq : p=3 := by
    rw [←ep] at dv
    have three : Nat.Prime 3 := by decide
    exact ((Nat.prime_dvd_prime_iff_eq three (Nat.prime_of_mem_primeFactors pr)).mp
      (three.dvd_of_dvd_pow dv)).symm
  subst p
  refine ⟨?_,?_,y,inc y ym,?_⟩
  · have val' : 3^n.factorization 3 = 3^1 ∨ 3^n.factorization 3 = 3^2 := by omega
    rcases val' with h|h
    · exact Or.inl (Nat.pow_right_injective (by decide : 1<3) h)
    · exact Or.inr (Nat.pow_right_injective (by decide : 1<3) h)
  · intro d
    exact (by decide : ¬Nat.Coprime 3 3)
      ((cp.coprime_dvd_left dv).coprime_dvd_right (d.trans (dvd_mul_left _ _)))
  · have follow : ∀ (p : List ℕ) (a : ℕ), (a::p).IsChain Edge → (x,y)∈links a p → x∣y+1 := by
      intro p
      induction p with
      | nil => simp [links]
      | cons z zs ih =>
        intro a c l
        rcases List.mem_cons.mp l with e|e
        · cases e; exact (List.isChain_cons_cons.mp c).1
        · exact ih _ c.tail e
    rw [ep]
    apply follow path 1 _ link
    have pathc := chains path pm
    cases path with
    | nil => exact List.IsChain.singleton _
    | cons z zs => exact List.isChain_cons_cons.mpr ⟨one_dvd _,pathc⟩

end ThreeTerminal

/- A lower bound for the actual exponent of 2, without any path assumption. -/
namespace ThreeTerminal
open PhysicalPrimePowerInventory UnorderedChain TwoPathUnordered

private theorem odd_cost (xs : List ℕ) (od : ∀ x∈xs, Odd x) :
    2^xs.length ∣ (xs.map (·+1)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨u,hu⟩ := od x (by simp)
    rw [List.length_cons,pow_succ',List.map_cons,List.prod_cons]
    exact mul_dvd_mul (show 2∣x+1 by omega) (ih (fun z zm => od z (by simp [zm])))

theorem odd_count {a : ℕ} (ap : 0<a) {xs : List ℕ} (d : Data (2^a::xs)) :
    xs.length ≤ a+1 := by
  have co (x : ℕ) (m : x∈xs) : Nat.Coprime 2 x :=
    ((List.pairwise_cons.mp d.cop).1 x m).coprime_dvd_left (dvd_pow_self 2 ap.ne')
  have cost := odd_cost xs (fun x m => Nat.coprime_two_left.mp (co x m))
  have bal := d.perfect
  rw [List.map_cons,List.prod_cons,List.prod_cons,←Nat.mul_assoc,←pow_succ'] at bal
  have dv := cost.trans (dvd_mul_left _ (2^a+1))
  rw [bal] at dv
  have cp := (Nat.coprime_list_prod_right_iff.mpr co).pow_left xs.length
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_dvd (by positivity) (cp.dvd_of_dvd_mul_right dv))

private theorem impossible {a : ℕ} (ap : 0<a) (lo : a≤3) {xs : List ℕ}
    (d : Data (2^a::xs)) (inc : xs.Pairwise (·<·)) (lg : 3<(2^a::xs).length) : False := by
  have len := odd_count ap d
  obtain _|⟨x,xs⟩ := xs
  · simp at lg
  have od (y : ℕ) (m : y∈x::xs) : y%2=1 :=
    Nat.odd_iff.mp (Nat.coprime_two_left.mp
      (((List.pairwise_cons.mp d.cop).1 y m).coprime_dvd_left (dvd_pow_self 2 ap.ne')))
  have eq := d.perfect
  have lo5 : 5≤x := by
    have xl := d.large x (by simp)
    have xo := od x (by simp)
    by_contra! low
    have xe : x=3 := by omega
    subst x
    by_cases aa : a≤2
    · exact (not_lt_of_ge (paid_even d (dvd_pow_self 2 ap.ne')
        (show 2^a∣3+1 from pow_dvd_pow 2 aa))) lg
    have cp := Nat.coprime_list_prod_right_iff.mpr
      (List.pairwise_cons.mp (List.pairwise_cons.mp d.cop).2).1
    apply (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp cp
    rw [show a=3 by omega] at eq
    norm_num [List.map_cons,List.prod_cons] at eq
    omega
  obtain _|⟨y,xs⟩ := xs
  · simp at lg
  obtain _|⟨z,xs⟩ := xs
  · simp at lg
  have xy := (List.pairwise_cons.mp inc).1 y (by simp)
  have yz := (List.pairwise_cons.mp (List.pairwise_cons.mp inc).2).1 z (by simp)
  have ox := od x (by simp)
  have oy := od y (by simp)
  have oz := od z (by simp)
  have h1 : 5*(x+1)≤6*x := by omega
  have h2 : 7*(y+1)≤8*y := by omega
  have h3 : 9*(z+1)≤10*z := by omega
  have h := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
  obtain _|⟨w,xs⟩ := xs
  · simp only [List.length_cons,List.length_nil] at len
    have pos : 0<x*(y*z) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at eq
    rcases (by omega : a=2 ∨ a=3) with rfl|rfl <;> norm_num at eq <;>
      nlinarith only [pos,eq,h]
  have zw := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp inc).2).2).1
    w (by simp)
  have ow := od w (by simp)
  have h4 : 11*(w+1)≤12*w := by omega
  simp only [List.length_cons] at len
  have nil : xs=[] := List.length_eq_zero_iff.mp (by omega)
  subst xs
  have pos : 0<x*(y*(z*w)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  rw [show a=3 by omega] at eq
  norm_num at eq
  nlinarith only [pos,eq,Nat.mul_le_mul h h4]

theorem binary_floor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (outside : ¬Known n) :
    4≤n.factorization 2 := by
  obtain ⟨ord,pp,large,cop,bal,prod⟩ := inventory hn
  have d : Data (denominators n) := ⟨pp,large,cop,bal⟩
  have big : 3<(denominators n).length := by
    by_contra! small
    exact outside (prod ▸ tiny d small)
  have two := PhysicalSourceFlow.dyadic hn big
  have bm : 2^n.factorization 2∈denominators n := by
    simp [denominators]
    exact ⟨2,⟨Nat.prime_two,two,hn.2.ne'⟩,rfl⟩
  have perm := List.perm_cons_erase bm
  by_contra! low
  exact impossible (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two) (by omega)
    (d.perm perm) (ord.sublist (List.erase_sublist)) (perm.length_eq ▸ big)

end ThreeTerminal

namespace TerminalTriple
open PathReconstruction PathQuotientBudget PhysicalPrimePowerInventory ChainCover UnorderedChain

def Covers (S : Finset ℕ) (a n : ℕ) : Prop :=
  ∃ b u v : List ℕ, (denominators n).Perm (b++(u++v)) ∧
    b.IsChain Edge ∧ u.IsChain Edge ∧ v.IsChain Edge ∧ terminal 1 b=2^a ∧
    (2*([b,u,v].map (terminal 1)).prod).primeFactors=S

def HasPool (S : Finset ℕ) (n : ℕ) : Prop :=
  ∃ ps : List (List ℕ), ps.length=3 ∧ (denominators n).Perm ps.flatten ∧
    (∀ p∈ps,p.IsChain Edge) ∧ (ps.map (terminal 1)).prod.primeFactors=S

private theorem orient {S : Finset ℕ} {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (positive : 0<n.factorization 2)
    (pool : HasPool S n) : Covers S (n.factorization 2) n := by
  obtain ⟨ps,len,perm,chains,eq⟩ := pool
  have endmem := (sharp_binary hn big ps perm chains).1
  obtain ⟨b,bmem,last⟩ := List.mem_map.mp endmem
  have move := List.perm_cons_erase bmem
  have restlen := move.length_eq
  rw [len] at restlen
  generalize re : ps.erase b = rest at move restlen
  obtain _|⟨u,rest⟩ := rest
  · simp at restlen
  obtain _|⟨v,rest⟩ := rest
  · simp at restlen
  have nil : rest=[] := by
    apply List.length_eq_zero_iff.mp
    simp only [List.length_cons] at restlen
    omega
  subst rest
  have ends := (move.map (terminal 1)).prod_eq
  have eqD : (2*([b,u,v].map (terminal 1)).prod).primeFactors=S := by
    rw [←ends,←eq]
    let e := (ps.map (terminal 1)).prod
    have ep : e≠0 := by
      have mass := PathReconstruction.cover_input_mass ps
      rw [←perm.prod_eq,(inventory hn).2.2.2.2.2] at mass
      exact fun z=>hn.2.ne' (by dsimp [e] at z; rw [z,mul_zero] at mass; exact mass.symm)
    have two : 2∣e := (dvd_pow_self 2 positive.ne').trans (List.dvd_prod endmem)
    change (2*e).primeFactors=e.primeFactors
    rw [Nat.primeFactors_mul (by decide) ep,show (2:ℕ).primeFactors={2} by decide +kernel]
    apply Finset.union_eq_right.mpr
    exact Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,ep⟩)
  refine ⟨b,u,v,?_,chains b bmem,chains u (move.mem_iff.mpr (by simp)),
    chains v (move.mem_iff.mpr (by simp)),last,eqD⟩
  simpa using perm.trans move.flatten

private theorem incoming (t : ℕ) (xs : List ℕ) {y : ℕ} (mem : y∈xs) :
    ∃ h, (h,y)∈links t xs := by
  induction xs generalizing t with
  | nil => simp at mem
  | cons z zs ih =>
    rcases List.mem_cons.mp mem with rfl|left
    · exact ⟨t,by simp [links]⟩
    obtain ⟨h,edge⟩ := ih z left
    exact ⟨h,List.mem_cons_of_mem _ edge⟩

end TerminalTriple

/- Three Euler paths, including a possible final drop x → x-1. -/
namespace ThreePathGap
open ChainCover PathReconstruction PhysicalPrimePowerInventory
open UnorderedChain TwoPathUnordered ThreeTerminal

abbrev EndsEven (xs : List ℕ) := xs.IsChain (fun x _ => ¬2∣x)

theorem regular (xs : List ℕ) (a : ℕ)
    (odd : ∀ x y, (x,y)∈links a xs → ¬2∣x) : EndsEven xs := by
  induction xs generalizing a with
  | nil => exact List.IsChain.nil
  | cons x xs ih =>
    have t := ih x (fun u v m => odd u v (List.mem_cons_of_mem _ m))
    cases xs with
    | nil => exact List.IsChain.singleton _
    | cons y ys => exact List.isChain_cons_cons.mpr ⟨odd x y (by simp [links]),t⟩

theorem bound {x : ℕ} {xs : List ℕ} (path : (x::xs).IsChain Edge)
    (last : EndsEven (x::xs)) (large : ∀ y∈x::xs, 2≤y) :
    mass (x::xs) ≤ ((x:ℚ)+1)/(x-1) := by
  induction xs generalizing x with
  | nil =>
    have l := large x (by simp)
    have h : (1:ℚ)<x := by exact_mod_cast (by omega : 1<x)
    simp only [mass,factor,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  | cons y ys ih =>
    have l := large x (by simp)
    have m := large y (by simp)
    have hx : (1:ℚ)<x := by exact_mod_cast (by omega : 1<x)
    have hy : (1:ℚ)<y := by exact_mod_cast (by omega : 1<y)
    have dv : x ∣ y+1 := (List.isChain_cons_cons.mp path).1
    have tail : mass (y::ys) ≤ (x:ℚ)/(x-1) := by
      by_cases fall : y+1=x
      · have odd : ¬2∣x := (List.isChain_cons_cons.mp last).1
        have nil : ys=[] := by
          cases ys with
          | nil => rfl
          | cons z zs =>
            have := (List.isChain_cons_cons.mp last.tail).1
            omega
        have eq : (y:ℚ)+1=x := by exact_mod_cast fall
        rw [nil]
        simp only [mass,factor,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        rw [eq,show (x:ℚ)-1=y by linarith]
      have step : 2*x≤y+1 := by
        obtain ⟨k,hk⟩ := dv
        have k2 : 2≤k := by
          by_contra! bad
          interval_cases k
          · rw [mul_zero] at hk
            omega
          · exact fall (hk.trans (mul_one _))
        nlinarith only [hk,Nat.mul_le_mul_left x k2]
      have scale : 2*(x:ℚ)≤y+1 := by exact_mod_cast step
      apply (ih path.tail last.tail (fun z hz => large _ (List.mem_cons_of_mem _ hz))).trans
      exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith only [scale])
    change factor x * mass (y::ys) ≤ _
    apply (mul_le_mul_of_nonneg_left tail (by unfold factor; positivity : 0≤factor x)).trans
    unfold factor
    exact le_of_eq (by field_simp)

theorem unique {n p x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : p.Prime) (odd : p≠2) (xm : x∈denominators n) (ym : y∈denominators n)
    (full : p^n.factorization p∣x+1) (hit : p∣y+1) : y=x := by
  by_contra ne
  obtain ⟨_,_,_,_,bal,prod⟩ := inventory hn
  have pm := (List.perm_cons_erase xm).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr ym)).cons x)
  have dv : p^(n.factorization p+1) ∣ 2*n := by
    rw [prod] at bal
    rw [pow_succ,←bal,(pm.map (·+1)).prod_eq]
    simp only [List.map_cons,List.prod_cons]
    exact Nat.mul_dvd_mul full (hit.trans (dvd_mul_right _ _))
  have key := (pr.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn.2.ne')).mp dv
  rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp odd)] at key
  omega

theorem base {n x p : ℕ} (pr : p.Prime) (xm : x∈denominators n) (div : p∣x) :
    x=p^n.factorization p := by
  obtain ⟨q,hq,eq⟩ := PhysicalPrimePowerInventory.mem_iff.mp xm
  rw [←eq] at div
  have qp := Nat.prime_of_mem_primeFactors hq
  have pq := (Nat.prime_dvd_prime_iff_eq pr qp).mp (pr.dvd_of_dvd_pow div)
  rw [pq,eq]

def tag (i : Fin 3) : ℕ := ![1,7,9] i
def weight (i : Fin 3) : ℚ := if i.val=0 then 7/6 else if i.val=1 then 4/3 else 5/4

private theorem triple : ∀ i j k : Fin 3, (tag i).Coprime (tag j) →
    (tag i).Coprime (tag k) → (tag j).Coprime (tag k) →
    weight i * (weight j * weight k)<2 := by decide +kernel

def Allowed (x : ℕ) := x=7 ∨ x=8 ∨ x=9 ∨ 13≤x

theorem allowed {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (a : 3≤n.factorization 2) (b : n.factorization 3=2)
    (ym : y∈denominators n) (yd : 9∣y+1) (x : ℕ) (xm : x∈denominators n) :
    Allowed x := by
  have xl := (inventory hn).2.2.1 x xm
  have two (h : 2∣x) : 8≤x := by
    rw [base Nat.prime_two xm h]
    exact Nat.pow_le_pow_right (by decide : 0<2) a
  have three (h : 3∣x) : x=9 := by rw [base (by decide : Nat.Prime 3) xm h,b]; rfl
  have next (h : 3∣x+1) : 9∣x+1 := by
    have full : 3^n.factorization 3∣y+1 := by rwa [b]
    rwa [unique hn (by decide) (by decide) ym xm full h]
  have ten : x≠10 := by
    intro t
    have eq := base Nat.prime_two xm (by omega)
    by_cases bigger : 4≤n.factorization 2
    · have := Nat.pow_le_pow_right (by decide : 0<2) bigger
      omega
    · rw [show n.factorization 2=3 by omega] at eq
      omega
  unfold Allowed
  by_cases high : 13≤x
  · exact Or.inr (Or.inr (Or.inr high))
  have small : x≤12 := by omega
  interval_cases x <;> first
    | decide
    | exact (ten rfl).elim
    | exact ((by decide : ¬8≤_) (two (by decide))).elim
    | exact ((by decide : ¬_=9) (three (by decide))).elim
    | exact (absurd (next (by decide)) (by decide))

private theorem charge (xs : List ℕ) (path : xs.IsChain Edge) (last : EndsEven xs)
    (ok : ∀ x∈xs,Allowed x) : ∃ i, tag i∣xs.prod ∧ mass xs≤weight i := by
  cases xs with
  | nil => exact ⟨0,one_dvd _,by norm_num [mass,weight]⟩
  | cons x xs =>
    have cap := bound path last (by
      intro z zm
      have hz := ok z zm
      unfold Allowed at hz
      omega)
    rcases ok x (by simp) with rfl|rfl|rfl|high
    · refine ⟨1,dvd_mul_right _ _,?_⟩
      norm_num [weight] at cap ⊢
      linarith
    · have nil : xs=[] := by
        cases xs with
        | nil => rfl
        | cons y ys => exact ((List.isChain_cons_cons.mp last).1 (by decide)).elim
      exact ⟨0,one_dvd _,by rw [nil]; norm_num [mass,factor,weight]⟩
    · refine ⟨2,dvd_mul_right _ _,?_⟩
      norm_num [weight] at cap ⊢
      linarith
    · have low : (13:ℚ)≤x := by exact_mod_cast high
      refine ⟨0,one_dvd _,cap.trans ?_⟩
      change _ ≤ (7:ℚ)/6
      exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)

theorem mass_eq {xs : List ℕ} (d : Data xs) : mass xs=2 := by
  have pos : 0 < (xs.prod:ℚ) := by
    have posNat : 0 < xs.prod := List.prod_pos fun y m => lt_of_lt_of_le (by decide : 0<2) (d.large y m)
    exact_mod_cast posNat
  have eq := ChainCover.mass_scaled _ d.large
  rw [d.perfect,Nat.cast_mul,Nat.cast_ofNat] at eq
  exact mul_right_cancel₀ pos.ne' eq

theorem one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps,p.IsChain Edge) (outside : ¬Four n) :
    n.factorization 3=1 := by
  have a : 3≤n.factorization 2 :=
    le_trans (by decide : 3≤4) (ThreeTerminal.binary_floor hn (fun h => outside (Or.inl h)))
  obtain ⟨e,_,y,ym,yd⟩ := ThreeTerminal.exponent hn ps len perm chains outside
  rcases e with done|b
  · exact done
  rw [b] at yd
  obtain ⟨_,pp,large,cop,bal,prod⟩ := inventory hn
  have d : Data (denominators n) := ⟨pp,large,cop,bal⟩
  have big : 3<(denominators n).length := by
    by_contra! small
    exact outside (Or.inl (prod ▸ tiny d small))
  have all (p : List ℕ) (pm : p∈ps) : ∃ i,tag i∣p.prod ∧ mass p≤weight i := by
    apply charge p (chains p pm)
    · apply regular p 1
      intro x z m dv
      have cp := (inverse_edge hn big ps perm chains pm m).1
      exact (by decide : ¬Nat.Coprime 2 2)
        ((cp.coprime_dvd_left dv).coprime_dvd_right (dvd_mul_right 2 _))
    · intro x xm
      exact allowed hn a b ym yd x (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨p,pm,xm⟩))
  obtain _|⟨u,ps⟩ := ps
  · simp at len
  obtain _|⟨v,ps⟩ := ps
  · simp at len
  obtain _|⟨w,ps⟩ := ps
  · simp at len
  have nil : ps=[] := by simpa using len
  subst ps
  have p : (denominators n).Perm (u++v++w) := by simpa [List.append_assoc] using perm
  have du := d.perm p
  have dv := du.perm (ThreeTerminal.rotate u v w)
  have dw := dv.perm (ThreeTerminal.rotate v w u)
  obtain ⟨i,idv,im⟩ := all u (by simp)
  obtain ⟨j,jdv,jm⟩ := all v (by simp)
  obtain ⟨k,kdv,km⟩ := all w (by simp)
  have nonneg (xs : List ℕ) : 0 ≤ mass xs := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    unfold factor
    positivity
  have low := triple i j k (((ThreeTerminal.across du).coprime_dvd_left idv).coprime_dvd_right jdv)
    (((ThreeTerminal.across dw).symm.coprime_dvd_left idv).coprime_dvd_right kdv)
    (((ThreeTerminal.across dv).coprime_dvd_left jdv).coprime_dvd_right kdv)
  have upper := mul_le_mul im (mul_le_mul jm km (nonneg _) ((nonneg _).trans jm))
    (mul_nonneg (nonneg _) (nonneg _)) ((nonneg _).trans im)
  have eq : mass (u++v++w) = mass u*(mass v*mass w) := by
    simp only [mass,List.map_append,List.prod_append,mul_assoc]
  rw [←eq,mass_eq du] at upper
  exact (low.not_ge upper).elim

end ThreePathGap

/- A strict two-path Euler bound after the unique numerator 2 modulo 3 has been used. -/
namespace OddThree
open ChainCover

def Clean (xs : List ℕ) := ∀ y∈xs, 2≤y ∧ Odd y ∧ y%3=1

private def marker (i : Fin 4) : ℕ := ![1,7,13,91] i
private def upper (i : Fin 4) : ℚ := if i.val=0 then 10/9 else if i.val=1 then 16/13 else
    if i.val=2 then 7/6 else 64/49

private theorem pair : ∀ i j : Fin 4, (marker i).Coprime (marker j) →
    11/8 * (upper i * upper j) < 2 := by decide +kernel

private theorem asc {xs : List ℕ} (clean : Clean xs) (path : xs.IsChain Edge) :
    xs.Pairwise (·<·) := by
  apply List.isChain_iff_pairwise.mp
  induction xs with
  | nil => exact List.IsChain.nil
  | cons x xs ih =>
    cases xs with
    | nil => exact List.IsChain.singleton x
    | cons y ys =>
      obtain ⟨xy,p⟩ := List.isChain_cons_cons.mp path
      obtain ⟨lo,yo,_⟩ := clean y (by simp)
      exact List.isChain_cons_cons.mpr
        ⟨TwoPathPhysicalGraph.odd_edge_increases lo (clean x (by simp)).2.1 yo xy,
          ih (fun z m=>clean z (by simp [m])) p⟩

private theorem charge (xs : List ℕ) (clean : Clean xs) (path : xs.IsChain Edge)
    (cop : xs.Pairwise Nat.Coprime) :
    ∃ i, marker i∣xs.prod ∧ mass xs≤upper i := by
  have ord := asc clean path
  cases xs with
  | nil => exact ⟨0,one_dvd _,by norm_num [mass,upper]⟩
  | cons x xs =>
    obtain ⟨lo,xo,r⟩ := clean x (by simp)
    have := Nat.odd_iff.mp xo
    by_cases seven : x=7
    · subst x
      cases xs with
      | nil => exact ⟨1,by decide,by norm_num [mass,factor,upper]⟩
      | cons y ys =>
        have yy := (List.pairwise_cons.mp ord).1 y (by simp)
        have ed : 7∣y+1 := (List.isChain_cons_cons.mp path).1
        have yo := Nat.odd_iff.mp (clean y (by simp)).2.1
        by_cases eq : y=13
        · subst y
          refine ⟨3,?_,?_⟩
          · change 91 ∣ 7*(13*ys.prod)
            exact ⟨ys.prod,by ring⟩
          cases ys with
          | nil => norm_num [mass,factor,upper]
          | cons z zs =>
            have zo := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).2
            have zz := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 z (by simp)
            have ez : 13∣z+1 := (List.isChain_cons_cons.mp path.tail).1
            by_cases eq : z=25
            · subst z
              cases zs with
              | nil => norm_num [mass,factor,upper]
              | cons t ts =>
                have tt := (List.pairwise_cons.mp zo).1 t (by simp)
                have et : 25∣t+1 := (List.isChain_cons_cons.mp path.tail.tail).1
                have to' := Nat.odd_iff.mp (clean t (by simp)).2.1
                have nc := (List.pairwise_cons.mp cop).1 t (by simp)
                have ne : t≠49 := by rintro rfl; exact (by decide : ¬Nat.Coprime 7 49) nc
                have bound := ThreeTerminal.top (m:=99) (by decide) (by omega : 99≤t)
                  (List.pairwise_cons.mp zo).2 path.tail.tail.tail
                change factor 7*(factor 13*(factor 25*mass (t::ts)))≤upper 3
                norm_num [factor,upper] at bound ⊢
                linarith
            have bound := ThreeTerminal.top (m:=38) (by decide) (by omega : 38≤z) zo path.tail.tail
            change factor 7*(factor 13*mass (z::zs))≤upper 3
            norm_num [factor,upper] at bound ⊢
            linarith
        have bound := ThreeTerminal.top (m:=27) (by decide) (by omega : 27≤y)
          (List.pairwise_cons.mp ord).2 path.tail
        refine ⟨1,dvd_mul_right _ _,?_⟩
        change factor 7*mass (y::ys)≤upper 1
        norm_num [factor,upper] at bound ⊢
        linarith
    by_cases eq : x=13
    · subst x
      have bound := ThreeTerminal.top (m:=13) (by decide) (by decide : 13≤13) ord path
      refine ⟨2,dvd_mul_right _ _,?_⟩
      norm_num [upper] at bound ⊢
      linarith
    have bound := ThreeTerminal.top (m:=19) (by decide) (by omega : 19≤x) ord path
    refine ⟨0,one_dvd _,?_⟩
    norm_num [upper] at bound ⊢
    linarith

theorem strict {u v : List ℕ} (cu : Clean u) (cv : Clean v)
    (pu : u.IsChain Edge) (pv : v.IsChain Edge) (cop : (u++v).Pairwise Nat.Coprime) :
    11/8 * mass (u++v)<2 := by
  obtain ⟨uc,vc,cross⟩ := List.pairwise_append.mp cop
  obtain ⟨i,idv,im⟩ := charge u cu pu uc
  obtain ⟨j,jdv,jm⟩ := charge v cv pv vc
  have cp := Nat.coprime_list_prod_left_iff.mpr
    (fun x m => Nat.coprime_list_prod_right_iff.mpr (cross x m))
  have nneg (xs : List ℕ) : 0 ≤ mass xs := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    unfold factor
    positivity
  have b := pair i j ((cp.coprime_dvd_left idv).coprime_dvd_right jdv)
  rw [show mass (u++v)=mass u*mass v by simp [mass]]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul im jm (nneg _) ((nneg _).trans im)) (by norm_num)) b

end OddThree

/- The one possible residue-2 vertex on an arbitrary three-path cover. -/
namespace OddThree
open PhysicalPrimePowerInventory ChainCover UnorderedChain TwoPathUnordered
open PathReconstruction PathQuotientBudget

theorem three_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps, p.IsChain Edge) (outside : ¬Four n)
    {u : List ℕ} (um : u∈ps) {h y : ℕ} (edge : (h,y)∈links 1 u) (d : 3∣y+1) :
    h=3^n.factorization 3 ∧ (h=3 ∨ h=9) ∧ ¬3∣(y+1)/h := by
  obtain ⟨exp,nod,_⟩ := ThreeTerminal.exponent hn ps len perm chains outside
  obtain ⟨src,dv,_⟩ := PathReconstruction.link_data 1 u
    (PathQuotientBudget.start (chains u um)) edge
  have g := (inverse_edge hn big ps perm chains um edge).2.1
  have pr : Nat.Prime 3 := by decide
  have stop : ¬3∣(y+1)/h := by
    rw [←g]
    intro bad
    exact nod ((pr.dvd_mul.mp (bad.trans (Nat.gcd_dvd_right _ _))).resolve_left (by decide))
  have dh : 3∣h := (pr.dvd_mul.mp (show 3∣h*((y+1)/h) by rwa [Nat.mul_div_cancel' dv])).resolve_right stop
  have hm := src.resolve_left (by omega)
  obtain ⟨p,pm,e⟩ := PhysicalPrimePowerInventory.mem_iff.mp
    (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨u,um,hm⟩))
  rw [←e] at dh
  have pe := (Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors pm)).mp
    (pr.dvd_of_dvd_pow dh)
  subst p
  exact ⟨e.symm,by rw [←e]; rcases exp with e|e <;> rw [e] <;> decide,stop⟩

theorem clean_mod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps, p.IsChain Edge) (outside : ¬Four n)
    {u : List ℕ} (um : u∈ps) (no : ∀ y∈u, ¬3∣y) : ∀ y∈u, y%3=1 := by
  intro y ym
  by_contra other
  have ne := no _ ym
  obtain ⟨h,edge⟩ := TerminalTriple.incoming 1 u ym
  have size := (three_eq hn big ps len perm chains outside um edge (by omega)).2.1
  have hm := (PathReconstruction.link_data 1 u (PathQuotientBudget.start (chains u um)) edge).1
  exact no h (hm.resolve_left (by omega)) (by omega)

end OddThree

/- If the binary exponent is odd, the binary path is forced and has length two. -/
namespace OddThree
open PhysicalPrimePowerInventory ChainCover UnorderedChain TwoPathUnordered
open PathReconstruction PathQuotientBudget

private def Valid (x : ℕ) (b : List ℕ) : Prop :=
  ∀ h y, (h,y)∈links 1 b →
    ¬2∣h ∧ h∣y+1 ∧ (3∣y+1 → h=x ∧ (h=3 ∨ h=9) ∧ ¬3∣(y+1)/h)

private theorem split_last {x y : ℕ} {b : List ℕ} (ok : Valid x (b++[y])) :
    Valid x b ∧ ¬2∣terminal 1 b ∧ terminal 1 b∣y+1 ∧
    (3∣y+1 → terminal 1 b=x ∧ (terminal 1 b=3 ∨ terminal 1 b=9) ∧ ¬3∣(y+1)/terminal 1 b) := by
  rw [Valid] at ok
  simp only [PathReconstruction.links_append,List.mem_append,List.mem_singleton] at ok
  exact ⟨fun h y e=>ok _ _ (Or.inl e),ok _ _ (Or.inr rfl)⟩

private theorem isolate {x B : ℕ} {b : List ℕ} (ok : Valid x b)
    (last : terminal 1 b=B) (d : 3∣B+1) (nd : b.Nodup) (none : 1∉b) :
    b=[x,B] ∧ (x=3 ∨ x=9) ∧ x∣B+1 ∧ ¬3∣(B+1)/x := by
  cases b using List.reverseRecOn with
  | nil => change 1=B at last; omega
  | append_singleton pre y =>
    rw [PathReconstruction.terminal_append] at last
    subst y
    obtain ⟨prev,_,dv,pay⟩ := split_last ok
    obtain ⟨eq,val,nod⟩ := pay d
    rw [eq] at dv val nod
    refine ⟨?_,val,dv,nod⟩
    cases pre using List.reverseRecOn with
    | nil => change 1=x at eq; omega
    | append_singleton p z =>
      rw [PathReconstruction.terminal_append] at eq
      subst z
      obtain ⟨sm,odd,dvx,_⟩ := split_last prev
      cases p using List.reverseRecOn with
      | nil => rfl
      | append_singleton t w =>
        rw [PathReconstruction.terminal_append] at odd dvx
        have ne : w≠1 := by intro e; apply none; simp [e]
        have w5 : w=5 := by
          have le := Nat.le_of_dvd (Nat.succ_pos x) dvx
          have bound : w≤10 := by omega
          interval_cases w <;> omega
        subst w
        have eqt := ((split_last sm).2.2.2 (by decide)).1
        have xt : x∈t := by
          rw [←eqt]
          exact (PathQuotientBudget.terminal_mem 1 t).resolve_left (by omega)
        have no := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2
        exact (no x (by simp [xt]) x (by simp) rfl).elim

theorem shape {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps, p.IsChain Edge) (outside : ¬Four n)
    {b : List ℕ} (bm : b∈ps) (nd : b.Nodup)
    (last : terminal 1 b=2^n.factorization 2) (odd : Odd (n.factorization 2)) :
    let x := 3^n.factorization 3
    let B := 2^n.factorization 2
    b=[x,B] ∧ (x=3 ∨ x=9) ∧ x∣B+1 ∧ ¬3∣(B+1)/x := by
  have ok : Valid (3^n.factorization 3) b := by
    intro h y e
    have cp := (inverse_edge hn big ps perm chains bm e).1
    have dv := (PathReconstruction.link_data 1 b
      (PathQuotientBudget.start (chains b bm)) e).2.1
    exact ⟨fun d => (by decide : ¬Nat.Coprime 2 2)
      ((cp.coprime_dvd_right (dvd_mul_right _ _)).coprime_dvd_left d),
      dv,three_eq hn big ps len perm chains outside bm e⟩
  have div : 3∣(2:ℕ)^n.factorization 2+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  exact isolate ok last div nd (physical_follows hn big ps perm chains bm).2

end OddThree

/- Unrestricted three-path classification at every odd binary exponent. -/
namespace OddThree
open PhysicalPrimePowerInventory ChainCover UnorderedChain TwoPathUnordered
open PathReconstruction PathQuotientBudget

private theorem first_mass {x a : ℕ} (val : x=3 ∨ x=9) (od : Odd a)
    (ne : a≠1) (pay : ¬3∣(2^a+1)/x) : factor x * factor (2^a) ≤ 11/8 := by
  have o := Nat.odd_iff.mp od
  by_cases eq : a=3
  · subst a
    rcases val with rfl|rfl
    · exact (pay (by decide)).elim
    · norm_num [factor]
  have lo : (32:ℕ)≤2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤a)
  have big : (32:ℚ)≤((2^a:ℕ):ℚ) := by exact_mod_cast lo
  have one : factor (2^a) ≤ 33/32 := by
    unfold factor
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  rcases val with rfl|rfl <;> norm_num [factor] at one ⊢ <;> linarith

private theorem conclude {x a : ℕ} {u v : List ℕ}
    (d : Data (x::2^a::(u++v))) (val : x=3 ∨ x=9) (od : Odd a)
    (dv : x∣2^a+1) (pay : ¬3∣(2^a+1)/x)
    (up : u.IsChain Edge) (vp : v.IsChain Edge)
    (ru : ∀ y∈u, y%3=1) (rv : ∀ y∈v, y%3=1) : Four (x::2^a::(u++v)).prod := by
  by_cases one : a=1
  · subst a
    have eq : x=3 := val.resolve_right (by rintro rfl; norm_num at dv)
    subst x
    exact Or.inl (terminal_two d)
  have even : 2∣2^a := dvd_pow_self 2 (by have := Nat.odd_iff.mp od; omega)
  obtain ⟨cp,cop⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp d.cop).2
  have odd (y : ℕ) (ym : y∈u++v) : Odd y :=
    Nat.coprime_two_left.mp ((cp _ ym).coprime_dvd_left even)
  have cu : Clean u := fun y m => ⟨d.large _ (by simp [m]),odd y (by simp [m]),ru _ m⟩
  have cv : Clean v := fun y m => ⟨d.large _ (by simp [m]),odd y (by simp [m]),rv _ m⟩
  have nn : 0 ≤ mass (u++v) := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    unfold factor
    positivity
  have gap := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (first_mass val od one pay) nn)
    (strict cu cv up vp cop)
  rw [mul_assoc] at gap
  change mass (x::2^a::(u++v))<2 at gap
  have pos : 0 < ((x::2^a::(u++v)).prod:ℚ) := by
    have nat := List.prod_pos (s:=x::2^a::(u++v)) fun y m =>
      lt_of_lt_of_le (by decide : 0<2) (d.large y m)
    exact_mod_cast nat
  have eq := ChainCover.mass_scaled _ d.large
  rw [d.perfect,Nat.cast_mul,Nat.cast_ofNat] at eq
  exact ((mul_lt_mul_of_pos_right gap pos).ne eq).elim

theorem classified {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pool : TerminalTriple.HasPool S n) (odd : Odd (n.factorization 2)) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  suffices small : Four n by simpa only [Four,Known,or_assoc] using small
  obtain ⟨_,pp,large,cop,bal,prod⟩ := inventory hn
  have d : Data (denominators n) := ⟨pp,large,cop,bal⟩
  by_contra outside
  have big : 3<(denominators n).length := by
    by_contra! small
    exact outside (Or.inl (prod ▸ tiny d small))
  obtain ⟨b,u,v,perm,bp,up,vp,last,_⟩ := TerminalTriple.orient hn big
    (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (PhysicalSourceFlow.dyadic hn big)) pool
  have perm' : (denominators n).Perm [b,u,v].flatten := by simpa using perm
  have paths : ∀ xs∈[b,u,v],xs.IsChain Edge := by simpa using And.intro bp (And.intro up vp)
  have nd := (List.nodup_append.mp (d.perm perm).nodup).1
  obtain ⟨eq,val,dv,pay⟩ := shape hn big [b,u,v] rfl perm' paths outside
    (b:=b) (by simp) nd last odd
  subst b
  have data := d.perm perm
  have three : 3∣3^n.factorization 3 := by omega
  have no (y : ℕ) (m : y∈u++v) : ¬3∣y :=
    (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp
      (((List.pairwise_cons.mp data.cop).1 y (by simp [m])).coprime_dvd_left three)
  have clean (w : List ℕ) := clean_mod hn big [[3^n.factorization 3,2^n.factorization 2],u,v]
    rfl perm' paths outside (u:=w)
  have done := conclude (u:=u) (v:=v) data val odd dv pay up vp
    (clean u (by simp) (fun y m=>no y (by simp [m])))
    (clean v (by simp) (fun y m=>no y (by simp [m])))
  apply outside
  rw [←prod,perm.prod_eq]
  exact done

end OddThree

/- Euler mass of two disjoint paths avoiding the unique numerator divisible by 3. -/
namespace ResiduePair
open ChainCover ThreePathGap PhysicalPrimePowerInventory

structure Clean (n : ℕ) (xs : List ℕ) : Prop where
  chain : xs.IsChain Edge
  ends : EndsEven xs
  mem : ∀ z∈xs, z∈denominators n
  low : ∀ z∈xs, 2≤z
  dyad : ∀ z∈xs, 2∣z → 16∣z
  residue : ∀ z∈xs, z%3=1

theorem Clean.rest {n x : ℕ} {xs : List ℕ} (h : Clean n (x::xs)) : Clean n xs :=
  ⟨h.chain.tail,h.ends.tail,fun z m => h.mem z (List.mem_cons_of_mem _ m),
    fun z m => h.low z (List.mem_cons_of_mem _ m),
    fun z m => h.dyad z (List.mem_cons_of_mem _ m),
    fun z m => h.residue z (List.mem_cons_of_mem _ m)⟩

theorem Clean.cap {n x m : ℕ} {xs : List ℕ} (h : Clean n (x::xs)) (lo : 2 ≤ m) (ge : m≤x) :
    mass (x::xs) ≤ ((m:ℚ)+1)/(m-1) := by
  have l : (2:ℚ) ≤ m := by exact_mod_cast lo
  have g : (m:ℚ)≤x := by exact_mod_cast ge
  exact (bound h.chain h.ends h.low).trans
    ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith))

theorem exclude {x : ℕ} (pp : IsPrimePow x) : x≠55 ∧ x≠91 ∧ x≠35 := by
  have chk : x.minFac ^ (Nat.log x.minFac x) = x := by
    obtain ⟨p,e,hp,ep,rfl⟩ := pp
    have pr := Nat.prime_iff.mpr hp
    simp [pr.pow_minFac ep.ne',Nat.log_pow pr.one_lt]
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> norm_num at chk

private def mark (i : Fin 7) : ℕ := ![1,5,19,7,13,91,455] i
private def weight (i : Fin 7) : ℚ :=
  if i.val=0 then 16/15 else if i.val≤2 then 10/9 else if i.val≤4 then 7/6 else
  if i.val=5 then 32/25 else 4/3

private def Good (n : ℕ) (xs : List ℕ) (i : Fin 7) :=
  mark i ∣ xs.prod ∧ mass xs ≤ weight i ∧
  (i=2 → 19∈denominators n) ∧ (i=6 → 19∉denominators n) ∧
  (7∣mark i → 7∈xs) ∧ (13∣mark i → 13∈xs)

set_option maxHeartbeats 0 in
private theorem table : ∀ i j : Fin 7, (mark i).Coprime (mark j) →
    ¬(i=2 ∧ j=6) → ¬(i=6 ∧ j=2) →
    weight i * weight j ≤ 64/45 ∧
    (21/16 ≤ weight i * weight j → (7∣mark i ∨ 7∣mark j) ∧ (13∣mark i ∨ 13∣mark j)) := by
  decide +kernel

private theorem charge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {xs : List ℕ} (c : Clean n xs) : ∃ i, Good n xs i := by
  cases xs with
  | nil => exact ⟨0,by simp [Good,mark,weight,mass]; norm_num⟩
  | cons x xs =>
    have lo := c.low x (by simp)
    have res := c.residue x (by simp)
    have dy := c.dyad x (by simp)
    by_cases eq : x=7
    · subst x
      cases xs with
      | nil =>
        exact ⟨3,by decide,by norm_num [mass,factor,weight],
          by intro h; exact absurd h (by decide),by intro h; exact absurd h (by decide),
          fun _=>by simp,by decide⟩
      | cons y ys =>
        have e : 7∣y+1 := (List.isChain_cons_cons.mp c.chain).1
        have yr := c.residue y (by simp)
        have yd := c.dyad y (by simp)
        have bad := (exclude ((inventory hn).2.1 _ (c.mem y (by simp)))).1
        by_cases eq : y=13
        · subst y
          have dvd : 91∣(7::13::ys).prod := ⟨ys.prod,by simp; ring⟩
          have basic (b : mass (7::13::ys)≤32/25) : Good n (7::13::ys) 5 :=
            ⟨dvd,b,by intro h; exact absurd h (by decide),by intro h; exact absurd h (by decide),
              fun _=>by simp,fun _=>by simp⟩
          cases ys with
          | nil => exact ⟨5,basic (by norm_num [mass,factor])⟩
          | cons z zs =>
            have ez : 13∣z+1 := (List.isChain_cons_cons.mp c.chain.tail).1
            have rz := c.residue z (by simp)
            by_cases eq : z=25
            · subst z
              cases zs with
              | nil => exact ⟨5,basic (by norm_num [mass,factor])⟩
              | cons t ts =>
                have et : 25∣t+1 := (List.isChain_cons_cons.mp c.chain.tail.tail).1
                have no : 19∉denominators n := by
                  intro m
                  have ex := base (by decide : Nat.Prime 5) (c.mem 25 (by simp)) (by decide)
                  have full : 5^n.factorization 5∣t+1 := by rwa [←ex]
                  have eq := unique hn (by decide) (by decide) (c.mem t (by simp)) m full (by decide)
                  omega
                refine ⟨6,⟨5*(t::ts).prod,?_⟩,?_,by intro h; exact absurd h (by decide),fun _=>no,
                  fun _=>by simp,fun _=>by simp⟩
                · change 7*(13*(25*(t::ts).prod))=455*(5*(t::ts).prod)
                  ring
                · have b := c.cap (m:=7) (by decide) (by decide)
                  norm_num [weight] at b ⊢
                  linarith
            refine ⟨5,basic ?_⟩
            have b := c.rest.rest.cap (m:=64) (by decide) (by omega)
            change factor 7*(factor 13*mass (z::zs))≤32/25
            norm_num [factor] at b ⊢
            linarith
        have b := c.rest.cap (m:=97) (by decide) (by omega)
        refine ⟨3,dvd_mul_right _ _,?_,by intro h; exact absurd h (by decide),
          by intro h; exact absurd h (by decide),fun _=>by simp,?_⟩
        · change factor 7*mass (y::ys)≤weight 3
          norm_num [weight,factor] at b ⊢
          linarith
        · exact fun no => ((by decide : ¬13∣mark 3) no).elim
    by_cases eq13 : x=13
    · subst x
      have b := c.cap (m:=13) (by decide) (by decide)
      refine ⟨4,dvd_mul_right _ _,?_,by intro h; exact absurd h (by decide),
        by intro h; exact absurd h (by decide),?_,fun _=>by simp⟩
      · norm_num [weight] at b ⊢
        linarith
      · exact fun no => ((by decide : ¬7∣mark 4) no).elim
    by_cases eq19 : x=19
    · subst x
      have b := c.cap (m:=19) (by decide) (by decide)
      refine ⟨2,dvd_mul_right _ _,?_,fun _=>c.mem _ (by simp),
        by intro h; exact absurd h (by decide),?_,?_⟩
      · norm_num [weight] at b ⊢
        linarith
      · exact fun no => ((by decide : ¬7∣mark 2) no).elim
      · exact fun no => ((by decide : ¬13∣mark 2) no).elim
    by_cases eq25 : x=25
    · subst x
      have b := c.cap (m:=19) (by decide) (by decide)
      refine ⟨1,dvd_mul_of_dvd_left (by decide : 5∣25) _,?_,by intro h; exact absurd h (by decide),
        by intro h; exact absurd h (by decide),?_,?_⟩
      · norm_num [weight] at b ⊢
        linarith
      · exact fun no => ((by decide : ¬7∣mark 1) no).elim
      · exact fun no => ((by decide : ¬13∣mark 1) no).elim
    refine ⟨0,one_dvd _,?_,by intro h; exact absurd h (by decide),
      by intro h; exact absurd h (by decide),?_,?_⟩
    · by_cases eq16 : x=16
      · subst x
        have nil : xs=[] := by
          cases xs with
          | nil => rfl
          | cons t ts => exact ((List.isChain_cons_cons.mp c.ends).1 (by decide)).elim
        rw [nil]
        norm_num [mass,factor,weight]
      have b := c.cap (m:=31) (by decide) (by omega)
      norm_num [weight] at b ⊢
      linarith
    · exact fun no => ((by decide : ¬7∣mark 0) no).elim
    · exact fun no => ((by decide : ¬13∣mark 0) no).elim

theorem nonneg (xs : List ℕ) : 0 ≤ mass xs := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  unfold factor
  positivity

theorem pair {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {u v : List ℕ}
    (cu : Clean n u) (cv : Clean n v) (cop : (u++v).Pairwise Nat.Coprime) :
    mass (u++v)≤64/45 ∧ (21/16 ≤ mass (u++v) → 7∈u++v ∧ 13∈u++v) := by
  obtain ⟨_,_,cross⟩ := List.pairwise_append.mp cop
  have cp := Nat.coprime_list_prod_left_iff.mpr
    (fun x m => Nat.coprime_list_prod_right_iff.mpr (cross x m))
  obtain ⟨i,idv,im,i2,i6,i7,i13⟩ := charge hn cu
  obtain ⟨j,jdv,jm,j2,j6,j7,j13⟩ := charge hn cv
  obtain ⟨b,f⟩ := table i j ((cp.coprime_dvd_left idv).coprime_dvd_right jdv)
    (fun h => j6 h.2 (i2 h.1)) (fun h => i6 h.1 (j2 h.2))
  have le : mass (u++v)≤weight i*weight j := by
    rw [show mass (u++v)=mass u*mass v by simp [mass]]
    exact mul_le_mul im jm (nonneg _) ((nonneg _).trans im)
  refine ⟨le.trans b,fun hi=>?_⟩
  obtain ⟨s,t⟩ := f (hi.trans le)
  exact ⟨List.mem_append.mpr (s.imp i7 j7),List.mem_append.mpr (t.imp i13 j13)⟩

end ResiduePair

/- Quantitative alternatives for the vertex after 3. -/
namespace ResiduePair
open ChainCover PhysicalPrimePowerInventory ThreePathGap UnorderedChain

private theorem no160 : ¬IsPrimePow 160 := by
  intro pp
  have chk : (160:ℕ).minFac ^ (Nat.log (160:ℕ).minFac 160) = 160 := by
    generalize hv : 160=x at pp ⊢
    obtain ⟨p,e,hp,ep,rfl⟩ := pp
    have pr := Nat.prime_iff.mpr hp
    simp [pr.pow_minFac ep.ne',Nat.log_pow pr.one_lt]
  norm_num at chk

theorem branch {n y : ℕ} {xs : List ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (path : (3::y::xs).IsChain Edge) (en : EndsEven (3::y::xs))
    (ym : y∈denominators n) (dy : 2∣y → 16∣y) (nod : ¬3∣(y+1)/3)
    (c : Clean n xs) :
    y=5 ∨ (y=11 ∧ mass (3::y::xs)≤32/21) ∨ mass (3::y::xs)≤80/57 := by
  have hit : 3∣y+1 := (List.isChain_cons_cons.mp path).1
  have lo := (inventory hn).2.2.1 _ ym
  have ne := (exclude ((inventory hn).2.1 _ ym)).2.2
  by_cases big : 39≤y
  · right; right
    have cap := bound path.tail en.tail (by
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact lo
      exact c.low z m)
    have ge : (39:ℚ)≤y := by exact_mod_cast big
    have b : mass (y::xs)≤20/19 := cap.trans
      ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
    change factor 3 * mass (y::xs)≤80/57
    norm_num [factor]
    linarith
  have possible : y=5 ∨ y=11 ∨ y=23 ∨ y=29 ∨ y=32 := by omega
  rcases possible with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · have b : mass (3::11::xs)≤32/21 := by
      cases xs with
      | nil => norm_num [mass,factor]
      | cons z zs =>
        have e : 11∣z+1 := (List.isChain_cons_cons.mp path.tail).1
        have r := c.residue z (by simp)
        have d := c.dyad z (by simp)
        have cap := c.cap (m:=43) (by decide) (by omega)
        change factor 3*(factor 11*mass (z::zs))≤32/21
        norm_num [factor] at cap ⊢
        linarith
    exact Or.inr (Or.inl ⟨rfl,b⟩)
  · right; right
    cases xs with
    | nil => norm_num [mass,factor]
    | cons z zs =>
      have e : 23∣z+1 := (List.isChain_cons_cons.mp path.tail).1
      have r := c.residue z (by simp)
      have d := c.dyad z (by simp)
      have pp := (inventory hn).2.1 _ (c.mem z (by simp))
      have z91 := (exclude pp).2.1
      have z160 : z≠160 := by rintro rfl; exact no160 pp
      have cap := c.cap (m:=229) (by decide) (by omega)
      change factor 3*(factor 23*mass (z::zs))≤80/57
      norm_num [factor] at cap ⊢
      linarith
  · right; right
    cases xs with
    | nil => norm_num [mass,factor]
    | cons z zs =>
      have e : 29∣z+1 := (List.isChain_cons_cons.mp path.tail).1
      have r := c.residue z (by simp)
      have d := c.dyad z (by simp)
      have cap := c.cap (m:=115) (by decide) (by omega)
      change factor 3*(factor 29*mass (z::zs))≤80/57
      norm_num [factor] at cap ⊢
      linarith
  · right; right
    cases xs with
    | nil => norm_num [mass,factor]
    | cons z zs => exact ((List.isChain_cons_cons.mp en.tail).1 (by decide)).elim

end ResiduePair

/- The unique successor of 3 in every three-path exception is 5 or 11. -/
namespace ResiduePair
open ChainCover PhysicalPrimePowerInventory ThreePathGap UnorderedChain TwoPathUnordered
open PathQuotientBudget PathReconstruction

private theorem head {p : List ℕ} (path : p.IsChain Edge) (endp : EndsEven p)
    (lo : ∀ z∈p, 2≤z) (mem : 3∈p) : ∃ xs, p=3::xs := by
  induction p with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,rfl⟩
    obtain ⟨tail,rfl⟩ := ih path.tail endp.tail (fun z zm => lo z (by simp [zm])) m
    have e : x∣4 := (List.isChain_cons_cons.mp path).1
    have b := Nat.le_of_dvd (by decide : 0<4) e
    have o := (List.isChain_cons_cons.mp endp).1
    have low := lo x (by simp)
    interval_cases x <;> omega

theorem orient {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps,p.IsChain Edge) (outside : ¬Four n) :
    ∃ (y : ℕ) (xs u v : List ℕ), ps.Perm [3::y::xs,u,v] ∧
      (denominators n).Perm ((3::y::xs)++(u++v)) ∧
      (3::y::xs).IsChain Edge ∧ EndsEven (3::y::xs) ∧
      Clean n xs ∧ Clean n u ∧ Clean n v ∧ ¬3∣(y+1)/3 := by
  obtain ⟨_,pp,large,cop,bal,prod⟩ := inventory hn
  have data : Data (denominators n) := ⟨pp,large,cop,bal⟩
  have big : 3<(denominators n).length := by
    by_contra! small
    exact outside (Or.inl (prod ▸ tiny data small))
  have a := ThreeTerminal.binary_floor hn (fun h=>outside (Or.inl h))
  have b := one hn ps len perm chains outside
  have dy (z : ℕ) (zm : z∈denominators n) (d : 2∣z) : 16∣z := by
    rw [base Nat.prime_two zm d]
    exact pow_dvd_pow 2 a
  have ends (p : List ℕ) (m : p∈ps) : EndsEven p := by
    apply regular p 1
    intro x z e d
    have cp := (inverse_edge hn big ps perm chains m e).1
    exact (by decide : ¬Nat.Coprime 2 2)
      ((cp.coprime_dvd_left d).coprime_dvd_right (dvd_mul_right _ _))
  have pr : Nat.Prime 3 := by decide
  have three : 3∈denominators n := by
    have dvd : 3^n.factorization 3∣n := Nat.ordProj_dvd n 3
    rw [b,pow_one] at dvd
    exact PhysicalPrimePowerInventory.mem_iff.mpr
      ⟨3,Nat.mem_primeFactors.mpr ⟨pr,dvd,hn.2.ne'⟩,by rw [b,pow_one]⟩
  obtain ⟨p,pm,inside⟩ := List.mem_flatten.mp (perm.mem_iff.mp three)
  obtain ⟨tail,rfl⟩ := head (chains p pm) (ends p pm)
    (fun z zm => large _ (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨p,pm,zm⟩))) inside
  cases tail with
  | nil =>
    exact ((ThreeTerminal.exponent hn ps len perm chains outside).2.1
      (List.dvd_prod (List.mem_map.mpr ⟨[3],pm,rfl⟩))).elim
  | cons y xs =>
    have path := chains _ pm
    have full : 3^n.factorization 3∣y+1 := by rw [b,pow_one]; exact (List.isChain_cons_cons.mp path).1
    have nod := (OddThree.three_eq hn big ps len perm chains outside pm (h:=3) (y:=y)
      (by simp [links]) (List.isChain_cons_cons.mp path).1).2.2
    have move := List.perm_cons_erase pm
    have length := move.length_eq
    rw [len] at length
    generalize e : ps.erase (3::y::xs)=rest at move length
    obtain _|⟨u,rest⟩ := rest
    · simp at length
    obtain _|⟨v,rest⟩ := rest
    · simp at length
    have nil : rest=[] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at length
      omega
    subst rest
    have ord : (denominators n).Perm ((3::y::xs)++(u++v)) := by simpa using perm.trans move.flatten
    have ym := ord.mem_iff.mpr (show y∈(3::y::xs)++(u++v) by simp)
    have nodup : (3::y::(xs++(u++v))).Nodup := (data.perm ord).nodup
    have clean (l : List ℕ) (chain : l.IsChain Edge) (ep : EndsEven l)
        (sub : ∀ z∈l, z∈xs++(u++v)) : Clean n l := by
      have orig (z : ℕ) (m : z∈l) : z∈denominators n :=
        ord.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub z m)))
      refine ⟨chain,ep,orig,fun z m=>large z (orig z m),fun z m=>dy z (orig z m),?_⟩
      intro z m
      have no : ¬3∣z := by
        intro d
        have eq := base pr (orig z m) d
        rw [b,pow_one] at eq
        exact (List.nodup_cons.mp nodup).1 (List.mem_cons_of_mem _ (eq ▸ sub z m))
      have next : ¬3∣z+1 := by
        intro d
        have eq := unique hn pr (by decide) ym (orig z m) full d
        exact (List.nodup_cons.mp (List.nodup_cons.mp nodup).2).1 (eq ▸ sub z m)
      omega
    have um := move.mem_iff.mpr (show u∈[3::y::xs,u,v] by simp)
    have vm := move.mem_iff.mpr (show v∈[3::y::xs,u,v] by simp)
    exact ⟨y,xs,u,v,move,ord,path,ends _ pm,
      clean xs path.tail.tail (ends _ pm).tail.tail (fun z m => by simp [m]),
      clean u (chains _ um) (ends _ um) (fun z m => by simp [m]),
      clean v (chains _ vm) (ends _ vm) (fun z m => by simp [m]),nod⟩

theorem successor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps,p.IsChain Edge) (outside : ¬Four n) :
    ∀ y∈denominators n, 3∣y+1 → y=5 ∨ (y=11 ∧ 7∈denominators n ∧ 13∈denominators n) := by
  obtain ⟨y,xs,u,v,_,ord,path,en,cx,cu,cv,nod⟩ := orient hn ps len perm chains outside
  have ym := ord.mem_iff.mpr (show y∈(3::y::xs)++(u++v) by simp)
  have b := one hn ps len perm chains outside
  have full : 3^n.factorization 3∣y+1 := by rw [b,pow_one]; exact (List.isChain_cons_cons.mp path).1
  intro z zm zd
  rw [unique hn (by decide) (by decide) ym zm full zd]
  obtain ⟨_,pp,large,cop,bal,_⟩ := inventory hn
  have data := (show Data (denominators n) from ⟨pp,large,cop,bal⟩).perm ord
  have dy (d : 2∣y) : 16∣y := by
    rw [base Nat.prime_two ym d]
    exact pow_dvd_pow 2 (ThreeTerminal.binary_floor hn (fun h=>outside (Or.inl h)))
  have eq : mass (3::y::xs)*mass (u++v)=2 := by
    rw [←mass_eq data]
    simp only [mass,List.map_append,List.prod_append]
  obtain ⟨cap,high⟩ := pair hn cu cv (List.pairwise_append.mp data.cop).2.1
  rcases branch hn path en ym dy nod cx with done|⟨eleven,le⟩|low
  · exact Or.inl done
  · right
    have gt : 21/16 ≤ mass (u++v) := by
      have h := mul_le_mul_of_nonneg_right le (nonneg (u++v))
      rw [eq] at h
      linarith
    obtain ⟨s,t⟩ := high gt
    exact ⟨eleven,ord.mem_iff.mpr (List.mem_append.mpr (Or.inr s)),
       ord.mem_iff.mpr (List.mem_append.mpr (Or.inr t))⟩
  have h := mul_le_mul low cap (nonneg _) (by norm_num)
  rw [eq] at h
  norm_num at h

end ResiduePair

/- A residual three-path Euler identity with a common physical terminal budget. -/
namespace ThreeVerifier
open ChainCover PathReconstruction PathQuotientBudget

structure Line (D h : ℕ) (xs : List ℕ) : Prop where
  positive : 1≤h
  path : (h::xs).IsChain Edge
  asc : xs.Pairwise (·<·)
  lock : ∀ x y, (x,y)∈links h xs → x.Coprime D

structure Front (D A B T S last p q r : ℕ) (u v w : List ℕ) : Prop where
  small : D.primeFactors.card≤3
  nz : D≠0
  even : 2∣D
  positive : 0<A
  threshold : 5≤last
  spent : S.Coprime D
  ledger : D=T*((quotients p u).prod*((quotients q v).prod*(quotients r w).prod))
  first : Line D p u
  second : Line D q v
  third : Line D r w
  balance : (A:ℚ)*mass (u++(v++w))=2*B
  pair : (u++(v++w)).Pairwise Nat.Coprime
  valid : ∀ y∈u++(v++w), last<y ∧ y%3=1 ∧ IsPrimePow y ∧ B.Coprime y

variable {D A B T S last p q r y : ℕ} {u v w : List ℕ}

theorem Front.rotate (f : Front D A B T S last p q r u v w) :
    Front D A B T S last q r p v w u := by
  have pm : (u++(v++w)).Perm (v++(w++u)) := by
    rw [←List.append_assoc v w u]
    exact List.perm_append_comm
  refine ⟨f.small,f.nz,f.even,f.positive,f.threshold,f.spent,?_,f.second,f.third,f.first,?_,
    (pm.pairwise_iff (fun h=>Nat.Coprime.symm h)).mp f.pair,
    fun z m => f.valid z (pm.mem_iff.mpr m)⟩
  · exact f.ledger.trans (by ac_rfl)
  · rw [show mass (v++(w++u))=mass (u++(v++w)) from (pm.map factor).prod_eq.symm]
    exact f.balance

theorem Front.large (f : Front D A B T S last p q r u v w) : ∀ z∈u++(v++w), 2≤z :=
  fun z m => by have := (f.valid z m).1; have := f.threshold; omega

theorem Front.less (f : Front D A B T S last p q r (y::u) v w) : A<2*B := by
  have more : (A:ℚ)<2*B := by
    rw [←f.balance]
    simpa using mul_lt_mul_of_pos_left (ChainCover.mass_strict (ys:=u++(v++w)) f.large)
      (show 0<(A:ℚ) by exact_mod_cast f.positive)
  exact_mod_cast more

theorem Front.weak (f : Front D A B T S last p q r u v w) : A≤2*B := by
  have h : (A:ℚ)≤2*B := by
    rw [←f.balance]
    simpa using mul_le_mul_of_nonneg_left (ChainCover.mass_one _ f.large) (by positivity : 0≤(A:ℚ))
  exact_mod_cast h

theorem Front.budget (f : Front D A B T S last p q r u v w) :
    (A/(A.gcd (2*B))).Coprime B :=
  TwoPathClassification.prefix_budget f.positive f.large (fun z m => (f.valid z m).2.2.2) f.balance

theorem Front.paid (f : Front D A B T S last p q r u v w) : T∣D :=
  ⟨_,f.ledger⟩

theorem Front.pop (f : Front D A B T S last p q r (y::u) v w) :
    Front D (A*(y+1)) (B*y) (T*((y+1)/p)) (S*p) last y q r u v w := by
  have ym : y∈(y::u)++(v++w) := by simp
  have yp := f.large y ym
  have payment := f.first.lock p y (by simp [links])
  have ledger : D=T*((y+1)/p*(quotients y u).prod*
      ((quotients q v).prod*(quotients r w).prod)) := f.ledger
  refine ⟨f.small,f.nz,f.even,Nat.mul_pos f.positive (Nat.succ_pos _),f.threshold,
    f.spent.mul_left payment,ledger.trans (by ac_rfl),?_,f.second,f.third,?_,
    (List.pairwise_cons.mp f.pair).2,?_⟩
  · exact ⟨by omega,f.first.path.tail,(List.pairwise_cons.mp f.first.asc).2,
      fun x z e => f.first.lock x z (List.mem_cons_of_mem _ e)⟩
  · have balance : (A:ℚ)*(factor y*mass (u++(v++w)))=2*B := f.balance
    have pos : (0:ℚ)<y := by exact_mod_cast (by omega : 0<y)
    dsimp [factor] at balance
    push_cast
    field_simp at balance
    linarith
  · intro z m
    obtain ⟨lo,res,pow,cp⟩ := f.valid z (List.mem_cons_of_mem _ m)
    exact ⟨lo,res,pow,cp.mul_left ((List.pairwise_cons.mp f.pair).1 z m)⟩

theorem Front.advance (f : Front D A B T S last p q r (y::u) v w)
    (low : ∀ z∈v++w, y<z) :
    Front D (A*(y+1)) (B*y) (T*((y+1)/p)) (S*p) y y q r u v w := by
  have step := f.pop
  have yl := (f.valid y (by simp)).1
  refine ⟨step.small,step.nz,step.even,step.positive,f.threshold.trans yl.le,step.spent,
    step.ledger,step.first,step.second,step.third,step.balance,step.pair,?_⟩
  intro z m
  refine ⟨?_,(step.valid z m).2⟩
  exact (List.mem_append.mp m).elim ((List.pairwise_cons.mp f.first.asc).1 z) (low z)

def feasible (A B a b c : ℕ) : Bool :=
  2*B*(a-1)*(b-1)*(c-1) ≤ A*(a+1)*(b+1)*(c+1)

private theorem cap {m : ℕ} (line : Line D p u) (mp : 2 ≤ m)
    (lo : ∀ z∈u, m≤z) : mass u * ((m:ℚ)-1) ≤ (m:ℚ)+1 := by
  have high : (2:ℚ) ≤ m := by exact_mod_cast mp
  cases u with
  | nil => simp [mass]; linarith
  | cons x xs =>
    exact (le_div_iff₀ (by linarith : 0<(m:ℚ)-1)).mp
      (ThreeTerminal.top mp (lo x (by simp)) line.asc line.path.tail)

theorem Front.feasible {a b c : ℕ} (f : Front D A B T S last p q r u v w)
    (ap : 2≤a) (bp : 2≤b) (cp : 2≤c)
    (ua : ∀ z∈u, a≤z) (vb : ∀ z∈v, b≤z) (wc : ∀ z∈w, c≤z) :
    feasible A B a b c=true := by
  have ha : (2:ℚ)≤a := by exact_mod_cast ap
  have hb : (2:ℚ)≤b := by exact_mod_cast bp
  have hc : (2:ℚ)≤c := by exact_mod_cast cp
  have nn (xs : List ℕ) (x : ℕ) (xp : (2:ℚ)≤x) : 0 ≤ mass xs*((x:ℚ)-1) :=
    mul_nonneg (ResiduePair.nonneg _) (by linarith)
  have first := mul_le_mul (cap f.first ap ua) (cap f.second bp vb)
    (nn v _ hb) (by positivity)
  have all := mul_le_mul first (cap f.third cp wc) (nn w _ hc) (by positivity)
  have eq : (A:ℚ)*(mass u*(mass v*mass w))=2*B := by
    simpa only [mass,List.map_append,List.prod_append] using f.balance
  have bound : 2*(B:ℚ)*((a:ℚ)-1)*((b:ℚ)-1)*((c:ℚ)-1)≤
      (A:ℚ)*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1) := by
    rw [←eq]
    calc
      _ = (A:ℚ)*(mass u*((a:ℚ)-1)*(mass v*((b:ℚ)-1))*(mass w*((c:ℚ)-1))) := by ring
      _ ≤ (A:ℚ)*(((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1)) :=
        mul_le_mul_of_nonneg_left all (by positivity)
      _ = _ := by ring
  simp only [ThreeVerifier.feasible,decide_eq_true_eq]
  exact_mod_cast (show 2*(B:ℚ)*((a-1:ℕ):ℚ)*((b-1:ℕ):ℚ)*((c-1:ℕ):ℚ)≤
      (A:ℚ)*((a:ℚ)+1)*((b:ℚ)+1)*((c:ℚ)+1) by
    rw [Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b),Nat.cast_sub (by omega : 1≤c)]
    simpa using bound)

end ThreeVerifier

/- Recover the initial state of the checker from an actual three-path cover. -/
namespace ThreeVerifier
open ChainCover PathReconstruction PathQuotientBudget
open PhysicalPrimePowerInventory ThreePathGap UnorderedChain TwoPathUnordered

private theorem asc {n : ℕ} {xs : List ℕ} (c : ResiduePair.Clean n xs) :
    xs.Pairwise (·<·) := by
  apply List.isChain_iff_pairwise.mp
  induction xs with
  | nil => exact List.IsChain.nil
  | cons x xs ih =>
    cases xs with
    | nil => exact List.IsChain.singleton _
    | cons y ys =>
      have e : x∣y+1 := (List.isChain_cons_cons.mp c.chain).1
      have le := Nat.le_of_dvd (Nat.succ_pos y) e
      have rx := c.residue x (by simp)
      have ry := c.residue y (by simp)
      have ne : x≠y := by
        intro eq
        rw [←eq] at e
        have one := Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl _)).mp e)
        have lo := c.low x (by simp)
        omega
      exact List.isChain_cons_cons.mpr ⟨by omega,ih c.rest⟩

private theorem support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (big : 3<(denominators n).length) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (paths : ∀ p∈ps,p.IsChain Edge) :
    let D := 2*(ps.map (terminal 1)).prod
    D≠0 ∧ D.primeFactors.card≤3 := by
  let ends := ps.map (terminal 1)
  have data := inventory hn
  have ep : ends.prod≠0 := by
    have mass := PathReconstruction.cover_input_mass ps
    rw [←perm.prod_eq,data.2.2.2.2.2] at mass
    exact fun z => hn.2.ne' (by dsimp [ends] at z; rw [z,mul_zero] at mass; exact mass.symm)
  have spec (x : ℕ) (m : x∈ends) : x=1 ∨ IsPrimePow x := by
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp m
    exact (PathQuotientBudget.terminal_mem 1 p).imp_right (fun t =>
      data.2.1 _ (perm.mem_iff.mpr (List.mem_flatten.mpr ⟨p,pm,t⟩)))
  have card := PathQuotientBudget.support_bound ends spec
  have eq : ends.length=3 := by simp [ends,len]
  have two : 2∣ends.prod := (dvd_pow_self 2 (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (PhysicalSourceFlow.dyadic hn big)).ne').trans
    (List.dvd_prod (sharp_binary hn big ps perm paths).1)
  refine ⟨Nat.mul_ne_zero (by decide) ep,?_⟩
  change (2*ends.prod).primeFactors.card≤3
  rw [Nat.primeFactors_mul (by decide) ep,show (2:ℕ).primeFactors={2} by decide +kernel,
    Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,ep⟩))]
  omega

theorem initial {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps,p.IsChain Edge) (outside : ¬Four n) :
    ∃ (y D : ℕ) (xs u v : List ℕ),
      Front D (4*(y+1)) (3*y) (4*((y+1)/3)) 3 5 y 1 1 xs u v ∧
      n=(3*y)*(xs++(u++v)).prod ∧
      (y=5 ∨ (y=11 ∧ 7∈u++v ∧ 13∈u++v)) := by
  obtain ⟨y,xs,u,v,_,ord,path,endp,cx,cu,cv,nod⟩ := ResiduePair.orient hn ps len perm chains outside
  let paths := [3::y::xs,u,v]
  let D := 2*(paths.map (terminal 1)).prod
  obtain ⟨_,pp,large,cop,bal,prod⟩ := inventory hn
  have data : Data (denominators n) := ⟨pp,large,cop,bal⟩
  have big : 3<(denominators n).length := by
    by_contra! small
    exact outside (Or.inl (prod ▸ tiny data small))
  have perm' : (denominators n).Perm paths.flatten := by simpa [paths] using ord
  have good : ∀ z∈paths,z.IsChain Edge := by
    simpa [paths] using And.intro path (And.intro cu.chain cv.chain)
  obtain ⟨nz,small⟩ := support hn big paths rfl perm' good
  have ym := ord.mem_iff.mpr (show y∈(3::y::xs)++(u++v) by simp)
  have yp := large _ ym
  have locks (p) (pm : p∈paths) (a b) (e : (a,b)∈links 1 p) : a.Coprime D :=
    (inverse_edge hn big paths perm' good pm e).1
  have lock3 := locks (3::y::xs) (by simp [paths]) 3 y (by simp [links])
  have lx : Line D y xs :=
    ⟨by omega,path.tail,asc cx,fun a b e=>locks (3::y::xs) (by simp [paths]) a b
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))⟩
  have lu : Line D 1 u := ⟨le_rfl,PathQuotientBudget.start cu.chain,asc cu,
    locks u (by simp [paths])⟩
  have lv : Line D 1 v := ⟨le_rfl,PathQuotientBudget.start cv.chain,asc cv,
    locks v (by simp [paths])⟩
  have ledger : D=4*((y+1)/3)*((quotients y xs).prod*
      ((quotients 1 u).prod*(quotients 1 v).prod)) := by
    exact (physical_budget hn paths perm' good).symm.trans (by
      simp only [paths,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,quotients,
        Nat.div_one,mul_one,mul_assoc])
  have d : Data (3::y::(xs++(u++v))) := data.perm ord
  have full : (4*(y+1:ℕ):ℚ)*mass (xs++(u++v))=2*((3*y:ℕ):ℚ) := by
    have eq : factor 3 * (factor y * mass (xs++(u++v)))=2 := mass_eq d
    have pos : (0:ℚ)<y := by exact_mod_cast (by omega : 0<y)
    unfold factor at eq
    push_cast at *
    field_simp at eq
    linarith
  obtain ⟨three,rest⟩ := List.pairwise_cons.mp d.cop
  obtain ⟨yc,pairs⟩ := List.pairwise_cons.mp rest
  have front : Front D (4*(y+1)) (3*y) (4*((y+1)/3)) 3 5 y 1 1 xs u v := by
    refine ⟨small,nz,dvd_mul_right _ _,by positivity,le_rfl,lock3,ledger,lx,lu,lv,?_,pairs,?_⟩
    · push_cast at full ⊢
      exact full
    intro z m
    have zm := ord.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    have res : z%3=1 := by
      simp only [List.mem_append] at m
      exact m.elim (cx.residue z) (fun t=>t.elim (cu.residue z) (cv.residue z))
    have dy : 2∣z → 16∣z := by
      simp only [List.mem_append] at m
      exact m.elim (cx.dyad z) (fun t=>t.elim (cu.dyad z) (cv.dyad z))
    have lo := large _ zm
    exact ⟨by omega,res,pp z zm,
      (three z (List.mem_cons_of_mem _ m)).mul_left (yc z m)⟩
  refine ⟨y,D,xs,u,v,front,?_,?_⟩
  · rw [←prod,ord.prod_eq]
    change 3*(y*(xs++(u++v)).prod)=_
    ring
  have branch := ResiduePair.branch hn path endp
    ym (fun dv => by
      rw [base Nat.prime_two ym dv]
      exact pow_dvd_pow 2 (ThreeTerminal.binary_floor hn (fun h=>outside (Or.inl h)))) nod cx
  have eq : mass (3::y::xs)*mass (u++v)=2 := by
    simpa only [mass,List.map_append,List.prod_append] using mass_eq (data.perm ord)
  obtain ⟨cap,high⟩ := ResiduePair.pair hn cu cv (List.pairwise_append.mp (data.perm ord).cop).2.1
  rcases branch with five|⟨eleven,le⟩|low
  · exact Or.inl five
  · refine Or.inr ⟨eleven,high ?_⟩
    have h := mul_le_mul_of_nonneg_right le (ResiduePair.nonneg (u++v))
    rw [eq] at h
    linarith
  have h := mul_le_mul low cap (ResiduePair.nonneg _) (by norm_num)
  rw [eq] at h
  norm_num at h

end ThreeVerifier

namespace ThreeVerifier
open ChainCover
variable {D A B T S last p q r y : ℕ} {u v w : List ℕ}

private theorem front_min (f : Front D A B T S last p q r u v w)
    (ym : y∈u) (low : ∀ z∈u++(v++w), y≤z) :
    (∃ xs, u=y::xs) ∧ ∀ z∈v++w, y<z := by
  have tail : ∀ z∈v++w, y<z := by
    intro z m
    refine lt_of_le_of_ne (low z (List.mem_append.mpr (Or.inr m))) ?_
    intro eq
    have cp := (List.pairwise_append.mp f.pair).2.2 y ym z m
    subst z
    rw [Nat.coprime_self] at cp
    have := f.large y (List.mem_append.mpr (Or.inl ym))
    omega
  refine ⟨?_,tail⟩
  cases u with
  | nil => simp at ym
  | cons x xs =>
    rcases List.mem_cons.mp ym with rfl|m
    · exact ⟨xs,rfl⟩
    exact ((low x (by simp)).not_gt ((List.pairwise_cons.mp f.first.asc).1 y m)).elim

end ThreeVerifier

/- The full unrestricted physical three-path classification from three initial checks. -/
namespace ThreeVerifier
open ChainCover PhysicalPrimePowerInventory UnorderedChain TwoPathUnordered

variable {D A B T S last p q r : ℕ} {xs u v : List ℕ}

theorem Front.flip (f : Front D A B T S last p q r xs u v) :
    Front D A B T S last p r q xs v u := by
  have pm : (xs++(u++v)).Perm (xs++(v++u)) := List.Perm.append_left _ List.perm_append_comm
  refine ⟨f.small,f.nz,f.even,f.positive,f.threshold,f.spent,?_,f.first,f.third,f.second,?_,
    (pm.pairwise_iff (fun h=>Nat.Coprime.symm h)).mp f.pair,
    fun z m => f.valid z (pm.mem_iff.mpr m)⟩
  · exact f.ledger.trans (by ac_rfl)
  · rw [show mass (xs++(v++u))=mass (xs++(u++v)) from (pm.map factor).prod_eq.symm]
    exact f.balance

theorem Front.low13 (f : Front D A B T S 7 p q r xs u v) :
    ∀ z∈xs++(u++v), 13≤z := by
  intro z m
  obtain ⟨lo,res,pow,_⟩ := f.valid z m
  have ne := (ThreeTerminal.small_prime_power pow).2.1
  omega

def Closed (A B T S last p q r : ℕ) : Prop :=
  ∀ {D : ℕ} {xs u v : List ℕ}, Front D A B T S last p q r xs u v →
    B*(xs++(u++v)).prod=87360

end ThreeVerifier

/- Direct elimination when the exact powers 7 and 13 start different paths. -/
namespace ThreeVerifier
open ChainCover PathReconstruction
open PhysicalPrimePowerInventory

private theorem first_bound {D A B T S last p q r y : ℕ} {xs u v : List ℕ}
    (f : Front D A B T S last p q r xs u v)
    (h : ∀ z∈xs, p∣z+1 → y≤z) : ∀ z∈xs, y≤z := by
  cases xs with
  | nil => simp
  | cons x xs =>
    have le := h x (by simp) (List.isChain_cons_cons.mp f.first.path).1
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact le
    exact le.trans ((List.pairwise_cons.mp f.first.asc).1 _ m).le

theorem split_closed : Closed 5376 3003 1792 3 13 11 7 13 := by
  intro D xs u v f
  have nil : u=[] := by
    cases u with
    | nil => rfl
    | cons t ts =>
      have locked : 7∣D := (by decide : 7∣1792).trans f.paid
      exact ((by decide : ¬Nat.Coprime 7 7)
        ((f.second.lock 7 t (by simp [links])).coprime_dvd_right locked)).elim
  subst u
  have low (z : ℕ) (m : z∈xs) : 43≤z :=
    first_bound (y:=43) f (fun t tm dv => by
      obtain ⟨lo,res,_,_⟩ := f.valid t (by simp [tm])
      omega) z m
  by_cases early : ∃ ws, v=25::ws
  · obtain ⟨ws,rfl⟩ := early
    have child := f.rotate.rotate.pop
    have follow : ∀ z∈ws, 124≤z := by
      apply first_bound child
      intro z m dv
      obtain ⟨lo,res,_,cop⟩ := child.valid z (by simp [m])
      have ne : z≠49 := by rintro rfl; exact (by decide : ¬Nat.Coprime (3003*25) 49) cop
      omega
    have impossible := child.feasible (by decide : 2≤124) (by decide : 2≤43)
      (by decide : 2≤1000) follow low (by simp)
    exact ((by decide : feasible (5376*26) (3003*25) 124 43 1000≠true) impossible).elim
  have later : ∀ z∈v, 64≤z := by
    cases v with
    | nil => simp
    | cons z zs =>
      have dv : 13∣z+1 := (List.isChain_cons_cons.mp f.third.path).1
      obtain ⟨lo,res,_,_⟩ := f.valid z (by simp)
      have ne : z≠25 := by rintro rfl; exact early ⟨_,rfl⟩
      have bound : 64≤z := by omega
      intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact bound
      exact bound.trans ((List.pairwise_cons.mp f.third.asc).1 t m).le
  have impossible := f.feasible (by decide : 2≤43) (by decide : 2≤1000)
    (by decide : 2≤64) low (by simp) later
  exact ((by decide : feasible 5376 3003 43 1000 64≠true) impossible).elim

end ThreeVerifier

/- Two explicit residual Euler equations for all physical three-path covers. -/
namespace ThreeVerifier
open ChainCover PhysicalPrimePowerInventory UnorderedChain TwoPathUnordered

def Residual (A B last p q r n : ℕ) : Prop :=
  ∃ xs u v : List ℕ, n=B*(xs++(u++v)).prod ∧
    A*((xs++(u++v)).map (·+1)).prod=2*n ∧
    (xs++(u++v)).Pairwise Nat.Coprime ∧
    (∀ z∈xs++(u++v), last<z ∧ z%3=1 ∧ IsPrimePow z ∧ B.Coprime z) ∧
    (p::xs).IsChain Edge ∧ (q::u).IsChain Edge ∧ (r::v).IsChain Edge ∧
    xs.Pairwise (·<·) ∧ u.Pairwise (·<·) ∧ v.Pairwise (·<·)

variable {D A B T S last p q r n : ℕ} {xs u v : List ℕ}

theorem Front.residual (f : Front D A B T S last p q r xs u v)
    (eq : n=B*(xs++(u++v)).prod) : Residual A B last p q r n := by
  refine ⟨xs,u,v,eq,?_,f.pair,f.valid,f.first.path,f.second.path,f.third.path,
    f.first.asc,f.second.asc,f.third.asc⟩
  have e := congrArg (fun z : ℚ => z * ((xs++(u++v)).prod:ℚ)) f.balance
  rw [mul_assoc,ChainCover.mass_scaled _ f.large,mul_assoc] at e
  rw [eq]
  exact_mod_cast e

private theorem joined (f : Front D 48 33 16 3 5 11 1 1 xs u v)
    (eq : n=33*(xs++(u++v)).prod) (outside : ¬Four n)
    (seven : 7∈u) (thirteen : 13∈u++v) : Residual 5376 3003 13 11 13 1 n := by
  have low (z : ℕ) (m : z∈u++(v++xs)) : 7≤z := by
    obtain ⟨lo,res,_,_⟩ := f.rotate.valid z m
    omega
  obtain ⟨⟨us,rfl⟩,tail⟩ := ThreeVerifier.front_min f.rotate seven low
  have child : Front D 384 231 128 3 7 11 7 1 xs us v :=
    (f.rotate.advance tail).rotate.rotate
  simp only [List.cons_append,List.mem_cons,show (13:ℕ)≠7 by decide,false_or,List.mem_append] at thirteen
  rcases thirteen with um|vm
  · obtain ⟨⟨ws,rfl⟩,rem⟩ := ThreeVerifier.front_min child.rotate um child.rotate.low13
    have final : Front D 5376 3003 256 21 13 11 13 1 xs ws v :=
      (child.rotate.advance rem).rotate.rotate
    apply final.residual
    rw [eq]
    simp only [List.prod_append,List.prod_cons]
    ring
  · obtain ⟨⟨ws,rfl⟩,rem⟩ :=
      ThreeVerifier.front_min child.rotate.rotate vm child.rotate.rotate.low13
    have final : Front D 5376 3003 1792 3 13 11 7 13 xs us ws :=
      (child.rotate.rotate.advance rem).rotate
    have done := split_closed final
    exfalso
    apply outside
    right
    rw [eq]
    simp only [List.prod_append,List.prod_cons] at done ⊢
    linear_combination done

theorem seeds (hn : Erdos1052.IsUnitaryPerfect n) (ps : List (List ℕ))
    (len : ps.length=3) (perm : (denominators n).Perm ps.flatten)
    (chains : ∀ p∈ps,p.IsChain Edge) (outside : ¬Four n) :
    Residual 24 15 5 5 1 1 n ∨ Residual 5376 3003 13 11 13 1 n := by
  obtain ⟨y,D,xs,u,v,f,e,ways⟩ := initial hn ps len perm chains outside
  rcases ways with rfl|⟨rfl,seven,thirteen⟩
  · exact Or.inl (f.residual e)
  right
  rcases List.mem_append.mp seven with m|m
  · exact joined f e outside m thirteen
  have swap : n=33*(xs++(v++u)).prod := by
    rw [e]
    simp only [List.prod_append]
    ring
  exact joined f.flip swap outside m (List.perm_append_comm.mem_iff.mp thirteen)

end ThreeVerifier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn outside ps len perm chains
  exact ThreeVerifier.seeds hn ps len perm chains outside
