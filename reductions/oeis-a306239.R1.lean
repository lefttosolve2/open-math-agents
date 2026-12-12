import OMAStatements.S_oeis_a306239

/-! Z.-W. Sun, A306239. Restricted and unrestricted cube-pair
searches share the same ordered-pentagonal discriminant.
The finite sieve uses our two-channel method from A262827. -/
namespace OMA.R_oeis_a306239_R1
open OMA.S_oeis_a306239

def H1 : Prop := ∀ n : ℕ, 1000000 < n →
  let hit := fun (u : ℕ × ℕ × ℕ) =>
    let (x,y,S) := u
    x ≤ y ∧ ∃ t : ℕ, t ≤ S ∧ t%2=S%2 ∧
      4*n+2*S = 4*(x^3+y^3)+3*(S^2+t^2)
  ∃ u, hit u ∧ (IsSquare u.1 ∨ IsSquare u.2.1)

def H2 : Prop := ∀ n : ℕ, 1000000 < n →
  let hit := fun (u : ℕ × ℕ × ℕ) =>
    let (x,y,S) := u
    x ≤ y ∧ ∃ t : ℕ, t ≤ S ∧ t%2=S%2 ∧
      4*n+2*S = 4*(x^3+y^3)+3*(S^2+t^2)
  ∀ u, hit u → (IsSquare u.1 ∨ IsSquare u.2.1) → ∃ v, v ≠ u ∧ hit v

lemma pent (x : ℕ) : 2*pen x+x=3*x^2 := by
  unfold pen
  have ev : x*(3*x-1)%2=0 := by
    rw [Nat.mul_mod]
    by_cases h : x%2=0
    · rw [h];simp
    · have t : (3*x-1)%2=0 := by omega
      rw [t];simp
  have h : x*(3*x-1)+x=3*x^2 := by
    cases x with
    | zero => decide
    | succ n =>
      rw [show 3*(n+1)-1=3*n+2 by omega]
      ring
  omega

lemma low (x : ℕ) : x ≤ pen x := by
  have := pent x
  have := Nat.le_self_pow (by decide : 2 ≠ 0) x
  omega

lemma bounded (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have b := Set.finite_Iic n
  refine (b.prod (b.prod (b.prod b))).subset ?_
  rintro ⟨x,y,z,w⟩ ⟨_,_,he⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  change x^3+y^3+pen z+pen w=n at he
  have := Nat.le_self_pow (by decide : 3 ≠ 0) x
  have := Nat.le_self_pow (by decide : 3 ≠ 0) y
  have := low z
  have := low w
  omega

lemma encode {n x y z w : ℕ} (p : P n x y z w) :
    (fun (u : ℕ × ℕ × ℕ) =>
    let (x,y,S) := u
    x ≤ y ∧ ∃ t : ℕ, t ≤ S ∧ t%2=S%2 ∧
      4*n+2*S = 4*(x^3+y^3)+3*(S^2+t^2)) (x,y,z+w) := by
  obtain ⟨h,g,e⟩ := p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g
  exact ⟨h,k,by omega,by omega,by nlinarith only [e,pent z,pent (z+k)]⟩

lemma decode {n x y S : ℕ} (p : (fun (u : ℕ × ℕ × ℕ) =>
    let (x,y,S) := u
    x ≤ y ∧ ∃ t : ℕ, t ≤ S ∧ t%2=S%2 ∧
      4*n+2*S = 4*(x^3+y^3)+3*(S^2+t^2)) (x,y,S)) :
    ∃ z w, P n x y z w ∧ z+w=S := by
  obtain ⟨h,t,l,r,e⟩ := p
  obtain ⟨i,rfl⟩ : ∃ i, S=2*i+t := ⟨(S-t)/2,by omega⟩
  refine ⟨i,i+t,⟨h,by omega,?_⟩,by omega⟩
  nlinarith only [e,pent i,pent (i+t)]

lemma twins (n : ℕ) :
    1 < a n ↔
    let good := fun (u : ℕ × ℕ × ℕ) =>
      let (x,y,S) := u
      x ≤ y ∧ ∃ t : ℕ, t ≤ S ∧ t%2=S%2 ∧
        4*n+2*S = 4*(x^3+y^3)+3*(S^2+t^2)
    ∃ u v, u ≠ v ∧ good u ∧ good v := by
  rw [a,Set.one_lt_ncard (bounded n)]
  constructor
  · rintro ⟨⟨x,y,z,w⟩,p,⟨i,j,k,l⟩,q,h⟩
    change P n x y z w at p
    change P n i j k l at q
    refine ⟨(x,y,z+w),(i,j,k+l),?_,encode p,encode q⟩
    intro eqn
    simp only [Prod.mk.injEq] at eqn
    obtain ⟨rfl,rfl,s⟩ := eqn
    have c := p.2.2
    have e := q.2.2
    have w₁ := p.2.1
    have w₂ := q.2.1
    have sum : z^2+w^2=k^2+l^2 := by
      have := pent z
      have := pent w
      have := pent k
      have := pent l
      omega
    have ss := congrArg (· ^ 2) s
    have h' : z=k := by nlinarith
    have h'' : w=l := by omega
    exact h (by rw [h',h''])
  · rintro ⟨⟨x,y,T⟩,⟨i,j,U⟩,ne,p,q⟩
    obtain ⟨z,w,h,ht⟩ := decode p
    obtain ⟨k,l,g,hu⟩ := decode q
    refine ⟨(x,y,z,w),h,(i,j,k,l),g,?_⟩
    intro eqn
    apply ne
    simp only [Prod.mk.injEq] at eqn ⊢
    omega


lemma restricted (n : ℕ) :
    (∃ x y z w : ℕ, x^6+y^3+pen z+pen w=n) ↔
    let hit := fun (u : ℕ × ℕ × ℕ) =>
      let (x,y,S) := u
      x ≤ y ∧ ∃ t : ℕ, t ≤ S ∧ t%2=S%2 ∧
        4*n+2*S = 4*(x^3+y^3)+3*(S^2+t^2)
    ∃ u, hit u ∧ (IsSquare u.1 ∨ IsSquare u.2.1) := by
  constructor
  · rintro ⟨x,y,z,w,h⟩
    obtain ⟨i,j,s,e⟩ : ∃ i j, i ≤ j ∧ pen i+pen j=pen z+pen w := by
      rcases le_total z w with p|p
      · exact ⟨z,w,p,rfl⟩
      · exact ⟨w,z,p,by omega⟩
    have a : (x*x)^3=x^6 := by ring
    rcases le_total (x*x) y with g|g
    · have p : P n (x*x) y i j := ⟨g,s,by omega⟩
      exact ⟨(x*x,y,i+j),encode p,Or.inl ⟨x,rfl⟩⟩
    · have p : P n y (x*x) i j := ⟨g,s,by omega⟩
      exact ⟨(y,x*x,i+j),encode p,Or.inr ⟨x,rfl⟩⟩
  · rintro ⟨⟨x,y,S⟩,p,h⟩
    obtain ⟨z,w,⟨_,_,e⟩,_⟩ := decode p
    change IsSquare x ∨ IsSquare y at h
    rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨i,y,z,w,by rw [←e];ring⟩
    · exact ⟨i,x,z,w,by rw [←e];ring⟩

lemma single (L : List ℕ) (n : ℕ)
    (h : (L.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0).testBit n) : n ∈ L := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact List.mem_cons_of_mem _ (ih h)
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have t := h.2
    rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at t
    exact List.mem_cons.mpr (Or.inl (by omega))

-- Two parallel channels count up to saturation at two. A cross term
-- is sound because the leading indices of different shifts are distinct.
lemma mix {α : Type} (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ)
    (R : ℕ → α → Prop) (W : ℕ → ℕ × α → Prop)
    (one : ∀ m, v.1.testBit m → ∃ b, R m b)
    (two : ∀ m, v.2.testBit m → ∃ b c, R m b ∧ R m c ∧ b ≠ c)
    (lift : ∀ i m b, R m b → W (f i + m) (i,b)) (hn : L.Nodup) (n : ℕ) :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    ((M f v L).1.testBit n → ∃ b, W n b ∧ b.1 ∈ L) ∧
    ((M f v L).2.testBit n → ∃ b c, W n b ∧ W n c ∧ b ≠ c) := by
  let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
  change ((M f v L).1.testBit n → _) ∧ ((M f v L).2.testBit n → _)
  induction L with
  | nil => simp [M]
  | cons i L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
    obtain ⟨left,right⟩ := ih nd
    let t := v.1 <<< f i
    let r := M f v L
    have hit (h : t.testBit n) : ∃ b, W n (i,b) := by
      simp only [t,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨b,g⟩ := one _ h.2
      exact ⟨b,by simpa only [show f i+(n-f i)=n by omega] using lift i _ b g⟩
    constructor
    · intro h
      change (r.1 ||| t).testBit n = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨b,g,j⟩ := left h
        exact ⟨b,g,List.mem_cons_of_mem _ j⟩
      obtain ⟨b,g⟩ := hit h
      exact ⟨(i,b),g,by simp⟩
    · intro h
      change ((r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t)).testBit n = true at h
      simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with (h|h)|⟨a,b⟩
      · exact right h
      · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨b,c,g,G,ne⟩ := two _ h.2
        have e : f i + (n-f i)=n := by omega
        exact ⟨(i,b),(i,c),by simpa only [e] using lift i _ b g,
          by simpa only [e] using lift i _ c G,fun h => ne (congrArg Prod.snd h)⟩
      · obtain ⟨z,g,j⟩ := left a
        obtain ⟨u,k⟩ := hit b
        exact ⟨z,(i,u),g,k,fun e => no (by simpa [e] using j)⟩

lemma getbit (b n m : ℕ) (h : n < m) (e : b % 2^m = 2^m-1) : b.testBit n := by
  have t := congrArg (fun k : ℕ => k.testBit n) e
  simpa [Nat.testBit_mod_two_pow,h] using t



theorem readShift (L : List ℕ) (v n : ℕ)
    (h : (L.foldr (fun i a => a ||| (v <<< i)) 0).testBit n) :
    ∃ i ∈ L, ∃ j, v.testBit j ∧ i+j=n := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,j,hj,e⟩ := ih h
      exact ⟨i,List.mem_cons_of_mem _ hi,j,hj,e⟩
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨x,by simp,n-x,h.2,by omega⟩


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma finite_masks :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    let sh := fun (L : List ℕ) (v : ℕ) => L.foldr (fun i r => r ||| (v <<< i)) 0
    let L := (List.range 820).map pen
    let v := sh L (sh L 1)
    let f := fun i : ℕ => (i/101)^3+(i/101+i%101)^3
    let u := M f (v,0) (List.range 505)
    let A := (List.range 3).map (fun i => i^6)
    let B := (List.range 101).map (fun j => j^3)
    let w := sh A (sh B v)
    let ex := sh [0,4,5,16,20,46] 1
    u.1 % 2^1000001 = 2^1000001-1 ∧ (u.2 ||| ex) % 2^1000001 = 2^1000001-1 ∧
      (w ||| (2^16)) % 2^1000001 = 2^1000001-1 := by
  decide +kernel

set_option maxRecDepth 6000 in
theorem finite_range (n : ℕ) (hn : n ≤ 1000000) :
    (0 < a n ∧ (a n=1 → n ∈ ({0,4,5,16,20,46} : Finset ℕ))) ∧
    (n ≠ 16 → ∃ x y z w : ℕ, x^6+y^3+pen z+pen w=n) := by
  let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
    L.foldr (fun i (r : ℕ × ℕ) =>
      let t := v.1 <<< f i
      (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
  let sh := fun (L : List ℕ) (v : ℕ) => L.foldr (fun i r => r ||| (v <<< i)) 0
  let L := (List.range 820).map pen
  let v := sh L (sh L 1)
  let f := fun i : ℕ => (i/101)^3+(i/101+i%101)^3
  let u := M f (v,0) (List.range 505)
  let A := (List.range 3).map (fun i => i^6)
  let B := (List.range 101).map (fun j => j^3)
  let w := sh A (sh B v)
  let ex := sh [0,4,5,16,20,46] 1
  have masks : u.1 % 2^1000001 = 2^1000001-1 ∧ (u.2 ||| ex) % 2^1000001 = 2^1000001-1 ∧
      (w ||| (2^16)) % 2^1000001 = 2^1000001-1 := finite_masks
  let R := fun (n : ℕ) (t : ℕ × ℕ) => t.1 ≤ t.2 ∧ pen t.1 + pen t.2=n
  have one (m : ℕ) (h : v.testBit m) : ∃ t, R m t := by
    dsimp only [v,sh] at h
    obtain ⟨i,hi,j,hj,e⟩ := readShift L _ m h
    have hj' := single L j hj
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hj'
    rcases le_total p q with a|a
    · exact ⟨(p,q),a,e⟩
    · exact ⟨(q,p),a,(add_comm _ _).trans e⟩
  let C := fun (t : ℕ × ℕ × ℕ) => (t.1/101,t.1/101+t.1%101,t.2.1,t.2.2)
  have inj : Function.Injective C := by
    rintro ⟨i,p,q⟩ ⟨j,r,s⟩ e
    simp only [C,Prod.mk.injEq] at e ⊢
    omega
  let Q := fun (n : ℕ) (t : ℕ × ℕ × ℕ) => C t ∈ {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hu : (u.1.testBit n → ∃ b, Q n b ∧ b.1 ∈ List.range 505) ∧
      (u.2.testBit n → ∃ b c, Q n b ∧ Q n c ∧ b ≠ c) := by
    refine mix f (v,0) (List.range 505) R Q one (by simp) ?_ List.nodup_range n
    rintro i m ⟨p,q⟩ h
    change p ≤ q ∧ pen p+pen q=m at h
    change P (f i+m) (i/101) (i/101+i%101) p q
    exact ⟨by omega,h.1,by dsimp [f];omega⟩
  obtain ⟨b,h,_⟩ := hu.1 (getbit _ n _ (by omega) masks.1)
  refine ⟨⟨(Set.ncard_pos (bounded n)).mpr ⟨C b,h⟩,?_⟩,?_⟩
  · intro eq
    have t := getbit _ n _ (by omega) masks.2.1
    rw [Nat.testBit_or,Bool.or_eq_true] at t
    rcases t with t|t
    · obtain ⟨b,c,g,k,ne⟩ := hu.2 t
      have h : 1 < a n := (Set.one_lt_ncard (bounded n)).mpr ⟨C b,g,C c,k,inj.ne ne⟩
      omega
    · have h := single [0,4,5,16,20,46] n t
      simpa using h
  · intro ne
    have t := getbit _ n _ (by omega) masks.2.2
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at t
    have k := t.resolve_right (Ne.symm ne)
    dsimp only [w,sh] at k
    obtain ⟨i,hi,j,hj,e⟩ := readShift A _ n k
    obtain ⟨l,hl,m,hm,g⟩ := readShift B _ j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨⟨p,q⟩,_,eq⟩ := one m hm
    exact ⟨x,y,p,q,by dsimp only at e g eq;omega⟩

lemma size (n : ℕ) (h : n ∈ ({0,4,5,16,20,46} : Finset ℕ)) : n ≤ 46 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  omega


lemma audit : ∃ L : List (ℕ × ℕ × ℕ × ℕ × ℕ),
    L.map Prod.fst=[0,4,5,16,20,46] ∧
    ∀ u ∈ L, ∀ x y : Fin 4, ∀ z w : Fin 7,
      x.val ≤ y.val → z.val ≤ w.val → x.val^3+y.val^3+pen z.val+pen w.val=u.1 →
      (x.val,y.val,z.val,w.val) = u.2 := by
  refine ⟨[(0,0,0,0,0),(4,1,1,1,1),(5,0,0,0,2),(16,2,2,0,0),(20,0,2,0,3),(46,1,1,4,4)],rfl,?_⟩
  decide +kernel

theorem listed_singletons (n : ℕ) (h : n ∈ ({0,4,5,16,20,46} : Finset ℕ)) : a n=1 := by
  have hi := size n h
  have pos := (finite_range n (by omega)).1.1
  obtain ⟨L,k,g⟩ := audit
  have m : n ∈ L.map Prod.fst := by rw [k];simpa using h
  obtain ⟨⟨j,v⟩,mem,t⟩ := List.mem_map.mp m
  change j=n at t
  subst j
  have same (x y z w : ℕ) (p : P n x y z w) : (x,y,z,w)=v := by
    obtain ⟨l,u,e⟩ := p
    have hy : y < 4 := by
      by_contra bad
      have := Nat.pow_le_pow_left (by omega : 4 ≤ y) 3
      omega
    have hw : w < 7 := by
      have := pent w
      have := Nat.le_self_pow (by decide : 2 ≠ 0) w
      by_contra bad
      have := Nat.pow_le_pow_left (by omega : 7 ≤ w) 2
      omega
    exact g (n,v) mem ⟨x,by omega⟩ ⟨y,hy⟩ ⟨z,by omega⟩ ⟨w,hw⟩ l u e
  have up : a n ≤ 1 := by
    apply (Set.ncard_le_one (bounded n)).mpr
    rintro ⟨x,y,z,w⟩ p ⟨X,Y,Z,W⟩ q
    exact (same x y z w p).trans (same X Y Z W q).symm
  omega

theorem sixteen : ¬(∃ x y z w : ℕ, x^6+y^3+pen z+pen w=16) := by
  intro h
  obtain ⟨⟨x,y,S⟩,t,g⟩ := (restricted 16).mp h
  obtain ⟨z,w,p,_⟩ := decode t
  have one := listed_singletons 16 (by decide)
  have up := (Set.ncard_le_one (bounded 16)).mp (le_of_eq one)
  have e := up (x,y,z,w) p (2,2,0,0) (show P 16 2 2 0 0 by norm_num [P,pen])
  simp only [Prod.mk.injEq] at e
  change IsSquare x ∨ IsSquare y at g
  rw [e.1,e.2.1] at g
  obtain ⟨i,hi⟩ := g.elim id id
  by_cases l : i<2
  · interval_cases i <;> norm_num at hi
  nlinarith

theorem necessary (sol : type_of% @OMA.S_oeis_a306239.main) : H1 ∧ H2 := by
  constructor
  · intro n hn
    exact (restricted n).mp (sol.2 n (by omega))
  · intro n hn hit u _ _
    obtain ⟨pos,exc⟩ := sol.1 n
    have big : 1 < a n := by
      by_contra bad
      have := size n (exc (by omega))
      omega
    obtain ⟨v,w,ne,p,q⟩ := (twins n).mp big
    by_cases e : v=u
    · exact ⟨w,fun j => ne (e.trans j.symm),q⟩
    · exact ⟨v,e,p⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306239.main := by
  intro h k
  constructor
  · intro n
    by_cases lo : n ≤ 1000000
    · exact (finite_range n lo).1
    obtain ⟨u,p,q⟩ := h n (by omega)
    obtain ⟨v,ne,g⟩ := k n (by omega) u p q
    have b : 1 < a n := (twins n).mpr ⟨v,u,ne,g,p⟩
    exact ⟨by omega,fun t => by omega⟩
  · intro n ne
    by_cases lo : n ≤ 1000000
    · exact (finite_range n lo).2 ne
    exact (restricted n).mpr (h n (by omega))

end OMA.R_oeis_a306239_R1
