import OMAStatements.S_mo_515117

/-!
A reversible reduction for MathOverflow 515117, building on the normalisation
by @i-qedaudit in the project notes. That approach used four distinct starts.
Here two distinct starts or four starts that are merely nonconstant give an
exact criterion at 30t+22. One such solution supplies all four target offsets.
In the four-start case we separate a singleton, or use two pairs.

The short range uses 15 quadruplets. In the main finite argument two disjoint
groups force nonconstancy for sums below 40000. A triple sum then covers
[40000,259000), and a sparse set of 168 fourth summands translates that interval.
The prime tests and the two interval computations are checked by the kernel.
Both bounds in the question hold through 1008000030. The two unbounded
hypotheses are necessary as well as jointly sufficient.
-/


namespace QuadSmall

/- Following the finite range investigated by @i-qedaudit, certify all
four residue classes modulo 30 without a modulo 7 filter. Encode a set
by its sum plus 100000 times its cardinality. Including each member of
the list at most once is enough for distinctness. -/

private theorem read (xs : List ℕ) (hd : xs.Nodup)
    (hb : ∀ x ∈ xs, x ≤ 16069) (n : ℕ)
    (h : (xs.foldr (fun x b => (b ||| (b <<< (100000+x))) &&& (2^700000-1))
      (2^0)).testBit n = true) :
    ∃ T : Finset ℕ, (∀ t ∈ T, t ∈ xs) ∧
      n = 100000*T.card + ∑ t ∈ T, t ∧ (∑ t ∈ T, t) ≤ 16069*T.card := by
  induction xs generalizing n with
  | nil =>
    simp only [List.foldr_nil,Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact ⟨∅,by simp,by simp [←h],by simp⟩
  | cons x xs ih =>
    have ⟨hx,hd'⟩ := List.nodup_cons.mp hd
    have hb' : ∀ y ∈ xs, y ≤ 16069 := fun y hy => hb y (List.mem_cons_of_mem x hy)
    rw [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,
      Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h.1 with h | ⟨he,h⟩
    · obtain ⟨T,hT,hc,hs⟩ := ih hd' hb' n h
      exact ⟨T,fun t ht => List.mem_cons_of_mem x (hT t ht),hc,hs⟩
    · obtain ⟨T,hT,hc,hs⟩ := ih hd' hb' _ h
      have hx' : x ∉ T := fun e => hx (hT x e)
      have := hb x (by simp)
      refine ⟨insert x T,?_,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp
        · exact List.mem_cons_of_mem x (hT t ht)
      · rw [Finset.card_insert_of_notMem hx',Finset.sum_insert hx']
        omega

private theorem repeat_hit (m s k t : ℕ) (hs : m.testBit s = true) (ht : t < 2^k) :
    ((List.range k).foldl (fun b i => b ||| (b <<< (30*2^i))) m).testBit (30*t+s) = true := by
  induction k generalizing t with
  | zero =>
    have : t=0 := by omega
    simpa [this] using hs
  | succ k ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.testBit_or,
      Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : t < 2^k
    · exact Or.inl (ih t h)
    rw [pow_succ] at ht
    right
    refine ⟨by omega,?_⟩
    rw [show 30*t+s-30*2^k=30*(t-2^k)+s by omega]
    exact ih _ (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem window (Q : ℕ → Prop)
    (hQ : ∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧
      (m = p ∨ m = p + 2 ∨ m = p + 6 ∨ m = p + 8))
    (A : ℕ → Prop)
    (hA : ∀ n, A n ↔
      (n % 30 = 22 ∧ n % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 24 ∧ (n - 2) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 28 ∧ (n - 6) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 0 ∧ (n - 8) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)))
    (n : ℕ) (lo : 1560 < n) (hi : n ≤ 53370) (ha : A n) :
    ∃ T : Finset ℕ, T.card ≤ 6 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n := by
  let ps : List ℕ := [11,101,191,821,1481,1871,2081,3251,3461,5651,9431,13001,15641,15731,16061]
  let xs := ps.flatMap (fun p => [p,p+2,p+6,p+8])
  have good (t : ℕ) (h : t ∈ xs) : Q t := by
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp h
    have pr : 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime := by
      simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact (hQ t).mpr ⟨p,pr.1,pr.2.1,pr.2.2.1,pr.2.2.2.1,pr.2.2.2.2,by simpa using ht⟩
  let b := xs.foldr (fun x a => (a ||| (a <<< (100000+x))) &&& (2^700000-1)) (2^0)
  let m := 2^0 ||| 2^22 ||| 2^24 ||| 2^28
  let mask := (List.range 11).foldl (fun a i => a ||| (a <<< (30*2^i))) m
  let want := mask &&& ((2^53371-1) ^^^ (2^1561-1))
  have check : want &&& ((b >>> 200000) ||| (b >>> 400000) ||| (b >>> 600000)) = want := by
    unfold want mask m b xs ps
    decide +kernel
  have hm : m.testBit (n%30) = true := by
    rcases (hA n).mp ha with h | h | h | h <;> rw [h.1] <;> unfold m <;> decide
  have hit : mask.testBit n = true := by
    have h := repeat_hit m (n%30) 11 (n/30) hm (by omega)
    rw [show 30*(n/30)+n%30=n by omega] at h
    exact h
  have hw : want.testBit n = true := by
    unfold want
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one,hit]
    simp [show n < 53371 by omega,show ¬n < 1561 by omega]
  rw [←check,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_or,Bool.or_eq_true] at hw
  simp only [Nat.testBit_shiftRight] at hw
  have solve (k : ℕ) (hk : k ≤ 6) (h : b.testBit (100000*k+n) = true) :
      ∃ T : Finset ℕ, T.card ≤ 6 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n := by
    obtain ⟨T,hT,hc,hs⟩ := read xs (by unfold xs ps; decide +kernel)
      (by unfold xs ps; decide +kernel) _ h
    have he : T.card = k := by omega
    exact ⟨T,by omega,fun t ht => good t (hT t ht),by omega⟩
  rcases hw.2 with (h | h) | h
  · exact solve 2 (by decide) h
  · exact solve 4 (by decide) h
  · exact solve 6 (by decide) h

end QuadSmall



namespace QuadBasis
open Finset

theorem pack (Q : ℕ → Prop) (x y z w n : ℕ)
    (a : Q x) (b : Q y) (c : Q z) (d : Q w)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (e : x+y+z+w=n) :
    ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ i ∈ T, Q i) ∧ ∑ i ∈ T, i = n := by
  refine ⟨{x,y,z,w},?_,?_,?_⟩
  · simp [xy,xz,xw,yz,yw,zw]
  · simp [a,b,c,d]
  · simp [xy,xz,xw,yz,yw,zw,← e,add_assoc]

theorem single (P Q : ℕ → Prop)
    (mem : ∀ i u, P i → (u=0 ∨ u=2 ∨ u=6 ∨ u=8) → Q (30*i+11+u))
    (i j k l t u : ℕ) (a : P i) (b : P j) (c : P k) (d : P l)
    (hd : l ≠ i ∧ l ≠ j ∧ l ≠ k) (ht : t=i+j+k+l+1)
    (hu : u=0 ∨ u=2 ∨ u=6 ∨ u=8) :
    ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ x ∈ T, Q x) ∧ ∑ x ∈ T, x = 30*t+22+u := by
  have small : u ≤ 8 := by omega
  apply pack Q _ _ _ _ _ (mem i 0 a (by simp)) (mem j 2 b (by simp))
    (mem k 6 c (by simp)) (mem l u d hu) <;> omega

theorem doubled (P Q : ℕ → Prop)
    (mem : ∀ i u, P i → (u=0 ∨ u=2 ∨ u=6 ∨ u=8) → Q (30*i+11+u))
    (i j t u : ℕ) (a : P i) (b : P j) (hd : i ≠ j) (ht : t=i+i+j+j+1)
    (hu : u=0 ∨ u=2 ∨ u=6 ∨ u=8) :
    ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ x ∈ T, Q x) ∧ ∑ x ∈ T, x = 30*t+22+u := by
  obtain ⟨x,y,hx,hy,he⟩ :
      ∃ x y : ℕ, (x=2 ∨ x=6 ∨ x=8) ∧ (y=2 ∨ y=6 ∨ y=8) ∧ x+y=8+u := by
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨2,6,by decide⟩
    · exact ⟨2,8,by decide⟩
    · exact ⟨6,8,by decide⟩
    · exact ⟨8,8,by decide⟩
  apply pack Q _ _ _ _ _ (mem i 0 a (by simp)) (mem i x a (.inr hx))
    (mem j 0 b (by simp)) (mem j y b (.inr hy)) <;> omega

theorem lift (P Q : ℕ → Prop)
    (mem : ∀ i u, P i → (u=0 ∨ u=2 ∨ u=6 ∨ u=8) → Q (30*i+11+u)) (t u : ℕ)
    (hu : u=0 ∨ u=2 ∨ u=6 ∨ u=8) (h : (∃ i j, P i ∧ P j ∧ i ≠ j ∧ t=i+j) ∨
    (∃ i j k l, P i ∧ P j ∧ P k ∧ P l ∧ ¬ (i=j ∧ j=k ∧ k=l) ∧ t=i+j+k+l+1)) :
    ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ x ∈ T, Q x) ∧ ∑ x ∈ T, x = 30*t+22+u := by
  rcases h with ⟨i,j,a,b,hd,ht⟩ | ⟨i,j,k,l,a,b,c,d,hd,ht⟩
  · have f := mem i 0 a (by simp)
    have g := mem j u b hu
    have ne : 30*i+11 ≠ 30*j+11+u := by omega
    refine ⟨{30*i+11,30*j+11+u},by simp [ne],?_,?_⟩
    · simpa using And.intro f g
    · rw [Finset.sum_pair ne];omega
  have choices :
      (l ≠ i ∧ l ≠ j ∧ l ≠ k) ∨ (k ≠ i ∧ k ≠ j ∧ k ≠ l) ∨
      (j ≠ i ∧ j ≠ k ∧ j ≠ l) ∨ (i ≠ j ∧ i ≠ k ∧ i ≠ l) ∨
      (i=j ∧ k=l ∧ i≠k) ∨ (i=k ∧ j=l ∧ i≠j) ∨ (i=l ∧ j=k ∧ i≠j) := by
    clear ht hu a b c d mem
    grind
  rcases choices with e|e|e|e|e|e|e
  · exact single P Q mem i j k l t u a b c d e (by omega) hu
  · exact single P Q mem i j l k t u a b d c e (by omega) hu
  · exact single P Q mem i k l j t u a c d b e (by omega) hu
  · exact single P Q mem j k l i t u b c d a e (by omega) hu
  · exact doubled P Q mem i k t u a c e.2.2 (by omega) hu
  · exact doubled P Q mem i j t u a b e.2.2 (by omega) hu
  · exact doubled P Q mem i j t u a b e.2.2 (by omega) hu

theorem realize (P : ℕ → Prop)
    (hP : ∀ i, P i ↔ (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime) (Q : ℕ → Prop)
    (hQ : ∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧
      (m=p ∨ m=p+2 ∨ m=p+6 ∨ m=p+8)) (i u : ℕ) (a : P i)
    (hu : u=0 ∨ u=2 ∨ u=6 ∨ u=8) : Q (30*i+11+u) := by
  obtain ⟨b,c,d,e⟩ := (hP i).mp a
  exact (hQ _).mpr ⟨30*i+11,by omega,b,c,d,e,by omega⟩

theorem normalize (p : ℕ) (hp : 11 ≤ p)
    (a : p.Prime) (b : (p+2).Prime) (c : (p+6).Prime) (d : (p+8).Prime) :
    p%30=11 := by
  have ne (x k : ℕ) (hx : x.Prime) (hk : 2 ≤ k) (hl : k < x) : x%k ≠ 0 := by
    intro eq
    rcases (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero eq) with e | e <;> omega
  have t := ne p 2 a (by omega) (by omega)
  have u := ne p 3 a (by omega) (by omega)
  have v := ne (p+2) 3 b (by omega) (by omega)
  have x := ne p 5 a (by omega) (by omega)
  have y := ne (p+2) 5 b (by omega) (by omega)
  have z := ne (p+6) 5 c (by omega) (by omega)
  have w := ne (p+8) 5 d (by omega) (by omega)
  have vals : ∀ i ∈ List.range 30, (i+0)%2 ≠ 0 → (i+0)%3 ≠ 0 → (i+2)%3 ≠ 0 → (i+0)%5 ≠ 0 → (i+2)%5 ≠ 0 → (i+6)%5 ≠ 0 → (i+8)%5 ≠ 0 →
      i=11 := by
    intro i hi
    have := List.mem_range.mp hi
    interval_cases i <;> omega
  apply vals (p%30) (List.mem_range.mpr (by omega)) <;> omega

theorem parse (P : ℕ → Prop)
    (hP : ∀ i, P i ↔ (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime) (Q : ℕ → Prop)
    (hQ : ∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧
      (m=p ∨ m=p+2 ∨ m=p+6 ∨ m=p+8)) (x : ℕ) (hx : Q x) :
    ∃ i u, P i ∧ u ≤ 8 ∧ u%2=0 ∧ x=30*i+11+u := by
  obtain ⟨p,h,a,b,c,d,e⟩ := (hQ x).mp hx
  have hmod := normalize p h a b c d
  refine ⟨p/30,x-p,?_,by omega,by omega,by omega⟩
  rw [hP]
  rw [show 30*(p/30)+11=p by omega,show 30*(p/30)+13=p+2 by omega,
    show 30*(p/30)+17=p+6 by omega,show 30*(p/30)+19=p+8 by omega]
  exact ⟨a,b,c,d⟩

theorem parity (T : Finset ℕ) (h : ∀ x ∈ T, x%2=1) :
    (∑ x ∈ T, x)%2=T.card%2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx,Finset.card_insert_of_notMem hx]
    have a := h x (Finset.mem_insert_self _ _)
    have b := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    omega

theorem distinct_even (a b c d : ℕ)
    (a0 : a%2=0) (b0 : b%2=0) (c0 : c%2=0) (d0 : d%2=0)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    12 ≤ a+b+c+d := by omega

theorem recover (P : ℕ → Prop)
    (hP : ∀ i, P i ↔ (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime) (Q : ℕ → Prop)
    (hQ : ∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧
      (m=p ∨ m=p+2 ∨ m=p+6 ∨ m=p+8)) (t : ℕ) (T : Finset ℕ)
    (hc : T.card ≤ 4) (hm : ∀ x ∈ T, Q x) (hs : ∑ x ∈ T, x = 30*t+22) :
    (∃ i j, P i ∧ P j ∧ i ≠ j ∧ t=i+j) ∨
    (∃ i j k l, P i ∧ P j ∧ P k ∧ P l ∧ ¬ (i=j ∧ j=k ∧ k=l) ∧ t=i+j+k+l+1) := by
  have hv := parity T (fun x hx => by
    obtain ⟨i,u,_,_,hu,e⟩ := parse P hP Q hQ x (hm x hx)
    omega)
  have hpos : 0 < T.card := by
    by_contra! e
    have : T=∅ := Finset.card_eq_zero.mp (by omega)
    simp [this] at hs
  rcases (show T.card=2 ∨ T.card=4 by omega) with h|h
  · obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp h
    rw [Finset.sum_pair ne] at hs
    obtain ⟨i,a,hi,h1,_,he⟩ := parse P hP Q hQ x (hm _ (by simp))
    obtain ⟨j,b,hj,h2,_,hf⟩ := parse P hP Q hQ y (hm _ (by simp))
    left
    have e : t=i+j := by omega
    exact ⟨i,j,hi,hj,by omega,e⟩
  obtain ⟨x,y,z,w,xy,xz,xw,yz,yw,zw,rfl⟩ := Finset.card_eq_four.mp h
  simp [xy,xz,xw,yz,yw,zw] at hs
  obtain ⟨i,a,hi,ha,ea,ex⟩ := parse P hP Q hQ x (hm _ (by simp))
  obtain ⟨j,b,hj,hb,eb,ey⟩ := parse P hP Q hQ y (hm _ (by simp))
  obtain ⟨k,c,hk,hc',ec,ez⟩ := parse P hP Q hQ z (hm _ (by simp))
  obtain ⟨l,d,hl,hd,ed,ew⟩ := parse P hP Q hQ w (hm _ (by simp))
  have sum' : t=i+j+k+l+1 := by omega
  right
  refine ⟨i,j,k,l,hi,hj,hk,hl,?_,sum'⟩
  rintro ⟨rfl,rfl,rfl⟩
  have := distinct_even a b c d ea eb ec ed
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

theorem classes (t : ℕ) :
    (30*t+22)%7 ∈ ({4,5,6,0,1} : Finset ℕ) ↔ ((t%7=0 ∨ t%7=5) ∨ (t%7=2 ∨ t%7=3 ∨ t%7=6)) := by
  rw [show (30*t+22)%7=(2*(t%7)+1)%7 by omega]
  have h : t%7 < 7 := by omega
  interval_cases h' : t%7 <;> decide

theorem shape (A : ℕ → Prop) (hA : ∀ n, A n ↔
      (n % 30 = 22 ∧ n % 7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 24 ∧ (n-2)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 28 ∧ (n-6)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 0 ∧ (n-8)%7 ∈ ({4,5,6,0,1} : Finset ℕ)))
    (n : ℕ) (hn : 53370 < n) (ha : A n) :
    ∃ t u : ℕ, 1779 ≤ t ∧ (u=0 ∨ u=2 ∨ u=6 ∨ u=8) ∧ n=30*t+22+u ∧
      ((t%7=0 ∨ t%7=5) ∨ (t%7=2 ∨ t%7=3 ∨ t%7=6)) := by
  obtain ⟨u,hu,h,mod'⟩ : ∃ u : ℕ, (u=0 ∨ u=2 ∨ u=6 ∨ u=8) ∧ (n-u)%30=22 ∧
      (n-u)%7 ∈ ({4,5,6,0,1} : Finset ℕ) := by
    rcases (hA n).mp ha with a|a|a|a
    · exact ⟨0,by simp,by omega,by simpa using a.2⟩
    · exact ⟨2,by simp,by omega,a.2⟩
    · exact ⟨6,by simp,by omega,a.2⟩
    · exact ⟨8,by simp,by omega,a.2⟩
  let t := (n-u)/30
  have he : n-u=30*t+22 := by dsimp [t];omega
  exact ⟨t,u,by omega,hu,by omega,(classes t).mp (by rwa [←he])⟩

end QuadBasis

namespace QuadRange
theorem starts (P : ℕ → Prop)
    (hP : ∀ i, P i ↔ (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime) (xs : List ℕ) :
    let prod : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ)
      (fun a => a+1) (fun d f a => f a * f (a+2^d))
    let depth : ℕ → ℕ := fun p : ℕ => if p ≤ 64 then 3 else if p ≤ 4096 then 6 else
      if p ≤ 16777216 then 12 else 15
    let test : ℕ → Bool := fun p : ℕ => (2 ≤ p && p ≤ (2^depth p)^2 && p.gcd (prod (depth p) 0) == 1)
    xs.all (fun i => test (30*i+11) && test (30*i+13) &&
      test (30*i+17) && test (30*i+19)) = true → ∀ i ∈ xs, P i := by
  intro prod depth test hit
  have spec (d a k : ℕ) (lo : a < k) (hi : k ≤ a+2^d) : k ∣ prod d a := by
    induction d generalizing a with
    | zero =>
      have h : k=a+1 := by omega
      change k ∣ a+1
      rw [h]
    | succ d ih =>
      change k ∣ prod d a * prod d (a+2^d)
      rw [pow_succ] at hi
      by_cases h : k ≤ a+2^d
      · exact dvd_mul_of_dvd_left (ih a lo h) _
      · exact dvd_mul_of_dvd_right (ih (a+2^d) (by omega) (by omega)) _
  have good (p : ℕ) (h : test p = true) : p.Prime := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨lo,hi⟩,hg⟩ := h
    by_contra hn
    have sq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have ge := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
    have upper : p.minFac ≤ 2^(depth p) := by
      generalize 2^(depth p)=z at hi ⊢
      nlinarith only [sq,hi]
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p)
      (spec (depth p) 0 p.minFac (by omega) (by omega))
    rw [hg] at hd
    have := Nat.dvd_one.mp hd
    omega
  intro i hi
  have hh := List.all_eq_true.mp hit i hi
  simp only [Bool.and_eq_true] at hh
  apply (hP i).mpr
  exact ⟨good _ hh.1.1.1,good _ hh.1.1.2,good _ hh.1.2,good _ hh.2⟩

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

theorem get (v n a b : ℕ) (lo : a ≤ n) (hi : n < b)
    (h : (v ||| (2^a-1)) % 2^b = 2^b-1) : v.testBit n := by
  have hh := congrArg (fun z : ℕ => z.testBit n) h
  simpa [Nat.testBit_or,Nat.testBit_mod_two_pow,hi,show ¬ n<a by omega] using hh

theorem bit1 {n : ℕ} (h : (1:ℕ).testBit n) : n=0 := by
  rwa [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm] at h

theorem decode (low high : List ℕ) (P : ℕ → Prop)
    (good : ∀ i ∈ low ++ high, P i) :
    let sh := fun (xs : List ℕ) (v : ℕ) => xs.foldr (fun i a => a ||| (v <<< i)) 0
    let sm := low.filter (fun t => t < 18000)
    let lt := sm.filter (fun t => t < 700)
    let ge := sm.filter (fun t => 700 ≤ t)
    let four := sh lt (sh ge (sh sm (sh sm 1)))
    let tri := sh low (sh low (sh low 1))
    ((four ||| 2^1928 ||| 2^2040 ||| (2^1778-1)) % 2^40000 = 2^40000-1) →
    ((tri ||| (2^40000-1)) % 2^259000 = 2^259000-1) →
    low.all (fun i => decide (i < 130000)) = true →
    (List.range 168).all (fun j => high.any (fun w =>
      decide (200000*j ≤ w ∧ w ≤ 200000*j+19000 ∧ (j=0 → w=0)))) = true →
    ∀ t : ℕ, 1779 ≤ t → t ≤ 33600000 → t ≠ 1929 → t ≠ 2041 →
    ∃ i j k l, P i ∧ P j ∧ P k ∧ P l ∧ ¬ (i=j ∧ j=k ∧ k=l) ∧ t=i+j+k+l+1 := by
  intro sh sm lt ge four tri sf st bound grid t tl tu ha hb
  have hit (xs : List ℕ) (v m : ℕ) (h : (sh xs v).testBit m) :
      ∃ i ∈ xs, ∃ j, v.testBit j ∧ i+j=m := readShift xs v m h
  have low_ok (i : ℕ) (h : i ∈ low) : P i := good _ (List.mem_append.mpr (.inl h))
  have sm_ok (i : ℕ) (h : i ∈ sm) : P i := low_ok _ (List.mem_filter.mp h).1
  by_cases h : t ≤ 40000
  · have has := get _ (t-1) 1778 40000 (by omega) (by omega) sf
    rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow] at has
    have t1 : 1928 ≠ t-1 := by omega
    have t2 : 2040 ≠ t-1 := by omega
    simp [t1,t2] at has
    obtain ⟨i,ii,x,hx,ex⟩ := hit lt _ _ has
    obtain ⟨j,jj,y,hy,ey⟩ := hit ge _ _ hx
    obtain ⟨k,kk,z,hz,ez⟩ := hit sm _ _ hy
    obtain ⟨l,ll,w,hw,ew⟩ := hit sm 1 _ hz
    have := bit1 hw
    simp only [lt,ge,List.mem_filter,decide_eq_true_eq] at ii jj
    exact ⟨i,j,k,l,sm_ok _ ii.1,sm_ok _ jj.1,sm_ok _ kk,sm_ok _ ll,by omega,by omega⟩
  let r := (t-59001)/200000
  have hr : r < 168 := by dsimp [r];omega
  obtain ⟨l,hl,hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp grid r (List.mem_range.mpr hr))
  obtain ⟨l1,l2,lg⟩ := of_decide_eq_true hw
  have lower : 40000+l < t := by
    by_cases q : r=0
    · have := lg q; omega
    · dsimp [r] at q l2;omega
  have upper : t ≤ 259000+l := by dsimp [r] at l1;omega
  have has := get tri (t-l-1) 40000 259000 (by omega) (by omega) st
  obtain ⟨i,ii,x,hx,ex⟩ := hit low _ _ has
  obtain ⟨j,jj,y,hy,ey⟩ := hit low _ _ hx
  obtain ⟨k,kk,z,hz,ez⟩ := hit low 1 _ hy
  have := bit1 hz
  have small := of_decide_eq_true (List.all_eq_true.mp bound i ii)
  have neq : ¬(i=j ∧ j=k ∧ k=l) := by
    by_cases q : r=0
    · have := lg q;omega
    · omega
  exact ⟨i,j,k,l,low_ok _ ii,low_ok _ jj,low_ok _ kk,good _ (List.mem_append.mpr (.inr hl)),
    neq,by omega⟩
end QuadRange

namespace QuadRange
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem finite (P : ℕ → Prop)
    (hP : ∀ i, P i ↔ (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime) :
    ∀ t : ℕ, 1779 ≤ t → t ≤ 33600000 → t ≠ 1929 → t ≠ 2041 →
    ∃ i j k l, P i ∧ P j ∧ P k ∧ P l ∧ ¬ (i=j ∧ j=k ∧ k=l) ∧ t=i+j+k+l+1 := by
  let low : List ℕ := [
    0, 3, 6, 27, 49, 62, 69, 108, 115, 188, 314, 433,
    521, 524, 535, 601, 630, 647, 700, 742, 843, 1057, 1161, 1459,
    1711, 1844, 2099, 2240, 2316, 2407, 2575, 2656, 2701, 2757, 2960, 3261,
    3304, 3370, 3661, 3884, 3976, 4073, 4515, 4805, 5242, 5523, 5561, 5705,
    6254, 6495, 6524, 6716, 6727, 7245, 7511, 8001, 8123, 8253, 8266, 8595,
    8680, 8889, 8960, 9201, 9491, 9509, 9810, 9862, 9982, 10016, 10066, 10871,
    11147, 11364, 11546, 11599, 11808, 11963, 12040, 12508, 12956, 12985, 13075, 13160,
    13251, 13258, 13404, 13425, 13734, 13968, 14028, 14241, 14752, 14811, 15084, 15448,
    15505, 15582, 15669, 15900, 16352, 16520, 16674, 17020, 17293, 17881, 17892, 17983,
    18305, 18640, 18780, 19001, 19088, 19530, 19827, 19922, 20243, 20741, 20887, 21069,
    21077, 21115, 21126, 21805, 21916, 22036, 22119, 22155, 22214, 22676, 22708, 23057,
    23505, 23838, 24482, 24545, 24646, 25606, 25767, 26526, 26781, 27135, 27405, 27457,
    27657, 27790, 27902, 28199, 28497, 28524, 28598, 29175, 29200, 29382, 29662, 30246,
    31002, 31268, 31555, 31832, 31951, 31982, 32543, 32602, 32781, 33411, 33445, 33543,
    33544, 33628, 33845, 34079, 34083, 34131, 34258, 34786, 35465, 35500, 35608, 35623,
    36375, 36435, 36466, 36694, 37253, 37260, 37295, 37351, 37394, 37404, 37555, 37929,
    38226, 38520, 38534, 38594, 38790, 38923, 38941, 39004, 39067, 39084, 39119, 39409,
    40362, 40946, 41012, 41114, 41541, 41545, 41902, 42409, 42850, 43270, 44072, 44086,
    44152, 44323, 44575, 44663, 44677, 45041, 45073, 45293, 45359, 45615, 46042, 46693,
    46745, 47032, 48019, 48233, 48394, 48713, 48954, 50287, 50477, 50802, 50865, 51365,
    52391, 52451, 52464, 52576, 52814, 52958, 53095, 53444, 53861, 53893, 54057, 54253,
    54368, 55103, 55303, 55685, 55958, 56062, 56181, 56395, 57060, 57295, 57592, 58257,
    58282, 58316, 58527, 58807, 59349, 59724, 59912, 59954, 60088, 60661, 61011, 61117,
    61134, 61246, 61922, 63017, 63420, 63482, 63675, 63735, 63748, 63864, 63924, 64179,
    64788, 65138, 65145, 65310, 65971, 65996, 66744, 66920, 66930, 67213, 67357, 68344,
    68733, 68792, 68852, 69194, 69306, 69450, 69481, 69579, 70255, 70552, 71204, 71393,
    71449, 71483, 71924, 71974, 72288, 72554, 72583, 73129, 73426, 73465, 74122, 74168,
    74871, 74941, 75211, 75432, 75554, 76321, 76334, 76468, 76786, 78008, 78092, 78742,
    79113, 79205, 79369, 80129, 80447, 80622, 80780, 81459, 81955, 82344, 82617, 82655,
    83331, 83601, 84503, 84731, 84874, 85070, 85088, 85375, 85477, 85886, 86498, 86499,
    86555, 86824, 87135, 87849, 88941, 89117, 89151, 89316, 89459, 89897, 90163, 90412,
    90509, 90951, 91056, 91063, 91976, 92057, 92137, 93008, 93505, 94090, 94664, 94675,
    94895, 94989, 95844, 95976, 96449, 97285, 97586, 97593, 98426, 98489, 99634, 99694,
    101580, 101962, 102073, 102116, 102227, 102546, 102977, 103085, 103382, 103442, 104320, 105119,
    105252, 105724, 106253, 106673, 106914, 106960, 107191, 107495, 108111, 109256, 109851, 110298,
    110887, 110963, 111362, 112227, 112381, 112482, 112601, 113340, 113868, 114541, 114590, 115584,
    115996, 117068, 117074, 117099, 117102, 117151, 117277, 118356, 119497, 119563, 119783, 120715,
    121764, 122325, 123017, 123781, 124257, 124505, 124705, 126602, 127260, 127904, 127928, 128327,
    128470, 129801]
  let high : List ℕ := [
    0, 200196, 400098, 600656, 800057, 1000523, 1200104, 1400031, 1603454, 1801050, 2000190, 2200534,
    2401644, 2600153, 2800013, 3000046, 3201810, 3400270, 3600009, 3800625, 4000023, 4203447, 4400801, 4601393,
    4801495, 5000394, 5200355, 5400965, 5600346, 5801040, 6000707, 6202293, 6401794, 6600636, 6800678, 7000959,
    7201330, 7400512, 7605549, 7800197, 8002659, 8201175, 8400000, 8600949, 8800777, 9000449, 9200306, 9405515,
    9600160, 9800665, 10000948, 10202402, 10401244, 10600022, 10801160, 11001976, 11201760, 11400126, 11600788, 11800067,
    12001675, 12200478, 12401087, 12601834, 12800882, 13001121, 13203634, 13402879, 13600065, 13802746, 14000892, 14200140,
    14401663, 14600537, 14801143, 15001517, 15203103, 15403290, 15600602, 15800046, 16001236, 16200187, 16401713, 16601641,
    16802737, 17003853, 17201583, 17402192, 17604117, 17802651, 18001784, 18201693, 18400710, 18602093, 18800578, 19004033,
    19200009, 19402467, 19601512, 19800367, 20001191, 20200152, 20402189, 20601213, 20802337, 21000612, 21200378, 21400715,
    21600764, 21800421, 22000468, 22203226, 22400647, 22601712, 22800386, 23002500, 23200765, 23400149, 23601802, 23800133,
    24000364, 24201978, 24400767, 24600313, 24801500, 25002267, 25200048, 25400598, 25600669, 25800316, 26006238, 26200058,
    26400807, 26600049, 26800546, 27004316, 27200431, 27400642, 27602323, 27800493, 28000545, 28200319, 28404599, 28600708,
    28800093, 29001045, 29200752, 29400420, 29604799, 29803416, 30000855, 30204397, 30401343, 30602348, 30800479, 31000185,
    31200021, 31404708, 31600422, 31801196, 32000912, 32202362, 32400941, 32605492, 32800095, 33000940, 33200821, 33400871]
  have h : ∀ i ∈ low++high, P i := starts P hP _ (by unfold low high;decide +kernel)
  exact decode low high P h (by unfold low;decide +kernel) (by unfold low;decide +kernel)
    (by unfold low;decide +kernel) (by unfold high;decide +kernel)
end QuadRange

namespace OMA.R_mo_515117_R2

-- The classes 0 and 5 can only be sums of two start indices in the same
-- class modulo 7. The other three classes also allow a mixed pair.
def H1 : Prop := ∀ (P : ℕ → Prop)
    (_ : ∀ i, P i ↔ (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime) (t : ℕ),
    33600000 < t → (t%7=0 ∨ t%7=5) →
    (∃ i j, P i ∧ P j ∧ i ≠ j ∧ t=i+j) ∨
    (∃ i j k l, P i ∧ P j ∧ P k ∧ P l ∧ ¬ (i=j ∧ j=k ∧ k=l) ∧ t=i+j+k+l+1)

def H2 : Prop := ∀ (P : ℕ → Prop)
    (_ : ∀ i, P i ↔ (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime) (t : ℕ),
    33600000 < t → (t%7=2 ∨ t%7=3 ∨ t%7=6) →
    (∃ i j, P i ∧ P j ∧ i ≠ j ∧ t=i+j) ∨
    (∃ i j k l, P i ∧ P j ∧ P k ∧ P l ∧ ¬ (i=j ∧ j=k ∧ k=l) ∧ t=i+j+k+l+1)

theorem necessary (sol : type_of% @OMA.S_mo_515117.main) : H1 ∧ H2 := by
  let Q := fun m : ℕ => ∃ p, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧
      (m=p ∨ m=p+2 ∨ m=p+6 ∨ m=p+8)
  let A := fun n : ℕ => 
      (n % 30 = 22 ∧ n % 7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 24 ∧ (n-2)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 28 ∧ (n-6)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 0 ∧ (n-8)%7 ∈ ({4,5,6,0,1} : Finset ℕ))
  have f := (sol Q (fun _ => Iff.rfl) A (fun _ => Iff.rfl)).2
  have needs (P : ℕ → Prop)
    (hP : ∀ i, P i ↔ (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime) (t : ℕ)
      (ht : 33600000 < t) (e : ((t%7=0 ∨ t%7=5) ∨ (t%7=2 ∨ t%7=3 ∨ t%7=6))) :
      (∃ i j, P i ∧ P j ∧ i ≠ j ∧ t=i+j) ∨
    (∃ i j k l, P i ∧ P j ∧ P k ∧ P l ∧ ¬ (i=j ∧ j=k ∧ k=l) ∧ t=i+j+k+l+1) := by
    have hn : A (30*t+22) := .inl ⟨by omega,(QuadBasis.classes t).mpr e⟩
    obtain ⟨T,hc,hm,hs⟩ := f _ (by omega) hn
    exact QuadBasis.recover P hP Q (fun _ => Iff.rfl) t T hc hm hs
  exact ⟨fun P hP t ht e => needs P hP t ht (.inl e),
    fun P hP t ht e => needs P hP t ht (.inr e)⟩

theorem four (Q : ℕ → Prop)
    (hQ : ∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧
      (m=p ∨ m=p+2 ∨ m=p+6 ∨ m=p+8)) (A : ℕ → Prop) (hA : ∀ n, A n ↔
      (n % 30 = 22 ∧ n % 7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 24 ∧ (n-2)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 28 ∧ (n-6)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 0 ∧ (n-8)%7 ∈ ({4,5,6,0,1} : Finset ℕ)))
    (n : ℕ) (lo : 53370 < n) (ha : A n) (h : n ≤ 1008000030 ∨ (H1 ∧ H2)) :
    ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ i ∈ T, Q i) ∧ ∑ i ∈ T, i = n := by
  let P := fun i : ℕ => (30*i+11).Prime ∧ (30*i+13).Prime ∧ (30*i+17).Prime ∧ (30*i+19).Prime
  obtain ⟨t,u,ht,hu,e,hc⟩ := QuadBasis.shape A hA n lo ha
  rw [e]
  apply QuadBasis.lift P Q (QuadBasis.realize P (fun _ => Iff.rfl) Q hQ) t u hu
  by_cases small : t ≤ 33600000
  · right
    exact QuadRange.finite P (fun _ => Iff.rfl) t ht small (by omega) (by omega)
  rcases h with h|⟨h1,h2⟩
  · omega
  rcases hc with h|h
  · exact h1 P (fun _ => Iff.rfl) t (by omega) h
  · exact h2 P (fun _ => Iff.rfl) t (by omega) h

theorem finite_range (Q : ℕ → Prop)
    (hQ : ∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧
      (m=p ∨ m=p+2 ∨ m=p+6 ∨ m=p+8)) (A : ℕ → Prop) (hA : ∀ n, A n ↔
      (n % 30 = 22 ∧ n % 7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 24 ∧ (n-2)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 28 ∧ (n-6)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) ∨
      (n % 30 = 0 ∧ (n-8)%7 ∈ ({4,5,6,0,1} : Finset ℕ))) (n : ℕ)
    (lo : 1560 < n) (hi : n ≤ 1008000030) (ha : A n) :
    ∃ T : Finset ℕ, T.card ≤ (if n ≤ 53370 then 6 else 4) ∧
      (∀ i ∈ T, Q i) ∧ ∑ i ∈ T, i = n := by
  split
  · exact QuadSmall.window Q hQ A hA n lo (by assumption) ha
  · exact four Q hQ A hA n (by omega) ha (.inl hi)

theorem main : H1 → H2 → type_of% @OMA.S_mo_515117.main := by
  intro h1 h2 Q hQ A hA
  have f := fun n l a => four Q hQ A hA n l a (.inr ⟨h1,h2⟩)
  refine ⟨?_,f⟩
  intro n lo a
  by_cases h : n ≤ 53370
  · exact QuadSmall.window Q hQ A hA n lo h a
  obtain ⟨T,hc,hm,e⟩ := f n (by omega) a
  exact ⟨T,by omega,hm,e⟩
end OMA.R_mo_515117_R2
