import OMAStatements.S_oeis_a377307

/-!
Jumping Frogs (OEIS A377307, https://oeis.org/A377307).
A run of singleton stacks can be collapsed onto either end or any specified pad.
Three traces absorb the least remaining offset or an initial run; lifting traces
by a translation preserves arbitrary untouched stacks. Induction on the number
of remaining offsets determines a sufficient number of appended ones.
-/

namespace A377307Endpoint
abbrev Board := ℕ → ℕ

def Move (a b : Board) : Prop :=
  ∃ s t : ℕ, 0 < a s ∧ 0 < a t ∧ Nat.dist s t = a s ∧
    b s = 0 ∧ b t = a t + a s ∧ ∀ i, i ≠ s → i ≠ t → b i = a i

def cleared (a : Board) (l n p : ℕ) : Board := fun i =>
  if i = p then n+1 else if l ≤ i ∧ i ≤ l+n then 0 else a i

def EitherEnd (l n : ℕ) (a : Board) : Prop :=
  ∀ p, p = l ∨ p = l+n → Relation.ReflTransGen Move a (cleared a l n p)

theorem ends (n l : ℕ) (a : Board) (h : ∀ i, l ≤ i → i ≤ l+n → a i = 1) :
    EitherEnd l n a := by
  induction n generalizing l a with
  | zero =>
    intro p hp
    have hpl : p = l := by rcases hp with hp|hp <;> omega
    subst p
    have he : cleared a l 0 l = a := by
      funext i
      by_cases he : i=l
      · subst i; simp [cleared, h l (by omega) (by omega)]
      · simp only [cleared, if_neg he]; split <;> rename_i hi <;> first | omega | rfl
    rw [he]
  | succ n ih =>
    intro p hp
    rcases hp with hp | hp
    · rw [hp]
      have tr := ih (l+1) a (fun i hl hr => h i (by omega) (by omega)) (l+1+n) (Or.inr rfl)
      refine tr.tail ⟨l+1+n,l,?_,?_,?_,?_,?_,?_⟩
      · simp [cleared]
      · simp [cleared, show l ≠ l+1+n by omega, h l (by omega) (by omega)]
      · simp [cleared,Nat.dist] <;> omega
      · simp [cleared, show l+1+n ≠ l by omega, show l ≤ l+1+n by omega, show l+1+n ≤ l+(n+1) by omega]
      · simp [cleared, show l ≠ l+1+n by omega, h l (by omega) (by omega)]; omega
      · intro i hs ht; simp only [cleared, if_neg hs, if_neg ht]; split <;> split <;> first | rfl | omega
    · rw [hp]
      have tr := ih l a (fun i hl hr => h i hl (by omega)) l (Or.inl rfl)
      refine tr.tail ⟨l,l+(n+1),?_,?_,?_,?_,?_,?_⟩
      · simp [cleared]
      · simp [cleared, show l+(n+1) ≠ l by omega, show ¬l+(n+1) ≤ l+n by omega, h (l+(n+1)) (by omega) (by omega)]
      · simp [cleared,Nat.dist] <;> omega
      · simp [cleared, show l ≠ l+(n+1) by omega]
      · simp [cleared, show l+(n+1) ≠ l by omega, show ¬l+(n+1) ≤ l+n by omega, h (l+(n+1)) (by omega) (by omega)]; omega
      · intro i hs ht; simp only [cleared, if_neg hs, if_neg ht]; split <;> split <;> first | rfl | omega
end A377307Endpoint

namespace A377307Endpoint
abbrev Reach := Relation.ReflTransGen Move

def state (x m : ℕ) (t : Finset ℕ) : Board := fun i =>
  if i < x then 1 else if i = x then m else if i ∈ t.image (fun j => x+m+j) then 1 else 0

def win (a : Board) : Prop := ∃ b, Reach a b ∧ ∃ p, 0 < b p ∧ ∀ i, i ≠ p → b i = 0

def Good (m : ℕ) (t : Finset ℕ) : Prop := ∃ x, win (state x m t)
end A377307Endpoint

namespace A377307Endpoint
theorem anyTarget (n l p : ℕ) (a : Board) (hl:l≤p) (hr:p≤l+n)
    (h : ∀ i, l ≤ i → i ≤ l+n → a i = 1) : Reach a (cleared a l n p) := by
  by_cases hp : p = l
  · exact ends n l a h p (Or.inl hp)
  by_cases hq : p = l+n
  · exact ends n l a h p (Or.inr hq)
  let nr := l+n-p
  let nl := p-l-1
  have hlp : l < p := by omega
  have hpn : p < l+n := by omega
  have hleftend : l+nl < p := by dsimp [nl]; omega
  have hnotleft : ¬ (l ≤ p ∧ p ≤ l+nl) := by omega
  have hright
 : ∀ i, p ≤ i → i ≤ p+nr → a i = 1 := by
    intro i hi hj
    apply h i
    · omega
    · dsimp [nr] at hj
      omega
  have r := ends nr p a hright p (Or.inl rfl)
  let b := cleared a p nr p
  have hleft : ∀ i, l ≤ i → i ≤ l+nl → b i = 1 := by
    intro i hi hj
    dsimp [b, cleared]
    have hip : i ≠ p := by
      dsimp [nl] at hj
      omega
    simp [hip]
    have hnot : ¬ (p ≤ i ∧ i ≤ p+nr) := by
      dsimp [nr]
      omega
    simp [hnot]
    apply h i hi
    dsimp [nl] at hj
    omega
  have q := ends nl l b hleft l (Or.inl rfl)
  have hm : Move (cleared b l nl l) (cleared a l n p) := by
    refine ⟨l,p,?_,?_,?_,?_,?_,?_⟩
    · simp [cleared, b, nl, hlp, hnotleft] <;> omega
    · simp [cleared, b, nr, nl, hlp, hnotleft, hp, hq] <;> omega
    · simp [cleared, b, nl, Nat.dist, hlp, hnotleft, hp, hq] <;> omega
    · simp [cleared, b, hlp, hnotleft, hp, hq] <;> omega
    · simp [cleared, b, nr, nl, hlp, hnotleft, hp, hq] <;> omega
    · intro i hs ht
      by_cases hleft : l ≤ i ∧ i ≤ l+nl
      · simp [hleft, hs, ht, b, cleared, nr, nl, hp, hq, hleftend] <;> omega
      · by_cases hright : p ≤ i ∧ i ≤ p+nr
        · simp [hright, hleft, hs, ht, b, cleared, nr, nl, hp, hq, hpn] <;> omega
        · have hout : ¬ (l ≤ i ∧ i ≤ l+n) := by
            intro hh
            rcases hh with ⟨hil, hir⟩
            by_cases hip : i ≤ l+nl
            · exact hleft ⟨hil, hip⟩
            · exact hright ⟨by dsimp [nl] at hip; omega, by dsimp [nr]; omega⟩
          simp [hleft, hright, hout, hs, ht, b, cleared, nr, nl, hp, hq] <;> omega
  have all := r.trans (q.tail hm)
  exact all
end A377307Endpoint

namespace A377307Endpoint
private def hop (a : Board) (s t v : ℕ) : Board := fun i =>
  if i = s then 0 else if i = t then v else a i
private theorem hop_valid (a : Board) (s t v : ℕ) (hs : 0 < a s) (ht : 0 < a t)
    (hd : Nat.dist s t = a s) (hv : v = a t + a s) : Move a (hop a s t v) := by
  have hn : s ≠ t := by rintro rfl; simp [Nat.dist] at hd; omega
  exact ⟨s,t,hs,ht,hd,by simp [hop],by simp [hop,Ne.symm hn,hv],by intro i hi hj; simp [hop,hi,hj]⟩
set_option maxHeartbeats 2400000 in
theorem absorbBaseFrom
    (anyTarget : ∀ (n l p : ℕ) (a : Board), l ≤ p → p ≤ l+n →
      (∀ i, l ≤ i → i ≤ l+n → a i = 1) →
      Relation.ReflTransGen Move a (cleared a l n p))
    (m d : ℕ) (hm : 0 < m) (hd : 2 ≤ d) :
    Relation.ReflTransGen Move (state (m+d+3) m ({d} : Finset ℕ))
      (state 0 (m+d+m+4) (∅ : Finset ℕ)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e+2 := ⟨d-2, by omega⟩
  let S := m+e+2
  let X := m+e+5
  let P := m+3
  let H := X+S
  let R := m+1
  let A := state X m ({e+2} : Finset ℕ)
  let B := cleared A (m+2) (e+1) P
  let C := hop B P X S
  let D := hop C X H (S+1)
  let E := hop D H (m+e+4) (S+2)
  let F := hop E (m+e+4) 0 (S+3)
  let G := cleared F 1 m R
  let K := hop G R 0 (S+m+4)
  have hmS : m ≤ S := by dsimp [S]; omega
  have hX4 : m+e+4 ≤ X+S := by dsimp [X,S]; omega
  have hP : P ≤ X := by dsimp [P,X]; omega
  have ab : Relation.ReflTransGen Move A B := by
    apply anyTarget
    · dsimp [P]; omega
    · dsimp [P]; omega
    · intro i hi hj
      dsimp [A,state,X]
      split <;> omega
  have bc : Move B C := by
    apply hop_valid <;> simp [B,A,P,X,S,cleared,state,Nat.dist]
    all_goals (try split_ifs) <;> omega
  have cd : Move C D := by
    apply hop_valid <;> simp [C,B,A,H,P,X,S,cleared,hop,state,Nat.dist]
    all_goals (try split_ifs) <;> omega
  have de : Move D E := by
    apply hop_valid <;> simp [D,C,B,A,H,P,X,S,cleared,hop,state,Nat.dist]
    all_goals (try split_ifs) <;> omega
  have ef : Move E F := by
    apply hop_valid <;> simp [E,D,C,B,A,H,P,X,S,cleared,hop,state,Nat.dist]
    all_goals (try split_ifs) <;> omega
  have fg : Relation.ReflTransGen Move F G := by
    apply anyTarget
    · dsimp [R]; omega
    · dsimp [R]; omega
    · intro i hi hj
      simp [R,F,E,D,C,B,A,H,P,X,S,cleared,hop,state]
      all_goals (try split_ifs) <;> omega
  have gk : Move G K := by
    apply hop_valid <;> simp [G,R,F,E,D,C,B,A,H,P,X,S,cleared,hop,state,Nat.dist]
    all_goals (try split_ifs) <;> omega
  have h := (((((ab.tail bc).tail cd).tail de).tail ef).trans fg).tail gk
  have hk : K = state 0 (m+(e+2)+m+4) (∅ : Finset ℕ) := by
    funext i
    simp [K,G,R,F,E,D,C,B,A,H,P,X,S,cleared,hop,state]
    split_ifs <;> omega
  rw [hk] at h
  simpa [A, X, Nat.add_assoc] using h
end A377307Endpoint

namespace A377307Endpoint

theorem manyBase (c : ℕ) (hc : 2 ≤ c) : Reach (state c 1 (Finset.Icc 1 c)) (state 0 (2*c+1) ∅) := by
  let a := state c 1 (Finset.Icc 1 c)
  have av (i : ℕ) : a i = if i ≤ c ∨ (c+2 ≤ i ∧ i ≤ c+c+1) then 1 else 0 := by
    have mem : i ∈ (Finset.Icc 1 c).image (fun j => c+1+j) ↔ c+2 ≤ i ∧ i ≤ c+c+1 := by
      simp only [Finset.mem_image,Finset.mem_Icc]
      constructor
      · rintro ⟨j,⟨hj,hj'⟩,rfl⟩; omega
      · rintro ⟨h,h'⟩; exact ⟨i-(c+1),⟨by omega,by omega⟩,by omega⟩
    simp only [a,state,mem]; split_ifs <;> omega
  let A := cleared a (c+2) (c-1) (c+2)
  have r1 : Reach a A := ends (c-1) (c+2) a (by intro i h h'; rw [av]; split_ifs <;> omega) (c+2) (Or.inl rfl)
  let B : Board := fun i => if i < c-1 then 1 else if i = c then 2 else if i = c+2 then c else 0
  let C : Board := fun i => if i < c-1 then 1 else if i = c+2 then c+2 else 0
  let D : Board := fun i => if i = 0 then c+3 else if i < c-1 then 1 else 0
  have ab : Move A B := by
    refine ⟨c-1,c,?_,?_,?_,?_,?_,?_⟩
    all_goals try intros i hi hj
    all_goals simp only [A,B,cleared,av,Nat.dist]; split_ifs <;> omega
  have bc : Move B C := by
    refine ⟨c,c+2,?_,?_,?_,?_,?_,?_⟩
    all_goals try intros i hi hj
    all_goals simp only [B,C,Nat.dist]; split_ifs <;> omega
  have cd : Move C D := by
    refine ⟨c+2,0,?_,?_,?_,?_,?_,?_⟩
    all_goals try intros i hi hj
    all_goals simp only [C,D,Nat.dist]; split_ifs <;> omega
  have r := ((r1.tail ab).tail bc).tail cd
  by_cases h : c = 2
  · have eq : D = state 0 (2*c+1) ∅ := by
      funext i; simp only [D,state,Finset.image_empty,Finset.notMem_empty,if_false]; split_ifs <;> omega
    rwa [←eq]
  have r2 := ends (c-3) 1 D (by intro i hl hr; simp only [D]; split_ifs <;> omega) (c-2) (Or.inr (by omega))
  refine r.trans (r2.tail ⟨c-2,0,?_,?_,?_,?_,?_,?_⟩)
  all_goals try intros i hi hj
  all_goals simp only [cleared,D,state,Nat.dist,Finset.image_empty,Finset.notMem_empty,if_false]; split_ifs <;> omega
end A377307Endpoint

namespace A377307Endpoint
def mv (a : Board) (s t : ℕ) : Board := fun i =>
  if i = s then 0 else if i = t then a t + a s else a i
lemma mv_move (a : Board) (s t : ℕ) (hs : 0 < a s) (ht : 0 < a t)
    (hd : Nat.dist s t = a s) (hne : s ≠ t) : Move a (mv a s t) := by
  refine ⟨s,t,hs,ht,hd,?_,?_,?_⟩
  · simp [mv]
  · have hne' : t ≠ s := Ne.symm hne
    simp [mv, hne, hne']
  · intro i his hit
    simp [mv, his, hit]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem oneStartBase :
    Reach (state 11 1 ({1} : Finset ℕ)) (state 0 13 (∅ : Finset ℕ)) := by
  let b0 := state 11 1 ({1} : Finset ℕ)
  let b1 := mv b0 1 0
  let b2 := mv b1 2 3
  let b3 := mv b2 4 3
  let b4 := mv b3 3 0
  let b5 := mv b4 5 6
  let b6 := mv b5 7 6
  let b7 := mv b6 6 9
  let b8 := mv b7 9 13
  let b9 := mv b8 11 10
  let b10 := mv b9 10 8
  let b11 := mv b10 13 8
  let b12 := mv b11 8 0
  have h01 : Move b0 b1 := mv_move _ _ _ (by norm_num [b0,state]) (by norm_num [b0,state]) (by norm_num [b0,state, Nat.dist]) (by omega)
  have h12 : Move b1 b2 := mv_move _ _ _ (by simp [b1,b0,mv,state] <;> omega) (by simp [b1,b0,mv,state] <;> omega) (by norm_num [b1,b0,mv,state, Nat.dist]) (by omega)
  have h23 : Move b2 b3 := mv_move _ _ _ (by simp [b2,b1,b0,mv,state] <;> omega) (by simp [b2,b1,b0,mv,state] <;> omega) (by norm_num [b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have h34 : Move b3 b4 := mv_move _ _ _ (by simp [b3,b2,b1,b0,mv,state] <;> omega) (by simp [b3,b2,b1,b0,mv,state] <;> omega) (by norm_num [b3,b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have h45 : Move b4 b5 := mv_move _ _ _ (by simp [b4,b3,b2,b1,b0,mv,state] <;> omega) (by simp [b4,b3,b2,b1,b0,mv,state] <;> omega) (by norm_num [b4,b3,b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have h56 : Move b5 b6 := mv_move _ _ _ (by simp [b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by simp [b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by norm_num [b5,b4,b3,b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have h67 : Move b6 b7 := mv_move _ _ _ (by simp [b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by simp [b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by norm_num [b6,b5,b4,b3,b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have h78 : Move b7 b8 := mv_move _ _ _ (by simp [b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by simp [b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by norm_num [b7,b6,b5,b4,b3,b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have h89 : Move b8 b9 := mv_move _ _ _ (by simp [b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by simp [b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by norm_num [b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have h910 : Move b9 b10 := mv_move _ _ _ (by simp [b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by simp [b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by norm_num [b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have h1011 : Move b10 b11 := mv_move _ _ _ (by simp [b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by simp [b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by norm_num [b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have h1112 : Move b11 b12 := mv_move _ _ _ (by simp [b11,b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by simp [b11,b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state] <;> omega) (by norm_num [b11,b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state, Nat.dist]) (by omega)
  have heq0 : b0 = state 11 1 ({1} : Finset ℕ) := rfl
  have heq12 : b12 = state 0 13 (∅ : Finset ℕ) := by
    funext i
    by_cases hi0 : i = 0
    · subst i
      norm_num [b12,b11,b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state]
    · by_cases hil : i ≤ 13
      · interval_cases i <;> norm_num [b12,b11,b10,b9,b8,b7,b6,b5,b4,b3,b2,b1,b0,mv,state]
      · have hi14 : 14 ≤ i := by omega
        have step (a : Board) (s t : ℕ) (hs : s ≤ 13) (ht : t ≤ 13) : mv a s t i = a i := by
          simp [mv,show i ≠ s by omega,show i ≠ t by omega]
        simp only [b12,b11,b10,b9,b8,b7,b6,b5,b4,b3,b2,b1]
        repeat rw [step _ _ _ (by decide) (by decide)]
        simp [b0,state,hi0,show ¬ i < 11 by omega, show i ≠ 11 by omega, show i ≠ 13 by omega]
  rw [← heq0, ← heq12]
  have r01 : Reach b0 b1 := Relation.ReflTransGen.single h01
  exact (((((((((((r01.tail h12).tail h23).tail h34).tail h45).tail h56).tail h67).tail h78).tail h89).tail h910).tail h1011).tail h1112)
end A377307Endpoint

namespace A377307Endpoint
private def word (n k : ℕ) := n * 2 ^ (k+1) + 2 ^ k - 1
private theorem word_succ (n k : ℕ) : word n (k+1) = word n k * 2 + 1 := by
  have h : 0 < (2:ℕ)^k := pow_pos (by decide) _
  simp only [word, pow_succ, ←Nat.mul_assoc]; omega
private theorem word_bits (n k i : ℕ) : (word n k).testBit i =
    if i<k then true else (n*2).testBit (i-k) := by
  induction k generalizing i with
  | zero => simp [word]
  | succ k ih =>
    rw [word_succ]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, show (word n k * 2 + 1) / 2 = word n k by omega, ih]
      simp

theorem bits_layout (n : ℕ) : ∃ t : Finset ℕ, (∀ j ∈ t, 0 < j) ∧ ∀ x : ℕ,
    (fun i => if (n * 2 ^ ((x+1)+1) + 2 ^ (x+1) - 1).testBit i then (1:ℕ) else 0) = state x 1 t := by
  let t := (Finset.range (2*n+1)).filter (fun j => (n*2).testBit j)
  have ht (j : ℕ) : j ∈ t ↔ (n*2).testBit j = true := by
    simp only [t, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro h
    by_contra! hj
    have hj' : n*2 < 2^j := by have this : n*2 < 2^(n*2) := Nat.lt_two_pow_self; exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_false_of_lt hj'] at h
    contradiction
  refine ⟨t,?_,?_⟩
  · intro j hj
    have h := (ht j).mp hj
    by_contra! hn
    have : j=0 := by omega
    simp [this, Nat.testBit_zero] at h
  · intro x; funext i
    change (if (word n (x+1)).testBit i then 1 else 0) = _
    rw [word_bits]
    by_cases h : i < x
    · simp [state,h,show i < x+1 by omega]
    by_cases e : i = x
    · subst i; simp [state]
    have miss : ¬ i < x+1 := by omega
    have eqv : i ∈ t.image (fun j => x+1+j) ↔ (n*2).testBit (i-(x+1)) = true := by
      constructor
      · intro hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        simpa using (ht j).mp hj
      · intro hb; exact Finset.mem_image.mpr ⟨_,(ht _).mpr hb,by omega⟩
    simp [state,h,e,miss,eqv]
end A377307Endpoint

namespace A377307Endpoint

def liftBoard (u : ℕ) (a f : Board) : Board := fun i => if i < u then f i else a (i-u) + f i

theorem shiftFrame {a b : Board} (u : ℕ) (f : Board)
    (r : Relation.ReflTransGen Move a b) (h : ∀ i, 0 < a i → f (i+u)=0) :
    Relation.ReflTransGen Move (liftBoard u a f) (liftBoard u b f) := by
  suffices P : Relation.ReflTransGen Move (liftBoard u a f) (liftBoard u b f) ∧
      (∀ i, 0 < b i → f (i+u)=0) from P.1
  induction r with
  | refl => exact ⟨.refl,h⟩
  | @tail b c r e ih =>
    obtain ⟨s,t,hs,ht,hd,hz,hp,ho⟩ := e
    have fs := ih.2 s hs
    have ft := ih.2 t ht
    have atShift (a : Board) (i : ℕ) : liftBoard u a f (i+u) = a i + f (i+u) := by
      simp [liftBoard,show ¬i+u<u by omega]
    constructor
    · refine ih.1.tail ⟨s+u,t+u,?_,?_,?_,?_,?_,?_⟩
      · simpa [atShift,fs] using hs
      · simpa [atShift,ft] using ht
      · simp only [atShift,fs,Nat.add_zero,Nat.dist] at *; omega
      · simp [atShift,hz,fs]
      · simp [atShift,hp,fs,ft]
      · intro i hi hj
        by_cases hu : i<u
        · simp [liftBoard,hu]
        · simp only [liftBoard, if_neg hu, ho (i-u) (by omega) (by omega)]
    · intro i hi
      by_cases his : i=s
      · subst i; omega
      by_cases hit : i=t
      · subst i; exact ft
      exact ih.2 i (by rwa [←ho i his hit])
end A377307Endpoint

namespace A377307Endpoint

def frogFrame (y k : ℕ) (T : Finset ℕ) : Board := fun i =>
  if i < y ∨ ∃ j ∈ T, i = y+k+j then 1 else 0

theorem stateLift {x m y k off : ℕ} {U T : Finset ℕ} (hk : k=x+m+off) (hm : 0 < m)
    (hs : ∀ j ∈ U, ∀ z ∈ T, j ≠ z+off) :
    state (y+x) m (U ∪ T.image (·+off)) = liftBoard y (state x m U) (frogFrame y k T) ∧
    ∀ i, 0 < state x m U i → frogFrame y k T (i+y) = 0 := by
  subst k
  have hh (i : ℕ) (z : ℕ) (hz : z ∈ T) (hi : i = x+m+off+z) : state x m U i = 0 := by
    have hn : i ∉ U.image (fun j => x+m+j) := by
      intro H
      rcases Finset.mem_image.mp H with ⟨j,hj,he⟩
      exact hs j hj z hz (by omega)
    simp [state, show ¬i<x by omega, show i≠x by omega, hn]
  constructor
  · funext i
    by_cases hy : i<y
    · simp [state,liftBoard,frogFrame,hy,show i<y+x by omega]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hy)
    by_cases ht : ∃ j ∈ T, q=x+m+off+j
    · obtain ⟨z,hz,hq⟩ := ht
      have hh' := hh q z hz hq
      have hmem : y+q ∈ (U ∪ T.image (·+off)).image (fun j => y+x+m+j) := by
        apply Finset.mem_image.mpr; exact ⟨z+off,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz),by omega⟩
      have hhf : ∃ j ∈ T, y+q = y+(x+m+off)+j := ⟨z,hz,by omega⟩
      simp only [liftBoard, if_neg (show ¬ y+q < y by omega), Nat.add_sub_cancel_left, hh', frogFrame, hhf, or_true, if_true, Nat.zero_add]
      simp only [state, if_neg (show ¬ y+q < y+x by omega), if_neg (show y+q ≠ y+x by omega), if_pos hmem]
    · have hhf : ¬∃ j ∈ T, y+q = y+(x+m+off)+j := by
        rintro ⟨z,hz,he⟩; exact ht ⟨z,hz,by omega⟩
      have mem : y+q ∈ (U ∪ T.image (·+off)).image (fun j => y+x+m+j) ↔ q ∈ U.image (fun j => x+m+j) := by
        constructor
        · intro h; rcases Finset.mem_image.mp h with ⟨j,hj,he⟩
          rcases Finset.mem_union.mp hj with hu|ha
          · exact Finset.mem_image.mpr ⟨j,hu,by omega⟩
          · rcases Finset.mem_image.mp ha with ⟨v,hv,rfl⟩; exact False.elim (ht ⟨v,hv,by omega⟩)
        · intro h; rcases Finset.mem_image.mp h with ⟨j,hj,he⟩
          exact Finset.mem_image.mpr ⟨j,Finset.mem_union_left _ hj,by omega⟩
      simp only [liftBoard, frogFrame, if_neg (show ¬ y+q < y by omega), Nat.add_sub_cancel_left, hhf, or_false, Nat.add_zero, state, Nat.add_lt_add_iff_left, Nat.add_right_inj, mem]
  · intro i hi
    have ht : ¬∃ j ∈ T, i+y=y+(x+m+off)+j := by
      rintro ⟨j,hj,he⟩; have := hh i j hj (by omega); omega
    simp [frogFrame,ht]
end A377307Endpoint

namespace A377307Endpoint

theorem toPlainTail {x m y off m' : ℕ} {U T : Finset ℕ}
    (hk : m'=x+m+off) (hm : 0 < m) (hs : ∀ j ∈ U, ∀ z ∈ T, j ≠ z+off)
    (r : Reach (state x m U) (state 0 m' ∅)) :
    Reach (state (y+x) m (U ∪ T.image (·+off))) (state y m' T) := by
  have ha := stateLift (y:=y) hk hm hs
  have hb := stateLift (y:=y) (x:=0) (m:=m') (k:=m') (off:=0) (U:=∅) (T:=T) (by omega) (by omega) (by simp)
  have r' := shiftFrame y (frogFrame y m' T) r ha.2
  rw [←ha.1, ←hb.1] at r'
  simpa using r'

theorem absorbLift (y m d : ℕ) (hm : 0 < m) (hd : 2 ≤ d) (t : Finset ℕ)
    (ht : ∀ j ∈ t, d ≤ j)
    (r : Reach (state (m+d+3) m {d}) (state 0 (m+d+m+4) ∅)) :
    let s := m+d
    Reach (state (y+s+3) m (insert d (t.image (·+1)))) (state y (s+m+4) t) := by
  have H := toPlainTail (off:=1) (y:=y) (T:=t) (by omega) hm (by intro j hj z hz; simp at hj; have := ht z hz; omega) r
  simpa [Nat.add_assoc] using H

theorem manyStartLift (y c : ℕ) (hc : 2 ≤ c) (t : Finset ℕ) (ht : ∀ j ∈ t, 2 ≤ j)
    (r : Reach (state c 1 (Finset.Icc 1 c)) (state 0 (2*c+1) ∅)) :
    Reach (state (y+c) 1 (Finset.Icc 1 c ∪ t.image (fun j => c+j))) (state y (2*c+1) t) := by
  have H := toPlainTail (off:=c) (y:=y) (T:=t) (by omega) (by decide) (by intro j hj z hz; have := (Finset.mem_Icc.mp hj).2; have := ht z hz; omega) r
  simpa only [Nat.add_comm c] using H

theorem oneStartLift (y : ℕ) (t : Finset ℕ) (ht : ∀ j ∈ t, 2 ≤ j)
    (r : Reach (state 11 1 {1}) (state 0 13 ∅)) :
    Reach (state (y+11) 1 (insert 1 (t.image (·+1)))) (state y 13 t) := by
  have H := toPlainTail (off:=1) (y:=y) (T:=t) (by decide) (by decide) (by intro j hj z hz; simp at hj; have := ht z hz; omega) r
  simpa using H
end A377307Endpoint

namespace A377307Endpoint

private theorem completeEmpty (m : ℕ) (hm : 0 < m) : Good m ∅ := by
  refine ⟨0, _, Relation.ReflTransGen.refl, 0, ?_, ?_⟩
  · simpa [state] using hm
  · intro i hi; simp [state,hi]

private theorem win_pre {a b : Board} (r : Reach a b) : win b → win a := by
  rintro ⟨z,hz,h⟩; exact ⟨z,r.trans hz,h⟩

abbrev AbsorbSpec := ∀ (y m d : ℕ), 0 < m → 2 ≤ d → ∀ (t : Finset ℕ),
  (∀ j ∈ t, d ≤ j) → Reach (state (y+(m+d)+3) m (insert d (t.image (·+1)))) (state y ((m+d)+m+4) t)
abbrev OneSpec := ∀ (y : ℕ) (t : Finset ℕ), (∀ j ∈ t, 2 ≤ j) →
    Reach (state (y+11) 1 (insert 1 (t.image (·+1)))) (state y 13 t)
abbrev ManySpec := ∀ (y c : ℕ), 2 ≤ c → ∀ (t : Finset ℕ), (∀ j ∈ t, 2 ≤ j) →
    Reach (state (y+c) 1 (Finset.Icc 1 c ∪ t.image (fun j => c+j))) (state y (2*c+1) t)

theorem separated (absorb : AbsorbSpec) (t : Finset ℕ) : ∀ m, 0 < m → (∀ j ∈ t, 2 ≤ j) → Good m t := by
  induction ht : t.card using Nat.strong_induction_on generalizing t with
  | h k ih =>
    intro m hm hall
    by_cases h : t.Nonempty
    · let d := t.min' h
      have hd : d ∈ t := Finset.min'_mem _ _
      have h2 := hall _ hd
      let u := (t.erase d).image (·-1)
      have hu j (hj : j ∈ u) : d ≤ j := by
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
        have hle := Finset.min'_le t a ha
        change d ≤ a at hle
        omega
      have hh : t = insert d (u.image (·+1)) := by
        ext i; simp only [Finset.mem_insert,Finset.mem_image,u,Finset.mem_erase]
        constructor
        · intro hi; by_cases e : i=d
          · exact Or.inl e
          · exact Or.inr ⟨i-1,⟨i,⟨e,hi⟩,rfl⟩,by have := hall _ hi; omega⟩
        · rintro (rfl|⟨j,⟨a,⟨hne,ha⟩,rfl⟩,rfl⟩)
          · exact hd
          · simpa [Nat.sub_add_cancel (show 1 ≤ a by have := hall _ ha; omega)] using ha
      have hlt : u.card < k := by
        have le : u.card ≤ (t.erase d).card := Finset.card_image_le
        have := Finset.card_erase_lt_of_mem hd
        omega
      obtain ⟨y,hy⟩ := ih u.card hlt u rfl ((m+d)+m+4) (by omega) (fun j hj => le_trans h2 (hu j hj))
      rw [hh]; exact ⟨_,win_pre (absorb y m d hm h2 u hu) hy⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]; exact completeEmpty m hm

theorem prefixDecomp (t : Finset ℕ) (ht : ∀ j ∈ t, 0 < j) :
    ∃ (c : ℕ) (u : Finset ℕ), (∀ j ∈ u, 2 ≤ j) ∧ t = Finset.Icc 1 c ∪ u.image (fun j => c+j) := by
  classical
  have ex : ∃ j : ℕ, 0 < j ∧ j ∉ t := by
    let z := t.sup id + 1
    refine ⟨z, Nat.zero_lt_succ _, fun hz => ?_⟩
    have le : z ≤ t.sup id := Finset.le_sup (f:=id) hz
    dsimp [z] at le; omega
  let a := Nat.find ex
  have ha : 0<a ∧ a∉t := Nat.find_spec ex
  let c := a-1
  have hc : c+1=a := by dsimp [c]; omega
  let u := (t.filter (fun j => a<j)).image (·-c)
  refine ⟨c,u,?_,?_⟩
  · intro j hj; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have := (Finset.mem_filter.mp hi).2; omega
  · ext j
    simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_image,u,Finset.mem_filter]
    constructor
    · intro hj
      by_cases h : j ≤ c
      · exact Or.inl ⟨ht j hj,h⟩
      · have hj' : j ≠ a := fun he => ha.2 (he ▸ hj)
        exact Or.inr ⟨j-c,⟨j,⟨hj,by omega⟩,rfl⟩,by omega⟩
    · rintro (⟨hj1,hj2⟩|⟨_,⟨i,⟨hi,hai⟩,rfl⟩,rfl⟩)
      · by_contra hn
        have le : a ≤ j := Nat.find_min' ex ⟨hj1,hn⟩
        omega
      · simpa [show c+(i-c)=i by omega] using hi

theorem allGood (hab : AbsorbSpec) (ho : OneSpec) (hmany : ManySpec)
    (t : Finset ℕ) (ht : ∀ j ∈ t, 0 < j) : Good 1 t := by
  obtain ⟨c,u,hu,he⟩ := prefixDecomp t ht
  rcases c with _|c
  · have he0 : t = u := by simpa using he
    rw [he0]; exact separated hab u 1 (by decide) hu
  · rcases c with _|c
    · obtain ⟨y,hy⟩ := separated hab u 13 (by decide) hu
      rw [he]; simpa [Nat.add_comm 1, Finset.Icc_self] using (show Good 1 (insert 1 (u.image (·+1))) from ⟨_,win_pre (ho y u hu) hy⟩)
    · obtain ⟨y,hy⟩ := separated hab u (2*(c+2)+1) (by omega) hu
      rw [he]; exact ⟨_,win_pre (hmany y (c+2) (by omega) u hu) hy⟩
end A377307Endpoint

open A377307Endpoint in
theorem OMA.solution : type_of% @OMA.S_oeis_a377307.main := by
  intro n
  obtain ⟨t,ht,hbits⟩ := bits_layout n
  have hab : AbsorbSpec := fun y m d hm hd t ht =>
    absorbLift y m d hm hd t ht (absorbBaseFrom anyTarget m d hm hd)
  have ho : OneSpec := fun y t ht => oneStartLift y t ht oneStartBase
  have hmany : ManySpec := fun y c hc t ht => manyStartLift y c hc t ht (manyBase c hc)
  obtain ⟨x,hx⟩ := allGood hab ho hmany t ht
  refine ⟨x+1, by omega, ?_⟩
  change win (fun i => if (n * 2 ^ ((x+1)+1) + 2 ^ (x+1) - 1).testBit i then 1 else 0)
  rw [hbits x]
  exact hx
