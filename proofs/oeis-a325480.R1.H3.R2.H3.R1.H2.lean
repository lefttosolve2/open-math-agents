import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

open private A325480Modular.divisorChoices from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace A325480Modular
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  candidateMask remainingChoices checkedRanks prepareTest PreparedTest calculateRank
  PreparedTest.mk PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table
  cachedTable readRank compatibleWith remainingGap lowest highest
  from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace Cert

/-- Light check: the pivot rejects every cofactor, whatever the residue mask. -/
def deadAt (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (pivot : ℕ × ℤ) : Bool :=
  (remainingChoices N state pivot.2 unsel).all fun u =>
    (checkedRanks
      (((state.filter (fun a => a.1 != pivot.1)).map
        fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod*u) []
      ((state.filter (fun a => a.1 != pivot.1)).filterMap
        fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))).isNone

theorem foldl_zero {α : Type} (f : ℕ → α → ℕ) (l : List α) (h : ∀ u ∈ l, f 0 u = 0) :
    l.foldl f 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a (List.mem_cons_self ..)]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem candidateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    candidateMask N state pivot (remainingChoices N state pivot.2 unsel) allowed = 0 := by
  unfold candidateMask
  apply foldl_zero
  intro u hu
  have hu' := List.all_eq_true.mp h u hu
  simp only [Option.isNone_iff_eq_none] at hu'
  simp only [hu']
  split <;> simp_all

theorem foldl_kill {α : Type} (g : ℕ → α → ℕ) (hz : ∀ x, g 0 x = 0) (l : List α) (x : α)
    (hx : x ∈ l) (hk : ∀ m, g m x = 0) (a : ℕ) : l.foldl g a = 0 := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hk]
      exact foldl_zero g l (fun u _ => hz u)
    · exact ih hx _

theorem stateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (hp : pivot ∈ state) (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    stateMask N state unsel allowed = 0 := by
  unfold stateMask
  refine foldl_kill _ (fun x => by simp) state pivot hp (fun m => ?_) allowed
  split
  · rfl
  · exact candidateMask_dead h m

theorem siftMask_nil (N : ℕ) (rem : List ℕ) : siftMask N rem [] = [] := by
  induction rem with
  | nil => rfl
  | cons p rem ih => simp [siftMask, nextMaskStates]

theorem siftMask_cons (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N (p :: rem) states = siftMask N rem (nextMaskStates N p rem states) := by
  rw [siftMask]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, siftMask_nil]
  · rfl

theorem nextMaskStates_flat (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    nextMaskStates N p rem states = states.flatMap fun s => nextMaskStates N p rem [s] := by
  simp [nextMaskStates]

theorem siftMask_split (N : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N rem states = [] ↔ ∀ s ∈ states, siftMask N rem [s] = [] := by
  induction rem generalizing states with
  | nil =>
    cases states with
    | nil => simp [siftMask]
    | cons s t =>
      simp only [siftMask]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h s (List.mem_cons_self ..)) (by simp)
  | cons p rem ih =>
    simp only [siftMask_cons]
    rw [ih, nextMaskStates_flat]
    constructor
    · intro h s hs
      rw [ih]
      intro t ht
      exact h t (List.mem_flatMap.mpr ⟨s,hs,ht⟩)
    · intro h t ht
      obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
      exact (ih _).mp (h s hs) t ht

/-- A state is finished: its mask dies, or everything below it dies. -/
def Done (N : ℕ) (rem : List ℕ) (state : List (ℕ × ℤ)) : Prop :=
  ∀ a, stateMask N state rem a = 0 ∨ siftMask N rem [(state,stateMask N state rem a)] = []

def offsets (N : ℕ) : List ℤ := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)

def valid (N : ℕ) (state : List (ℕ × ℤ)) (x : ℤ) : Bool :=
  state.all (fun (_,y) => x != y && (x-y).natAbs < N)

theorem expand_sound {N p : ℕ} {rem : List ℕ} {state : List (ℕ × ℤ)}
    (h : ∀ x ∈ offsets N, valid N state x = true → Done N rem ((p,x) :: state)) (b : ℕ) :
    siftMask N (p :: rem) [(state,b)] = [] := by
  rw [siftMask_cons, siftMask_split]
  intro t ht
  simp only [nextMaskStates, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_filterMap] at ht
  obtain ⟨x,hx,hx2⟩ := ht
  split at hx2
  · rename_i hv
    split at hx2
    · cases hx2
    · rename_i hne
      cases hx2
      rcases h x hx hv b with h0 | h0
      · exact absurd h0 hne
      · exact h0
  · cases hx2

def chkKids (N p : ℕ) (f : List (ℕ × ℤ) → ℕ → Option ℕ) (state : List (ℕ × ℤ)) :
    List ℤ → ℕ → Option ℕ
  | [], c => some c
  | x :: xs, c =>
    if valid N state x then
      match f ((p,x) :: state) c with
      | none => none
      | some c' => chkKids N p f state xs c'
    else chkKids N p f state xs c

def deadIdx (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match state[k]? with
  | some pivot => deadAt N state unsel pivot
  | none => false

def chkNode (N : ℕ) : List ℕ → List (ℕ × ℤ) → ℕ → Option ℕ
  | [], state, c => if c % 16 != 0 && deadIdx N state [] (c % 16 - 1) then some (c / 16) else none
  | p :: rem, state, c =>
    if c % 16 = 0 then chkKids N p (chkNode N rem) state (offsets N) (c / 16)
    else if deadIdx N state (p :: rem) (c % 16 - 1) then some (c / 16) else none

theorem chkKids_sound {N p : ℕ} {f : List (ℕ × ℤ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P s) {state : List (ℕ × ℤ)} :
    ∀ (xs : List ℤ) (c c' : ℕ), chkKids N p f state xs c = some c' →
      ∀ x ∈ xs, valid N state x = true → P ((p,x) :: state)
  | [], _, _, _, x, hx, _ => by cases hx
  | y :: ys, c, c', h, x, hx, hv => by
    rw [chkKids] at h
    by_cases hy : valid N state y = true
    · rw [if_pos hy] at h
      cases hfy : f ((p,y) :: state) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf _ _ _ hfy
        · exact chkKids_sound hf ys c2 c' h x hx hv
    · rw [if_neg hy] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hv hy
      · exact chkKids_sound hf ys c c' h x hx hv

theorem deadIdx_done {N : ℕ} {state : List (ℕ × ℤ)} {rem : List ℕ} {k : ℕ}
    (h : deadIdx N state rem k = true) : Done N rem state := by
  unfold deadIdx at h
  split at h
  · rename_i pivot hk
    exact fun a => Or.inl (stateMask_dead (List.mem_of_getElem? hk) h a)
  · cases h

theorem chkNode_sound (N : ℕ) : ∀ (rem : List ℕ) (state : List (ℕ × ℤ)) (c c' : ℕ),
    chkNode N rem state c = some c' → Done N rem state
  | [], state, c, c', h => by
    rw [chkNode] at h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      exact deadIdx_done hd.2
    · cases h
  | p :: rem, state, c, c', h => by
    rw [chkNode] at h
    split at h
    · exact fun a => Or.inr (expand_sound
        (chkKids_sound (fun s c c' hs => chkNode_sound N rem s c c' hs) _ _ _ h) _)
    · split at h
      · rename_i hd
        exact deadIdx_done hd
      · cases h


def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

def chkRange (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) : Bool :=
  (chkKids N p (chkNode N rem) (seedSt N i)
    ((List.range' lo (hi-lo)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)) c).isSome

/-- Every first-level offset with index in the range leads to a finished state. -/
def Cov (N p : ℕ) (rem : List ℕ) (i lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → valid N (seedSt N i) ((j : ℤ)-((N-1 : ℕ) : ℤ)) = true →
    Done N rem ((p,(j : ℤ)-((N-1 : ℕ) : ℤ)) :: seedSt N i)

theorem Cov.of {N p : ℕ} {rem : List ℕ} {i lo hi c : ℕ}
    (h : chkRange N p rem i lo hi c = true) : Cov N p rem i lo hi := by
  intro j h1 h2 hv
  obtain ⟨c',hc⟩ := Option.isSome_iff_exists.mp h
  exact chkKids_sound (fun s c c' hs => chkNode_sound N rem s c c' hs) _ _ _ hc _
    (List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨h1,by omega⟩,rfl⟩) hv

theorem Cov.app {N p : ℕ} {rem : List ℕ} {i a b c : ℕ}
    (h1 : Cov N p rem i a b) (h2 : Cov N p rem i b c) : Cov N p rem i a c := by
  intro j hl hh hv
  by_cases hj : j < b
  · exact h1 j hl hj hv
  · exact h2 j (Nat.le_of_not_lt hj) hh hv

theorem Cov.seed {N p : ℕ} {rem : List ℕ} {i : ℕ} (hr : ownerRemainder N = p :: rem)
    (h : Cov N p rem i 0 (2*N-1)) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0
  · simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hx, if_false]
    rw [hr, expand_sound (fun x hx hv => ?_)]
    · rfl
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact h j (Nat.zero_le _) (List.mem_range.mp hj) hv

theorem seed_zero {N i : ℕ} (hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]


end Cert

namespace Fast

def inP (q : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight 140132362412 q) 1) 1

def dec (N j : ℕ) : ℤ := (j : ℤ)-((N-1 : ℕ) : ℤ)

def decS (N : ℕ) (a : ℕ × ℕ) : ℕ × ℤ := (a.1,dec N a.2)

def fdist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

def vgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.beq (Nat.mod n q) 0 then Nat.succ (vgo q f (Nat.div n q)) else 0

def vq (q n : ℕ) : ℕ := bif Nat.beq n 0 then 0 else vgo q 7 n

def lgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.ble q n then Nat.succ (lgo q f (Nat.div n q)) else 0

def lg (q n : ℕ) : ℕ := lgo q 7 n

def tup (t : PreparedTest) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,PreparedTest.period t,PreparedTest.table t)

def finv (m q t : ℕ) : ℕ :=
  (fun di => bif Nat.beq (Nat.mod (Nat.mul di t) m) 1 then di else (t.gcdA m % (m : ℤ)).toNat)
    (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m)

def prepK (p g m t : ℕ) : Option PreparedTest :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (PreparedTest.mk g m (t.gcdA m % (m : ℤ)).toNat T tb)

def fprepK (p q g m t : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (g,m,finv m q t,T,tb)

def fprepD (N p q : ℕ) (neg : Bool) (d : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (fun g => (fun m =>
      fprepK p q g m ((fun t0 => bif neg then Nat.mod (Nat.sub m t0) m else t0) (Nat.mod (Nat.div d g) m)))
    (Nat.div (Nat.pow q (Nat.succ (lg q (Nat.sub N 1)))) g)) (Nat.pow q (vq q d))

def frank (c f m di T tb : ℕ) : ℕ :=
  (fun ir => bif Nat.blt ir T then Nat.mod (Nat.sub T ir) T else T)
    (Nat.mod (Nat.shiftRight tb (Nat.mul 11 (Nat.mod (Nat.mul di (Nat.mod (Nat.div c f) m)) m))) 2048)

def fcompat (T r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (T2,r2) :: rest => (fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2) && fcompat T r rest

def fcr (c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => false
  | known, (f,m,di,T,tb) :: rest =>
    (fun r => bif Nat.blt r T && fcompat T r known then fcr c ((T,r) :: known) rest else true)
      (frank c f m di T tb)

def fallK (g : ℕ → Bool) (q : ℕ) : ℕ → ℕ → Bool
  | 0, acc => g acc
  | e+1, acc => g acc && fallK g q e (Nat.mul acc q)

def fall (f : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => f acc
  | (q,e) :: rest, acc => fallK (fun a => fall f rest a) q e acc

def flo : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => flo r (bif Nat.ble a j then a else j)

def fhi : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => fhi r (bif Nat.ble j a then a else j)

def fcap (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) : ℕ :=
  Nat.sub (Nat.sub N 1)
    ((fun a b => bif Nat.ble a b then a else b) (Nat.sub jp (flo st jp)) (Nat.sub (fhi st jp) jp))

def fkn (jp : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q,j) :: r => Nat.mul (Nat.pow q (vq q (fdist jp j))) (fkn jp r)

def fguard (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) : Bool :=
  Nat.ble N 40 && st.all (fun a => inP a.1 && Nat.blt a.2 80) && unsel.all inP

def fdeadAt (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) : Bool :=
  bif fguard N st unsel && inP pv.1 && Nat.blt pv.2 80 then
    (fun others =>
      fall (fun c => fcr c [] (others.filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2))) (fkn pv.2 others))
      (st.filter fun a => !(Nat.beq a.1 pv.1))
  else Cert.deadAt N (st.map (decS N)) unsel (decS N pv)

def fvalid (N j : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (_,i) :: r => !(Nat.beq j i) && Nat.blt (fdist j i) N && fvalid N j r

def fdeadIdx (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match st[k]? with
  | some pv => fdeadAt N st unsel pv
  | none => false

def fkids (N p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid N j st then
      match f ((p,j) :: st) c with
      | none => none
      | some c' => fkids N p f st n (Nat.succ j) c'
    else fkids N p f st n (Nat.succ j) c

def fnode (N : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | [], st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st [] (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | p :: rem, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      fkids N p (fnode N rem) st (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 16)
    else bif fdeadIdx N st (p :: rem) (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

def fRange (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) : Bool :=
  (fkids N p (fnode N rem) [(3,i),(2,Nat.sub N 1)] (Nat.sub hi lo) lo c).isSome


theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

theorem nblt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt]

theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp

theorem inP_lt {q : ℕ} (h : inP q = true) : q < 38 := by
  by_contra hq
  have h38 : 38 ≤ q := by omega
  have h0 : Nat.shiftRight 140132362412 q = 0 := by
    change 140132362412 >>> q = 0
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    calc 140132362412 < 2^38 := by norm_num
      _ ≤ 2^q := Nat.pow_le_pow_right (by norm_num) h38
  rw [inP, h0] at h
  exact absurd h (by decide)

theorem inP_prime {q : ℕ} (h : inP q = true) : q.Prime := by
  have hq := inP_lt h
  interval_cases q <;> first | exact absurd h (by decide) | norm_num

theorem vgo_eq {q : ℕ} (hq : q.Prime) : ∀ (f n : ℕ), n ≠ 0 → n < q^f → vgo q f n = n.factorization q
  | 0, n, h0, h => by
    simp at h; exact absurd h h0
  | f+1, n, h0, h => by
    rw [vgo]
    by_cases hd : q ∣ n
    · have hm : Nat.beq (Nat.mod n q) 0 = true := by
        rw [nbeq, decide_eq_true_eq]; exact Nat.mod_eq_zero_of_dvd hd
      rw [hm, cond_true]
      obtain ⟨k,rfl⟩ := hd
      have hk : k ≠ 0 := by rintro rfl; simp at h0
      have hdiv : Nat.div (q*k) q = k := Nat.mul_div_cancel_left k hq.pos
      have hlt : k < q^f := by
        rw [pow_succ'] at h; exact Nat.lt_of_mul_lt_mul_left h
      rw [hdiv, vgo_eq hq f k hk hlt, Nat.factorization_mul hq.ne_zero hk]
      simp [hq.factorization_self]; omega
    · have hm : Nat.beq (Nat.mod n q) 0 = false := by
        rw [nbeq, decide_eq_false_iff_not]; exact fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [hm, cond_false, Nat.factorization_eq_zero_of_not_dvd hd]

theorem vq_eq {q n : ℕ} (hq : q.Prime) (hn : n < q^7) : vq q n = n.factorization q := by
  unfold vq
  by_cases h0 : n = 0
  · subst h0; simp
  · have : Nat.beq n 0 = false := by rw [nbeq, decide_eq_false_iff_not]; exact h0
    rw [this, cond_false]; exact vgo_eq hq 7 n h0 hn

theorem lgo_eq {q : ℕ} (hq : 1 < q) : ∀ (f n : ℕ), n < q^f → lgo q f n = Nat.log q n
  | 0, n, h => by
    have h0 : n = 0 := by simpa using h
    subst h0; simp [lgo]
  | f+1, n, h => by
    rw [lgo]
    by_cases hle : q ≤ n
    · have hm : Nat.ble q n = true := by rw [nble, decide_eq_true_eq]; exact hle
      rw [hm, cond_true, Nat.log_of_one_lt_of_le hq hle]
      have hlt : n / q < q^f := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at h; exact h)
      show lgo q f (n / q) + 1 = _
      rw [lgo_eq hq f (n / q) hlt]
    · have hm : Nat.ble q n = false := by rw [nble, decide_eq_false_iff_not]; exact hle
      rw [hm, cond_false, Nat.log_of_lt (not_le.mp hle)]

theorem lg_eq {q n : ℕ} (hq : 1 < q) (hn : n < q^7) : lg q n = Nat.log q n := lgo_eq hq 7 n hn

theorem small_lt {q n : ℕ} (hq : 1 < q) (hn : n < 128) : n < q^7 :=
  lt_of_lt_of_le hn (le_trans (by norm_num : 128 ≤ 2^7) (Nat.pow_le_pow_left hq 7))

theorem fallK_eq (g : ℕ → Bool) (q : ℕ) : ∀ (e acc : ℕ),
    fallK g q e acc = (List.range (e+1)).all fun k => g (acc * q^k)
  | 0, acc => by simp [fallK]
  | e+1, acc => by
    rw [fallK, fallK_eq g q e, List.range_succ_eq_map (n := e+1), List.all_cons, List.all_map]
    simp [Function.comp_def, pow_succ', mul_assoc]

theorem dc_nil : A325480Modular.divisorChoices [] = [1] := rfl

theorem dc_cons (p e : ℕ) (rest : List (ℕ × ℕ)) : A325480Modular.divisorChoices ((p,e) :: rest) =
    (List.range (e+1)).flatMap fun k => (A325480Modular.divisorChoices rest).map fun d => p^k*d := by
  rw [A325480Modular.divisorChoices]

theorem fall_eq (f : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
    fall f l acc = (A325480Modular.divisorChoices l).all fun d => f (acc * d)
  | [], acc => by simp [fall, dc_nil]
  | (q,e) :: rest, acc => by
    rw [fall, fallK_eq, dc_cons, List.all_flatMap]
    congr 1; funext k
    rw [fall_eq f rest, List.all_map]
    simp [Function.comp_def, mul_assoc]

theorem fcompat_eq (T r : ℕ) : ∀ known : List (ℕ × ℕ), fcompat T r known = compatibleWith (T,r) known
  | [] => rfl
  | (T2,r2) :: rest => by
    rw [fcompat, fcompat_eq T r rest]
    simp only [compatibleWith, List.all_cons, nbeq, nmod]
    congr 1

theorem rank_eq (c : ℕ) (t : PreparedTest) : calculateRank c t = (PreparedTest.period t,
    frank c (PreparedTest.factor t) (PreparedTest.modulus t) (PreparedTest.deltaInverse t)
      (PreparedTest.period t) (PreparedTest.table t)) := by
  unfold calculateRank frank readRank
  simp only [nblt, Bool.cond_eq_ite, decide_eq_true_eq]
  rfl

theorem fcr_eq (c : ℕ) : ∀ (ts : List PreparedTest) (known : List (ℕ × ℕ)),
    fcr c known (ts.map tup) = (checkedRanks c known ts).isNone
  | [], known => by simp [fcr, checkedRanks]
  | t :: rest, known => by
    show fcr c known ((PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,
      PreparedTest.period t,PreparedTest.table t) :: rest.map tup) = _
    rw [fcr, checkedRanks]
    simp only [rank_eq, fcompat_eq, fcr_eq c rest, nblt, Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
    split <;> simp

theorem inv_unique {m t di : ℕ} (hdi : di % m = di) (h : (di * t) % m = 1) :
    (t.gcdA m % (m : ℤ)).toNat = di := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.mod_zero] at h
    have hd1 : di = 1 := Nat.dvd_one.mp (Dvd.intro t h)
    subst hd1
    have ht1 : t = 1 := by simpa using h
    subst ht1
    first | decide | rfl | simp
  · have hdm : di < m := by rw [← hdi]; exact Nat.mod_lt _ hm
    have hm1 : m ≠ 1 := by
      rintro rfl
      rw [Nat.mod_one] at h
      exact absurd h (by decide)
    have hmz : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have ha : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ℤ) = t.gcdA m % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmz)
    have halt : (t.gcdA m % (m : ℤ)).toNat < m := by
      have := Int.emod_lt_of_pos (t.gcdA m) (by exact_mod_cast hm : (0 : ℤ) < (m : ℤ))
      omega
    have h1 : ((di : ZMod m)) * (t : ZMod m) = 1 := by
      have : ((di * t : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        rw [← ZMod.natCast_mod (di * t) m, h]
      simpa using this
    have hcop : Nat.Coprime t m := by
      apply Nat.coprime_of_mul_modEq_one di
      show (t * di) % m = 1 % m
      rw [mul_comm, h, Nat.mod_eq_of_lt (by omega)]
    have h2 : (t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) = 1 := by
      have hb := Nat.gcd_eq_gcd_ab t m
      rw [hcop] at hb
      have hb' := congrArg (fun z : ℤ => (z : ZMod m)) hb
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero, Nat.cast_one, Int.cast_one] at hb'
      have hc : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = ((t.gcdA m : ℤ) : ZMod m) := by
        rw [← Int.cast_natCast, ha, ZMod.intCast_mod]
      rw [hc, ← hb']
    have he : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = (di : ZMod m) := by
      calc (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m)
          = ((di : ZMod m) * (t : ZMod m)) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) := by rw [h1, one_mul]
        _ = (di : ZMod m) * ((t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m)) := by ring
        _ = (di : ZMod m) := by rw [h2, mul_one]
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp he) halt hdm

theorem finv_eq (m q t : ℕ) : finv m q t = (t.gcdA m % (m : ℤ)).toNat := by
  unfold finv
  show (bif Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
    then Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m else _) = _
  cases hc : Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
  · rfl
  · rw [nbeq, decide_eq_true_eq] at hc
    rw [cond_true]
    exact (inv_unique (Nat.mod_mod _ _) hc).symm

theorem fprepK_eq (p q g m t : ℕ) : fprepK p q g m t = (prepK p g m t).map tup := by
  unfold fprepK prepK
  cases cachedTable p m with
  | none => rfl
  | some x =>
    obtain ⟨m',T,tb⟩ := x
    show some (g,m,finv m q t,T,tb) = _
    rw [finv_eq]; rfl

theorem prepareTest_K (N p q : ℕ) (d : ℤ) : prepareTest N p q d =
    prepK p (q^d.natAbs.factorization q) (q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q)
      ((d/((q^d.natAbs.factorization q : ℕ) : ℤ)) %
        ((q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q : ℕ) : ℤ)).toNat := rfl

theorem neg_mod (a M : ℕ) : ((-(a : ℤ)) % (M : ℤ)).toNat = (M - a % M) % M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hle : a % M ≤ M := (Nat.mod_lt a hM).le
    have h1 : (((M - a % M : ℕ)) : ℤ) = (M : ℤ) - (a : ℤ) % (M : ℤ) := by
      rw [Nat.cast_sub hle, Int.natCast_mod]
    have h2 : (-(a : ℤ)) % (M : ℤ) = ((M : ℤ) - (a : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have h3 : -(a : ℤ) - ((M : ℤ) - (a : ℤ) % (M : ℤ)) = (M : ℤ) * (-(1 + (a : ℤ) / (M : ℤ))) := by
        have := Int.emod_add_mul_ediv (a : ℤ) (M : ℤ)
        linarith
      rw [h3, Int.mul_emod_right]
    rw [h2, ← h1, ← Int.natCast_mod, Int.toNat_natCast]

theorem prepareTest_nat {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ)) =
      prepK p (q ^ vq q d) (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
        (bif neg then (q ^ (lg q (N - 1) + 1) / q ^ vq q d - d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) %
            (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
          else d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) := by
  have hna : (bif neg then -(d : ℤ) else (d : ℤ)).natAbs = d := by cases neg <;> simp
  have hGd : q ^ vq q d ∣ d := by
    rw [vq_eq hq (small_lt hq.one_lt hd)]; exact Nat.ordProj_dvd d q
  rw [prepareTest_K, hna, ← vq_eq hq (small_lt hq.one_lt hd),
    ← lg_eq hq.one_lt (small_lt hq.one_lt (by omega : N - 1 < 128))]
  generalize q ^ vq q d = G at hGd ⊢
  generalize q ^ (lg q (N - 1) + 1) / G = M
  congr 1
  cases neg
  · show ((d : ℤ) / (G : ℤ) % (M : ℤ)).toNat = d / G % M
    have : (d : ℤ) / (G : ℤ) % (M : ℤ) = ((d / G % M : ℕ) : ℤ) := by norm_cast
    rw [this, Int.toNat_natCast]
  · show ((-(d : ℤ)) / (G : ℤ) % (M : ℤ)).toNat = (M - d / G % M) % M
    have : (d : ℤ) / (G : ℤ) = ((d / G : ℕ) : ℤ) := by norm_cast
    rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hGd), this, neg_mod]

theorem fprepD_eq {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    fprepD N p q neg d = (prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ))).map tup := by
  rw [prepareTest_nat p neg hq hd hN, ← fprepK_eq]; rfl

theorem flo_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun low w => min low w.2) (dec N a) = dec N (flo st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, flo, ← flo_eq N r]
    congr 1
    show min (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : a ≤ j
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [min_eq_left this]; simp [h]
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [min_eq_right this]; simp [h]

theorem fhi_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun high w => max high w.2) (dec N a) = dec N (fhi st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, fhi, ← fhi_eq N r]
    congr 1
    show max (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : j ≤ a
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [max_eq_left this]; simp [h]
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [max_eq_right this]; simp [h]

theorem fcap_eq (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) :
    remainingGap N (st.map (decS N)) (dec N jp) = fcap N st jp := by
  show N - 1 - min (dec N jp - (st.map (decS N)).foldl (fun low w => min low w.2) (dec N jp)).toNat
      ((st.map (decS N)).foldl (fun high w => max high w.2) (dec N jp) - dec N jp).toNat =
    N - 1 - (bif Nat.ble (jp - flo st jp) (fhi st jp - jp) then jp - flo st jp else fhi st jp - jp)
  rw [flo_eq, fhi_eq]
  have h1 : (dec N jp - dec N (flo st jp)).toNat = jp - flo st jp := by unfold dec; omega
  have h2 : (dec N (fhi st jp) - dec N jp).toNat = fhi st jp - jp := by unfold dec; omega
  rw [h1, h2, nble]
  by_cases h : jp - flo st jp ≤ fhi st jp - jp
  · rw [min_eq_left h]; simp [h]
  · rw [min_eq_right (not_le.mp h).le]; simp [h]

theorem fkn_eq (N jp : ℕ) : ∀ (o : List (ℕ × ℕ)), (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    ((o.map (decS N)).map fun (q,y) => q^(dec N jp - y).natAbs.factorization q).prod = fkn jp o
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons, List.prod_cons, fkn,
      fkn_eq N jp r (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    show q ^ (dec N jp - dec N j).natAbs.factorization q * _ = q ^ vq q (fdist jp j) * _
    have hn : (dec N jp - dec N j).natAbs = fdist jp j := by
      unfold dec; show _ = (jp - j) + (j - jp); omega
    rw [hn, vq_eq hq.1 (small_lt hq.1.one_lt hq.2)]

theorem dsub (N a b : ℕ) : dec N a - dec N b =
    bif Nat.blt a b then -((fdist a b : ℕ) : ℤ) else ((fdist a b : ℕ) : ℤ) := by
  have hf : fdist a b = (a - b) + (b - a) := rfl
  rw [nblt, hf]; unfold dec
  by_cases h : a < b
  · rw [decide_eq_true h, cond_true]; omega
  · rw [decide_eq_false h, cond_false]; omega

theorem ftests_eq {N : ℕ} (p jp : ℕ) (hN : N ≤ 128) : ∀ (o : List (ℕ × ℕ)),
    (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    (o.filterMap fun a => fprepD N p a.1 (Nat.blt jp a.2) (fdist jp a.2)) =
      ((o.map (decS N)).filterMap fun (q,y) => prepareTest N p q (dec N jp - y)).map tup
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    have ih := ftests_eq p jp hN r (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have e : fprepD N p q (Nat.blt jp j) (fdist jp j) =
        (prepareTest N p q (dec N jp - dec N j)).map tup := by
      rw [dsub]; exact fprepD_eq p _ hq.1 hq.2 hN
    simp only [List.map_cons, List.filterMap_cons, ih, decS, e]
    cases prepareTest N p q (dec N jp - dec N j) <;> simp

theorem rc_eq (N : ℕ) (st : List (ℕ × ℤ)) (x : ℤ) (u : List ℕ) : remainingChoices N st x u =
    A325480Modular.divisorChoices (u.map fun q => (q,Nat.log q (remainingGap N st x))) := rfl

theorem deadAt_fast {N : ℕ} {st : List (ℕ × ℕ)} {unsel : List ℕ} {pv : ℕ × ℕ} (hN : N ≤ 40)
    (hst : ∀ a ∈ st, a.1.Prime ∧ a.2 < 80) (hun : ∀ q ∈ unsel, q.Prime) (hp : pv.2 < 80) :
    Cert.deadAt N (st.map (decS N)) unsel (decS N pv) =
      fall (fun c => fcr c [] ((st.filter fun a => !(Nat.beq a.1 pv.1)).filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2)))
        (fkn pv.2 (st.filter fun a => !(Nat.beq a.1 pv.1))) := by
  have hfil : (st.map (decS N)).filter (fun a => a.1 != (decS N pv).1) =
      (st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N) := by
    rw [List.filter_map]; congr 1
    apply List.filter_congr; intro a _
    show (a.1 != pv.1) = !(Nat.beq a.1 pv.1)
    rw [nbeq]; rfl
  have ho : ∀ a ∈ st.filter (fun a => !(Nat.beq a.1 pv.1)), a.1.Prime ∧ fdist pv.2 a.2 < 128 := by
    intro a ha
    have h := hst a (List.mem_filter.mp ha).1
    refine ⟨h.1,?_⟩
    have hf : fdist pv.2 a.2 = (pv.2 - a.2) + (a.2 - pv.2) := rfl
    omega
  have hcap : fcap N st pv.2 < 128 := by
    have : fcap N st pv.2 ≤ N - 1 := Nat.sub_le _ _
    omega
  have hl : (unsel.map fun q => (q,Nat.log q (remainingGap N (st.map (decS N)) (decS N pv).2))) =
      unsel.map fun q => (q,lg q (fcap N st pv.2)) := by
    apply List.map_congr_left; intro q hq
    show (q,Nat.log q (remainingGap N (st.map (decS N)) (dec N pv.2))) = _
    rw [fcap_eq, lg_eq (hun q hq).one_lt (small_lt (hun q hq).one_lt hcap)]
  unfold Cert.deadAt
  rw [rc_eq, hl, hfil, fall_eq]
  show ((A325480Modular.divisorChoices _).all fun u => (checkedRanks
    ((((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).map
      fun (q,y) => q^(dec N pv.2-y).natAbs.factorization q).prod*u) []
    (((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).filterMap
      fun (q,y) => prepareTest N pv.1 q (dec N pv.2-y))).isNone) = _
  rw [fkn_eq N pv.2 _ ho, ftests_eq pv.1 pv.2 (by omega) _ ho]
  simp only [fcr_eq]

theorem fdeadAt_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) :
    fdeadAt N st unsel pv = Cert.deadAt N (st.map (decS N)) unsel (decS N pv) := by
  unfold fdeadAt
  cases hg : (fguard N st unsel && inP pv.1 && Nat.blt pv.2 80)
  · rfl
  · rw [cond_true]
    simp only [fguard, Bool.and_eq_true, List.all_eq_true, nble, nblt, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨hN,hst⟩,hun⟩,hp1⟩,hp2⟩ := hg
    exact (deadAt_fast hN (fun a ha => ⟨inP_prime (hst a ha).1,(hst a ha).2⟩)
      (fun q hq => inP_prime (hun q hq)) hp2).symm

theorem fvalid_eq (N j : ℕ) : ∀ st : List (ℕ × ℕ),
    fvalid N j st = Cert.valid N (st.map (decS N)) (dec N j)
  | [] => rfl
  | (q,i) :: r => by
    rw [fvalid, fvalid_eq N j r]
    show _ = ((dec N j != dec N i && decide ((dec N j - dec N i).natAbs < N)) &&
      Cert.valid N (r.map (decS N)) (dec N j))
    have hn : (dec N j - dec N i).natAbs = fdist j i := by
      unfold dec; show _ = (j - i) + (i - j); omega
    have hne : (dec N j != dec N i) = !(Nat.beq j i) := by
      rw [nbeq]; unfold dec
      by_cases h : j = i <;> simp [h]
    rw [hn, hne, nblt]

theorem fdeadIdx_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) :
    fdeadIdx N st unsel k = Cert.deadIdx N (st.map (decS N)) unsel k := by
  unfold fdeadIdx Cert.deadIdx
  rw [List.getElem?_map]
  cases st[k]? with
  | none => rfl
  | some pv => exact fdeadAt_eq N st unsel pv

theorem fkids_eq {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {f' : List (ℕ × ℤ) → ℕ → Option ℕ}
    (hf : ∀ s c, f s c = f' (s.map (decS N)) c) (st : List (ℕ × ℕ)) : ∀ (n j c : ℕ),
    fkids N p f st n j c =
      Cert.chkKids N p f' (st.map (decS N)) ((List.range' j n).map (dec N)) c
  | 0, j, c => rfl
  | n+1, j, c => by
    rw [fkids, List.range'_succ, List.map_cons, Cert.chkKids, fvalid_eq, hf, List.map_cons]
    simp only [← fkids_eq hf st n]
    cases Cert.valid N (st.map (decS N)) (dec N j) <;> rfl

theorem fnode_eq (N : ℕ) : ∀ (rem : List ℕ) (st : List (ℕ × ℕ)) (c : ℕ),
    fnode N rem st c = Cert.chkNode N rem (st.map (decS N)) c
  | [], st, c => by
    have hb : (!(Nat.beq (Nat.mod c 16) 0)) = (c % 16 != 0) := by rw [nbeq]; rfl
    rw [fnode, Cert.chkNode, fdeadIdx_eq, hb, Bool.cond_eq_ite]; rfl
  | p :: rem, st, c => by
    have hk := fkids_eq (N := N) (p := p) (f' := Cert.chkNode N rem)
      (fun s c => fnode_eq N rem s c) st (2*N-1) 0 (c/16)
    have ho : Cert.offsets N = (List.range' 0 (2*N-1)).map (dec N) := by
      unfold Cert.offsets; rw [List.range_eq_range']; rfl
    rw [fnode, Cert.chkNode, fdeadIdx_eq, ho, ← hk, nbeq]
    by_cases h : c % 16 = 0
    · simp only [nmod, h, decide_true, cond_true, if_true]; rfl
    · simp only [nmod, h, decide_false, if_false, Bool.cond_eq_ite]; rfl

theorem fRange_eq (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) :
    fRange N p rem i lo hi c = Cert.chkRange N p rem i lo hi c := by
  unfold fRange Cert.chkRange
  rw [fkids_eq (f' := Cert.chkNode N rem) (fun s c => fnode_eq N rem s c)]
  have hs : ([(3,i),(2,Nat.sub N 1)] : List (ℕ × ℕ)).map (decS N) = Cert.seedSt N i := by
    simp [decS, dec, Cert.seedSt]
  rw [hs]; rfl

theorem cov {N p : ℕ} {rem : List ℕ} {i lo hi c : ℕ} (h : fRange N p rem i lo hi c = true) :
    Cert.Cov N p rem i lo hi := Cert.Cov.of (by rw [← fRange_eq]; exact h)

end Fast

namespace Free
open Cert

/-! ### Rank lists: failing depends only on the set of tests -/

theorem cw_cons (r a : ℕ × ℕ) (k : List (ℕ × ℕ)) : compatibleWith r (a :: k) = true ↔
    r.2 % r.1.gcd a.1 = a.2 % r.1.gcd a.1 ∧ compatibleWith r k = true := by
  unfold compatibleWith
  simp [List.all_cons]

theorem cw_nil (r : ℕ × ℕ) : compatibleWith r [] = true := rfl

theorem cr_some (c : ℕ) : ∀ (ts : List PreparedTest) (k : List (ℕ × ℕ)),
    (checkedRanks c k ts).isSome = true ↔
      (∀ t ∈ ts, (calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true) ∧
      ts.Pairwise (fun t t' => (calculateRank c t').2 % (calculateRank c t').1.gcd (calculateRank c t).1
        = (calculateRank c t).2 % (calculateRank c t').1.gcd (calculateRank c t).1)
  | [], k => by simp [checkedRanks]
  | t :: ts, k => by
    rw [checkedRanks]
    by_cases h : ((calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true)
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = true := by simp [h.1, h.2]
      simp only [hb, if_true]
      rw [cr_some c ts, List.pairwise_cons, List.forall_mem_cons]
      simp only [cw_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h, fun u hu => ⟨(h1 u hu).1, (h1 u hu).2.2⟩⟩, fun u hu => (h1 u hu).2.1, h2⟩
      · rintro ⟨⟨_, h1⟩, h2, h3⟩
        exact ⟨fun u hu => ⟨(h1 u hu).1, h2 u hu, (h1 u hu).2⟩, h3⟩
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = false := by
        rcases not_and_or.mp h with h | h
        · simp [h]
        · simp [h]
      simp only [hb]
      constructor
      · intro hh; simp at hh
      · rintro ⟨h1, _⟩
        exact absurd (h1 t (List.mem_cons_self ..)) h

theorem none_of {α : Type} {o : Option α} (h : o.isSome = true → False) : o.isNone = true := by
  cases o with
  | none => rfl
  | some a => exact (h rfl).elim

theorem not_some {α : Type} {o : Option α} (h : o.isNone = true) : o.isSome = true → False := by
  cases o with
  | none => intro h2; cases h2
  | some a => cases h

theorem cr_none_cons {c : ℕ} {t : PreparedTest} {ts : List PreparedTest}
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] (t :: ts)).isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  exact ⟨fun u hu => ⟨(hs.1 u (List.mem_cons_of_mem _ hu)).1, cw_nil _⟩, (List.pairwise_cons.mp hs.2).2⟩

theorem cr_none_perm {c : ℕ} {ts ts' : List PreparedTest} (hp : ts.Perm ts')
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] ts').isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  refine ⟨fun u hu => hs.1 u (hp.mem_iff.mp hu), ?_⟩
  refine (hp.pairwise_iff ?_).mpr hs.2
  intro a b hab
  rw [Nat.gcd_comm]
  exact hab.symm

/-! ### Cofactor lists -/

theorem mem_dc_cons {p e : ℕ} {l : List (ℕ × ℕ)} {d : ℕ} :
    d ∈ A325480Modular.divisorChoices ((p,e) :: l) ↔
      ∃ k, k ≤ e ∧ ∃ d' ∈ A325480Modular.divisorChoices l, d = p^k*d' := by
  rw [Fast.dc_cons]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩

theorem dc_perm {l l' : List (ℕ × ℕ)} (h : l.Perm l') :
    ∀ d, d ∈ A325480Modular.divisorChoices l → d ∈ A325480Modular.divisorChoices l' := by
  induction h with
  | nil => exact fun d h => h
  | cons a _ ih =>
    obtain ⟨p, e⟩ := a
    intro d hd
    rw [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, hk, d', ih d' hd', rfl⟩
  | swap a b l =>
    obtain ⟨p, e⟩ := a
    obtain ⟨q, f⟩ := b
    intro d hd
    simp only [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', ⟨j, hj, d2, hd2, rfl⟩, rfl⟩ := hd
    exact ⟨j, hj, _, ⟨k, hk, d2, hd2, rfl⟩, Nat.mul_left_comm ..⟩
  | trans _ _ ih1 ih2 => exact fun d hd => ih2 d (ih1 d hd)

theorem dc_mono (e e' : ℕ → ℕ) (h : ∀ q, e' q ≤ e q) : ∀ (U : List ℕ) (d : ℕ),
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e' q)) →
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e q))
  | [], d, hd => hd
  | q :: U, d, hd => by
    rw [List.map_cons, mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, le_trans hk (h q), d', dc_mono e e' h U d' hd', rfl⟩

/-! ### The cap only shrinks, and it bounds the new exponent -/

theorem lowest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    lowest x (a :: S) = lowest (min x a.2) S := rfl

theorem highest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    highest x (a :: S) = highest (max x a.2) S := rfl

theorem lowest_le : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S ≤ x
  | [], x => le_refl x
  | a :: S, x => by rw [lowest_cons]; exact le_trans (lowest_le S _) (min_le_left _ _)

theorem highest_ge : ∀ (S : List (ℕ × ℤ)) (x : ℤ), x ≤ highest x S
  | [], x => le_refl x
  | a :: S, x => by rw [highest_cons]; exact le_trans (le_max_left _ _) (highest_ge S _)

theorem lowest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → lowest x S ≤ lowest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [lowest_cons, lowest_cons]; exact lowest_mono S _ _ (min_le_min h (le_refl _))

theorem highest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → highest x S ≤ highest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [highest_cons, highest_cons]; exact highest_mono S _ _ (max_le_max h (le_refl _))

theorem lowest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S = x ∨ ∃ a ∈ S, lowest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [lowest_cons]
    rcases lowest_mem S (min x b.2) with h | ⟨a, ha, h⟩
    · rcases min_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem highest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), highest x S = x ∨ ∃ a ∈ S, highest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [highest_cons]
    rcases highest_mem S (max x b.2) with h | ⟨a, ha, h⟩
    · rcases max_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem gap_cons (N : ℕ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) (x : ℤ) :
    remainingGap N (a :: S) x ≤ remainingGap N S x := by
  unfold remainingGap
  have h1 : lowest x (a :: S) ≤ lowest x S := by
    rw [lowest_cons]; exact lowest_mono S _ _ (min_le_left _ _)
  have h2 : highest x S ≤ highest x (a :: S) := by
    rw [highest_cons]; exact highest_mono S _ _ (le_max_left _ _)
  have h3 := lowest_le S x
  have h4 := highest_ge S x
  omega

theorem valid_iff {N : ℕ} {S : List (ℕ × ℤ)} {x : ℤ} :
    valid N S x = true ↔ ∀ b ∈ S, x ≠ b.2 ∧ (x - b.2).natAbs < N := by
  unfold valid
  rw [List.all_eq_true]
  constructor
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb

theorem exp_le {N : ℕ} {S : List (ℕ × ℤ)} {pv : ℕ × ℤ} {y : ℤ} (q : ℕ) (hp : pv ∈ S)
    (hv : valid N S y = true) :
    (pv.2 - y).natAbs.factorization q ≤ Nat.log q (remainingGap N S pv.2) := by
  rw [valid_iff] at hv
  have hlo : ∃ b ∈ S, lowest pv.2 S = b.2 := by
    rcases lowest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  have hhi : ∃ b ∈ S, highest pv.2 S = b.2 := by
    rcases highest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  obtain ⟨b1, hb1, e1⟩ := hlo
  obtain ⟨b2, hb2, e2⟩ := hhi
  have h1 := lowest_le S pv.2
  have h2 := highest_ge S pv.2
  have h3 := hv pv hp
  have h4 := hv b1 hb1
  have h5 := hv b2 hb2
  have hn : (pv.2 - y).natAbs ≠ 0 ∧ (pv.2 - y).natAbs ≤ remainingGap N S pv.2 := by
    unfold remainingGap
    omega
  by_cases hq : q.Prime
  · exact Nat.le_log_of_pow_le hq.one_lt (le_trans (Nat.ordProj_le q hn.1) hn.2)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

/-! ### One more prime placed keeps a dead pivot dead -/

theorem dead_step {N : ℕ} {S : List (ℕ × ℤ)} {q : ℕ} {U : List ℕ} {pv : ℕ × ℤ} {y : ℤ}
    (hp : pv ∈ S) (hv : valid N S y = true) (h : deadAt N S (q :: U) pv = true) :
    deadAt N ((q,y) :: S) U pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  rw [Fast.rc_eq] at hu
  have hu2 : u ∈ A325480Modular.divisorChoices
      (U.map fun r => (r, Nat.log r (remainingGap N S pv.2))) :=
    dc_mono _ _ (fun r => Nat.log_mono_right (gap_cons N (q,y) S pv.2)) U u hu
  by_cases hq : (q != pv.1) = true
  · have hm : q ^ (pv.2 - y).natAbs.factorization q * u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨_, exp_le q hp hv, u, hu2, rfl⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq, if_true, List.map_cons, List.prod_cons, List.filterMap_cons]
    rw [show ∀ a b c : ℕ, a * b * c = b * (a * c) from fun a b c => by ring]
    cases prepareTest N pv.1 q (pv.2 - y) with
    | none => exact h0
    | some t => exact cr_none_cons h0
  · have hm : u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨0, Nat.zero_le _, u, hu2, by simp⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq]
    exact h0

theorem dead_perm_unsel {N : ℕ} {S : List (ℕ × ℤ)} {U U' : List ℕ} {pv : ℕ × ℤ} (hU : U.Perm U')
    (h : deadAt N S U pv = true) : deadAt N S U' pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  apply h
  rw [Fast.rc_eq] at hu ⊢
  exact dc_perm (hU.symm.map _) u hu

theorem dead_perm_state {N : ℕ} {L L' : List (ℕ × ℤ)} {pv : ℕ × ℤ} (hL : L.Perm L')
    (h : deadAt N L [] pv = true) : deadAt N L' [] pv = true := by
  unfold deadAt at h ⊢
  have hf := hL.filter (fun a => a.1 != pv.1)
  have hk := (hf.map fun (q,y) => q^(pv.2-y).natAbs.factorization q).prod_eq
  simp only [Fast.rc_eq, List.map_nil, Fast.dc_nil, List.all_cons, List.all_nil, Bool.and_true] at h ⊢
  rw [← hk]
  exact cr_none_perm (hf.filterMap _) h

/-- Pairwise validity of a state. -/
def PV (N : ℕ) (L : List (ℕ × ℤ)) : Prop :=
  L.Pairwise fun a b => a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N

theorem PV_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {x : ℤ} (hS : PV N S)
    (hv : valid N S x = true) : PV N ((p,x) :: S) :=
  List.pairwise_cons.mpr ⟨valid_iff.mp hv, hS⟩

theorem PV_head {N : ℕ} {T S : List (ℕ × ℤ)} {a : ℕ × ℤ} (h : PV N (T ++ a :: S)) :
    valid N S a.2 = true :=
  valid_iff.mpr (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1

theorem dead_ext {N : ℕ} {pv : ℕ × ℤ} : ∀ (T S : List (ℕ × ℤ)), pv ∈ S →
    deadAt N S (T.map Prod.fst) pv = true → PV N (T.reverse ++ S) →
    deadAt N (T.reverse ++ S) [] pv = true
  | [], S, _, h, _ => h
  | (q,y) :: T, S, hp, h, hv => by
    have hv' : PV N (T.reverse ++ (q,y) :: S) := by
      simpa [List.reverse_cons, List.append_assoc] using hv
    have := dead_ext T ((q,y) :: S) (List.mem_cons_of_mem _ hp) (dead_step hp (PV_head hv') h) hv'
    simpa [List.reverse_cons, List.append_assoc] using this

/-! ### Covers -/

/-- Every full valid completion of S by the primes U is dead at some pivot. -/
def Cover (N : ℕ) (S : List (ℕ × ℤ)) (U : List ℕ) : Prop :=
  ∀ T : List (ℕ × ℤ), (T.map Prod.fst).Perm U → (∀ a ∈ T, a.2 ∈ offsets N) → PV N (T ++ S) →
    ∃ pv ∈ T ++ S, deadAt N (T ++ S) [] pv = true

theorem cover_leaf {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {pv : ℕ × ℤ} (hp : pv ∈ S)
    (h : deadAt N S U pv = true) : Cover N S U := by
  intro T hT _ hv
  refine ⟨pv, List.mem_append_right _ hp, ?_⟩
  have h1 : deadAt N S (T.reverse.map Prod.fst) pv = true :=
    dead_perm_unsel (hT.symm.trans ((List.reverse_perm T).symm.map _)) h
  have := dead_ext T.reverse S hp h1 (by rwa [List.reverse_reverse])
  rwa [List.reverse_reverse] at this

theorem cover_branch {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {q : ℕ} {rest : List ℕ}
    (hU : U.Perm (q :: rest))
    (h : ∀ x ∈ offsets N, valid N S x = true → Cover N ((q,x) :: S) rest) : Cover N S U := by
  intro T hT ho hv
  have hq : q ∈ T.map Prod.fst := (hT.trans hU).mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨⟨q', y⟩, ha, hqq⟩ := List.mem_map.mp hq
  simp only at hqq
  subst hqq
  have hpT := List.perm_cons_erase ha
  have hrest : ((T.erase (q',y)).map Prod.fst).Perm rest :=
    List.Perm.cons_inv (((hpT.map Prod.fst).symm.trans (hT.trans hU)))
  have hLL : (T.erase (q',y) ++ (q',y) :: S).Perm (T ++ S) :=
    List.perm_middle.trans (hpT.symm.append_right S)
  have hsym : ∀ {a b : ℕ × ℤ}, (a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N) →
      (b.2 ≠ a.2 ∧ (b.2 - a.2).natAbs < N) := by
    intro a b hab
    exact ⟨fun e => hab.1 e.symm, by omega⟩
  have hv' : PV N (T.erase (q',y) ++ (q',y) :: S) := (hLL.pairwise_iff hsym).mpr hv
  obtain ⟨pv, hpv, hd⟩ := h y (ho _ ha) (PV_head hv') (T.erase (q',y)) hrest
    (fun b hb => ho b (List.mem_of_mem_erase hb)) hv'
  exact ⟨pv, hLL.mem_iff.mp hpv, dead_perm_state hLL hd⟩

theorem cover_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {rem : List ℕ} {x : ℤ}
    (h : Cover N S (p :: rem)) (hx : x ∈ offsets N) : Cover N ((p,x) :: S) rem := by
  intro T hT ho hv
  have e : (T ++ [(p,x)]) ++ S = T ++ (p,x) :: S := by simp
  have h2 := h (T ++ [(p,x)])
    (by rw [List.map_append]; exact (List.perm_append_singleton _ _).trans (hT.cons p))
    (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ho a ha
      · rw [List.mem_singleton.mp ha]; exact hx)
    (by rw [e]; exact hv)
  rw [e] at h2
  exact h2

theorem cover_done {N : ℕ} : ∀ (rem : List ℕ) (S : List (ℕ × ℤ)), PV N S → Cover N S rem →
    Done N rem S
  | [], S, hv, h => by
    obtain ⟨pv, hp, hd⟩ := h [] (List.Perm.refl _) (fun a ha => by cases ha) hv
    exact fun a => Or.inl (stateMask_dead hp hd a)
  | p :: rem, S, hv, h => fun _ => Or.inr (expand_sound
      (fun x hx hval => cover_done rem ((p,x) :: S) (PV_cons hv hval) (cover_cons h hx)) _)

theorem cover_seed {N p : ℕ} {rem : List ℕ} {i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : Cover N (seedSt N i) (p :: rem)) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0
  · simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hx, if_false]
    have hpv : PV N (seedSt N i) := by
      unfold PV seedSt
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨by simpa using hx, by simp only; omega⟩
    rw [hr, expand_sound (fun x hx hv => ?_)]
    · rfl
    · exact cover_done rem _ (PV_cons hpv hv) (cover_cons h hx)

/-! ### The free-order checker (shifted natural offsets, as in Fast) -/

/-- Take the prime with index m out of the list of unplaced primes. -/
def gpick : ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, [] => none
  | 0, q :: r => some (q, r)
  | m+1, a :: r =>
    match gpick m r with
    | none => none
    | some (q, rest) => some (q, a :: rest)

theorem gpick_perm : ∀ (m : ℕ) (U : List ℕ) (q : ℕ) (rest : List ℕ),
    gpick m U = some (q, rest) → U.Perm (q :: rest)
  | m, [], _, _, h => by cases m <;> simp [gpick] at h
  | 0, a :: r, q, rest, h => by
    rw [gpick] at h
    cases h
    exact List.Perm.refl _
  | m+1, a :: r, q, rest, h => by
    rw [gpick] at h
    cases hg : gpick m r with
    | none => rw [hg] at h; cases h
    | some w =>
      obtain ⟨q', rest'⟩ := w
      rw [hg] at h
      cases h
      exact ((gpick_perm m r q rest' hg).cons a).trans (List.Perm.swap _ _ _)

/-- One node: digit k+1 = dead by pivot st[k]; digit 0 then digit m = place the prime with index m. -/
def gnode (N : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0, U, st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | fuel+1, U, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) =>
        Fast.fkids N q (gnode N fuel rest) st (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 256)
    else bif Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

def gRange (N fuel : ℕ) (U : List ℕ) (m i lo hi c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) =>
    (Fast.fkids N q (gnode N fuel rest) [(3,i),(2,Nat.sub N 1)] (Nat.sub hi lo) lo c).isSome

def gDead (N : ℕ) (U : List ℕ) (i k : ℕ) : Bool :=
  Fast.fdeadIdx N [(3,i),(2,Nat.sub N 1)] U k

theorem fkids_cov {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P (s.map (Fast.decS N))) (st : List (ℕ × ℕ)) :
    ∀ (n j c c' : ℕ), Fast.fkids N p f st n j c = some c' → ∀ j', j ≤ j' → j' < j + n →
      Fast.fvalid N j' st = true → P ((p, Fast.dec N j') :: st.map (Fast.decS N))
  | 0, j, c, c', _, j', h1, h2, _ => by omega
  | n+1, j, c, c', h, j', h1, h2, hv => by
    rw [Fast.fkids] at h
    by_cases hj : Fast.fvalid N j st = true
    · rw [hj, cond_true] at h
      cases hfy : f ((p,j) :: st) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        by_cases e : j' = j
        · subst e; exact hf _ _ _ hfy
        · exact fkids_cov hf st n (j+1) c2 c' h j' (by omega) (by omega) hv
    · have hj2 : Fast.fvalid N j st = false := by simpa using hj
      rw [hj2, cond_false] at h
      by_cases e : j' = j
      · subst e; exact absurd hv hj
      · exact fkids_cov hf st n (j+1) c c' h j' (by omega) (by omega) hv

theorem gdead_cover {N : ℕ} {st : List (ℕ × ℕ)} {U : List ℕ} {k : ℕ}
    (h : Fast.fdeadIdx N st U k = true) : Cover N (st.map (Fast.decS N)) U := by
  rw [Fast.fdeadIdx_eq] at h
  unfold deadIdx at h
  split at h
  · rename_i pv hk
    exact cover_leaf (List.mem_of_getElem? hk) h
  · cases h

theorem mem_offsets {N : ℕ} {x : ℤ} (hx : x ∈ offsets N) : ∃ j, j < 2*N-1 ∧ x = Fast.dec N j := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact ⟨j, List.mem_range.mp hj, rfl⟩

theorem gnode_sound (N : ℕ) : ∀ (fuel : ℕ) (U : List ℕ) (st : List (ℕ × ℕ)) (c c' : ℕ),
    gnode N fuel U st c = some c' → Cover N (st.map (Fast.decS N)) U
  | 0, U, st, c, c', h => by
    rw [gnode] at h
    by_cases hb : (!(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1)) = true
    · exact gdead_cover ((Bool.and_eq_true _ _).mp hb).2
    · have hb2 := eq_false_of_ne_true hb
      rw [hb2, cond_false] at h
      cases h
  | fuel+1, U, st, c, c', h => by
    rw [gnode] at h
    by_cases h0 : Nat.beq (Nat.mod c 16) 0 = true
    · rw [h0, cond_true] at h
      cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => rw [hg] at h; cases h
      | some w =>
        obtain ⟨q, rest⟩ := w
        rw [hg] at h
        refine cover_branch (gpick_perm _ _ _ _ hg) (fun x hx hv => ?_)
        obtain ⟨j, hj, rfl⟩ := mem_offsets hx
        exact fkids_cov (P := fun S => Cover N S rest)
          (fun s c c' hs => gnode_sound N fuel rest s c c' hs) st _ 0 _ _ h j (Nat.zero_le _)
          (by rw [Nat.zero_add]; exact hj) ((Fast.fvalid_eq N j st).trans hv)
    · have h02 := eq_false_of_ne_true h0
      rw [h02, cond_false] at h
      by_cases hd : Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) = true
      · exact gdead_cover hd
      · have hd2 := eq_false_of_ne_true hd
        rw [hd2, cond_false] at h
        cases h

theorem seed_map (N i : ℕ) :
    ([(3,i),(2,Nat.sub N 1)] : List (ℕ × ℕ)).map (Fast.decS N) = seedSt N i := by
  simp [Fast.decS, Fast.dec, seedSt]

/-- First-level offsets lo ≤ j < hi of the prime with index m are all covered. -/
def GCov (N : ℕ) (U : List ℕ) (m i lo hi : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, lo ≤ j → j < hi →
    valid N (seedSt N i) (Fast.dec N j) = true → Cover N ((q, Fast.dec N j) :: seedSt N i) rest

theorem GCov.of {N fuel : ℕ} {U : List ℕ} {m i lo hi c : ℕ}
    (h : gRange N fuel U m i lo hi c = true) : GCov N U m i lo hi := by
  unfold gRange at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp h
    refine ⟨q, rest, hg, fun j h1 h2 hv => ?_⟩
    have h3 := fkids_cov (P := fun S => Cover N S rest)
      (fun s c c' hs => gnode_sound N fuel rest s c c' hs) _ _ lo c c' hc j h1
      (by show j < lo + (hi - lo); omega)
      (by rw [Fast.fvalid_eq, seed_map]; exact hv)
    rw [seed_map] at h3
    exact h3

theorem GCov.app {N : ℕ} {U : List ℕ} {m i a b c : ℕ}
    (h1 : GCov N U m i a b) (h2 : GCov N U m i b c) : GCov N U m i a c := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hl hh hv => ?_⟩
  by_cases hj : j < b
  · exact c1 j hl hj hv
  · exact c2 j (Nat.le_of_not_lt hj) hh hv

theorem GCov.seed {N p : ℕ} {rem : List ℕ} {m i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : GCov N (p :: rem) m i 0 (2*N-1)) : checkOwnerSeed N i = true := by
  obtain ⟨q, rest, e, hc⟩ := h
  refine cover_seed hr hi (cover_branch (gpick_perm _ _ _ _ e) (fun x hx hv => ?_))
  obtain ⟨j, hj, rfl⟩ := mem_offsets hx
  exact hc j (Nat.zero_le _) hj hv

theorem gDead.seed {N p : ℕ} {rem : List ℕ} {i k : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : gDead N (p :: rem) i k = true) : checkOwnerSeed N i = true := by
  have h2 := gdead_cover h
  rw [seed_map] at h2
  exact cover_seed hr hi h2

end Free

namespace Cheap
open Cert Fast Free

/-! ### Class kills: one check at the parent kills a whole set of children

At a state st with the prime C still to place, a pivot pv of st and a set zs of offsets for C:
for every cofactor u allowed at st (cap of st, unplaced rest), either the tests of st already fail,
or for every z in zs the tests of the child (C,z) :: st fail. When C does not divide x_pv - z, the
known part of the child equals that of st and its cofactors are a subset, so the child is dead at pv. -/

def fbit (m j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m j) 1) 1

def fbits : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, j, m => bif fbit m j then j :: fbits n (Nat.succ j) m else fbits n (Nat.succ j) m

def ftest (N p jp : ℕ) (a : ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  fprepD N p a.1 (Nat.blt jp a.2) (fdist jp a.2)

def fclass (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (pv : ℕ × ℕ) (C : ℕ) (zs : List ℕ) : Bool :=
  bif fguard N st rest && inP pv.1 && Nat.blt pv.2 80 && inP C && !(Nat.beq C pv.1) &&
      zs.all (fun z => Nat.blt z 80 && Nat.beq (vq C (fdist pv.2 z)) 0) then
    (fun others =>
      fall (fun c => fcr c [] (others.filterMap (ftest N pv.1 pv.2)) ||
          zs.all (fun z => fcr c [] (((C,z) :: others).filterMap (ftest N pv.1 pv.2))))
        (rest.map fun q => (q,lg q (fcap N st pv.2))) (fkn pv.2 others))
      (st.filter fun a => !(Nat.beq a.1 pv.1))
  else false

/-- Read n class checks: digit k (pivot index), then an 80-bit mask of offsets. Returns the union mask. -/
def hcls (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, acc, c => some (acc, c)
  | n+1, acc, c =>
    match st[Nat.mod c 16]? with
    | none => none
    | some pv =>
      (fun m => bif fclass N st rest pv C (fbits 80 0 m) then
          hcls N st rest C n (Nat.lor acc m) (Nat.div (Nat.div c 16) 1208925819614629174706176)
        else none) (Nat.mod (Nat.div c 16) 1208925819614629174706176)

/-- Children of st by prime p, offsets j..j+n-1, skipping offsets in mask. -/
def hkids (N p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) (mask : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid N j st && !(fbit mask j) then
      match f ((p,j) :: st) c with
      | none => none
      | some c' => hkids N p f st mask n (Nat.succ j) c'
    else hkids N p f st mask n (Nat.succ j) c

/-- One node. Digit 0, m: place prime m, every child below. Digit 15, m, n, n classes: place prime m,
class-covered children skipped. Digit k+1: dead by pivot st[k]. -/
def hnode (N : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0, U, st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | fuel+1, U, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) => hkids N q (hnode N fuel rest) st 0 (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 256)
    else bif Nat.beq (Nat.mod c 16) 15 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) =>
        match hcls N st rest q (Nat.mod (Nat.div c 256) 16) 0 (Nat.div c 4096) with
        | none => none
        | some (acc, c2) => hkids N q (hnode N fuel rest) st acc (Nat.sub (Nat.mul 2 N) 1) 0 c2
    else bif fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

/-- Chunk check: children lo..hi-1 of st by the prime with index m, skipping mask. -/
def hRange (N fuel : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask lo hi c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) => (hkids N q (hnode N fuel rest) st mask (Nat.sub hi lo) lo c).isSome

/-- Chunk check: the classes of a class node (children by prime m covered by the union mask). -/
def hClass (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (n mask c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) =>
    match hcls N st rest q n 0 c with
    | none => false
    | some (acc, _) => Nat.beq acc mask


/-! ### Soundness -/

theorem fbit_eq (m j : ℕ) : fbit m j = m.testBit j := by
  show Nat.beq ((m >>> j) &&& 1) 1 = _
  rw [nbeq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]

theorem mem_fbits {m z : ℕ} : ∀ (n j : ℕ), z ∈ fbits n j m ↔ j ≤ z ∧ z < j + n ∧ fbit m z = true
  | 0, j => by simp [fbits]; omega
  | n+1, j => by
    rw [fbits]
    cases hb : fbit m j
    · rw [cond_false, mem_fbits n (Nat.succ j)]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, by omega, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e; rw [hb] at h3; cases h3
        · omega
    · rw [cond_true, List.mem_cons, mem_fbits n (Nat.succ j)]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨le_refl _, by omega, hb⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · exact Or.inl e.symm
        · exact Or.inr ⟨by omega, by omega, h3⟩

theorem lgo_mono (q : ℕ) : ∀ (f n n' : ℕ), n ≤ n' → lgo q f n ≤ lgo q f n'
  | 0, _, _, _ => le_refl _
  | f+1, n, n', h => by
    simp only [lgo, nble, Bool.cond_decide]
    by_cases h1 : q ≤ n
    · have h2 : q ≤ n' := le_trans h1 h
      rw [if_pos h1, if_pos h2]
      exact Nat.succ_le_succ (lgo_mono q f _ _ (Nat.div_le_div_right h))
    · rw [if_neg h1]; exact Nat.zero_le _

theorem fcap_cons (N : ℕ) (a : ℕ × ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) :
    fcap N (a :: st) jp ≤ fcap N st jp := by
  rw [← fcap_eq, ← fcap_eq, List.map_cons]
  exact gap_cons N _ _ _

theorem fcr_cons_tup {c : ℕ} {t0 : PreparedTest} {L : List PreparedTest}
    (h : fcr c [] (L.map tup) = true) : fcr c [] (tup t0 :: L.map tup) = true := by
  rw [fcr_eq] at h
  rw [← List.map_cons, fcr_eq]
  exact cr_none_cons h

theorem fclass_dead {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {pv : ℕ × ℕ} {C : ℕ} {zs : List ℕ}
    (h : fclass N st rest pv C zs = true) {z : ℕ} (hz : z ∈ zs) :
    fdeadAt N ((C,z) :: st) rest pv = true := by
  unfold fclass at h
  cases hg : (fguard N st rest && inP pv.1 && Nat.blt pv.2 80 && inP C && !(Nat.beq C pv.1) &&
      zs.all (fun z => Nat.blt z 80 && Nat.beq (vq C (fdist pv.2 z)) 0))
  · rw [hg, cond_false] at h; cases h
  rw [hg, cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨hgu, hp1⟩, hp2⟩, hC⟩, hCp⟩, hzs⟩ := hg
  have hz2 := hzs z hz
  simp only [nblt, nbeq, decide_eq_true_eq] at hz2 hp2
  have hgu' := hgu
  simp only [fguard, Bool.and_eq_true, List.all_eq_true, nble, nblt, decide_eq_true_eq] at hgu'
  obtain ⟨⟨hN, hst⟩, hun⟩ := hgu'
  have hfil : ((C,z) :: st).filter (fun a => !(Nat.beq a.1 pv.1)) =
      (C,z) :: st.filter (fun a => !(Nat.beq a.1 pv.1)) := List.filter_cons_of_pos (by simpa using hCp)
  unfold fdeadAt
  have hg2 : (fguard N ((C,z) :: st) rest && inP pv.1 && Nat.blt pv.2 80) = true := by
    simp only [fguard, Bool.and_eq_true, List.all_cons, List.all_eq_true, nble, nblt, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hN, ⟨hC, hz2.1⟩, hst⟩, hun⟩, hp1⟩, hp2⟩
  rw [hg2, cond_true]
  simp only []
  rw [hfil]
  have hkn : fkn pv.2 ((C,z) :: st.filter (fun a => !(Nat.beq a.1 pv.1))) =
      fkn pv.2 (st.filter (fun a => !(Nat.beq a.1 pv.1))) := by
    rw [fkn, hz2.2]; exact Nat.one_mul _
  rw [hkn, fall_eq]
  beta_reduce at h
  rw [fall_eq] at h
  rw [List.all_eq_true] at h ⊢
  intro d hd
  have hd2 : d ∈ A325480Modular.divisorChoices
      (rest.map fun q => (q, lg q (fcap N st pv.2))) :=
    dc_mono (fun q => lg q (fcap N st pv.2)) (fun q => lg q (fcap N ((C,z) :: st) pv.2))
      (fun q => lgo_mono q 7 _ _ (fcap_cons N _ _ _)) rest d hd
  have h1 := h d hd2
  simp only [Bool.or_eq_true, List.all_eq_true] at h1
  rcases h1 with h1 | h1
  · -- the tests of st already fail
    have ho : ∀ a : ℕ × ℕ, a ∈ st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1)) → a.1.Prime ∧ fdist pv.2 a.2 < 128 := by
      intro a ha
      have h := hst a (List.mem_filter.mp ha).1
      refine ⟨inP_prime h.1, ?_⟩
      have hf : fdist pv.2 a.2 = (pv.2 - a.2) + (a.2 - pv.2) := rfl
      omega
    have e1 := ftests_eq (N := N) pv.1 pv.2 (by omega) _ ho
    have e1' : (st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).filterMap (ftest N pv.1 pv.2) =
        (((st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).map (decS N)).filterMap
          (fun (q,y) => prepareTest N pv.1 q (dec N pv.2 - y))).map tup := e1
    rw [e1'] at h1
    show fcr _ [] (((C,z) :: st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).filterMap (ftest N pv.1 pv.2)) = true
    rw [List.filterMap_cons, e1']
    have eC : ftest N pv.1 pv.2 (C,z) = (prepareTest N pv.1 C
        (bif Nat.blt pv.2 z then -((fdist pv.2 z : ℕ) : ℤ) else ((fdist pv.2 z : ℕ) : ℤ))).map tup := by
      have hf : fdist pv.2 z = (pv.2 - z) + (z - pv.2) := rfl
      have hd : fdist pv.2 z < 128 := by omega
      exact fprepD_eq pv.1 _ (inP_prime hC) hd (by omega)
    rw [eC]
    cases prepareTest N pv.1 C _ with
    | none => exact h1
    | some t0 => exact fcr_cons_tup h1
  · exact h1 z hz

theorem fclass_cover {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {pv : ℕ × ℕ} {C : ℕ} {zs : List ℕ}
    (h : fclass N st rest pv C zs = true) (hp : pv ∈ st) {z : ℕ} (hz : z ∈ zs) :
    Cover N (((C,z) :: st).map (decS N)) rest := by
  have h2 := fclass_dead h hz
  rw [fdeadAt_eq] at h2
  exact cover_leaf (List.mem_map_of_mem (List.mem_cons_of_mem _ hp)) h2

/-- Offset j of C is covered by some class check. -/
def ClassOK (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C j : ℕ) : Prop :=
  ∃ pv ∈ st, ∃ zs, fclass N st rest pv C zs = true ∧ j ∈ zs

theorem ClassOK.cover {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {C j : ℕ}
    (h : ClassOK N st rest C j) : Cover N (((C,j) :: st).map (decS N)) rest := by
  obtain ⟨pv, hp, zs, h1, h2⟩ := h
  exact fclass_cover h1 hp h2

theorem fbit_lor (a b j : ℕ) : fbit (Nat.lor a b) j = (fbit a j || fbit b j) := by
  rw [fbit_eq, fbit_eq, fbit_eq]
  exact Nat.testBit_lor a b j

theorem fbit_zero (j : ℕ) : fbit 0 j = false := by
  rw [fbit_eq]; exact Nat.zero_testBit j

theorem hcls_sound (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) :
    ∀ (n acc c acc' c' : ℕ), hcls N st rest C n acc c = some (acc', c') →
      ∀ j, fbit acc' j = true → fbit acc j = true ∨ ClassOK N st rest C j
  | 0, acc, c, acc', c', h, j, hj => by
    rw [hcls] at h; cases h; exact Or.inl hj
  | n+1, acc, c, acc', c', h, j, hj => by
    rw [hcls] at h
    cases hk : st[Nat.mod c 16]? with
    | none => rw [hk] at h; cases h
    | some pv =>
      rw [hk] at h
      simp only [] at h
      cases hf : fclass N st rest pv C (fbits 80 0 (Nat.mod (Nat.div c 16) 1208925819614629174706176)) with
      | false => rw [hf, cond_false] at h; cases h
      | true =>
        rw [hf, cond_true] at h
        rcases hcls_sound N st rest C n _ _ acc' c' h j hj with h2 | h2
        · rw [fbit_lor] at h2
          rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
          · exact Or.inl h3
          · refine Or.inr ⟨pv, List.mem_of_getElem? hk, _, hf, ?_⟩
            rw [mem_fbits]
            have hm := h3
            rw [fbit_eq] at hm
            have hj80 : j < 80 := by
              by_contra hc
              have hx : Nat.mod (Nat.div c 16) 1208925819614629174706176 < 2^j :=
                lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
                  (le_trans (by norm_num : (1208925819614629174706176:ℕ) ≤ 2^80)
                    (Nat.pow_le_pow_right (by norm_num) (by omega)))
              rw [Nat.testBit_eq_false_of_lt hx] at hm
              cases hm
            exact ⟨Nat.zero_le _, by omega, h3⟩
        · exact Or.inr h2

theorem hkids_cov {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P (s.map (decS N))) (st : List (ℕ × ℕ)) (mask : ℕ) :
    ∀ (n j c c' : ℕ), hkids N p f st mask n j c = some c' → ∀ j', j ≤ j' → j' < j + n →
      fvalid N j' st = true → fbit mask j' = false → P (((p, j') :: st).map (decS N))
  | 0, j, c, c', _, j', h1, h2, _, _ => by omega
  | n+1, j, c, c', h, j', h1, h2, hv, hm => by
    rw [hkids] at h
    by_cases hj : (fvalid N j st && !(fbit mask j)) = true
    · rw [hj, cond_true] at h
      cases hfy : f ((p,j) :: st) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        by_cases e : j' = j
        · subst e; exact hf _ _ _ hfy
        · exact hkids_cov hf st mask n (j+1) c2 c' h j' (by omega) (by omega) hv hm
    · have hj2 : (fvalid N j st && !(fbit mask j)) = false := by simpa using hj
      rw [hj2, cond_false] at h
      by_cases e : j' = j
      · subst e; rw [hv, hm] at hj; exact absurd rfl hj
      · exact hkids_cov hf st mask n (j+1) c c' h j' (by omega) (by omega) hv hm

theorem branch_cover {N : ℕ} {st : List (ℕ × ℕ)} {U : List ℕ} {q : ℕ} {rest : List ℕ}
    (hU : U.Perm (q :: rest))
    (h : ∀ j, j < 2*N-1 → fvalid N j st = true → Cover N (((q,j) :: st).map (decS N)) rest) :
    Cover N (st.map (decS N)) U := by
  refine cover_branch hU (fun x hx hv => ?_)
  obtain ⟨j, hj, rfl⟩ := mem_offsets hx
  exact h j hj ((fvalid_eq N j st).trans hv)

theorem hnode_sound (N : ℕ) : ∀ (fuel : ℕ) (U : List ℕ) (st : List (ℕ × ℕ)) (c c' : ℕ),
    hnode N fuel U st c = some c' → Cover N (st.map (decS N)) U
  | 0, U, st, c, c', h => by
    rw [hnode] at h
    by_cases hb : (!(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1)) = true
    · exact gdead_cover ((Bool.and_eq_true _ _).mp hb).2
    · have hb2 := eq_false_of_ne_true hb
      rw [hb2, cond_false] at h
      cases h
  | fuel+1, U, st, c, c', h => by
    rw [hnode] at h
    by_cases h0 : Nat.beq (Nat.mod c 16) 0 = true
    · rw [h0, cond_true] at h
      cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => rw [hg] at h; cases h
      | some w =>
        obtain ⟨q, rest⟩ := w
        rw [hg] at h
        refine branch_cover (gpick_perm _ _ _ _ hg) (fun j hj hv => ?_)
        exact hkids_cov (P := fun S => Cover N S rest)
          (fun s c c' hs => hnode_sound N fuel rest s c c' hs) st 0 _ 0 _ _ h j (Nat.zero_le _)
          (by rw [Nat.zero_add]; exact hj) hv (fbit_zero j)
    · have h02 := eq_false_of_ne_true h0
      rw [h02, cond_false] at h
      by_cases h15 : Nat.beq (Nat.mod c 16) 15 = true
      · rw [h15, cond_true] at h
        cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
        | none => rw [hg] at h; cases h
        | some w =>
          obtain ⟨q, rest⟩ := w
          rw [hg] at h
          simp only [] at h
          cases hc : hcls N st rest q (Nat.mod (Nat.div c 256) 16) 0 (Nat.div c 4096) with
          | none => rw [hc] at h; cases h
          | some w2 =>
            obtain ⟨acc, c2⟩ := w2
            rw [hc] at h
            refine branch_cover (gpick_perm _ _ _ _ hg) (fun j hj hv => ?_)
            cases hm : fbit acc j with
            | true =>
              rcases hcls_sound N st rest q _ 0 _ acc c2 hc j hm with h1 | h1
              · rw [fbit_zero] at h1; cases h1
              · exact h1.cover
            | false =>
              exact hkids_cov (P := fun S => Cover N S rest)
                (fun s c c' hs => hnode_sound N fuel rest s c c' hs) st acc _ 0 _ _ h j (Nat.zero_le _)
                (by rw [Nat.zero_add]; exact hj) hv hm
      · have h152 := eq_false_of_ne_true h15
        rw [h152, cond_false] at h
        by_cases hd : fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) = true
        · exact gdead_cover hd
        · have hd2 := eq_false_of_ne_true hd
          rw [hd2, cond_false] at h
          cases h

/-! ### Assembly of chunk checks -/

/-- Children lo..hi-1 by the prime with index m, outside mask, are covered. -/
def HC (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask lo hi : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, lo ≤ j → j < hi → fvalid N j st = true →
    fbit mask j = false → Cover N (((q,j) :: st).map (decS N)) rest

/-- Children in mask by the prime with index m are covered. -/
def CC (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, fbit mask j = true → fvalid N j st = true →
    Cover N (((q,j) :: st).map (decS N)) rest

theorem HC.of {N fuel : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask lo hi c : ℕ}
    (h : hRange N fuel U m st mask lo hi c = true) : HC N U m st mask lo hi := by
  unfold hRange at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨q, rest, hg, fun j h1 h2 hv hm => hkids_cov (P := fun S => Cover N S rest)
      (fun s c c' hs => hnode_sound N fuel rest s c c' hs) _ _ _ lo c c' hc j h1
      (by show j < lo + (hi - lo); omega) hv hm⟩

theorem HC.app {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask a b c : ℕ}
    (h1 : HC N U m st mask a b) (h2 : HC N U m st mask b c) : HC N U m st mask a c := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hl hh hv hm => ?_⟩
  by_cases hj : j < b
  · exact c1 j hl hj hv hm
  · exact c2 j (Nat.le_of_not_lt hj) hh hv hm

theorem HC.one {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask j q : ℕ} {rest : List ℕ}
    (hg : gpick m U = some (q, rest)) (h : Cover N (((q,j) :: st).map (decS N)) rest) :
    HC N U m st mask j (j+1) :=
  ⟨q, rest, hg, fun j' h1 h2 _ _ => by
    have : j' = j := by omega
    subst this; exact h⟩

theorem CC.of {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {n mask c : ℕ}
    (h : hClass N U m st n mask c = true) : CC N U m st mask := by
  unfold hClass at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    simp only [] at h
    cases hc : hcls N st rest q n 0 c with
    | none => rw [hc] at h; cases h
    | some w2 =>
      obtain ⟨acc, c2⟩ := w2
      rw [hc] at h
      simp only [nbeq, decide_eq_true_eq] at h
      subst h
      refine ⟨q, rest, hg, fun j hj _ => ?_⟩
      rcases hcls_sound N st rest q n 0 c acc c2 hc j hj with h1 | h1
      · rw [fbit_zero] at h1; cases h1
      · exact h1.cover

theorem CC.union {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {a b : ℕ}
    (h1 : CC N U m st a) (h2 : CC N U m st b) : CC N U m st (Nat.lor a b) := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hj hv => ?_⟩
  rw [fbit_lor] at hj
  rcases Bool.or_eq_true_iff.mp hj with h | h
  · exact c1 j h hv
  · exact c2 j h hv

theorem CC.cast {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {a b : ℕ}
    (h : CC N U m st a) (e : a = b) : CC N U m st b := e ▸ h

theorem CC.zero {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {q : ℕ} {rest : List ℕ}
    (hg : gpick m U = some (q, rest)) : CC N U m st 0 :=
  ⟨q, rest, hg, fun j hj _ => by rw [fbit_zero] at hj; cases hj⟩

theorem node_cover {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask : ℕ}
    (h1 : HC N U m st mask 0 (2*N-1)) (h2 : CC N U m st mask) : Cover N (st.map (decS N)) U := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine branch_cover (gpick_perm _ _ _ _ e1) (fun j hj hv => ?_)
  cases hm : fbit mask j with
  | true => exact c2 j hm hv
  | false => exact c1 j (Nat.zero_le _) hj hv hm

end Cheap

theorem r36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide

set_option maxHeartbeats 0 in
abbrev top25 : Free.Cover 36 (Cert.seedSt 36 25) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 0 7 0x3000000000356fdfbf7ac200000000008100040810122f3334000000000397dcbee5b7200000000000020010008100000000002001400a00031f33311111111000000000001f1e7cf9e112f0000000002d7bdef6b9e112f330000000001b7fdffefdf111f30000000000f7fdffffaf115f344000000000033fdffeff7211f41000000000036fdffeff7211f324000000000037ddffeff7211f111000000000017ccbee5f7200000000004020411200021f00000000003501880d402000000000042fc57f2b7021f2000000000077fdeffff5014f220000000000063031818420000000000714dca7e53021f3000000000033e9df0ef220000000000441420b105021f000000000037fdffcff7200000000004000001000021f000000000037fdffebf7200000000004000001000021f44000000000037fdffedf7211f41000000000037fdffef77211f3000000000040000010003000000000037fdffefe7221f1111000000000006fdfbf7e6212f0000000000328dcb1946112f3000000000037fdffeffb111f234000000000007ddffeffe211f000000000004080081021000000000003f5ef7efc024f3334000000000007fdffefee211f0000000000079def7bce112f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 7 14 0x2300000000fff7fdffeffb110f33333333000000005ef7bdef73de112f333342000000002ff7fdff7bbf214f33000000001ef7bdef7bde112f33000000001bf7fdfffcff114f3333333000000000ef7bdef7ade112f3440000000004202101080830000000003975cbee577200000000000000400200131f3440000000007a4f967eb3f200000000000100080040100000000001200900400031f3420000000007b7fdf7ef7f211f330000000003f7fdffff3f214f331000000000004fd67eb3d200000000001100881440121f30000000006f739e77b1c112f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 14 19 0x17e6b7b5f9ae00200000028094048025000121f30000003feff7fdfbffbf115f24333333320000000bdef7bdee7bde112f2400000000004000001000300000003bfb7fdffa800221f4400000003dfb7fdffac00211f00000000a4a0505029003000000035957adaf96c0223f4400000003feb7fdffafe0211f51400000000042021011808300000002fb97dcbea5f0221f2100000003eff3fdffbfbf214f000000019fa4bd67ab3f2000000026053009814c0021f00000003ffb7edffafff200000000004000001000021f00000000400000000100200000003bff7f5ffbeff024f223000000037d33e9df0efa200000000824410209104021f522000000019fa4fd67ab3f2000000006043001810c0021f00000003ffb7fddfafff200000000004000001000021f4200000003ffb7fdefafff211f5200000002fff7fdfebffb210f35200000000fff7fdff9ffb210f53000000002ff7fdffbbbf214f000000001fa4fd67a93f2000000000053009814c0121f3000000000076fdfbb7e7200000000000100040810122f3000000000037fdffbfbb214f3000000000015fdffbffd114f3000000000005fdffbffe114f000000029cb3a14e19d0112f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 19 22 0x34333333330000017bdef7bdcf7bde112f4355000000eefff7fdebe000313f43354000000fffbf7fd6ffeff213f33220000007adef7bd6f7bde112f43354400000077ff37fdf7eff0211f00000004042021010808300000072fb87dcb6e5f6200000009004000401200031f0000001059e20934416730000002f261564c2bc98200000040800010010200034f3334400000003ffb7fdf7afff211f000000006ff7fdf7f7bf200000000100000000040124f331130000000003b7edf7fdbe114f330000007bde673de7339e112f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 22 23 0x435000003ffbbf7fdbff800213f3000003c7fde3fdb1ffc03000000380014000e0000123f3551443000003dfbf76fdbbf7e0212f353000001ffeff7fd9fffbf214f3300000000020000000008200000007fdf7fdbf7ff7124f33330000037b9c77bd8e3bde112f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 23 24 0x1115000006fdfbf7ed400000312f43355000007efeff7fd7bfe00313f53000007ffedf7fd7fff80214f323000004006003001800c03000003f59fa4fd67eb3e200000008004000001000131f000000101402000040503000007ef6bf1ed7fbdaf100000000800010000200034f000000af36156442bcd8300000750c9e2193d4327224f3330000000feff7fd7effbf200000000100000000040124f311000000002400040000902000000005bf7e97ff56f124f3313000000001bf7ed7ffdef114f3330000067bcce33d66719e112f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 24 27 0x344332300001fbffdf7f9feffc0314f5300001fffeef7f9ffffa0214f5300001fffef77f9ffffb0214f223300000f50c9e2193d432620000102f1605e0c0bc58124f333333333300000f73dc67b9ee33dc112f000000204081000000003000007dfbf76fc000000222f311114000002c58b162c580000300000d123460d0a30000222f44332300000fffeff3fcffffbf214f35300000fffeff7f8ffffbf214f52000000af2615e4c2bc98200000150d1e2181d4347124f300000000080000000020200000007f7f7fcff7fdf124f33333000007739ef3b8cf79dc112f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 27 28 0x31111115500001e7cf9f3e5c00000312f355151000016e5dbb764dd0000300000810204081020000122f44300001eb8f5d714fae3c03000001470820e1051c00124f35300001fffeff775ffffbf214f300000620e0c4101883833000019df1f33e1e77c7c124f000001ffeff7f5dfffbf200000000100000000040124f3531230000000f3ff7e5fefcff114f33333300000e739cf731ce7b9c112f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 28 30 0x3500001f6ffff7ddf00000313f300001efdbbf7cddfb800300000102040010204000222f0000082304118008c0003000017dcdbe65df73c00223f300001f72fb979cbee5f720000000100000040020010000008c046001011808031f32000001ffeff7dddfffbf214f3333300000f7b9ef79dcf7bde112f3000012e5cb972c400000300000c1a3460c1a00000222f3300001fefbff7edfbf800300000010000000040000123f400001efdebf7eddfbe00300000102040000204000222f32300001fffefe7edffffbe214f00000f50c9e2093d43272000010af361564c2bcd8124f333000001ff7ff7eddffdff114f3300000000c180083103062000000073e77e5ce7cf9124f3333300000e7b8ee72dc7739e112f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 30 32 0x30000081122440910000030000176eddb374e00000122f00001ef5fbf76ddf0000300000102040010200000122f35300001fefbff77dfbf800313f400001fffedf77dffff80200000000100000000040124f3211000010af260564c2bc98200000f5059e2093d4166124f33200001fffeff779ffffbf214f00000024000400009000300000150c9e2191d432720000008b361164c22cd8134f3320000000feff77dfeffbf214f3000000004081000400103000000003f767dfbf7ef222f333300000f739ce739ce73dc112f3300001020408100040000300000fdbbf76bdfb8000222f300001020408100040800300000fdfb776bdfbf700222f333333300000f7bd6f7bdeb7bde112f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 32 33 0x3100001bffeff6fd800000214f34443300001fffefd6fdffffbc200000000100000000040124f22400001ff7ffb4fdffefff211f300000c000180003000063000010af2614e4c2bc98200000350d862110d4361134f32000007ffeff6fd7fffbf214f33400000000ffb6fdffefff211f441142000000003d32e9df4afa200000000008404202101121f334000000000036fdffeffb211f300000b6aded4b56f6ada112f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 33 34 0x33000017bffff5fd000000314f4300001fbfeff5fdf80000214f433323400001ff7ffb1fdffefff211f33400001fffeff5ddffffbf214f3200000202804050080a01300001ded7fb5a9f7b5fe124f3333333300000733def199ef79cc112f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 34 36 0x3300001ebffff3fde00000314f400000022800050000000300001fd57ff3adff0000124f33300001fddfff3fdff4000114f33213400001fddfdf3bdff77c0114f33400001fffeff37dffffbf214f300000222084041088821300001dddf7b3b8f777de124f3400000fffeff3fcffffbf214f3300000007ffb3fdff6fff200000000004000001000121f3333300000e71dcf338ee7b9c112f = true := by decide +kernel
  have h14 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,36),(3,25),(2,35)] 1 638320790755314400 0x8dbc56091b78ae01 = true := by decide +kernel
  have h15 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,36),(3,25),(2,35)] 638320790755314400 := Cheap.CC.cast (Cheap.CC.of h14) (by decide)
  have h16 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,36),(3,25),(2,35)] 638320790755314400 0 39 0xc421082210843102000013bdef61dcf7bcee022f2400000108420084210842200001ef7bce579de77bc122f00000b1ad4a48d6a5ac63000014e52b427095a538022f3400000084210000108020100000f7bdee7bdef7bde022f3100000840108400084a103000017bdef63dcf7b5ee022f5400000f7bdee7b5ef7bde300000084210040108020122f32200000008520000290802300001ef7ade779d6f7bc022f000001494200a4a108523000002b6bde7591ef7ac122f31000000084200842108423000000779de779c6f7bc122f4400000003ffa7fdffaffe211f3100000001004610800308300000000f7a1ed7bdcf6022f0000000000c004002000300000000ff27f9ffcffe221f00000000102081c40a202000000002fc77c3bf1de021f000000000486247122882000000000b61d98edc76021f14000000000084090842042000000000063d4f7b9ea022f44000000000000080040023000000000027f5ffaff4221f0000000000008004102030000000000277dfbefda221f4000000000007fdffeffc211f = true := by decide +kernel
  have h17 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,36),(3,25),(2,35)] 638320790755314400 39 71 0x84210040000000100000f7bdee7bc000000022f00000021084210800000300001bdef7a5ed000000022f43300001f5fffe7fdfc0000115f00001080210040108000100000f7bdee7bdef0000022f00000109420084a10800200001ef69de7795ef400122f00000a4284a5214a52003000000000100000080001000015bd6a42dcb52c00032f3300000108020084010800300001ef7b5e779def700122f00000108400084210840300000000080000040000200001ef7b5e779daf780032f00000f7bde67bdef7bd0300001084210040108420122f = true := by decide +kernel
  have h18 : Free.Cover 36 ([(11,36),(3,25),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h16)).app ((Cheap.HC.of h17))) h15
  have h19 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,25),(2,35)]) (mask := 0) (j := 36) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h18
  have h20 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 37 40 0x3300001480161000d20000300000b7be967fd2d8000124f3300001bfeff77fdefe000114f4300001ff7ff37bdffeff0200000008004000001000121f31200000750c962193d43202000000a73614e4429cd0124f333300000f7ade77bd6f7bd0112f3500001d7fffb7fdf00000114f4335200001df73bb6a577dce8100000008c40118802310024f333300000f7bdeb7bdef7bd8112f343300000008004000001000300001ff7fd97fdffefc0221f33200001fffefd7bdffffbc214f300000007ff97fdfeeffc200000008004000001000121f3311000000000197dcbee5d4200000000004020411208121f00000f7bdcd7bdee7bdc112f = true := by decide +kernel
  have h21 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 40 43 0x22300001ffbfbf7fd7f8000114f5500001feefbf7fdfbe000313f4300000e86f34379a1bd803000011790834845e4200223f00000008004000001000300001ff7fb97fdffef80221f355000007effbf7fd7bff80313f334400000003fbb7fdffaf80211f3300000000004000002000200000f7ada17bd6f0b80122f333500001fffcdf7fdfffc00214f300001020400100040800300000fdfbd76fdfbf7c0222f3333300000f7bdc77bdef3bc0112f33400001fbbfef7fdfe8000300000040000000010000124f33000008264004c82099003000017d9bef325df66e0124f333300000f5bdef7adef7bc0112f = true := by decide +kernel
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 43 45 0x3400000000080001000000300000088201104020000200001f67c7e6f8fc0000134f35500001fefcff7fdfbfc00313f5500001fefe7f7fdfbfe00313f00000008004000001000300001ff7ebb7fdffee00221f000012e5ca972c5cb800300000d1a2460d1a34600222f35500001fefeff7f5fbfe00313f3333300000400004200002000200000b6bc2b5b5e95a00122f200000002800051000000300001efd77f7ace00000124f34300000008004000001000300001ff7f5b7fdffef00221f400001ffef7e7fdbffd00300000001000000400200021f5500001feff7f77dfbff00313f44333300000000400000200000200000e7b94e73dce7300122f = true := by decide +kernel
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 45 47 0x3300001bffaff7fd800000214f300001eedbbf7edde0000300000102040010200000122f4300001020008100040800300000fdfb776fdfbf000222f5500001fefbbf7fdfbf800313f4200001fffaff5fdfff800214f400001efdbbf7e5dfb800300000102040010204000122f4300000008004000001000300000017bfb7fdfde800221f300000b6b92f5b5e97800112f300000fffcff7fc000000214f24300001020408100040000300000fde9f76fdfbe000222f300001f72db87dcbee40020000008d046021411800021f435000007ffdbf7fd7ffc00213f333300000b7adee5bd6f7000112f = true := by decide +kernel
  have h24 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,47),(3,25),(2,35)] 1 1595464521307676672 0x16243a876c4860001 = true := by decide +kernel
  have h25 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,47),(3,25),(2,35)] 1595464521307676672 := Cheap.CC.cast (Cheap.CC.of h24) (by decide)
  have h26 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,47),(3,25),(2,35)] 1595464521307676672 0 71 0x77b5ee3bd000000300001084211440000000122f100000e7b5ef7bde00000300001084200040000000122f0000061004230840000030000196f7bd4f5b00000122f1000006310c6318c0000030000198e7294e5380000122f00000200042108420000300001def7bd6f5bc0000022f00000f735ef7bdef0000300001084210040100000122f000009485294a52940001000016b52d6358d68000022f00000420084210842000300001bde77b5ed7bc000022f5500000f7b1ef7bdef7000300001084010040008000122f400000f7b5ef7bdef7000300001084200040108000122f00000421080210842000300001bde77b5ed7bd000022f00000f7b5ed7bdef7000300001084210040108000122f3500000f7b5ee7bdef7000300001004210000108000022f300000d7b5eb63def500030000028421414010a000022f00000421084200842000300001bde77b5ed7bd000022f000006100423084210003000009ef7bd4f4bde000122f000001ff7ff3fd7fe000300000600000400001000020f1000001284200940100003000000d73de769def000022f000000fd7bf7edcfb000300000002040010204000023f50000002f7ff7fdfbf000314f4000000084210842000003000000073de779def000022f43 = true := by decide +kernel
  have h27 : Free.Cover 36 ([(11,47),(3,25),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h26)) h25
  have h28 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,25),(2,35)]) (mask := 0) (j := 47) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h27
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 48 51 0x3300001bbbfff7fd800000314f3430000105882c414208000300000fa37d31e9df0000221f5500001febfff7bdfb8000313f3400000010080008040000200000b6bd6f5b5eb0000122f31000017fdeff7fd000000214f34400001020408100040000300000fdd9f76fdfbc000222f400000008004000000000300001ff5ff37fdffc000221f00001ffcfff3fdbfc000300000001000000400000021f44433000007799e73bdcf0000112f34300000e80e741f1a0c00030000115c18a60c570000200000020001000080000133f5500001feedff7fdfbe000313f3300000e82e741f0a0e00030000015c18a60c570000200000020001000080000133f3400000f78def7bcef6000112f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 51 53 0xb6bdef7bd800000300001084210040000000022f3000008420084210800003000017adef73dcf60000022f00000f6bde77bdee0000200001084210040100000022f00000f6bdef3bdee0000300001084210040100000022f300000f6bdef5bdee0000300000084210040100000022f3500000f6bdef7b5ee0000300000084200040100000022f00001aefef71f5fe0000117f31000017f7eff7fd000000214f31111000008102040810000003000000c58b162c400000200001122448110000000132f333100001ff7fdb7fdff0000211f4000003201940c8060000300001cd7e6b335f90000221f51500001f72fb96dcbe0000200000084042021010000021f44300000000048000020000200000573d872bdec0000122f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 53 56 0x300001f6ffff7fdf00000313f50000176bdbf7edf00000300000800240010000000023f00001f76ffb7fdf00000200000008004000000000021f30000003000800c000000300001f4ffe77f1f00000021f3500001f6ffff7f5f00000313f10000020411020800000030000057beaf5f5700000223f300000008004004000000200000f62deb7b1600000122f334342200001dbfffb7fdf00000014f00001fb7ff97fdf80000200000008004000000000021f4400000001880000c00000200000f3a5697bd280000122f300001000408100000000300000bdfbf76fd800000222f35500001fcbfff7fdf80000313f42500000fdffdf7fdbc0000014f00001fd7feb7fdfc0000200000008004000000000021f00001fd7ffb5fdfc0000200000008004000000000021f3340000020008010000000020000095bd4f4bde80000122f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 56 58 0x35000019effff7fd800000313f3200001dfbfff77dc00000014f00000008004000000000300001df5ffb7fdc00000221f000008d58b56ad40000030000152a54a150800000022f0000111680b445800000300000ce97743b8400000021f43500001deffff5fdc00000313f300000020408100000000300000ddfbf76fcc00000222f00000979d2f5bcc00000112f51500000e3bdef7bde00000200001004200000000000022f00001ebffff7fde00000116f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 58 60 0x345000015eb7ef7bd000000300000200810040000000023f2000017ff7ff7ed000000014f2000017ffdff7f9000000014f000017f7fbb7fd000000200000008004000000000021f330000040000020000000020000037b5af5bd000000122f00000084210040000000100000b7bdef7bc000000022f431000000010c0210800000300001bdef3b5ed000000122f2211200000b7bdef7bd800000012f110000096912d6b4800000300001296e52149000000022f100000108401084000000300001af7bde779800000022f100000b7bde77bd800000300001084210040000000022f000008421082210000003000013bdef71dc800000022f00000021085010800000300001bdef7a5ed000000022f00000b7bdef6bd800000300001084210040000000022f100001084200000000000100000b7bdef7bd800000022f000008421094010000002000013bdef63dc800000022f00000b7bdef7b5800000300001084210040000000122f4000008dbc07091800000117f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,25),(2,35)] 0 60 71 0x32100000fb7fbf7fc000000314f4200000fffdff7f8000000014f400000ff7ff37fc000000200000008004000000000021f400000020408100000000300000fdfbf76f8000000222f00000f73de77b8000000112f = true := by decide +kernel
  have h35 : Free.Cover 36 ([(3,25),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app ((h19).app (((Cheap.HC.of h20)).app (((Cheap.HC.of h21)).app (((Cheap.HC.of h22)).app (((Cheap.HC.of h23)).app ((h28).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app ((Cheap.HC.of h34)))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,25),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h35
  exact h35

theorem seed25 : checkOwnerSeed 36 25 = true :=
  Free.cover_seed r36 (by decide) top25

set_option maxHeartbeats 0 in
abbrev top26 : Free.Cover 36 (Cert.seedSt 36 26) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 0 8 0x223110000000001566bf35f9820000000000811008a044021f113414000000000077fbffdfce211f11000000000010a000085230000000000675bdef785222f000000000197fbcffdc7114f3310000000000401084210820000000000b5eb7bdee7022f0000000000e77bdef7ad200000000001000210842122f1414000000000077dbffdfee211f120000000000f7f3ffbfed011f1111111111000000000033019808c020000000000c4fa67f32f021f000000000084210840002000000000073daf7bdef022f414000000000077fbffdeee211f0000000000e77bdef72d200000000001080210842022f414000000000077fbffdfae211f0000000000e77bdef78d200000000001080210842022f000000000004210842002000000000073daf7bde7122f000000000015100e8807114f000000000077fbfffff7110f3333344000000000037fbffdfba211f30000000000277bdef7b9112f23000000000007fbfffff6110f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 8 14 0x4000000017f77fbffd000211f3400000001fb77fbffdf80211f33000000003281100c8065300000001cd766bf35f9a221f4200000001ff77fbbfdffe211f34300000001ff77fbfddffe211f33330000000139e77b9cd7bd112f33344300000000ff73fbffcffe211f3300000000f777fbbeeddf200000000088000400220123f3443000000001f77fbffcdfe211f3300000000bde37bdee5bd112f34114000000007577fbbff5c0213f4000000007f77fbffd7f0211f3333442000000007f77fbff97fe211f33000000003d677bdeb7bd112f000000000021084210843000000000000421080212000000000056b1ad6b52131f000000003ff7fbfffbf7110f233333333000000000de77bdef6bd112f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 14 15 0x3000000008102000810003000000035ef5fbf7ac00222f300000003ff57fbff9ffc200000000008000002000121f344300000003ff76fbff9ffe211f3300000000004002001000300000001f727b96d8bee200000002089040822411031f300000000ff77fbff8ffe200000000008000002001121f330000000007f5fbffbf7f114f33000000039dc67bcea73d112f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 15 19 0x450000002fbff7fbfbf800313f3352430000002fff777bfbdffe211f333340000000003d7fbfbff3f114f300000037bde77bdaf7bd112f2330000000ff7f7fbfefdff114f400000000008000002000300000007bf77fbff5800221f00000000080000000200300000007e7f7fbff7c00223f3400000007ff77fbff5ff0211f2300000007dfb7fbff7f78214f344300000007ff76fbff5ffe211f300000007ff77bbff5ffe200000000008000002001021f44300000007ff77dbff5ffe211f00000000400000000100200000007bff7f3ff7eff024f443000000033f51fa8f567e200000004c02601300980021f541143200000005f727b95d4bee200000002005002801400021f5400000007f7f7fbf77dff213f300000003ff77fbff1ffe200000000008000002001121f4300000001dff7fbff5f7f214f443000000007f77fbff57fe211f3110000000007f1fbff3f7f114f330000000001f7fbff7f5f214f30000000000f3fbff7fef114f3000000000037fbff7f7b214f3313000000000007dbbf7efd112f000000072d2613961709112f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 19 22 0x3443333000001efff77dbdfdffe200000010008000002001021f33330000000000f7fbdfff6f214f2000000b7bde75bdef7ad112f33333333333000000f7bde77bcef3bd112f430000007eeff7fbb7fc00300000001000000400200221f433230000007fdff3fbf7ff7f214f3354420000002fff77fbf3dffe211f333000000001ff7fbf7fd7f214f33000000000000400008002000000000017bbf7f7fc124f00000077a5e37bd2f5bd112f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 22 24 0x10000077ff7f7fb700000214f0000077ffff7fb7fffff116f4334300000382fec17ba0bfe030000007d0036801f4000223f251143000002a19394323a864820000005a6c03498169b0124f31130000015e4c03c98579302000002a1b154322a86c4124f3330000000fff77fbbddffe200000010008000002001121f300000007dff7fbbf7f7f200000000200000000080124f34300000000080001000020200000000f5f7fabfefd7124f30000000003040020800c20000000000f3fb9f7fb3124f3000002f7b8877b9c47bd112f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 24 28 0x33500003feffff7f3fa0000313f432300003fbffbf7f3feff80314f333333333300001ee7b9e773dcf7b9112f1100000f7ff7f7f9f00000214f00001f7ffff7f9ffffff116f300000e7dfbf7ead00000300000102040010200000122f4500000fff77f7fafff000213f3432300000fffdfe7faffff7e214f300000010008000002001300000f4efa7792be9df42000000a105002841420a031f55122000002a193d4323a864f20000015e2423c0857890124f333333300000e771de73a8ef79d112f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 28 29 0x31500002108061080020000300001ee7b9e76bdc0000222f00001080210042108000200002f7bdef7a9ef0000022f100000c6318c6218c600020000339ca731ca739800122f300000421084000842108200003bdef7b5eb7bdef7022f100000c6318c6018c631820000339ce731ca739ce7122f33333300002fe9b7f4cbfa6dfd114f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 29 31 0x44335500003febfff7bbfb8000313f5500003fefbff7bbfbf800313f32300003fffdfd7bbffff7c214f300003fefff76bbffdffe200000010008000002001121f300001fffdff7b9ffff7f200000000200000000080124f3300000000ff77bbffcffe200000000008000002001121f3000000000777bbffdf7e200000000008000002001121f33300001cf3bdc639dee73c112f4335500003fef7ff7dbfbf000313f33230000367efec7dbd9fbf8100000881011000220404024f2300003fffdfe7dbffff7e214f335342000002feffd7dbbbfbff114f33333300001ef73dc75b9ee7bd112f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 31 32 0x3500003deffff77bc00000313f300003860e1c3030e000030000078f1e3478f00000122f3300003fefeff77bfbfe00300000010000000040000123f5300003fffddf77bffff40214f300000090048020012009300001f4efa7653be9df4200002021010008404202131f334200001ea193d4327a864f20000215a2c23418568b0124f353420000006fff777bf7dffe211f320000000fdff77bfeff7f214f3333300001ce7ade673d6f739112f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 32 34 0x3300003beffff5fb800000114f400003fbffff5fbf80000314f00001010020100400000300002fe7fdf4fbbf0000124f3300000110002000044000300003eefff55fbfbbff0124f3400003fffdfe5fbffff7e214f33400003fffdff5dbffff7f214f3333342000000000f75fbffdefe211f3344000000000015fbffdffc211f00001ab7bd655bdeb6ad112f322100002108021080210800300001ef7bde67bdef000022f300000421084010842108200003bdef7b4eb7bdef7022f000008421084010842102000037bdef72daf7bdef022f33333300002fe9b7f4dbfa6dfd114f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 34 37 0x350000008090001200000030000373f6fe7e9000000124f3100003f3fffe7fbf00000114f3445500003feffbe7fbfbff80313f300003fefff63fbffdffe200000010008000002000121f35400003e3ff7c7baf8ffde100000180082001060020024f32000003ffdfe7fbbfff7e214f330000000fff67fbfedffe200000000008000002000121f333330000167739e33b9cf59c112f300001084200042108420200002f7bdef3b9ef7bc0022f2000000000210802108403000000001de37bdef5bd222f000000000080210842002000000000073daf7bdef022f0000000000108021084230000000000637bdef7b5222f00003dfffef3fbfffde7117f = true := by decide +kernel
  have h13 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,37),(3,26),(2,35)] 1 3190929076975102524 0x2c487516d890ea3c1 = true := by decide +kernel
  have h14 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,37),(3,26),(2,35)] 3190929076975102524 := Cheap.CC.cast (Cheap.CC.of h13) (by decide)
  have h15 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,37),(3,26),(2,35)] 3190929076975102524 0 41 0x224000010a442152a440850200002e5b3d42d1bbf720023f00002f6bd497b1ea7bd8300001084290042148420100000010020008010000032f00000210848008425084200003def7b56f3bdaf78022f0000086210841108421810000379def53caf7bde4022f00000f7bded7b9ef7bdc300001084210040108420122f000008431084208842101000007bcef53da77bdec022f312000000108400080210043000001ef7bd6f3bdef78022f3000001004211800108c03000000529484294a52142000000a529425294a528032f0000007bded7b9e77bdc300000004210042108420222f0000002108521080290830000001ef785eb7bd6f4022f000000199ed7b8cd7bdc300000006610043308420122f00000009ce1298e6194c30000000000010000008020000000631c46318e630032f00000000048020012008300000000fb57dbfecff4221f000000003f51fbcfda7c200000000008600302180121f44000000000f57faffd6fc200000000000001000800021f110000000006d7b1eb7b5830000000000004a140424222f00000000021480210a0030000000001c37bdef5bc222f = true := by decide +kernel
  have h16 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,37),(3,26),(2,35)] 3190929076975102524 41 71 0x4300003cffffd7fbc00000115f00002e7bded7b9e00000300001084210042000000122f300003f3fffd7fbf00000315f3300000012840009400000300003dcd7bd6f2bc0000122f00000240840128420000300003daf7bd6d3bc0000022f00002f7bded7b9ef0000300001080210042108000122f200001e9efbd3fb7a6000100002160040400858000025f3300000030040018421000300003dcf7bd6e3bde000122f00002f7bd6d7b9ef7b00300001084210042108400122f000021584010a8210840300001ea7bdc753def780022f = true := by decide +kernel
  have h17 : Free.Cover 36 ([(11,37),(3,26),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h15)).app ((Cheap.HC.of h16))) h14
  have h18 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,26),(2,35)]) (mask := 0) (j := 37) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h17
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 38 39 0x3400000208000100000000300003cf7ffb6fbe00000124f4211000002800010000a0000300002d6ffda7fbb40000124f43333400003fffdfb6fbffff78214f33400003fffdfb7bbffff78214f000002800010000a0000300002d3ffda7f3b4fff0100001040020000410008034f33344000000000737fbffdf78211f3300001c67bda633def718112f = true := by decide +kernel
  have h20 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 39 41 0x231000033fffe77fb800000114f22300001ef7bce77bdef780200002108401080210840122f00000c423006211843002000033bdce71dae7bce0022f1000008421084200842002000007bdee73daf7bde0022f1333300002aff7477babfdd40114f33000033ffff77fb000000114f00000002000001000000300003398e731ca738000100000c611846308c0000032f00001084010042108400100002f7bde77b9ef7800022f00002508421280210900300001af7b5657bdef600222f100000421084010842100200003bdef735eb7bdef0022f00000421084200842100200003bdef735eb7bdef0022f140000000fff77fbfedff0211f331000027fbd375e9fef4f0114f = true := by decide +kernel
  have h21 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 41 43 0x322100000210002108421000300003def7bd6f3bde000122f300002108421080210800300001ef7b9677bdef780222f000008421080210842003000037bdeb73daf7bd80022f100000210802108421080300003def7bd6b3bdef00122f000001084210802108003000002f7b9e77b9ef780222f333300002ef57372bbbd5d80114f323300000002000040000000300002efdfdf7bba00000124f00000210042108421000300003def79d6f3bde000022f300002108c01080610840300001ef73d677b9ef780222f00001084a1400250a400200002f7b5cb7b9af5bc0022f1133300002aff7577babfdd40114f = true := by decide +kernel
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 43 45 0x2000008420084210800003000037adef73daf60000122f00001080210042108000200002f7bcef7b9ef0000022f231000000420080210840003000037bdaf73daf7b800122f300000421084010842000200003bdee7b5eb7bde00022f1000008420084010842002000037bdef73daf7bc00022f3333300002fe9a7f4dbfa6c00114f234300002fffb7f7fbfff800213f33333300001ef7b5e77bdef700112f = true := by decide +kernel
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 45 48 0x3300002040010200080000300001fb77ef5fbf70000222f000006503081900ca0003000039af4d766bf35000221f2400003fef7f77fbffd000211f333300000003400001a00000200001ef43d677a5eb000122f3335500001ffebfd7fbbff800311f333300002008001000000800200001ef7bdc77bdee000122f32300003fbfdff7fbf80000214f00003ff7dff7fbff0000214f00000010008000002000300003fefcf77fbffdc00221f33400003fefdf77fbfbfc00313f300001ffedff3fbbffc00300002001000000400000021f300001000080000000000300002fffd7f7dbfffc00223f3333000000004000002000002000016b78d635bd6b400122f = true := by decide +kernel
  have h24 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,48),(3,26),(2,35)] 1 1276360243970506752 0x11b68ae1234b00001 = true := by decide +kernel
  have h25 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,48),(3,26),(2,35)] 1276360243970506752 := Cheap.CC.cast (Cheap.CC.of h24) (by decide)
  have h26 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,48),(3,26),(2,35)] 1276360243970506752 0 71 0x420084210000000300001bdef7b5e8000000122f0000277adef7b9000000300001084210042000000122f100000028084010800000300003bd6f7b5eb000000022f310000042218c231880000300002b9ce735ca700000122f000014e639c2739c0000200002b10c63588630000122f00002f7a9ef7b9ef6000300001084210042108000022f00001084010042108000200002f7adef7b9ef6000022f000008420084210840003000037bcef73daf7a000022f00002f7adaf7b9ef6000300001084210042108000022f25500001084000042000000200002f7adef7b9ef6000022f00002f7adee7b9ef6000300001084210042108000022f22000008420880210440003000037bce773daf3a000022f435000029080a14000500003000016f6b5e37bdae000222f00002f7adef7b9ef6000300001084210002108000122f00002f7adef7a9ef6000300001084210042108000022f000029084a14802500003000016f6b5e373dae000222f55000007eefff7fb7be000314f44400000002def7b9ef6000300000004210042100000222f00000000fbf7ebdfa000300000002040010200000223f4 = true := by decide +kernel
  have h27 : Free.Cover 36 ([(11,48),(3,26),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h26)) h25
  have h28 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,26),(2,35)]) (mask := 0) (j := 48) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h27
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 49 52 0x2040810200000000300001eb77ef5fbe00000222f33500002ff7fdf7fbbf0000014f00000400000000100000300003bf7ff77fbef0000024f33300002000001000000000200001ef7bd677bde0000122f335500003fe3fff7fbfb0000313f500003ffb9ff7fbff8000214f200003ffbf7f7faff8000014f400001ffaff77fbbf8000300002001000000400000021f3333400001ef3b5677bda8000112f35300002fbdfff7ba000000114f300002040810200080000300001fbd3ef5fbf7c000222f200002ffdf7f7fbffc000213f325000037fdfef7fbdfc000014f5500003fedffe7fbfbc000313f3334400000408100200080000200000af5a4e57bd24000122f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 52 55 0x3300003faffff7fbf80000313f3500003fafdff7fbf80000313f00001fbefdf7fbb80000300002001000000400000021f2200003bbfff77fbe80000014f33500003faffff7f3f80000313f3300000208000100000000200001ca79d6673c80000122f300001fdffff3f8000000114f300002040810200080000300001f8f7ef5fbf40000222f333300002040810200080000300001f9f7ef5f3f40000222f300000000022000000000200001ec7bdc773dc0000122f00001e2c78f1e3c000003000020c3870618200000122f00003ee5fbf7ebde0000300000102040010200000122f333300002000005000000000200001ee7bda77bde0000122f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 55 57 0x3111110000020408102000000030000048b162458000000200002850a14280000000132f3400001000080000000000300002effe7f7fbe00000223f0000288140022040000020000167ebbf5dba00000021f300003effffd7fbe00000014f33400000ef7a9c77bc00000112f30000204081020000000030000173f7ef5fb000000222f5115500002441932648900000300001a3468d1a3400000222f515500003e7dfbf7ebd00000312f00001f7ebff7fbb00000300002001000000400000021f200003f7feff7f9f00000014f00003445a02511600000200000b3a5dd2ea900000021f300001606b03181a000003000029794fc27a500000021f00000e7dfbf7ead00000300000102040010200000222f400000100008080000000200001675ad637ad00000122f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 57 59 0x1a77bde77b800000200002108421080000000122f00003b7ffff7fb800000116f300001000080000000000300002d7ff7f7fbc00000223f00002040810200000000300001db77ef5fbc00000222f0000208b005022c00000200001d74fba7d9000000021f300001dfaffd7fa800000300002005000001400000121f3500003deffff7bbc00000313f00002000401000000000200001c77b9c73bc00000122f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 59 60 0x4100002573cef7b900000030000108c210042000000122f0000267bdef7b9000000300001084210042000000122f0000277bdef7b9000000300001004210042000000122f000004539ca63900000030000338c6351c2000000122f000002408421280000003000035af7bd6d3000000022f20000277bdef7b9000000300001080210040000000122f100002779def7b9000000300001084010042000000022f122000004731ca63900000030000318c6350c2000000022f110000277bd6f7b9000000300001084010042000000022f1000021184010880000003000016e7bde773000000022f22000004021006010000003000033bdef71da000000022f5150000042100021000000030000335ef7b5ab000000022f12000002008401000000003000035ef7bd6f3000000022f0000277bdef6b9000000300001084210042000000022f40000077bdef7b9000000300001084210040000000122f0000077bdef7b8000000300000084210042000000022f000024483116d8000000117f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,26),(2,35)] 0 60 71 0x33313300000440020220000000200001ab7b5e558000000122f3300002ebdfbf7ea000000300000102040010000000022f00002040810200000000300000f9f7ef5fa000000222f400002040810200000000300000fbd7ef5fa000000222f00002feeff77fa000000200000010008000000000021f300002ffffdf7fa000000014f52100000feeff77fa000000011f33511500002efdfbf7ca000000312f00002040810200000000300000fbf7ef5ea000000222f00000e94bd674a000000112f = true := by decide +kernel
  have h35 : Free.Cover 36 ([(3,26),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app ((h18).app (((Cheap.HC.of h19)).app (((Cheap.HC.of h20)).app (((Cheap.HC.of h21)).app (((Cheap.HC.of h22)).app (((Cheap.HC.of h23)).app ((h28).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app ((Cheap.HC.of h34)))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,26),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h35
  exact h35

theorem seed26 : checkOwnerSeed 36 26 = true :=
  Free.cover_seed r36 (by decide) top26

set_option maxHeartbeats 0 in
abbrev top27 : Free.Cover 36 (Cert.seedSt 36 27) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 0 5 0x333333000000000033f7efdfab200000000000400102040122f0000000000d6f7bdef6b112f23344000000000037d7ffbff9211f000000000037f5ffbff9200000000000000004002021f344000000000037f7f7bff9211f33000000000037f7ffbbf9200000000000000004002021f344000000000037f7ffbfe9211f14000000000007f7ffbff8211f000000000016d5b5eb6a112f3000000000017f7ffbffd111f000000000004210842002000000000003d6f7bdee021f000000000007f7ffffee110f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 5 7 0x4002008020000000000f7b7fdff2f020f0000000003f7f7ffffaf110f10000000000010002108430000000001d6f7bdef58022f0000000000210042108430000000001c6f7bdef5a222f1000000000080210042103000000000173d6f7bdcf022f10000000000200002108430000000001d6f7bdef5b022f10000000001400218a40120000000000b735e75bde122f0000000000f795ef7bde300000000010042108401022f10000000000310046188430000000001c6f6b9e75b222f1120000000000f7b5ef7bde300000000010042100001222f000000000084210802102000000000173d6f7bdcf022f0000000000e530ce629c3000000000112c7318d43022f0000000001004210800120000000000f7b5ef7bde022f0000000000108421080230000000001e773def79d022f0000000000210042108430000000000d6f7bdef4b222f2000000000077b1e77bd4300000000000006188403222f000000000010e729cc51200000000000710d6338c022f11000000000000021084002000000000007b5af7bde022f0000000001c246de2b84117f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 7 16 0x4300000003fff7f7ff7fef110f22233333334000000000004010080203000000000033b6ff77db124f000000007bd6f7bde77b112f333000000003dd3f7efdbbc200000000020400102040122f000000003df3f7efdbbf200000000020000102040122f33220000000025012009404a3000000001af4d7e6bb35221f442000000003ef7f7f7bbfd211f000000001af4d7e4bb352000000002503201940ca021f3000000001df3f7efd9bf200000000020400102040122f33000000000037f7fffafb214f000000000bd2f7a5e97b112f1000000001ff7f7fffdef110f3000000000ff7f7fffeef110f3330000000005f377efdf3f200000000020400102040122f4440000000006b3e59fac7d200000000004402601300021f0000000006b3f19fac7d200000000014402605302021f0000000007a064750c1e20000000000469308d361100000000001100022000034f33344110000000001f3f7efdf3f212f000000000004001020403000000000073f7efdf37222f32111000000000013f59fac7d200000000000002401200121f0000000003d6633def31112f = true := by decide +kernel
  have h4 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,16),(3,27),(2,35)] 1 257516325885051 0xea35b120d47b1 = true := by decide +kernel
  have h5 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,16),(3,27),(2,35)] 257516325885051 := Cheap.CC.cast (Cheap.CC.of h4) (by decide)
  have h6 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,16),(3,27),(2,35)] 257516325885051 0 71 0x18e5394c6000030000000040000020000020000000631a463180000132f00000009fbf7e7de8000300000002040010200000223f50000000dfff7f7fac000314f40000000000008004000030000000feff777fafe00021f33000000008c310046188030000000f7346f7b8e770222f0000000b021012c09600200000004fda7e53e69f8021f0000000bdef5b5ee7bde300000004210042108421022f0000000084210042108430000000f7bd6b7bcef7b222f00000008421080200842300000007bde773def7bd022f0000000421004010842120000000bdef7b5ee7bde022f0000000108421004210830000000ef7b5e77adef7022f0000000084010002008430000000000204000102010000000f7bd6b7bcef5b032f00000006210043008421100000009def7b4ee7bde022f0000000080212040109430000000b7bd6d5b4ef6a200000004040002020001132f0000000108421080210830000000ef7b5e77adef7022f000000008c310044188430000000f73c6f7b8e77b222f000000008420004210043000000012942509485282000000005295a7284ad3032f1000000007bd6f7bce77b200000000042100021084122f000000001bd6f7bced7b200000000042100421084122f0000000008421084200810000000007b5e77adef7022f0000000006f7b5ee7b5e300000000010042108421122f2 = true := by decide +kernel
  have h7 : Free.Cover 36 ([(11,16),(3,27),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h6)) h5
  have h8 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,27),(2,35)]) (mask := 0) (j := 16) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h7
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 17 23 0x3443244000003dffed7f7bfbffc211f33333000001ef7bd6f7bdef7b112f4000000cef767739200003000001210890844c0000223f4333323000001ff7ff7e7dffdff014f000001dffef7f3dfbffd200000020010000004002021f33333000000000037f7dffffb114f2000001c77bd6e39def71112f31000000fbfff7f7efffef110f241000000000052f74a5fe910000000000a50031a006024f0000003bfff7f7fbffef110f33433344300000000fef7f7fdaffd211f330000000f7bd6f7bdef7b112f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 23 24 0x5115000004fdfbf7e7400000312f15111111000005af66f7b3780000313f4433330000006003001000c00630000069df4e7877d3be9200000102081040020410031f53000007ffbff7f57ffeff214f333310000000000f7f77ffeef214f33000000000007f77ffefe214f000005ab7bd6d53def6a112f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 24 25 0x31100000010042100000000300000def7bd6f6800000022f400000081020400100000300000f7afdf3f6ef8000223f00000ded7bd6f6bdc000200000210842100420000022f00000210842100421000300000def6bd6f6bdee00222f00000421084010842108300000bdef7b5e67bdef7022f00000108421080210842300000ef7bde772def7bd022f512000000508420200210143000001af7bd6d6bdef6b022f0000001084210042108430000006f7bd6f6b5ef7b222f430000001080210040108430000002f7bd6f6b9ef7b222f00000001bff7f6ffdeff200000000400000000100125f000000000004200846102000000000033d6f7b9eb122f000009d9eff5f2b3dffb117f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 25 26 0x81020400000000300001b7efdf3f5800000222f300001871e3c7851000003000003060c1030600000200000408102040800000132f443430000023410a085046820300001dcbee5770fb97c0221f000000b818170102e060300001f47e760f4fd1f90124f3223300001d4327a064f50c9e2000002bc8855910af221124f3000008000100002000043000002bc9857910af26120000154366a024d50d9a134f55555111143333300000408102040810204300000b162c50b062c58b200000081020400102040132f35422000001dffef7f5dfbffd211f3333333000000000000000800413000000000037f5f7ffba124f0000196d3a54b49d2e5b112f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 26 28 0x111111111000002850a1420000000300002468d1a342000000222f153111115000016bd7af5e3000000312f00000081020400000000300003d7efdf3f3c00000222f5500003fcffff7f3f80000313f00003eedfbf7e3de0000300000102040010200000122f500003ff7bff7f3ff0000214f4000001620b105082c400300003e9dd4e7a37d3800221f500003fffaff7f3fffe00214f3323000020008c0011800230300001fff53f3e27ffd4f124f35300003fffbff7e3fffeff214f333333333000000000077f3fffef7214f33000000000017f3fffefd214f000025c74bd2e3a5e971112f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 28 29 0x35100007dbfbff7e7c00000314f400007ce9f3e7c79e00003000003060c1020600000222f5500006ea2f75163a8a00030000114c08a684534000223f00004081020400102000300003f7e7df3e7efd000222f43513400000001800020000600300007fbe3ff6c7fef8ff124f5100007fffbff767fffeff214f000007ffbff7e77ffeff200000000400000000100124f3522000003ff3ff7e7bffcff114f33310000000003f7e7fffebf214f300003cee7bd6673def3b112f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 29 30 0x31100002001140002000000300004feeebf5d4000000124f4400004001020400100000300003f7efdf3d7e00000222f500007feffff7d7fa0000313f5500007fedfff7d7fbc000313f344330000023411a085046823300007dcbee5352fb97dc221f3555343000042bc9857930af261200001d4263a00475098e124f352200000ffef7f7d6fffbdf114f333320000005f9af4d7e6bf352000000206103001040c2121f33000000001af4d7e6bb35200000000210100084042100000000040200110088031f33330000256d4bd296a5e95b112f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 30 31 0x344500007feffff7b7fa0000313f5500006ea2775133a8b00030000114d08a684534000223f5500007feff7f7b7fbff00313f3300007fdffee7b7ffbffc200000020010000004002121f5534000042bc9856930af261200003d4127a024f5049e124f3532000003fdbff7b7bff6ff114f0000001ffef7b7fbbffd200000020010000004002121f33000000007ef7b7ffb7fd200000000010000004002121f00000000065732fb975c20000000001a085046823121f300001def73c6b7b9e77b112f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 31 33 0x433300000000400000000100300007fffbbf6f7fffe80224f33333300003def7bd6f7bdef7b112f31000077ffbff777000000214f3300004081020400102000300003f7e7df377efd000222f500007fff9ff777fffc00214f45300007fffbdf777fffec0214f2300007fffbfb777fffef8214f2400007fffbfd777fffefc214f00007fdffef377ffbffd200000020010000004002121f3333333333000035ef599277accd7b112f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 33 34 0x3151111115000074f9f3e5c7000000312f32111300003f7efdf1f7e00000212f00007eedfbf5e7de0000300000102040010200000122f445400007fbfdff5f7fefc00314f32400000112002040044800300007eadfed5b7fab7e0124f0000103802050040e000300006fc7fd70f7bf1ff0124f3534400000c806401201900c830000735f9af0d7e6bf35221f300000224112081044822300007dcbee5532fb97dc200000010008004002001031f3200000fffbff5f6fffeff214f35442000000806401200900c830000005f9af4d7e6bf35221f33334000000001ff5f7fffdef210f3330000356d5a50b6ad2d5b112f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 34 36 0x34300006fdffff3f6000000114f43300007effbff3f7e00000214f43300007fbefff3f7fee000314f3400000020000000008000300007fdfeff3f7ff7e00124f4300003030660204c0c198300004fcf99d1f33f3e64124f000000020000400008003000042bc9843930af260200003d4167a024f5059e134f354400003d4327a064f50c9e20000429c9852930a7261124f3400007fffbff377fffeff214f32000007ffbff3f77ffeff214f333333333333000004ee43c27721e13b112f = true := by decide +kernel
  have h20 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 36 37 0x33400000088400100022000300007f773fe6f7fdd000124f300007fffbde7f7fffec0200000000400000000100124f00000000400000000100300007fffbfa7f7fffef8224f33330000000fbfe7f7fefefe200000000400000000100124f00000001fee7f7ff9ffc200000000010000004002121f340000000007e7f7fffb7e213f300003def7986f7bccf7a112f = true := by decide +kernel
  have h21 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 37 38 0x300004100480001000000300003affb7d7f6800000124f00000128000500000000300007cd7ffd2f7c00000124f4300007f9fffd7f7fc0000314f300000100200004040000300007ef7dfd7f3fb0000124f444300001100c20010440308300006eff3dd5e7bbfcf4124f334000020a03414068280d0300005e5fcbc371797f2c124f352200003d43278064f50c9c2000042bc1857830af060124f312000001003000020400c0300003edfcfd3f1fb7f3c124f00000100c200104403083000006ff3dd7e73bfcf4124f30000009df4c7a75d3be82000001620b105082c414121f3333333000038c63bd4631dee30112f = true := by decide +kernel
  have h22 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,38),(3,27),(2,35)] 1 2553283163021257600 0x236f158246de2b801 = true := by decide +kernel
  have h23 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,38),(3,27),(2,35)] 2553283163021257600 := Cheap.CC.cast (Cheap.CC.of h22) (by decide)
  have h24 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,38),(3,27),(2,35)] 2553283163021257600 0 41 0x4210840100421080100003def7b96f7bdef78022f3400000108420084210040300005ef7bda773def7b8022f24000008420080210042103000077bdef33d6f7bde8022f00004210842000421080100003def7b96f7bdef78022f000023398e1114c728c83000058c671a46338d630100000400000200000100032f00006f7bdeb795ef7bd8300001084210042108420022f1200000401080200842100300007bdef7b5e77bdef0022f00000a421085200842901000005bdef32d6f7bd68022f000001204200900100483000000080010040008002000000d7bda763def7b0032f000000003081840c206020000000004002000000810000000fcb3653f2df90031f00000000010000004000300000007feb7f7ff3ff8221f00000002108421080210300000001ef33d6f7bde8022f000000009ca530ce62983000000006312c7318d60022f00000000009406a031002000000003f23f15fcaf8021f440000000002b7f7ffbfb8211f0000000001a14252d4801000000000016b5ad2b58022f000000000084210842003000000000033d6f7bde8022f1000000000021204210903000000000016d5bdef60222f = true := by decide +kernel
  have h25 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,38),(3,27),(2,35)] 2553283163021257600 41 71 0x2f7bdeb7b0000000300001084210040000000122f00006f7bdeb7b4000000300000084210042000000122f13000004010806000000003000073def7b1e7000000122f3300007d7fffb7f7f00000115f300007fafffb7f7fe0000315f400000421080210842000300007bdeb7b5e77bd800122f500000000080000040000300001084010042008400100006f7bd6b7b5eb7800032f2500004631842310c6310030000394e7394a739ce00122f000001000000800000403000038ce71946739ce001000046318c2310c63180032f = true := by decide +kernel
  have h26 : Free.Cover 36 ([(11,38),(3,27),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h24)).app ((Cheap.HC.of h25))) h23
  have h27 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,27),(2,35)]) (mask := 0) (j := 38) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h26
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 39 41 0x333000077bffef7f7d80000115f3300003004201002100000200004f73dee7b5ef0000122f31400004210842100421080300003d6d7a96b6bdef40200000002000001000000032f0000077bdef7b56f7bc0300000084200042108420022f3120000000420000200840020000007bdef7b5ef7bc0022f300007bb7feb7f76fff60117f00000084210042000000100006f7bde77b4000000022f300002108021084210800300005ef7bd6773def000022f00002529485294a52940100005ad6b525635ad680022f00004210840100421080300003def7b56f7bdef70222f00002108420084210840300005ef7bd6773def7b0022f00004210842100421080300003def7b56d7bdef70222f3333300006bffbd47d7ff7b80117f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 41 43 0x300003fbffbf7f0000000314f33333333300003def7bd6f7bdef00112f3433300006f82f5c173e0bdc030000107d0816841f4200223f3333300003def79d6f7bdef40112f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 43 44 0x677bd6f7b5000000300001084210042000000122f300004210842100400000300003d6f73d6f7b00000222f00004200842100420000300003def73d6f7bc0000022f00004210842100421000300003def53d6f7bdec00222f250000290a509485294a00300005675a56332d6b500022f1300000421004210842100200005094a5204252940010000294a5294a5294a00032f00000421004200842100300007bdef7b5e77bde00022f00000210842100421000300000def73d6f6bdef00222f110000007194c730ce630030000018c6330c6119c00122f3344000000000080040020003000000003677f3ff9b00221f0000736fd5e6e6dfab00117f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 44 46 0x2300000320406404000000300007c5f9f93f3f00000124f300007fbfdff7f3f80000114f4335500007fefdef7f7fbfc00313f5500007fefdf77f7fbfc00313f335500007fefdff7b7fbfc00313f000068058d0095a014003000017fa52f7425fe800124f43333300000012000001000000200003d295a5694bd2c00122f11110000142840a140000000300002b56ad52b0000000122f2300000000000002000000300007f7feff7f5f00000124f300007fafeff7f7fe0000314f00000020010000004000300007fdfcef7f7ffbc00221f5500007fefebf7f7fbfe00313f400007fdfeed7f7ffbe00200000020010000004000121f00000020010000004000300007fdfeef3f7ffbe00221f34433330000000280800140400020000356d4a52b6ad2c00122f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 46 48 0x2300007dbf7ff7f7c00000314f300007ebf7ff7f7e00000314f00002000100000000000300005ffe6ff7f7ffe000223f321400007fdf7cf7f7ffb000211f00005ffe7fb7f7bff000300002001000000400000021f335200007fef7ff777fbf000313f5000007ff6ff7f77ff000213f3333300002010081000040000200001cee71867738c000122f2335500007fefb7f7f7fbf800313f30000543aa1c506a87000300002bc51e22f1578800021f330000000001000000400030000001fbef7f7fdb800221f300004200002100001000200001def33c6f7b9e000122f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 48 49 0x323000077befff7f7000000314f3300004000280005000000300003f7ed7f7d2f00000124f300004080020400102000300003f7eddf3f7efc000222f00007efcf3f7e7dfa000300000102040010204000022f324000054e6a53531a9c000300000b1858c2c6162000021f000052ea9714b2a5c000300002d1468a3455a2000021f300000080000000020000300007f7effe7f7fde000024f00000020010000004000300007fdefef3f7ffa000221f34443330000000280000140000020000156c5182b6a8c000122f = true := by decide +kernel
  have h34 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,49),(3,27),(2,35)] 1 6381858188309823488 0x5890ea35b12000001 = true := by decide +kernel
  have h35 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,49),(3,27),(2,35)] 6381858188309823488 := Cheap.CC.cast (Cheap.CC.of h34) (by decide)
  have h36 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,49),(3,27),(2,35)] 6381858188309823488 0 71 0x8401084200000003000057bdef73d4000000122f100000021004210800000300007bdcf7b5e7000000022f000008401284210000003000075bded73d6c00000122f10000084010c4200000003000076bdef33d6e00000122f11000008001004210800003000077bdee73d6f00000022f5500006f59def7b5ec0000300001080210040100000022f3000042109421004a0000300002de56bd6f7b50000222f500006f79def7b5ef0000300001080210040108000222f00000420084210840000300007bdcf7b5e77bc000022f00006f79cef7b5ef4000300001084210042108000022f2000028485294252940003000047b5a963d2d68000122f400006f79de77b5ef4000300001084210042108000022f00000421080210840000300007bdcf7b5e77bc000022f00006f79def5b5ef4000300001084210042108000022f500000800000400000000300001004210002108000100006779def3b5ef4000032f00002108421080210000300001ef5bde773dec000022f15000010c4010060008000200000f39def795ef4000022f000002109421004a00003000005ed6bd6f735c000222f455000000bdfff7f7eec000315f0000007dfbf7e7d78000300000000040010204000223f50000002dfff7f7fbc000314f4444 = true := by decide +kernel
  have h37 : Free.Cover 36 ([(11,49),(3,27),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h36)) h35
  have h38 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,27),(2,35)]) (mask := 0) (j := 49) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h37
  have h39 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 50 52 0x3500007fe7fff7f7fa0000313f343200003e95f4e7a77d00002000041420a1050820000021f3500007bf7ff77f7ef0000014f333300000a000005000000002000035e75a52f7ad0000122f00000210842100000000100003deb7bd6f0000000022f3113300006f7bdef7b4000000012f3500004210042100020000300003deb7bd6f7bd8000222f00002108021084210000300005ef3bde773de8000022f4300006f7bded7b5ef0000300000080210042108000022f1100003deb7bd677bd8000200004210842100420000122f00000021084010840000300004a5294a5014a00001000035886312c6318000032f4400002bfb3dc357fe0000117f = true := by decide +kernel
  have h40 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 52 55 0x500007daffff7f7c00000313f111111000070a1c38706180000300000b062c50b1600000222f300007f9fbef7f7f80000200000020010000000000021f3330000002001000000000030000019ffef7f7d80000221f000044000022000000002000039af3bd4f7980000122f5500004210842100400000300003c4f7bd6b7a00000222f00007edffff7f7fc0000116f300004081020400100000300003f2efdf3f7e80000222f500007febfff7f7fa0000313f3500007feff7f7f7fa0000313f00003e8853d302fa0000300004167a824f5040000024f500007fcffef7f7fe0000211f00007fcffe77f7fe0000200000020010000000000021f300004081020400100000300003f6efdf3d7ee0000222f434400002200001100000000200001dab7246d5b80000122f = true := by decide +kernel
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 55 57 0x3300002000100000000000300005edfeff7f7e00000223f4500007eb7fff7f7e00000314f32200005efffbf7f7600000014f00000020010000000000300007edffed7f7e00000221f300002000100000000000300005effeff7e7e00000223f31111115500001ebd7af5e3c00000312f300003cc77bd6e3a00000112f351150000481122448000000030000166cd9b364000000122f1511100007b2bffd5f7800000313f33200007f3ff7f7f7f00000314f300001044802411200000300006f3b7dd3e6d00000021f0000562ab515a2a000003000029554aa255500000021f300005d1aecc766b00000300002265132091400000021f1511200007f2bffd5f7e00000313f300000000c0000060000020000196f3184f7900000122f = true := by decide +kernel
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 57 58 0x3500003890175202c0000030000442fe8a5f5000000124f511500001c1c78f1e3c000003000060c1830604000000122f00007cf5fbf7e7c00000300000102040010000000122f500007deefff7f7c00000313f3335100007dbbfff777c00000314f51100001c3c78f1e3c000003000060c1830604000000122f511500003cfdfbf7e3c00000312f5000005effff7f7400000313f300002010081100000000200001cc673c663000000122f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 58 60 0x30e1c387000000003000003162c50b0000000200000408102040000000132f1000067ffbff7f6000000214f35000077affff7f7000000313f000076edfbf7e7000000300000102040010000000022f4000077dfeef7f7000000200000020010000000000021f000006903081a400000030000716fcb7653000000021f4000001000000000000003000076ffffd7f7000000024f35000077effff7d7000000313f000016eddbb764000000300000112244091000000222f000000008080000000002000025ab6a56d5000000122f33500007aeffff7f7800000313f00002000100000000000300005bdfeff7f7800000223f100007bf7bff7f7800000214f200007bfefff7d7800000014f3300007bdffcf7f7800000200000020010000000000021f00005bfeffb7f7800000300002001000000000000021f00000020010000000000300007bdffed7f7800000221f000078f9f3e5c78000003000003060c1030000000222f3500007beffff777800000313f00002000100000000000300005bffeff7e7800000223f00000081020400000000300003b7efdf3f3800000222f0000008102040000000030000037efdf3f7000000222f000000104000000000002000038c6399463000000122f = true := by decide +kernel
  have h44 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 60 62 0x31100005bfffde7f4000000117f00000210842100000000300002def7bd6f0000000022f1000043118021800000003000024ee7bd676000000222f31111500006f7bdef7b4000000312f00004200842100000000300002def7bd6f6000000022f400002108021084000000300004ef7bde772000000022f111000027398653940000003000048c631a462000000022f100002108401084000000300004ef7bde772000000022f1100004210040100000000300002def7bd6f6000000022f11100004210042000000000300002def7bd6f6000000022f00006f7bdef734000000300000084210042000000022f00006f7bdef794000000300000084210042000000022f100000401084200000000300006bdef7b5e6000000022f0000236f00c246000000117f = true := by decide +kernel
  have h45 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,27),(2,35)] 0 62 71 0x311100002f7efdf3f0000000212f00003feffff7f0000000313f00003fdf7ef7f0000000200000020010000000000021f1200001ffffbf7f0000000014f200003fdffef7f0000000211f000034e9d32740000000300000b162c50b0000000222f300000200000100000000200002def6a56f0000000122f = true := by decide +kernel
  have h46 : Free.Cover 36 ([(3,27),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app ((h8).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app (((Cheap.HC.of h19)).app (((Cheap.HC.of h20)).app (((Cheap.HC.of h21)).app ((h27).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app ((h38).app (((Cheap.HC.of h39)).app (((Cheap.HC.of h40)).app (((Cheap.HC.of h41)).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app (((Cheap.HC.of h44)).app ((Cheap.HC.of h45))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,27),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h46
  exact h46

theorem seed27 : checkOwnerSeed 36 27 = true :=
  Free.cover_seed r36 (by decide) top27

set_option maxHeartbeats 0 in
abbrev top28 : Free.Cover 36 (Cert.seedSt 36 28) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 0 6 0x330000000001f7efff7fdb111f30000000000f7effff7ef114f33000000000071adcd7e63200000000000640328194021f3333111000000000007efdfbf76212f000000000035ed7bdef6112f333333000000000035ef7bdef3112f122000000000007ef7ffbfd011f311000000000017eb7ff5bd114f33000000000007efff7ffa111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 6 9 0x34114000000000bb7efdfbe78212f33000000000df7effb7efb200000000020000008004021f330000000007b5ef7bdef7112f20000000007f7effffd7f115f0000000000420084210030000000002b5ef7bdea0222f000000000004210842102000000000373cef7bda0022f410000000001b7efff7fb8211f10000000001e7efff7fba200000000020000008004021f4140000000001f3efff7fbb211f0000000000200842108420000000003d6e7bdef3b022f10000000000210042108420000000003d6e7bdef3b022f1120000000003f7efbffdbf011f110000000001c66394e73910000000002318c631886022f10000000001f7effd7fbb200000000020000008004021f11311000000000094a5294a1220000000001634ad6b58d122f140000000000f7efff7fab211f14000000000077efff7fb3211f1000000000037efff7fbb211f22000000000202a3015180114f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 9 17 0x222233300000000fdf7efff6ffb111f000000005ff7effff400213f33330000000069d74eea77d32000000001620a105802c021f333000000000077efdfb776200000000000000204081122f0000000057b5ef6bd6f7112f2331000000001d67eb3f59fa20000000002800480a404121f3000000001df7afff7dfb200000000020000008004021f3442000000001df7efef7dfb211f33000000001ff7effff5ff214f3430000000001f7efff7ddb211f30000000017a5af6bd4d7112f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 17 19 0x4433333330000001ef7b5ef7bdef7112f4430000000002000000800030000001f7df7effd7000221f4440000001ff9f7effd7f80211f000000041420a105880030000001be9d74ef877c0221f440000001ffcf7effd7fe0211f540000001fdf77effdf7f0213f440000001ffdb7effd7ff8211f2430000001ffde7effd7ffa211f30000000040000000010020000001fbff7e7fdfeff024f530000001fdff7ebfdff7f014f35420000001ffdf7efbd7ffb211f000000041620a101882c30000001be9d74ef877d3221f000000041620a104882c30000000be9d74ef877d3221f4200000007fdf7effd7ffb211f00000001fbf7efddbf7e200000002040000200081122f3443000000007df7effd77fb211f323000000000027effdfffb114f31000000000007effcfffd114f000000067025e33816f1112f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 19 24 0x411000004fdfbf7ef400000213f000005fffff7ef7fffff116f433544000003bffdb7efbf7ff8211f333333000003def7b5ef3bdef7112f3433333333000001def7b5ef5bdef7112f33000000ffdff7efeff7ff114f3440000002100020084010030000005ef7b5ef73de00022f440000005ef6b5ef73dee0200000021004200802100022f15544442220000005ef7b5ef73def7212f3110000007fd6f7eb77f5bf114f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 24 25 0x351100000cfdfbf7eec00000212f500000f7fdff7eef00000213f3440000062c58b162c588003000008d183468c1a3400200000102040000204000132f33000000041c0082801070300000ffbe3d76c7fef8c124f32300000fff7ff6eefffdff214f00000d3be9d70efa77d32000002c41620a005882c021f3333333330000095cd794ae6bce57112f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 25 26 0x44421111300000ac5ab56ad5a000030000050a142040a00000122f00001060283004180000300000f9dd7c7e9e7c000223f35500001fefeff7edfbfe00313f335300001fff7fd7edfffdfc214f00000a251144a02894453000015daeeb14dd76bba124f5300001fff7ff7cdfffdff214f000004001c8001900072300001bffe377e46fff8d124f1111112200000850a142840a142830000062c58b160c58b16200000102040000204081132f33333330000000000f7edfffdef214f33000000000037edffffbb114f00001b8ce795c473cee3112f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 26 27 0x4500003bdffff7ebfc0000310f33333333300003bdef7b5eb7bdef7112f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 27 29 0x511000076fdfbf7e7000000312f11100007afdfbf7e7800000212f51100007cfdfbf7e7c00000212f21511100004fafe7f7e3f80000313f3444432400007fff7ff3e7fffdff214f35300007fff7ff6e7fffdff214f0000057930a70615e4c22000078860f10c1e2183c100000200c04000080301034f552200000a864f50c0ea193d20000053930a72614e4c2124f35422000003bffdf7e7bf7ffb211f33000000001ff7e7fffdff214f331430000000000f7e7fefcef114f30000719c77b0c63bdc67112f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 29 30 0x3000082111042020000003000075eeefb5cd000000124f3400007efdfbf7cfdf8000300008100040000204000122f40000be9947d30afa6400300004166a824c5059a00124f3230000ffff7f77cffffdf0214f300009facfd63cb3f59fa200006053029004c0a605121f0000fb97dcb4c5f72fb920000046823410a08d046021f00000fff7ff7cefffdff200000000800000000200124f33300000003dcb6c5f72fb920000000023410a089046121f3000000001d67cb3f59fa200000000029004c0a405121f33000073dce731ce739cf7112f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 30 32 0x44300007ebdfbf76fd80000200008102040000200000122f3300007efdebf76fdfbe00300008102040000204000122f4530000100c02010040300030000efb3fd766fbecff0124f35540000bfffdff36ffff7ff213f30000efb3fdf64fbecff710000104c020100413008024f33333000000001ff76ffffdff214f30000000000f76fdfbf6e200000000000000204081122f30000739ee7314f739ce7112f33443230000ffff7f77affffdf0214f333300000003fdf7afff3ffb200000000020000008004121f33000000000ff7affffcff214f300007bdef735af7b9ef7112f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 32 34 0x400005efdfbf5ec000000200008102040000000000122f455515000076cddbb56edc0000300000810204081000000122f430000fffd7ff5efffc000214f30000ffefdff5effbfc00300000010000000040000123f330000ffbffde5efff7ffa200000040020000008004121f3200003fff7ff5ebfffdff214f3200000fff7ff5eefffdff214f33333344000000000075efff7ff3211f300005bd4d7a5ea6bd6f5112f333440000004002000000800030000ffbfedf6efff7e00221f4240000ffeffbf6effbff80313f333333333300007bde63b4ef31def7112f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 34 37 0x3440000008000000002000030000ff6fffe7effc0000124f0000ffbeffe7effee000300000040000000010000124f3333200007fff7fe7e7fffdfe214f33333300007bcef7a5e77bdef2112f310000f7c7ffe3ef000000300000030001000000000123f443333333444000000001df3efff7dfb211f33000073def7b1ef7bdcf7112f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 37 38 0x40000410488008100000030000b6fb77d76e000000124f40000ffbfffd7eff80000314f30000410088000104000030000befd77d7eefbc000124f332540000ffbffd57efff7ff0211f300004102880041040a2030000befd77d3aefbf5dc124f3520000ffff7fd7cffffdfc214f33551422200000efd77d7aefbf5dc114f3333331110000000000d7efdfbf6c212f30000739cf711ce7b9ce4112f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 38 39 0x3330000febfffb7efe00000314f0000020000000008000030000fdbfffb7eff00000124f34443320000e57ffca76f95fff0100001880031000620008024f3400007a864f10c9ea1938200008539b0a70614e6c0124f3354000001bffdb7efdf7ff8211f333440000000001b7efff7fb8211f3300007a9eb7b54f5bdea0112f = true := by decide +kernel
  have h16 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,39),(3,28),(2,35)] 1 5106566326042515200 0x46de2b048dbc57001 = true := by decide +kernel
  have h17 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,39),(3,28),(2,35)] 5106566326042515200 := Cheap.CC.cast (Cheap.CC.of h16) (by decide)
  have h18 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,39),(3,28),(2,35)] 5106566326042515200 0 42 0x8421080200842100300007bdef735ef7bdef0022f00004210a4010852108020000bdef5b56e7adef70022f0000000800000400000030000210042008021084010000def7bd676bdef7b0032f000008401004200842103000094a529404294a52010000631ac6318d6318c0032f0000c6318c6208c631801000039ce7314e739ce70022f120000108424000212042020000ef7bda77aded7bd0022f0000084212040109421030000f7bded73cef6bde0022f500000f7bde77adef7bd0300001080210040108420122f000002108421080210803000001ef7b56e7bdef70022f0000000002000000800030000001ffd77effd7ff0221f0000000210042108421030000000dee73cef63de0100000000010000008000032f00000004310042180420200000003ce77ade77bd0022f1000000010c4200860100100000000f335eb79def0022f4343000000007d77ebff57f0211f100000000003420085a102000000000743cef7a560122f000000000167eb3f59b0200000000021004c0a600021f000000000167eb7f5bd020000000000100480a400021f4000000000077efff7fe0211f = true := by decide +kernel
  have h19 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,39),(3,28),(2,35)] 5106566326042515200 42 71 0x4450000008401004200000010000ef7bde77ac000000022f30000200842108420000030000def7bd676bc00000022f330000fbdfff77efec0000115f00008420084200842000300007bdef735ef7bc000022f0000084210042108400030000f7bd6f73cef7b000122f0000210802108421080010000def7bd676bdef000022f0000084200042108420030000f7bdef73cef7bc00022f0000421080210842108030000bdef7b56e7bdef00022f = true := by decide +kernel
  have h20 : Free.Cover 36 ([(11,39),(3,28),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h18)).app ((Cheap.HC.of h19))) h17
  have h21 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,28),(2,35)]) (mask := 0) (j := 39) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h20
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 40 42 0x3230000fefffdd7efe00000014f0000084010842108400010000f7bded73cef78000022f300007bdef4b5ef7bdec0200008421084200842100122f0000084210042108420030000f7bded73cef7bdc0022f00007bdef4b4ef7b5ec020000842109420084a100022f000003def5b5ef7bdec0200000421084200042100122f355142000002fef5f7afbdfdc0011f3330000bcfddc76ef3f7780114f33430000ffaffef7effe0000314f4435540000bfffde77effff7e0213f333400007fbffef7e7feffe0314f33333300007bce7635e73b9ee0112f = true := by decide +kernel
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 42 44 0x3300009ffff7f7ec000000114f30000efff77f7ee000000214f330000ff9ff7f7effc0000314f0000046823410a08d00030000fb97c4b6e5f72e00221f30000008000000002000030000ff7ff7e7effdff00024f33333300000001400000a40000200004bdea7a5ef53d200122f3230000ffdf7bf7effc0000214f3550000bfefd9f7effbf780200004000200000000800123f340000ffeffaf7effbff80313f30000400020000000080030000bfffdbf76ffff780223f3333000088000844000422002000072def0b16f7a5c80122f = true := by decide +kernel
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 44 46 0x230000feffdff7ebe00000114f40000811050220e040000300007eeb8fd5e1fb8000124f33300007efddbf76fdfbc00300008102040000204000122f320000ffbfdff7affefc00314f400001fffdff7edfff400213f33300000420000200000000200007a5ad7b52d7bdc00122f3300007effeff7ede00000114f30000ff9feff7effc0000314f0000bffbcff7efff8000200004000200000000000123f00007efcebf7efdfa000200008102040000204000122f3550000cf82e5c163e0b80030000306d08368c1b4600223f0000000080000000020030000ffff6ff76ffffc00224f5500001fefeff7edfbfe00313f44000007ffcff7ef7ff600213f330000c400006200003000200003adae5956d7ace00122f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 46 49 0x30000400020000000000030000bffcdff7efffc000223f300005060a8304418200030000af9e53c7abe7c000223f500000ffedff7eeffe000213f350000002efff7effbe000313f400008400104200082000200007bdce3b5ee71c000122f30000feff7ff7efe00000114f340000ffe77ff7effb0000313f33300007efd7bf76fdfb000300008102040000204000122f3400003fef7ff7ebfbf000313f33300000420000200000000200007ad677b56b7bd000122f30000122408912200000030000e9dbb766cd800000122f0000ffbfbff7eff80000314f3333320000ffefbff7cffbf800313f3300000001000000800000200007b9eb7b5cf7bd800122f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 49 50 0x3330000febdfff7efe00000314f550000ffcdfff7eff80000313f330000400020000000000030000bffddff76fffc000223f00000001080000840000200007adcf7b56f7bc000122f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 50 51 0x30000bfbbfff7e8000000314f310000feabffd5efe00000300000050002000000000123f3511500007e79fbf7efd00000212f00003e38f9f3e7c8000030000c183060408300000122f140000b7c3dbe3edf00000300004818240402040000123f550000ffe9fff7effb8000313f550000ffeafff7effb8000313f0000ffebbff7effb8000300000010000000040000123f4222000006203101880c000030000f95bcaf647f28000021f240000ffbbfdf7efff0000211f550000ffebfef7effb8000313f0000ffbbfd77efff0000200000040020000008000021f0000cf8a7c53e39f000030000307183840c608000021f3550000ffabffd56fea8000300000040002200110000223f550000ffebfff7affb8000313f00003e78f9f3c7cf800030000c183060408300000122f45500000febfff7eefb8000313f55000007ebfff7ef7b8000313f000001ebfff7efdb8000300000010000000040000223f5000000fbdff7efef8000213f43330000aa10085508040000200001008900004400000122f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 51 53 0x33351100007cedfbf7efc00000212f3333511500007eedfbf6efde0000212f4000000210000008000002000079cef7b4ef7a0000122f310000010000210000000030000deb7ffd6ec000000124f350000ff67fff7eff00000313f330000c6663321898c0000300003991ccc666730000021f34500003ff7dff7ebff0000213f400000021800000c00000200005b5677a5ab3b0000122f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 53 55 0x3351100007abdfbf7ef800000212f33300000003880001c00000200007b9c77b5ee380000122f30000ee82f7416ba0000030000105d08b684400000223f50000ff1ffff7eff00000314f3551500007ed5fbf7efdc0000312f30000080000000020000030000f7dffef7efdc0000024f30000ee82f7416ba0000030000115d08b6045c0000223f550000ffcffff7aff80000313f551500003eddfbf7ebdc0000312f55000007cffff7ef780000313f40000a000085000000000200005a56f6a52b780000122f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 55 57 0x300007ebffff7e0000000314f31100005efdfbf7ec000000212f50000fee7fff7efe00000313f330000defeff77efa00000300002001000000400000021f30000febffde7efe00000200000040020000000000021f500003eeffff7ebe00000313f300000420000200000000200005ad6f725eb600000122f50000f76ffff7ef000000313f5551500007e3dfbf7efd00000312f310000ff7d7ff7eff00000214f3350000ff6ffff3eff00000313f5551500007e7dfbf7cfd00000312f500000f7fdff7eef00000213f30000840010420000000020000731ce7b1ce700000122f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 57 60 0x5111000076ddfbf7ef000000212f20000f7fdfff7af000000014f331000007ffdff7ee000000213f000084000042000000002000073dcf7b5ee000000122f351100007afdfbf7ef800000312f00001940ca064000000030000e2bd35f1af800000221f3320000f9ffffb7ef800000014f551100007afdfbf76f800000312f1510000022c58b1628000003000008d1a3468c000000222f300000020020200000000200007adcf5b56e000000122f3515111111111100004cd9b366cc000000312f333320000fd7fffe7efc00000014f3511000004fdfbf7ef400000312f000001200000800000002000058def7a56f400000122f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 60 61 0x33551100006851a3468c00000030000062c58b162000000222f50000efcffff7ee000000313f10000eff77ff7ee000000214f33400002e7cf9f3e2000000300000183060408000000122f00000001080000000000200006b56f7b5aa000000122f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 61 63 0x10000077bdee3a0000000300003884201440000000222f300002008421080000000300009ef7bde768000000022f1110000061084220800000030000b9ef7bd4e0000000022f000036feaff6e8000000117f550000000421000000000020000cf7bdef7ac000000022f30000000842108400000030000def7bde768000000022f100008401084200000000300005bdcf7b5ec000000022f00008420084200000000300005bdef7b5ec000000022f10000cf7b5ef7ac000000300001084010040000000022f1100004210802108000000300009def7bd6e4000000022f00008421080200000000300005bdef7b5ec000000022f10000cf7bded7ac000000300001084010040000000022f10000010840008400000030000def7bde768000000022f10000010842108400000030000daf7bde568000000122f0000084212840000000030000d7bded73cc000000022f000080000001400000002000046de2b848c000000127f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,28),(2,35)] 0 63 71 0x11100005efdfbf7e0000000212f3500007f6ffff7e0000000313f13300007efdfbe7e0000000200000102040000000000022f500007feffff5e0000000313f400000021000000000000200005b5eb7a5a0000000122f = true := by decide +kernel
  have h35 : Free.Cover 36 ([(3,28),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app ((h21).app (((Cheap.HC.of h22)).app (((Cheap.HC.of h23)).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app ((Cheap.HC.of h34)))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,28),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h35
  exact h35

theorem seed28 : checkOwnerSeed 36 28 = true :=
  Free.cover_seed r36 (by decide) top28

set_option maxHeartbeats 0 in
abbrev top29 : Free.Cover 36 (Cert.seedSt 36 29) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 0 2 0x1000000000017d7ffeffd213f1121000000000017dd7bfebd013f00000000000147a023d01000000000016985f5c2d023f211000000000000001000002000000000017dfe7ffec124f1000000000007dfeffffc114f000000000017d5ff3fec011f1000000000007cfffeffe213f1000000000007d7f7fffe114f21000000000007ddffeffe213f2000000000007dfff6ffe213f0000000000079ff7b7fe100000000000040080800024f2000000000007dfffcffe213f1111000000000002d099604c1000000000005096694b2023f000000000007c1ff17fe011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 2 3 0x8110220020000000000175eefddf8120f1000000000037cfffeffb213f1000000000037df9ffffb114f2000000000037dfefeffb213f1000000000037dfd7fffb114f2000000000037dfff6ffb213f21000000000035dfcfbbf9100000000000000100402024f1000000000037dfdffbfb114f000000000021084210802000000000016d7bded7b121f000000000021084210802000000000016d7bdef5b121f000000000017cfa739db011f = true := by decide +kernel
  have h3 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,29),(2,35)] 0 0 31 0x111000000000077d7fefff7211f1211000000000037ddfeeff7011f10000000000330d186cc32000000000044d2679334021f111000000000003105082c42000000000074cfa77d33021f11000000000041420a105020000000000369df4efa7021f111000000000043561a90d5200000000003489e44f22021f2200000000000088044022200000000003755fbafd5021f21000000000057defff7f7011f1000000000077dffefbf7211f1440000000000779ff7fef7010f111000000000047d67eb375200000000001008814402021f41000000000077cffdffb7010f1000000000047d67eb3d5200000000003009804c02021f411110000000000040020010030000000000639f5dfae7021f4411141113000000000007d67eb3f1211f310000000000135f9afcd5200000000000480250120021f1 = true := by decide +kernel
  have h4 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,29),(2,35)] 0 31 71 0x1000000000037defb1f3020000000000000004e0c0020f11000000000057defb1f342000000000000000460c0020f000000000067dffbff76200000000000000040080020f331133000000000043d67eb3f5200000000000008014002021f114000000000076dfdffbf7010f2140000000000575ffbff77210f = true := by decide +kernel
  have h5 : Free.Cover 36 ([(23,3),(3,29),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h3)).app ((Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (st := [(23,3),(3,29),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h6 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,29),(2,35)]) (mask := 0) (j := 3) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h5
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 4 6 0x40080100002000000000137d7feffd0120f0000000000400801000020000000001a7d7feffde120f0000000000400801000020000000001b757feffdf120f10000000001f7d6ffffdf114f41112000000000176dfbb7fdd013f20000000001f7dffdefdf213f20000000001f7dffeefdf213f10000000001f7deffbfdf114f20000000001f7dfffcfdf213f1000000000077deffffd7114f00000000016757f89fd7011f0000000000200400800020000000000c7dbff7fee120f0000000000200400800020000000000d6dbff7fef120f0000000000200400800020000000000d75bff7fef120f10000000000f79fffefef213f0000000000008000400020000000000874447a2a310000000000701ab81d4c033f0000000000b7df5fffef100000000004000200000023f2110000000000329699434c10000000000c5096694a3023f431113000000000073def7bdcf111f0000000000e61e7df7cf011f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 6 8 0x3f7deffdf00300000000000001002000220f10000000007f5dbffff7f114f40000000000200404801030000000006d75bfb7f6f120f10000000000020000080120000000006f5cfbbf77e100000000010000400000030f150000000005030081814010000000002f4dd7a7e3d023f441120000000000008000400020000000007975fcfbf67023f0000000006f7dffbef7f100000000010000040000020f0000000003f54defef7f011f0000000000f7dffbff00200000000010000040080120f00000000025294a5290a20000000001a44b5ad6b5121f20000000002f7df7fffbf113f1110000000002e21954432b100000000011586a2b494024f0000000002108421080220000000001e75bdeb7bd121f000000000084108210022000000000373cf7de7bd120f341000000000377cffdfdbf110f111000000000037ddefffb9114f1000000000007ddffffbe114f0000000001f6df77b5ba011f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 8 10 0x801000002000000001bf75feffd80120f000000000404809010002000000001b735f6fedf0120f1000000000420041000002000000001bd75bef7def100000000000000000010030f000000001bf757effdff100000000040080100000020f2000000001ff7dfbfedff213f000000001b7757bffdff011f22000000000400800002002000000000bf75feffcff020f110000000000f7d77ffeef114f2000000000ff3dfcffeeb011f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 10 11 0x200500a0100020000000017f2df5feb00120f0000000008010020000020000000037d6dfdffbfc120f222000000003ff7dfdfebff213f000000000080100000402000000003f77cffdfbbf020f40000000008018030020020000000033f65fcff1ff120f000000000c018030020020000000003f65fcff8ff120f0000000037c7df5df2ff011f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 11 12 0x3ff7deffd000300000000000001002000220f000000007ed7dfdbf75c2000000000100002400a0120f433000000006ff5dfbff7fe110f000000001002004000012000000006ff5d7bff7fe120f000000003ff7ddffe7ff200000000400000001000123f24123000000001000080004002000000006dd7d6eff377023f3000000001000004000012000000006ff5dfb7f7fe120f413000000001002020040012000000006fe5ddbf97f6120f4000000001002024040092000000002fe5ddbfb3f6120f000000000002004000012000000000ff5dfbff6fe120f10000000007f79ffff77f114f222000000003fd5d4f7d266011f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 12 14 0xbff7deffc000300000000400001000000220f000000000100000400003000000017ef7dffbd000220f00000000400001000000200000001aff7deffde00120f00000000010000040080300000001faf7dffbdf00220f000000006004018010002000000019f73de7fcff0120f40000000040100300400c2000000013fe3dcff9ff3120f00000001bff7cfffcfff200000000400000001000023f00000001bff7dbffcfff200000000400000001000023f4300000000400009010004200000001bfb7d67edfdb120f3000000000006dfffdffe114f000000006b73cb7fdffe011f000000000100000c0000300000000def7dff3ec00220f00000000280500a00400200000000d7b2df5febf8120f41300000000dff3df7feffd110f300000000202404808010200000000dfd39b7f6fed120f0000000015078887c543100000000eaf055782abc023f00000000040080000200200000000fbf75fefedff020f1000000000004000000022000000001ff3df7fedfd120f200000000dfb39defedef011f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 14 16 0x1002004000000200000006efd7dbff7e00120f300000000010000044080300000007fcf7defb3f40220f400000001002084100210200000006fb975bef7de8120f00000001402005002014200000006bfc7daff5fea120f300000001002004000000200000006ffd75bff7fef120f00000004008000020040200000003ff77cffd7fbf020f4400000000002084100210200000006fbd759ef7def120f0000000300600c010030200000004ff97d3ee7fcf120f2200000007eda74def7bfb011f000000018030060080002000000027ec7d9ff3fe0120f24413000000037fe7ddfdbff7110f000000008010020000082000000037fe7ddfebff7120f200000003fef7d7fcbffd011f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 16 18 0x20000000408801020044020000001bf776cfddfbbf120f20000000000001040000030000000410820000084120000000bef75cfbcf7be130f2220000001ff7f69ffcfbcf011f20000000240400900202420000000dbfb796fedfdb120f0000000208410820042020000000df7b6d7d6fbdf120f22220000000ffbf79ff6fbd5011f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 18 19 0x30000000801000000c000300000037eef7defb3e00220f300000009012004008010300000036fed75bfb7f6f120f0000000100200000801010000003effd7dbfb7fef020f31300000000100200000801200000001eef5dfbbd77e120f330000000000f7dffbff5f110f220000003feff75bfbdfd9011f = true := by decide +kernel
  have h16 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,29),(2,35)] 1 9876165957730304 0x23165213a740000 = true := by decide +kernel
  have h17 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,29),(2,35)] 9876165957730304 := Cheap.CC.cast (Cheap.CC.of h16) (by decide)
  have h18 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,29),(2,35)] 9876165957730304 0 47 0x6fbff7dff3f800300000010000000040000223f400000008050002040000300000077daf7ddf1fc00220f00000018030040040100300000067f4f79ff3fe00120f0000001022044080110020000006fdcf39f77eee0120f0000001002004000010020000006ffd779ff7fef0120f0000001042004100210420000006fbdd79ef7def8120f0000001002004000010020000006ffdf39ff7feff120f242200000000020000050080300000076f8f4ddf0ff7d200000000000202020002130f230000001102204400010020000006efdd71bf77eef120f450000001080100000410820000006f7de79df7bef7120f50000001022044080110020000006fddf39777eefd120f30000001022044080100220000006fddf39b77eefd120f20000001082104200010820000006f7de79db7bef7120f30000001402805002004020000006bfd778fe5febf120f300000000020040000000200000007fdf79ff77eff120f300000000020040000000200000001fdf79ff7deff120f222223320000000005f79ff7fe7f110f30000000000014020050020000000001f69fd7fabf120f22220000000000004000010020000000000179ff7fefd120f2 = true := by decide +kernel
  have h19 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,29),(2,35)] 9876165957730304 47 71 0x1002004000000020000002ffdf79ff00000120f0000000022044080000020000006fddf39f760000120f400000000050002040000300000077faf7ddf10000220f0000007bbff7def78000300000000400001000000220f50000007f3ff7def7d000300000000400000002000220f = true := by decide +kernel
  have h20 : Free.Cover 36 ([(23,19),(3,29),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h18)).app ((Cheap.HC.of h19))) h17
  have h21 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,29),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h20
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 20 21 0x200400800000002000000dbfbf75fef8000120f4000000ffbff7dfefe800213f000000ffbbf7deefdf80300000000400001002000120f000000400c008020060020000009ff3f45fcff9ff100000020000100000000030f3000000d7faf75debfd7f100000028050080040080020f2222000000fbbbf5ddeff95f011f = true := by decide +kernel
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 21 22 0x1bfbff7ded80000300000000400001000000220f000000400801000000002000001bdf7f6dfdfc000120f3000001febff7dedfc000300000000400001000000220f13000000081900000400003000001f766f3dfdbd000220f000000400801000004002000001bff5f6dfdffbc0120f000000408811020044002000001bf76e6dddfbbe0120f000000404801010024002000001bfb776dedfdbf0120f243000000402804008014022000000bfd7f0df5febfd120f000001bff7f6d7dffbff100000040080100000400020f55000000c0000300000c0120000013fe7f4df9ff3fe120f40000000000010000040020000003ff7f6dfdbfbff120f22000001bc7c71d79bfe7f011f = true := by decide +kernel
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 22 23 0x80100200000000200000377eff5dfbf0000120f50000000801000004c0003000003f6fef7debb2000220f5000001ff3ff7debfd000300000200400000002000220f0000008090120200480030000037f4fe5ddbfb400120f000000a0140280100a0020000035fe9f55faff5c0120f30000008010000000080120000037feff4dfbff7fe120f0000008010020000080120000037feff5cfbff7fe120f0000008210420801082120000037defb5d3bef7de120f43330000007feff5dfb7f7fe110f24200000000010200040801300000003eef5dfbbb77e120f222000003f65df6cbb5bdf9011f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 23 24 0x1000006fffbf7df600000114f50000077ffbf7df700000114f000006fdfbf7cf5f8000300000100040010204000222f2000000002004000010002000006ffddf3df7fefc0120f250000000030060040180220000067fcfe1df3fe7fc120f000001002004000010022000006ffdff39f7feffd120f5000000002004000010022000006ffdff3de7feffd120f5400000000200400001002200000017def3df79ef7d100000000000000040080030f220000067dfde79e7dfb7f011f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 24 26 0x140000800000300001ff7ebf7dd7f0000124f00000f7bcef79def7a00300001084210040108400021f22233300001bff7fe6ddffbff7110f00001084210040108421200000f7bdef799ef7bde121f222200001ff7efb6d9ff67bf011f25300000fffaff7deffee00213f2500000210420040002104200000defbde79ef7defa120f200000220040000102204200000ddfbbf75eefddfb120f300000202404008002024200000dfdbfb7d4fedfdb120f3000002044080100020442000005fbbf77ce7ddfbb120f2200000ffbefc75c7fb7ff011f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 26 27 0x100003bffdff7db800000114f00000400208000100000300003b7fdf77dbe00000124f2100003ff7dff7dbff0000114f00002f7bdef799ef0000300001080210042108000121f224000008010400800082102000037defbd75bef7dec120f3000008010000000080102000017feffd7d9ff7fef120f200000001002000008010200000002ffd7dbff3fef120f22200003b63ff57d9f79fbe011f = true := by decide +kernel
  have h28 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,29),(2,35)] 1 7196323958815561177 0x63de7a8345d595d90 = true := by decide +kernel
  have h29 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,29),(2,35)] 7196323958815561177 := Cheap.CC.cast (Cheap.CC.of h28) (by decide)
  have h30 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,29),(2,35)] 7196323958815561177 0 59 0x10400200000000300007befbff5d7800000124f50000061c70c7861800003000079838f3051e40000124f00004210842100420000300003dee7bd6d7bde000121f100000004000080001000300007ffb3ff757ffe000124f00002000100000000400300005fffebf7d7fffb80123f00007dbfbef7d6ffdfe0300000240400001002000220f223300006ffdffb7d7feffd8110f5555534333400003def7bd6d7bdef78111f2234300001000040080010200200006fddfba757eefdde120f200001002024040090120200006fedfdb397f6fedf120f5553300001002004000010020200002ff5feb757faff5f120f53200001082000200010821200006f7defb5c7bef7de120f500000ff5feb7d5faff5f1000010020140000500a0020f2223300000002100200410801200000001efb5d7beb7de120f222233000000000037d7feffdb110f2 = true := by decide +kernel
  have h31 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,29),(2,35)] 7196323958815561177 59 71 0x100000002000040000000300006ffdbff796000000124f1000077ffbff7d7000000114f = true := by decide +kernel
  have h32 : Free.Cover 36 ([(23,27),(3,29),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h30)).app ((Cheap.HC.of h31))) h29
  have h33 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,29),(2,35)]) (mask := 0) (j := 27) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h32
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 28 30 0xed7bdef78dc00000300001084210042000000121f22211100008442c23141180000300002b9d15c68ae40000123f00008421084200840000300007bcef7b5cf7a0000121f0000000480008000120030000fffb77f74fffed00124f230000210420040082100030000defbdf73cf7defb0120f530000a0040280400a0100200005febfd738ff5febf120f2222000000000002008421082000000000015cf7bdef5121f0000fd8ff573cffe7ef9011f = true := by decide +kernel
  have h35 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 30 31 0x400208000000000030001affdf7f79e000000124f1150001fbfd7ff78f800000114f10001fefdfff79fe00000114f2300000010020000000000200017fef7df79ff7f000120f530001fffdf7f79ffff700114f13300008110220000081000200017eefdd739f77eef0120f2400000010020000000100200017feffdf39ff7feff120f000000100200000801002000003effdf79fb7feff120f430000001040000100210420000000fbdf79ef5defb120f20000000000000200084020000000000f79dfff7af124f0001eaff77739fbddfef011f = true := by decide +kernel
  have h36 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,31),(3,29),(2,35)] 1 36744851644414164442 0x1fdefefe355bbfdda0 = true := by decide +kernel
  have h37 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,31),(3,29),(2,35)] 36744851644414164442 := Cheap.CC.cast (Cheap.CC.of h36) (by decide)
  have h38 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,31),(3,29),(2,35)] 36744851644414164442 0 71 0x10000002000040000000030001fddbfff35fc00000124f10000002000040000000030001ffcbfff35ffe0000124f130000000200004000080030001fff9eff71fffe600124f222440000ffdffbe75feffdfe110f22400010030020040100300200007fcff9f31fe7fcff120f554200007fdffbf757effdff110f5200000020060040180200300001fcff9f71de7fcff120f31000002200400001022042000001dfbbf75eafddfb120f10000003026044018130220000000fd9f31f63ecfd120f000000000c010030040020000000013f65fcff9ff120f10000000000200410220420000000001d75aef5dcb100000000000000008010030f10000000000375fffeffb114f0000000000004000180020000000000071fffe7fe124f = true := by decide +kernel
  have h39 : Free.Cover 36 ([(23,31),(3,29),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h38)) h37
  have h40 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,29),(2,35)]) (mask := 0) (j := 31) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h39
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 32 33 0x8800900000000030001fb77ff66df800000124f0000200804000080000030001df77fbf6df700000124f530001fff6fff6dfffc000114f0000044088100220440030001fbbf57e6dddfb800120f2344000000c000020020040020001ff3fe774df9ff3f0120f2440001006008008030000020000ff9ff3d65fcff9fc120f000000400800002004002000003bff7f6df9ffbff120f341100000077ffe6dff5dfff114f300000002084008210020200000001f7b6d7debbdf120f0000000008000020040020000000017f6dfdff9ff120f110000000000a014608c112000000000354cb9d73ae120f000000000020084210842000000000056d7bdef73121f0001fb7edf56dfb7bdb7011f = true := by decide +kernel
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 33 34 0x10001dfeffff5dc000000114f10001efeffff5de000000114f20001ffeffff5dffe0000114f0000008010000040000030001ff7f6ff5dfbff000120f200000180100400c0180020001fe7fcff1df3fe400120f0000200000000002080130000008410801040004020001df7bef71cfbdf7be130f340000008010000040000020001ff7feff55fbff7fe120f20000000010000040080120000007feff5dfb7f7fe120f3000000001200404801012000000000df59fb7f4fe120f20001c7ef1ff15fe7fd7f011f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 34 36 0x223330001fef7dff3df7f0000110f20000010020000080100030001feff5ff3df7fe000120f2330000000000000080100220001feffdff1df7feffd120f000001002000008010022000002ffdff3df3feffd120f2000001042080108210022000000fbdf73cf5defbd120f0000000020000080100220000007fdff3df77effd120f000000006000018030062000000039ff3de7f8ff9120f00000000200000800002200000000dff3df7feffd120f20000000000000280500220000000007e3dd7faf75100000000001000000008030f0000000000000080100220000000000f3df7fefed120f0001ebf55ff1df97ae6f011f = true := by decide +kernel
  have h44 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 36 37 0x330001bbff7fe7d8000000110f2222233330000fdf9f7e7dfbf4000112f340000040000000200400020001fbff7fa7ddffbff0120f340000040000000200400020001fbff7fe6ddffbff6120f5300000401b0260640d81a20000027e4fc1d93f27e4120f00000000a0040280500a20000007f5fe3dd77aff4120f0000000080000200400820000003f7fe7ddfbbff6120f00000000c0000300200c2000000033fe7dcff9ff2120f10000000008010200400820000000037e6dddfbbf6120f000000000080120240082000000000367cdfdbfb6120f0000000000000200400820000000001e7ddffbfd6120f0001bdd5ffa6df73bb9e011f = true := by decide +kernel
  have h45 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 37 38 0x22335000008100200440081003000177eef5d79bf77e00120f330000000000000400801020001f7feff97dbff7fe8120f0000080100000400801020001f7feffc7dbff7fec120f2434000008110200440001002000177eefdd39bf77eec120f0000421084010842108420001bdef7bd657bdef78121f330000000000000400801020001f7feffd79bff7fec120f33000000000000040080102000017feffd7d9ff7fec120f22000000410801040004102000001bef7d6dbdf7bec120f00000000100204408810200000000efd5dbbf67ec120f200017ffbf7831cdfe7fc011f = true := by decide +kernel
  have h46 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 38 39 0x1110000460228804000000030000b93dd72780000000124f22220000100200000801000030001effdbfb7d7fef800120f20000100200000801000030001effdfdb7d7feffc0120f334000000080100000500a0300000ff5feb7d5faff58120f000000020000080100202000003fdffb7d7beffd8120f0000000200000801002020000007dffb7d7f6ffd8120f00000002000008010020200000005ffb7d7fe7fd8120f400000000fab7ddf1ef782000000000100020e0080120f0000000000010821042020000000007b6d7defb58120f0000000000008811020020000000001b757eefdd8120f0000d7b7b5b7ddb76f58011f = true := by decide +kernel
  have h47 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 39 41 0x2222232400000200400001002000200001df7bef7dcfbdf60120f20001f757fef7d5ffbfe0011f22220000200400001002000030001dffbfb77cffdff80120f300002200400011022040200001dfbbf77cafddfb0120f3000000000000100200402000007fbff77cf7dffb0120f000000040000100200402000000fbff77cfedffb0120f0000000400001002004020000000bff77cffcffb0120f200000001fe57dfbbde70200000000012000440080120f3000000000010120240002000000000f67cdfdbeb0120f0000000000009012020020000000003774fedfdb0120f0001ffef2b77db6edeb0011f = true := by decide +kernel
  have h48 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 41 42 0x33300007feffdf780000000110f22235400000110200440001000200017eef5df39f77e000120f00008010000040080100300017feffcf79ff7fec0120f00017feffdf39ff7fec0100008010000040080100020f300008000000040080100300007feffdf78ff7fec0120f300000000010000044080300000007fcf7defb3f40220f000000000000400800002000000000df79ff7fec0120f0000ff377cf3cfff7ec0011f = true := by decide +kernel
  have h49 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 42 43 0x35130001dcfffbd7df400000114f220001002000008010000030000ffdf7bf75feff000120f350001dfffbbf7df7ff800114f0001002000008010020020000ffdfebf75feffc00120f0001002000008010020030000ffdffbb75feffd80120f000000240080900202002000000dbfb774fedfd80120f0000000000008010020020000000ffbf75feefd80120f00000000000080100200200000003fbf75fefbd80120f000000000100000c0080300000000faf7dff3ef00220f0001fd772bb7dfeeaf80011f = true := by decide +kernel
  have h50 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,29),(2,35)] 1 9947630088298240 0x2357511dc51f000 = true := by decide +kernel
  have h51 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,29),(2,35)] 9947630088298240 := Cheap.CC.cast (Cheap.CC.of h50) (by decide)
  have h52 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,29),(2,35)] 9947630088298240 0 71 0x2222220000024040010100000020001f9bfb7f6de800000120f22223340001ffaff7f6dfde0000110f22350001bfff77f7defff000114f0000004000010020040020001ffbfd7f6dfdff800120f0000004000010020040030001ffbff776dfdffb00120f00008050020140280500300017faff5d69fd7fa00120f320001bfb7f6f2dfdbfb00100004008010100200400020f0000004000010020040030001ffbff7f4dfdffb00120f20000084000210420840030001f7bef7d65bdf7b00120f000000000022000000003000008c1100104608c0020001f73ee7d49b9f7300130f00000040000100200400300001fbff7f6dddffb00120f000000420041080104002000001bdf7b6d7defb00120f000000400001002004002000000bff7f6dfcffb00120f0000004040010120240020000003fb7f6ded7db00120f00000008030200050000300000017f4f5dff8ff00220f00000007b7f7deff5f00300000000400001002000220f300000000010000040000300000003f6f7dfdbbf00220f00000000012000040000300000001f6d7dffbdf00220f = true := by decide +kernel
  have h53 : Free.Cover 36 ([(23,43),(3,29),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h52)) h51
  have h54 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,29),(2,35)]) (mask := 0) (j := 43) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h53
  have h55 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 44 45 0x22223500017fff6ff7ddfff000114f300010080040280500a0030000ff5fe9f55faff400120f200008080020240480800200017f6fedf19fb7f600120f400000180200600c0080030001fe7fcff15f3fe600120f0000008000020040080030000ff7feff5cfbff600120f5000007ffeff7dd7ffe00114f200000008010000000000300000037eef7dffbde00220f00000007aff7deff5e00300000000400001002000220f000000000002004008002000000002ff5dfbff200120f0000fde76df34f7b7a00011f = true := by decide +kernel
  have h56 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 45 46 0x2221330000014000010020000020001feafd7f2df5e0000120f00018000100006000000300007fff8ff7d9fff800124f31400004002000110008800300010bdd8566c2f760001000034201a100d080400033f4240001feffdff3df7fec00110f2350000ffffdff75bfffc00114f33353345400002f7bdef799ef7800311f2000001010024048010002000002fedfd3db3f6c00120f000000000004008010002000000ffdff3df6fec00120f20000000000040080100020000000fdff3df7eec00120f0001f1ef9f725ba6fc00011f = true := by decide +kernel
  have h57 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 46 48 0x2230001fbff7fe3ddffb000100000000001002004000020f2000000000010020040003000000ff7fe7ddefb000120f30000000000100000400020000007f7fe7ddf7b000120f0000efff7ff3dfc7f000011f22220000210802108421000030001def5bde75bdec000121f10001ffff3ff7d7fff000114f3400017fffbef7dfffe800113f2100000a0100000500a00020001f5febfd79aff5800120f000000ffbff7deefd800300000000000001002000220f00000008030200050000300000077bcf5dff2f800220f00000000010000240000300000003bef7dfdbb800220f400000001bff7deffd800110f0001b3dd3ef59fe79800011f = true := by decide +kernel
  have h58 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 48 49 0x220001ffbefff7dff80000114f3331133444000042100421084200003000139ce7394c739c000121f2140001fefedfd7dffbe000114f0001fffefdf75fffa000100000000000080004000023f0000f8a87c441e2a000010001075683a3c1d5e000023f0000000200004000000030001fffcfff69fffe000124f311000077fefef7d7dfe000114f2000001febff7debfc000300000200400001000000220f00000006bff7deff4000300000000400001002000220f0000dfbe5de6d7bf6000011f = true := by decide +kernel
  have h59 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 49 51 0x2220000000800018000000020001ffe3fff65ffe0000124f550001fff1fbf0dffc000010000000a000500028000023f0001fffbffb5dffe8000100000000000200010000023f550000004200010010800010001ffb9ffd4dfee0000023f50001fffbfff65fff8000114f5500000febfff7defb8000313f000000000080100200002000003fbff77cfbd8000120f5000000fbbff7dfef8000213f000077ebfb96deaf8000011f220001fffdfbf6dfff4000100000000000100008000023f0000040080000200400030001fbfd7fe7ddff8000020f3331115440000108421004210800020000e739ce719ce70000121f000006fdfbf7cf5f8000300000100040010204000222f000000fdbff7deefc000300000000400001000000220f0001befdfbe5df6fc000011f = true := by decide +kernel
  have h60 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,29),(2,35)] 1 226822107719401472 0x325d58155d200000 = true := by decide +kernel
  have h61 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,29),(2,35)] 226822107719401472 := Cheap.CC.cast (Cheap.CC.of h60) (by decide)
  have h62 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,29),(2,35)] 226822107719401472 0 54 0x110001ffe6fff6dffe0000114f12111440001fcf5ff96dff30000114f23211554000118b68c53462d0000100008701438481c20000023f350000080004000200000030000a301518088c000001000144f6a277513f0000033f0001fff7fdf3dffd0000100000000000400020000023f50000402683328004000030001bfd17c855ffa0000220f40001bdf7bed7defb0000100004000410001040000020f31500008701438481c200003000118b68c43462d0000100004040202010100000033f000005000280014200002000118b68c53462d000010000e241712098900000033f0000210042108421000030001def7bde55bde0000121f10001fff7fff65fff0000114f100007ff7fff6d7ff0000114f5500001f32ffe75dfc0000300000085001080020000124f000000001904000400003000001f7e6f3dfdb0000220f00000000030200050000300000077fcf5dff20000220f00000037bff7defb0000300000000400001000000220f00000007bff7defe0000300000000400001000000220f = true := by decide +kernel
  have h63 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,29),(2,35)] 226822107719401472 54 71 0x2222330001aff7fef7de000000110f2330001bbf7fef7df800000110f0000100002010040000020001ef77fdf6dfb00000124f1110001ffb5fff69ff80000114f = true := by decide +kernel
  have h64 : Free.Cover 36 ([(23,51),(3,29),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h62)).app ((Cheap.HC.of h63))) h61
  have h65 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,29),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h64
  have h66 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 52 54 0x80041000000030001fddf7ff3cfc00000124f10001ffd7fff3dffc0000114f0001ffdfdfe7dff40000100000000001000080000023f550000020100008080000030001fdcefef75f780000023f1250001fd8dfec6df600000100000242012100900000023f100007fdffff3d7fc0000114f50000001fbff7dff80000213f0001fdd7dee7d7f80000011f10001feeffff5dfe00000114f0000420084210842000020001bdeb7bd6d7bc0000121f50001ffeefff5dffe0000114f50000008200410020000030001ff6d7fb6dfda0000123f0001bb81d5c0cee0000010000446e2237111e0000023f00008101400080400000100017eeebf775fbe0000023f50001feeeff575fba0000100000101008080400000023f200000008010000040000300000007fef7dff80000220f0001feea7757dbfc0000011f = true := by decide +kernel
  have h67 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 54 56 0x2111150001ef7bdef79c000000111f110001fd7effe7dfc00000114f2212540001ef7bdef79de00000111f2120000000400020000000030001f76bfbf5ddf00000023f0000421084010840000020001294a529485200000100009425294252900000031f00000002001040000000300001f7dffe79df00000124f0000ed7fdbd7ddf00000011f150001ffbff7d7dfe80000113f00000020001000080000300000c0004000300000010001f39ff9e7dcf00000033f120001ffbfff57dfe80000113f2000006bdfbf7cf580000300000102040010200000222f0001ffbff577cf780000011f = true := by decide +kernel
  have h68 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,56),(3,29),(2,35)] 1 3215412302882799616 0x2c9f707417c000000 = true := by decide +kernel
  have h69 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,56),(3,29),(2,35)] 3215412302882799616 := Cheap.CC.cast (Cheap.CC.of h68) (by decide)
  have h70 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,56),(3,29),(2,35)] 3215412302882799616 0 71 0x200842108000000030000def7bde740000000121f31111300015ef7bde750000000111f0000001480229000000030001beeb7fd548000000124f10001eeffffd7de000000114f31150000002000240000000030001dc9ffbd3df400000124f00000c0801a10020000030001f2b7fe56dfc00000124f10001fedfffd7dfe00000114f151150001f6df7b67dda00000100000000008000400000023f0000004000010020000030001febff7f6dfc00000020f0000c88060401220000010001367f9bb7cdc00000023f0000ec2074101b0000001000112df89e7c4e00000023f100004a0324019280000010001b4ecdaf64d600000023f20001feffff77dfa00000113f331113550001def7bde55bc00000111f10001feffffd6dfe00000114f10001feffffd75fe00000114f111111110001fe2f7fc58fe00000314f1100000002202044000000300007e7ddfc793e00000124f45000000ffbff7dec00000310f = true := by decide +kernel
  have h71 : Free.Cover 36 ([(23,56),(3,29),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h70)) h69
  have h72 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,29),(2,35)]) (mask := 0) (j := 56) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h71
  have h73 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 57 59 0x10001bbffff77d8000000114f0000001000820000000030001faefff75df800000124f500006000100018000000100019befcff7c7800000023f0000000810204080000030001dbb766d59b000000100002040810204000000032f20001fbfffdf7de800000113f0001fbf6fdd35e800000100000009020481000000023f0000010200a04000000030001fafdff569f800000124f100000bffff77de800000114f0001baffd5d6de800000011f10001ddffffb7dc000000114f10001edffffb7de000000114f10001fdbfffb7dfc00000114f10001fdefffb7dfc00000114f150001fdfdfef7df400000113f0001fdffeef7df400000100000000010000800000023f110001fdbfffb75fc00000114f0001cdadeff75fc00000011f = true := by decide +kernel
  have h74 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 59 60 0x1150001f7dfbef7d7000000114f120001f7f7fef6df000000114f0001f7fdfbf7dd000000100000000040002000000023f1000080040002000000003000177ebbff5df000000023f000060002000180000003000004000200010000002000193ffcdf7c6000000033f21150000b4c65a630d000000300014229a114d0000000023f1150001f7ffbef3d7000000114f10001f7fffef5df000000114f10001f7fffef79f000000114f0000001001020000000030000f7effef5cf000000124f10000008000100000000030000777ffee7d7000000124f0001f7d5af7187000000011f = true := by decide +kernel
  have h75 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 60 62 0x1150001ddffbbf7d4000000114f0001dffbeff7d4000000100000000100008000000023f5120000010000800000000020001dafefd775c000000023f0001dfffaff7d4000000100000000100008000000023f20001dfffeff7d4000000113f000052c3286194000000100018d3cd69648000000023f0000020004400000000030001ddfffbb5dc000000124f100005ffffbf7d4000000114f0001ddfaaef5d4000000011f10001cffffdf7dc000000114f5100010b8885c54200000010000e07578329c000000023f220000689634431a0000001000087694bb484000000023f0000e59852c418000000100010a678d33c6000000023f20000445a22251000000010001aba5d5d2ca000000023f0001ef7bdee79c000000100000084210042000000021f2100000ffffdf7dc000000114f0001cffd57e3dc000000011f = true := by decide +kernel
  have h76 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 62 64 0x1100017f9feff7d0000000114f1111200016fbbf7d5d0000000013f100017fff3ff7d0000000113f100006080104010000000100011f6fcfb7c0000000023f00017ffeeef7d0000000100000001100000000000024f1100000044000200000000300017fb9ffd4d0000000023f100017fffeff3d0000000114f00017fdb5ed3d0000000011f11100013ff7f7f6d0000000114f11100019fdff7f3d8000000114f10001affff7f7d8000000114f211250001bfeedff748000000013f20000a59a52c508000000100011a658d32c0000000023f0000040222011000000030001bbfdddb6c8000000123f200010ffcdfa7d8000000011f = true := by decide +kernel
  have h77 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,29),(2,35)] 0 64 71 0x110000efff5ff7c0000000114f1000096244b520000000010000694bb4a5c0000000023f10000fff7dff7c0000000114f20000ffff7ff780000000113f3111110000f7bdef33c0000000111f0000dfffdbe7c0000000100002000240000000000024f1110000ff7fdfe3c0000000114f0000ef777fa3c0000000011f = true := by decide +kernel
  have h78 : Free.Cover 36 ([(3,29),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app ((h6).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app ((h21).app (((Cheap.HC.of h22)).app (((Cheap.HC.of h23)).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app ((h33).app (((Cheap.HC.of h34)).app (((Cheap.HC.of h35)).app ((h40).app (((Cheap.HC.of h41)).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app (((Cheap.HC.of h44)).app (((Cheap.HC.of h45)).app (((Cheap.HC.of h46)).app (((Cheap.HC.of h47)).app (((Cheap.HC.of h48)).app (((Cheap.HC.of h49)).app ((h54).app (((Cheap.HC.of h55)).app (((Cheap.HC.of h56)).app (((Cheap.HC.of h57)).app (((Cheap.HC.of h58)).app (((Cheap.HC.of h59)).app ((h65).app (((Cheap.HC.of h66)).app (((Cheap.HC.of h67)).app ((h72).app (((Cheap.HC.of h73)).app (((Cheap.HC.of h74)).app (((Cheap.HC.of h75)).app (((Cheap.HC.of h76)).app ((Cheap.HC.of h77)))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,29),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h78
  exact h78

theorem seed29 : checkOwnerSeed 36 29 = true :=
  Free.cover_seed r36 (by decide) top29

set_option maxHeartbeats 0 in
abbrev top30 : Free.Cover 36 (Cert.seedSt 36 30) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 0 2 0x111000000000013bbefff7d114f000000000000001000002000000000015bfeffffd124f1000000000017afeffffd114f000000000005235ad6b5100000000001294a52948021f1000000000017bfebfffd113f1000000000017bff9fffd113f1000000000017bffbbffd113f1000000000017bfefff7d114f000000000011a7edbf7d011f11000000000006bff3fffe114f000000000003affdfffe100000000000400020000023f2000000000003befdfffe100000000000400020000023f000000000007bfffdffe213f21000000000003bffdfdfe113f000000000006aaffddfe011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 2 3 0x10030060082000000000007bcff9ff0120f1110000000000359fdffbfb114f0000000000238a457348200000000001425ba8cb3024f000000000021084210802000000000016b5bdef7b121f000000000027bf77fffb100000000001000080000023f2000000000037bffbdffb213f11000000000025219630cb100000000001296694b30023f000000000027bff7fbfb100000000001000080000023f11000000000037beffdfdb110f000000000015ad7b7bdb011f = true := by decide +kernel
  have h3 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 0 [(23,3),(3,30),(2,35)] 1 496068733970 0x7380002c121 = true := by decide +kernel
  have h4 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 0 [(23,3),(3,30),(2,35)] 496068733970 := Cheap.CC.cast (Cheap.CC.of h3) (by decide)
  have h5 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 0 [(23,3),(3,30),(2,35)] 496068733970 0 25 0x1121000000000077beafffd5014f1000000000001000020102000000000076bf3fdfe7024f1000000000000040000802000000000077bbbeff77024f1112000000000077afdefdf3014f2000000000077bfeff7f7214f5000000000051000220013000000000026bff4dff6024f144144000000000077bdeb7bd6211f2000000000077bffdf7f7214f000000000000044000803000000000077bbbeff77024f0000000000042040040030000000000739fbf7bf7024f211000000000075bfbfb7f7014f000000000077bdef6bd6200000000000002108421021f1111144000000000077bcef79d6211f111000000000004082080043000000000063b79d7ef3024f111142000000000077bdef7b56211f111142000000000050004028003000000000027bdaf5396221f11114000000000077bdef7bd6211f141144000000000037bdef7bd2211f14111000000000007bdef7bd6211f = true := by decide +kernel
  have h6 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 0 [(23,3),(3,30),(2,35)] 496068733970 25 71 0x114154000000000073bdef7bd6211f0000000000771def3b96300000000000080004040200000000000002108421031f000000000077adef7bd6200000000000002108421021f111444000000000021004210842000000000056b5ad6b52021f000000000077b9ef7bd6200000000000002108421021f1112200000000006318c631842000000000014a5294a52021f = true := by decide +kernel
  have h7 : Free.Cover 36 ([(23,3),(3,30),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h5)).app ((Cheap.HC.of h6))) h4
  have h8 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,30),(2,35)]) (mask := 0) (j := 3) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h7
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 4 6 0x400841080120000000001b5b7bef7de120f10000000001f6beffffdf114f4111140000000000f73def7bde111f0000000000800240050020000000000012104b082100000000017694bb4a5d033f41000000000177bfafffdf113f110000000000001000080220000000001f7abfbf5dd023f000000000177bfbeffdf100000000008000400000023f10000000001f7befffddf114f3000000000050020140002000000000027b5febfd7120f000000000000050000802000000000007baffff5e124f0000000001f437eafdd6011f0000000000042108420020000000000739ef7bde0121f0000000000200400800020000000000d79bff7fef120f20000000000f7afffdfef213f0000000000b7bfdbffef100000000004000200000023f0000000000151f888fc510000000000e2a075702a023f20000000000f7bfff5fef213f10000000000f7bf7fffaf114f0000000000300600c0002000000000047b9ff3fe7120f0000000000778ff97fa7011f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 6 8 0x1002004000020000000006779ffbff70120f0000000001022044080020000000006e59fbbf77e120f10000000007f5bbffff7f114f0000000001002004000020000000006f69ffbff7f120f0000000000200000801010000000007d7bbff7f6f020f244221220000000003d6b7bdef7b111f0000000001002004000020000000006f79ffbdf7f120f000000000764bbeddf7f011f000000000000100200002000000000377affdffb0120f000000000080100200002000000000337affdffb8120f000000000080100200002000000000357affdffbc120f441111110000000002d6b5dbfebb114f0000000000020001000020000000002f5bb7edfbf100000000010000802000033f430000000001f7bff7febf010f0000000002f7bf7effbf100000000010000800000023f000000000090120240082000000000367adfdafb7120f000000000010120240002000000000067adfdbfb7120f000000000316bbf6efb7011f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 8 10 0x31000000001402801008012000000000bf51faff5fe120f22000000001ff7bfdfddff213f2000000001ff7bffeddff213f0000000000108210400020000000000673defbdf7120f000000001bf79f9efdf7011f333000000000d77bff7fef0110f410000000008410821042020000000005b2b7d6fadf120f2000000000ff7bfdfdeff213f000000000bf7b777feef100000000040008800010024f2000000000ff7bffbdeff213f2000000000ff7bffddeff213f1000000000ff7bffedeff213f000000000df7bff7beff100000000020000080000020f43000000000100200400802000000000cf79ff3ee7f120f50000000001f7bff7fedf110f1000000000010020040002000000000067bdf7bef7120f2000000000b73bfd0aed6011f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 10 11 0x40000000000010120200420000000037e6bedfdbfa120f0000000008410821002020000000037b697defbdf120f0000000008110220400820000000037e6bcdfbbf7120f22000000003ff7bfefdbff213f410000000001012020008020000000016f69fdbf97f120f000000000011022040002000000000066bddfbbf7120f000000003fe79e6ff9f7011f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 11 12 0x1082104200402000000006d75afbdf780120f000000001002004000002000000006f75bfbff7f0120f0000000010420c4180302000000006f95b3be77cc120f1000000001002000000012000000006ff1bfbff7fe120f000000004000000020042000000003ff7beffd7fb020f2000000007ff7bffbd7ff213f1000000001002000000012000000006ff5bfbf77fe120f3000000001042080100212000000006fb5b7bee7de120f3000000001040084100212000000000fb5b7bef5de120f2222000000007d53befb65e4011f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 12 13 0x7db7bff7eed8200000000820000080120120f100000000044080880011200000000fbb63f77cfee124f300000000200000800002200000000dff33f7feffd120f000000007ff7afffcfff200000000800000002000023f44000000007ff7bdffcfff213f000000007ff7beffcfff200000000800000002000023f00000000200400800002200000000dff3bf77effd120f300000000200000800002200000000dff3bf7fcffd120f00000000ffb62cf7cfff011f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 13 15 0x2413000000037fe7bdffbff6110f4000000000010020000082000000037fe73dffbff7120f54000000037ff7afff9fff213f3000000008010020000002000000037fe7b5ffbff7120f43000000008014028010022000000035fe3bd7eaff5120f33000000000067bdffbff7110f2200000003fee727febff4011f00000000480101200400200000001b776bedfdbf0120f00000000c0100300400c2000000013fe5bcff9ff3120f00000000400001000004200000001bff73effdffb120f00000000c0100300400c2000000013fe79cff9ff3120f4000000017ff7bbffdfff213f4000000001526089305491000000016ad1b56cdab6023f00000001aff5be9fd7fa100000000500201400805020f130000000007f7beffdf7b110f2000000000010030040042000000000067bcff9ff3120f200000001ff7519dfdf66011f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 15 17 0x2000008000030000000bfdf7bff68000220f30000000300600c00800030000000cbf97b3fe7800120f30000000200400800002020000000dff37b7feffd0120f0000000200400800002020000000dffb3b7feffdf120f100000002344688901a2320000000dcbb1172ee5dc120f0000000200400800002020000000dffb7b7eeffdf120f30000000200c018020020200000001ff37a7fcbf9f120f20000000000500a0040202000000000027b5febfd7120f0000000b3b739feebef7011f00000007ddf7bff77c00200000000020000080000120f00000000000000080d00300000007fdf7bff772c0220f100000001002000000010200000006ffd5bbff7fef120f43000000016004058030142000000069fd3aa7f4fe9120f00000000200400001002200000007dff3bf7f6ffd020f00000006ffd7bbbf7fef100000001002004000010020f200000007ddf5af3f7ffb011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 17 18 0x480901200400020000001b5f67adfdbc00120f3250000000600c010010000200000019fb37a7fcff80120f30000000600c018010040200000019ff17a7fcff9c120f44330000001bff76affdffbf110f00000017fff3affdfffe100000008000400000001023f00000004108210400841200000003ef75afbd77be120f2000000000010120040402000000000067adfdbfb7120f20000001fc3d6affd7fe3011f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 18 19 0x10020000080000300000027fdf7bff30000220f0000003ebff7befbc000300000000400001002000120f3100000008010000000000200000037def79ffbfc00120f30000003fbbf7befbdf80300000000400001002000120f00000000000020200000300000008080100000480200000037f6f69fdbfb60130f443300000037fee79ffbff7e110f400000008400021002084200000037bef71efbdf7b120f400000037fef79fbbff7f100000000010020000080020f300000008110200400881200000037eef59fb3f77e120f4400000007fef79ffaff7f100000000000020000080020f433000000001ef79ffbfd7f110f2230000000000100200408020000000000679dfbbf77120f2000000368ae73fb2fdc6011f = true := by decide +kernel
  have h19 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,30),(2,35)] 1 20365646398455808 0x485a728f3380000 = true := by decide +kernel
  have h20 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,30),(2,35)] 20365646398455808 := Cheap.CC.cast (Cheap.CC.of h19) (by decide)
  have h21 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,30),(2,35)] 20365646398455808 0 71 0x350000006ffdf7bff60000110f0000007bbff7bef78000300000000400001000000220f0000001002000000000030000006dfdf7bff7c000220f350000006efdf7bff7e000210f30000001002000000000030000006fddf7bff7fc00220f34430000006ffcf7bff7fee0110f2330000000020040080100020000006fdd73bf77eef0120f4430000004008010020040020000002ff5f2bfd7faff120f13000000100a808400010030000006ff5743bf3feff220f4430000000040000100200420000006fbdf79ef7defb120f4430000006ffdf7aff7feff110f5330000006ffdf7bf77feff110f3330000006ffdf7bfb7feff110f53130000000040000100000420000002fbdf7bef3defb120f4300000003fdf7bff7beff110f23300000000004008010020200000000fdb7b7f6eedf120f22222330000000003b7bff7ffbe114f2223000000000037bff7fefb110f1000000000017bff7fefd110f2 = true := by decide +kernel
  have h22 : Free.Cover 36 ([(23,19),(3,30),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h21)) h20
  have h23 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,30),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h22
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 20 21 0xbfbff7bee80000300000000400001000000220f000000efbff7beee0000300000000400001000000220f30000009003000008000030000006fbcf7bfe7d800220f000000200400800002002000000dffbb73feffdf8120f5000000204400810002042000000cfb9f53ee7dcfb100000010020000082000030f000000204400810022042000000dfbbf72eefddfb120f51000000000400a000020020000000002f71febfd7f120f20000000000108200420020000000000673defbdf7120f000000afbfb5afefff67011f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 21 23 0x2fdfbf7af9f8000300000100040010204000222f0000008090120200400020000037e6fe5bdbfa000120f0000008010020000080020000037febf5bfbff780120f45000000c0080300000c0120000033fe7f49f9ff3fe120f0000008010020000080120000037feff5bdbff7fe120f2222000000000012020048012000000000065bdbfb7f6120f000003fcfbf79dbe6df7011f000000103200000000003000000efcdf7bfc00000220f000000480901200400003000001b5f6f69fdbc000120f000000400801000000002000001bf77f6bfdff000120f000000108200000800003000001ef3df7bfd7f800220f000000400801000004002000001bfd7f6bfdff800120f000000400801000004002000001bff3f6bfdffb80120f5000000400811020044082000001bf77a6bddfbbf0120f000000410821040084102000001bef7d2bbdf7bef120f222000000fd1bb3bfdfecff011f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 23 24 0x1002004000000002000006dfdff3bf7c0000120f5000005fdbff7be7fc000300000000400001000000220f2000000100282800800003000005efdd753f77fc00220f000001002004000010002000006ffddf3bf7fefc0120f0000018230440841182220000067dcfa1b73ee7dc100000000000200000000030f000001002004000010022000006ffdff2bf7feffd120f30000008030060000100120000067fcff1be3fe7fc100000100000000400002030f2000000002004000010022000000001ff3bf7febfd120f2000007dddde6be7fbbbf011f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 24 25 0x180002000000300000f7fe7f7bcf00000124f500000fbf7ff7bef80000213f500000ffb7ff7beff8000213f5500000fefbff7befbf800313f00000208410020042084200000df7bed79efbdf78120f50000000100200400a0142000001febfd7badf5feb120f220000000048010020240420000000037f6bedfd3fb120f000000000010020060042000000000067bcff9ff3120f00000f3bbfd7bed5f7f7011f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 25 26 0x545110000077bdef7bd000000311f55411400000f5bdef7bdec0000111f00000001100020000000300001ff6eff79dff0000124f545554300000f7b9ef7bdef7800311f00001dffbbf7bcffdf80300000200400001002000220f00000400801000004000200001bff7ee7bdffbfe0120f300000440881100204008200001bbf77a6bddfbbf0120f300000408810020004088200001bf77ee79dfbbf76120f00000440881100204408200001bbf77e69ddfbbf7120f5552000000008010000040082000000ef7de7bde7bef7120f000000008010000040082000000007fe7bdffaff7120f233000000000067bdffbff7110f000017d7baa79defeef7011f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 26 27 0x2200000000000300003fdddff7bbfc0000124f00000000a00010000000300003fef5ff7abfe0000124f00002108021080210800300001ef7bde73bdef000121f23000008090120000400102000037f6fed39bfb7f6f100000000000020008000030f3000008010020000000102000037feffd6bbff7fef120f433300000c018030000000102000033fe7fc799ff3fe7120f52000007ff7ff7bb7fdfff213f220000000000300200c0102000000000047b9ff3fe7120f000000000001000020802000000000006bbffdf7e124f00003fcfbf729b7fdbf6011f = true := by decide +kernel
  have h30 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,30),(2,35)] 1 6547950268613376913 0x5adefe13a79fbb910 = true := by decide +kernel
  have h31 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,30),(2,35)] 6547950268613376913 := Cheap.CC.cast (Cheap.CC.of h30) (by decide)
  have h32 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,30),(2,35)] 6547950268613376913 0 71 0x400408000000000300005bffbf77b4000000124f100007bffbff7b7800000114f00004210842100400000300003cef7bd6b7a00000121f100007fdfbff7b7fc0000114f00004210842100420000300003dee7bd6b7bde000121f0000300600c010030060300004ff9fe37a7fcff80120f214000000000177b7fefed0213f00000002004000010000200006ffdff37b7feffd0120f333000018030020040000102000067fcff97b3fe7fc8120f43300001102204400001000200006efddf93b77eefdc120f300001002004000000020200006ffdffb3b7feffdf120f3300001002004000000000200006ffdffb7a7feffdf120f32000001022044008000222000002fddfb3b73eefdd120f22000000020140000500a0200000001feb797fabf5f120f2230000000001f7b7fffedf114f21000000000037b7fffefb114f000000000000040180302000000000017b3fe7fcd120f = true := by decide +kernel
  have h33 : Free.Cover 36 ([(23,27),(3,30),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h32)) h31
  have h34 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,30),(2,35)]) (mask := 0) (j := 27) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h33
  have h35 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 28 29 0xc0000800000030000dfff3ff7a4000000124f0000200084000080000030000dfbf7bf7af780000124f00008420084200842000300007bdef7b5af7bc000121f20000000000800020000030000204408010002044020000dfbbf676afddfba0130f30000200400000002004020000dffbff778ffdffbf120f22222000000000010020240402000000000067adfdbfb7120f20000dfbefcf78f9f3fd3011f = true := by decide +kernel
  have h36 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 29 31 0x11110000ff7edff79bf00000114f40000400801000104200020001bdf7baf79efbdf00100000200400000000000030f20000000801000004008020001bff7fed79ffbff7c120f240000600c010010060040200019ff3fe738ff9ff3f120f30000000801000004008020001bff7fef69ffbff7f120f300000008000000040080200003ff7fef79bfbff7f120f300000028050080140080200001fd7faf71debfd7f120f00000009012004048090200000006fed79bfa7f6f120f20000000001000004008020000000002f79ffbff3f120f0000000000140284508220000000000639d7baf75120f0001ff7ffbd299fedfb7011f = true := by decide +kernel
  have h37 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 31 32 0x10001fffbfff700000000114f00000024000400000000300037fdbfff330000000124f1110003bff3fff638000000114f10003effbfff73e000000114f0001008c20110400000030002fd73dfe63bc00000124f220001002004400811020020002efddebb737eefc00120f20000042084100210420020002fbdf79e73defbdc0120f0000042084100210420820000fbdf7be72defbdf7120f300000028040020100280200000017faf71febfd7f120f400000001040004108210200000002fbd73bef3def120f000000000410021042082000000007be73defb5f7120f3000000000400101202402000000003b772fedf9bf120f1110000000000000800010020000000001f733ffee5f124f00012dffedf72ffbb3df011f = true := by decide +kernel
  have h38 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 32 33 0x1110003fbf77ff6af800000114f5540003ffb3fff6bffe8000114f3130002404800002020000020001bfb6f6f69fdbe000120f550003fffddff6bfff7c00113f223440001ffbff776bfdffbf0110f230002000008000020000020001ffbff7d6bfdffbfc120f34320000004000000020040020000002ff5f6bfd7faff120f300000000000000200400200000001f7f6bfdfdbff120f310000000002028408010030000000001743bf3febf220f000000000010022044002000000000066bddfbbf7120f1000000000016bfffdffd114f1000000000006bfffdffe114f0003fbfadf56bff7dfb4011f = true := by decide +kernel
  have h39 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 33 34 0x10003f7effff5bf000000114f0000001800010000000030003fde7fff4bfc00000124f10003ffebfff5bfff8000114f2440000008410801040000030003df7baf75afbdf000120f0000008010000040080030003ff7fedf5bfbff7c0120f0001ff7feff59fbff7fe100000080100000400801020f00000080000004000000300000001302400c0981320000007ecfd1bb2f67ec130f433200000007eff5bfbf77fe110f20000000000000040080120000000003f5bfbff7be120f0000000000000040080120000000001f5bfbff7de120f1000000000010020048012000000000065bdbfb7f6120f0003f5fbbdf59fef7f17011f = true := by decide +kernel
  have h40 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 34 36 0x13000220000000030003eecfffd1be000000124f2130003bfdff7f3befc0000114f50003ffcffff3bffe0000114f0000210420801082100030003defb5f73af7de000120f230000020020000180100020003fcff9ff3be7fc800120f20000000020000080100020003feffddf3bf7fefc0120f30000000020000080100220003feffdff33f7feffd120f320000020060000180300420000fcff9ff3ae7fcff9120f33322200000000200000801000200001eefddf3bd77eefd120f3200000000200000801000200000effdff3be7feffd120f52000001ff7ff3bfdfdfff213f000000002000008010022000000ffdff3bf6feffd120f00000000200000801002200000001dff3bf7fcffd120f00000000094128a514a220000000006b2975aea5d120f000000000010028050022000000000063bd7faff5120f0003efcf3df32ccfdef7011f = true := by decide +kernel
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 36 38 0x300037effffd7b0000000114f10000090100040480000020003f6dedfd3bb7c0000120f22000008010000040080102000007feffd7baff7fec120f0000000100000400801020000003effd7bbfb7fec120f000000007dd7bff7f6dc200000000020000080120120f0000000000000500a0142000000000fd7baff5ee8120f0000000000040480901020000000001d3bb7f6fcc120f0000000000100600c0102000000000047b9ff3fe4120f00037fdbefd7befbf6d4011f22222220000000080000200400820000001f7fe7bdfdbff6120f0000000088010220440820000000f77e6bddebbf6120f410000000000210220c01820000000037c6b9df3be6120f000000000000020040002000000000067bdffbff6120f0001b77dfbe7bf7cfbf6011f = true := by decide +kernel
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 38 39 0x22340000010220040800000030003eedddfb3b77c0000120f30000120040000901000020003edf5bfb7b6fe0000120f313300036fedfdb7b7f6c000100008010000000080000020f33340003effd7fb7b7fef000110f3330000000020040881102020003eefddfb1b77eefd8120f200001042080108210020200000fbdf7b6b5defbd8120f0000000300200c0180302000001fcff97b3de7fc8120f40000000400000008010030000000bfdb7bff6fef8220f00000002000008010020200000001ffb7b7febfd8120f00000000000008010020200000000ffb7b7feefd8120f14000000000037bff7fef0210f0002efd57fb5bddeaff0011f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 39 40 0x330001dffbff7780000000110f220000200400001002000030003dfebff77affc0000120f220000200400001002000030003dffbfb77affdff80120f30000202404009012024030002dfdbf9772fedfd80120f340000200000001002000020001dffbff778ffdffb0120f3354400002008801032024080200001bf37e6789f9bf30120f3000000010020140280502000001faff57abdd7fa0120f00000000100210420840200000001ef75afbdd7b0120f0001eeeee9779bdfdff0011f = true := by decide +kernel
  have h44 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 40 41 0x2230003f5fffef7bfc00000114f0000410820042084000030003bed7def39f780000120f3440000040880002204000030003bbf75ee79dfbbc00120f30000000800002004008020003bff7fef71ffbff60120f240000404808010004040020001bfb7f6f69fdbfb60120f000048190220240c81803000037e6fcd793f37e60120f500000408001020044080200001bf77ee79dfbbf60120f00000008100220400880200000037eef59fbbf760120f300000000020028280100300000003bcf797d7bee0220f1000000000000000400802000000001ef79ffbfd60120f10000000000000004008020000000002f79ffbff20120f0002bddfdef715fbbda0011f = true := by decide +kernel
  have h45 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 41 42 0x22223300037feffdf7bff60000110f233343000008010020040000002000377eefcd7bbf77ec0120f220000a014008000020140300035febfd73aff5fe80120f00008010000000080100300017feffdf79ff7fec0120f23400007fcff9f737e7fcc0100000020040080180100020f332000001effdf7bfd7fec0110f00000000000000080100300000007fdf7bff77ec0220f3200000003fdf7bff7bec0110f0002ef2f7cf387df3fc0011f = true := by decide +kernel
  have h46 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 42 43 0x220001002000008010020030002ffdff3f73feffd00120f345000000a010028010020020002ff5febb53faff580120f30001010020048090120030002fedfdbe33f6fed80120f30001202000801012020020002dfdbfb772fedfd80120f0001002000008010020020000ffdffbf71feffd80120f00000020000080100200300001fdffbf73deffd80120f0000002000008010020020000001ffbf73febfd80120f40000001402000000010030000000bf9f7bff5fe80220f30003ff3ff3a71df8ff80011f = true := by decide +kernel
  have h47 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 43 44 0x2233300017fbff7f6b0000000110f22222222222350003bfff77f7befff000114f400020140200500a0000030001febf97f2bf5fe800120f0002004000010020040030001ffbff3f6bfdffb00120f330000204000811022040020001dfbbf676afddfb00120f240002024040010120000020001fdbfb7f4bedfdb00120f0002004000010020040030001ffbff7f63fdffb00120f400000040000100200000300007fbff7f6b7dffb00120f000000400001000004002000001bff7f6bfdffb00120f0000000bf5f7bff5fe00200000014020000080100120f30000000000010020040030000000077f6bfdff300120f0000003a32f537ddb700011f = true := by decide +kernel
  have h48 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 44 45 0x2222200000180200600c0000030003fe7bcff1bf3f8000120f3340003ff7f6ff5bfbff000110f0000080100000400800010003f7feefd7bbff7e00020f400000180200600c0080020003fe7fcff0bf3fe600120f0000108200420841080030003ef7defb537bef600120f00000088010220440800300003f77eef59bbbf600120f00000080000200400800200001f7feff5bdbff600120f30001f99b6fd639fbfe00011f = true := by decide +kernel
  have h49 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 45 47 0x2200037fffbdf79fffe800100008000000020001000023f0003fdffbf77beffd800100000200000001002000020f0002003000040800c00030001ffcfbff1b7ff3800124f3540000fdffbff7aeffd800110f45000000ffbff7beefd800310f0001f7ffbd75afeff800011f23330003feefdff3bf7e0000110f0000010000040080100030003feff9ff3bf7fe800120f00002000100008000400300021bbd0d5686ef400010001c442c2213110b800033f300008010020400881000300037eefddf2bf77ec00120f33440003feffdff33f7fec00110f000001000004008010002000002ffdff3bf3fec00120f40000000480941280500030000007b5f63ad75ac00120f0003fbef9f763fb7fc00011f = true := by decide +kernel
  have h50 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 47 49 0x33130001bf7efdf380000000112f30003dffefff79c000000114f2140000021000422008000030003fda6ffb59ff60000124f10000088001102022000030003f778fee79fdd8000124f50003fffeeff79fffe000114f0000000c0801a1002000300003ff2f7f61affc000124f000003c6ffe3bfb1e0003000000380014000e0000223f0000003ebff7befbc000300000000400001002000120f0000000000200400800020000001effd7bbfd6000120f30001dfd2eff7bbb9a000011f2220000040000100200400030003fbff3fe7bdffb000120f20000ffff7ff7affff000114f00000200004010080000300007dff7fb7a7f7f000124f5000000300200280800003000001cf3df797d7f000220f000000000200000800003000000077df7bff77000220f00036fdf3ff3a7df7000011f = true := by decide +kernel
  have h51 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 49 51 0x22220000200000801002000030003dff9ff77affd8000120f0002004000010020000010001ffbbf7f6bfdf8000020f0000100200000801000010003eff9ffb7b7fe8000020f2500000ffb7ff7beff8000213f0000000000801000000020000001bff77affd8000120f00027cf9f797befd8000011f2223330003eefdffb7b7e00000110f20000010000200004000030003feedffd7bffa0000124f0003fff9fff7bfff8000114f0003fffcfff7bfffc000114f0003fffdf7f7bfffc000114f2000006fdfbf7af5f8000300000100040010204000222f0000000010420841000020000001defb5b7bcc000120f0000000000400800000030000000dffb7b7fec000120f00019e68f7e7bf7cc000011f = true := by decide +kernel
  have h52 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,30),(2,35)] 1 270397947648344064 0x3c0a580319300000 = true := by decide +kernel
  have h53 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,30),(2,35)] 270397947648344064 := Cheap.CC.cast (Cheap.CC.of h52) (by decide)
  have h54 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,30),(2,35)] 270397947648344064 0 50 0x10003fff5fff6bfff0000114f215000100a68057002b000030000101008000404000020002e74073a0b9d00000133f22000040002004100200002000118b68c53062d000010002274113a089d00000033f0000008000020040000010003ff77eff5bfbf0000020f0003fff7f7f3bffd0000100000000000400020000023f0003fff7fdf3bffd0000100000000000400020000023f50000100200000001000030003eff5ffb7b7fe0000020f0003fff7ffd3bffd0000100000000000400020000023f0002c54162a0b15000003000118b68c43062d0000100002200110408820000033f3311112420003def7bde33bde0000111f0000400008010100000030003bff7f7f4beff0000124f0003fff7fff6bfff0000114f331135440003def7bde73bde0000111f00000000400100000000300007ff7bff6b7ff0000124f351114400002f73def7b9ef0000311f0000079308f3211e0000300001864f7049ce10000124f5000003f77ff7bfbf0000213f000000000100200400003000001f7fef79fdb0000120f5000000008110020400002000000777ee79df30000120f3 = true := by decide +kernel
  have h55 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,30),(2,35)] 270397947648344064 50 71 0x222222230000000001002000000030003bbf7fef79f800000120f10003ffd7fff6bffc0000114f0000010000210004000020003fee7ffd6bffa0000124f50003fff3fff6bfff0000114f = true := by decide +kernel
  have h56 : Free.Cover 36 ([(23,51),(3,30),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h54)).app ((Cheap.HC.of h55))) h53
  have h57 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,30),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h56
  have h58 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 52 53 0x210003ff6ffff5bff00000114f10003ffedfff5bffe0000114f0003bdef3bd6b7bc0000100004200842108420000021f50003ffefeff7bffa0000113f20002000040020800000030001ffefbff4b7fe0000124f00000080001200020000300003f6fffe5bbfc0000124f00000400008200100000300001befff75bdee0000124f0001ff6daf76b9fe0000011f = true := by decide +kernel
  have h59 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 53 54 0x40000840010000030003fb5fff73bfe00000124f22115500000088005400280000300039f47cfa3a7d40000123f0000044000300118000020003fb9ffdc7bee40000023f20003ffdfff67bff40000100000000001000080000023f00018c4318c2318c000030002739ce7318e700000121f200002f5bdef7b9ec0000300001084210002100000121f100001fdffff3bdfc0000114f0003ff4ffc73b1fc0000011f = true := by decide +kernel
  have h60 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 54 55 0x20001080210842100000030002f6bdef739ee00000121f3331111540002f79def739ef00000111f21500037fbbeff7bdf80000114f0002000000010020000030001ffbff7f6bfd80000020f150000042000100108000030003fb9ffdc7bee00000023f150001ffbfbff797f80000114f200002f3bdef7b9e80000300001084210002100000121f0003be9bf5f78bf80000011f = true := by decide +kernel
  have h61 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 55 56 0x10003f77fffe7bf000000114f0000000400108000000030003ff5bffe73ff00000124f10003ff6fffe7bff00000114f10003ff77ffe7bff00000114f12111500018b6885b422d00000100006416324319200000023f00008000400020000000300002412020109000000100035b6dadf696f00000033f0000080200410220000030003f77dfbb6bdd00000023f0003ff7ffdb7bfd00000100000000004000200000023f20003ff7fffb7bfd00000113f31111540001ef7bdef3bde00000111f10001ff7fffe79ff00000114f50000007f7ff7bfe00000213f0003f747a9b39fe00000011f = true := by decide +kernel
  have h62 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 56 57 0x2210000000100002000000030003fedeffd79fe00000124f0003fefdff77bfa00000100000000008000400000023f2550003feffff67bfa00000113f10001feffffd79fe00000114f00033eddf7e79fe00000011f = true := by decide +kernel
  have h63 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,57),(3,30),(2,35)] 1 67515167434464034816 0x3a8f60f122a4000000 = true := by decide +kernel
  have h64 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,57),(3,30),(2,35)] 67515167434464034816 := Cheap.CC.cast (Cheap.CC.of h63) (by decide)
  have h65 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,57),(3,30),(2,35)] 67515167434464034816 0 71 0x1084210800000030003bdef7bd6b0000000121f0000081003420000000030003e5effcb5be000000124f10003f9ffffb7bf800000114f0000401084210840000030003bcef7bd6b7800000121f10003fdf7ffb7bfc00000114f000308d284618200000010000f52c7b963dc00000023f0003fdff7ef7bf400000100000000010000800000023f40003fdffbff7bec00000010f25120003082584128200000010000b59a5bc52dc00000023f0000080004000200000020000240002000900000010003d1ffe9f7b4c00000033f0003fdfffe77bf400000100000000010000800000023f000269c334a19a40000010001943ccb1625800000023f0000000200010000000020001f57cfa963d400000100020881054082800000033f000084210842108000003000339ce7390a7000000100004010842108400000031f10003fdffffb6bfc00000114f3151111550001f9bd3f7727c00000314f50000408008500100000030000bd3ff7a7aec00000124f100003dffffb7bbc00000114f500000deffff7bec00000313f000005ffbff7be400000300000000400001000000220f = true := by decide +kernel
  have h66 : Free.Cover 36 ([(23,57),(3,30),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h65)) h64
  have h67 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,30),(2,35)]) (mask := 0) (j := 57) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h66
  have h68 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 58 59 0x37bdbbde79e800000100008020421021000000023f0003fbffddf7be800000100000000020001000000023f0003fbfffcf7be800000100000000020001000000023f10003fbffff76bf800000114f0000010000a000000000200003affff57bb800000124f100000bffff77be800000114f0003fbfbdef6ba800000011f = true := by decide +kernel
  have h69 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 59 60 0x10002f7fffef7a0000000114f000000040100800000003000377fbfef730000000124f1110003b6fffed7b8000000114f10003f5fffef7bf000000114f21150002f77fdef7bb000000114f0003f7fdfbf7bd000000100000000040002000000023f000282010100a00000003000175febef71f000000023f20000004400220000000030003f7bbfbd5bd000000023f220000406020301000000010003b39fddc7ae000000023f0003f7fffef7bf000000114f11110000009001100000000030002f72fdee5bb000000124f1000017fffef7bd000000114f0002357db8f5bd000000011f = true := by decide +kernel
  have h70 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 60 62 0x11111130003cef7bde738000000111f0002120119008c000000300018dbec6f720000000100004000200010000000033f20003dfffebf7b4000000100000000100008000000023f0003cfbefbf7bc000000011f0000ec4476223a0000001000303ab89d584000000023f2110002000100008000000010000edfe7ef73e000000023f00028cb34251a200000010001634cb9a61c000000023f0003efbdf756ba000000100000042082104000000023f0003effff7b7ba000000100000000080004000000023f000041000a200000000030003aefff5d3be000000124f0003efef7b33be000000011f = true := by decide +kernel
  have h71 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 62 63 0x10002bffff7f7a0000000114f0000000108002000000030003bbfef7f798000000124f0001a458d22528000000100021ba52dd290000000023f10003bfff67f7a8000000100000000800010000000024f120003bf6fdf37a8000000100000090004000000000023f11100008000600030000000300002000100008000000200031f6f8fa780000000133f1150003bfff77f6a8000000114f10003bffff7f738000000114f110000bfff77f7a8000000114f0002bbfdef6628000000011f = true := by decide +kernel
  have h72 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 63 65 0x1110002bffedff780000000114f0002fff6dff780000000100000001200020000000024f0002dffbdbf7a0000000100002000240000000000024f0000100008000000000010002efff77f7a0000000023f00006b4431a2000000001000294bbca55a0000000023f20002bff37bb7a0000000011f100017fffeff780000000114f00001000120000000000300032fffedf7b0000000124f100030629c394a00000003000078c63c6310000000023f00000208010400000000200037de7fef3b0000000023f21500037fffaff790000000113f21120000012a0085000000003000368c5b462900000001000016000b0000000000033f100037fffeff730000000114f00013eebefc730000000011f = true := by decide +kernel
  have h73 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,30),(2,35)] 0 65 71 0x10000ffffbff780000000114f10001f7ffbff780000000114f110000031601930000000010001f8c9fc6480000000023f20001fffe7ff700000000100000001000080000000023f0001ffffbff780000000114f200008080404000000000300013f7f9fb780000000023f0001fffeff7700000000100000001000080000000023f10001ffffbfb780000000114f10001ffffbfd780000000114f110001fff7bff680000000114f0000f7cf1f1680000000011f = true := by decide +kernel
  have h74 : Free.Cover 36 ([(3,30),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app ((h8).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app ((h23).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app ((h34).app (((Cheap.HC.of h35)).app (((Cheap.HC.of h36)).app (((Cheap.HC.of h37)).app (((Cheap.HC.of h38)).app (((Cheap.HC.of h39)).app (((Cheap.HC.of h40)).app (((Cheap.HC.of h41)).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app (((Cheap.HC.of h44)).app (((Cheap.HC.of h45)).app (((Cheap.HC.of h46)).app (((Cheap.HC.of h47)).app (((Cheap.HC.of h48)).app (((Cheap.HC.of h49)).app (((Cheap.HC.of h50)).app (((Cheap.HC.of h51)).app ((h57).app (((Cheap.HC.of h58)).app (((Cheap.HC.of h59)).app (((Cheap.HC.of h60)).app (((Cheap.HC.of h61)).app (((Cheap.HC.of h62)).app ((h67).app (((Cheap.HC.of h68)).app (((Cheap.HC.of h69)).app (((Cheap.HC.of h70)).app (((Cheap.HC.of h71)).app (((Cheap.HC.of h72)).app ((Cheap.HC.of h73)))))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,30),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h74
  exact h74

theorem seed30 : checkOwnerSeed 36 30 = true :=
  Free.cover_seed r36 (by decide) top30

set_option maxHeartbeats 0 in
abbrev top31 : Free.Cover 36 (Cert.seedSt 36 31) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 0 3 0x2200190010000000000374dffe6fb023f20000000000337f5f7feb100000000000000a00010024f1110000000000337fdf7bfb114f0000000000376fff7bfb011f10000000000137feffffd114f1310000000000117fef7ffd114f0000000000032b819dc01000000000014447e623d023f1100000000001777effefd114f00000000000207110398100000000001578cefc65023f10000000000177ffbbffd113f10000000000177fefff7d114f00000000001167dfbf7d011f200000000000223e111f010000000000055c1eae0e023f21110000000000073ff7f7f6114f0000000000077bff9ff6011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,31),(2,35)] 0 0 32 0x110000000000775ffefff7011f11112300000000007773ff9ff4011f11423120000000000177cffe7f7011f1111321111230000000000667b77dbb6011f1111111210000000000577efff7f7011f110000000000776ffffdf7014f20000000000577ffffef7015f0000000000777f6ffd77200000000000000900200020f310000000000767ff7ffb7011f31110000000000377dfbefd7011f1110000000000114088024010000000000663f35f9a7021f111330000000000372ffd7fe3011f111100000000001775ffaff5011f11110000000000010008004030000000000067bb7ddb6021f = true := by decide +kernel
  have h3 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,31),(2,35)] 0 32 71 0x377f6ffd70200000000000000900280020f0000000000577f6ffd74200000000000000900280020f11110000000000677b7fdbf6011f1130000000000004006003030000000000753fe9ff47021f130000000000767ff7ffb7011f = true := by decide +kernel
  have h4 : Free.Cover 36 ([(23,3),(3,31),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h2)).app ((Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (st := [(23,3),(3,31),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h5 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,31),(2,35)]) (mask := 0) (j := 3) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h4
  have h6 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,4),(3,31),(2,35)] 1 713365207777 0xa617e13ae10 = true := by decide +kernel
  have h7 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,4),(3,31),(2,35)] 713365207777 := Cheap.CC.cast (Cheap.CC.of h6) (by decide)
  have h8 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,4),(3,31),(2,35)] 713365207777 0 71 0x110000000000a05008814020000000000172bf57ea8120f0000000000200400800020000000000c77bff7fee120f11110000000000a47f75bfee100000000005000080001024f41111111110000000000012800250010000000000e406fd80cf024f11110000000000d6517bda2f10000000000210c042180024f10000000000f7777fffef114f0000000000b77fcfffef100000000004000200000023f10000000000f77f77ffef114f0000000000a57f71bfee1000000000052008a4001024f0000000000240210010910000000000d37dedfee6023f121110000000000767fbf3fcf013f0000000000776f4fbde9100000000008010b00206024f10000000000f77f7ffbef114f1111110000000000f6577fdaef114f10000000000777f7fffe7114f10000000000377f7fffeb114f1111111000000000016577fdaed114f = true := by decide +kernel
  have h9 : Free.Cover 36 ([(23,4),(3,31),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h8)) h7
  have h10 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,31),(2,35)]) (mask := 0) (j := 4) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h9
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 5 7 0x11111110000000003f47d7f8faf114f10000000003f75dffffbf114f0000000002e075703bb81000000000117088fc407023f0000000003d775f3febf10000000000200a040100024f0000000002f77f7effbf100000000010000800000023f10000000003f77dffefbf114f1110000000003d77dfbfbbf114f1110000000000757dffbfb7114f20000000003f65df6ebb5011f111110000000000421084210020000000000b52d6b5ac0121f20000000001777fbfffdf113f11520000000001f77dfbbedd013f110000000000151c0e8e0710000000001e223f111d8023f0000000000000100000410000000001f77effdfdb020f1120000000001f77ebffbd7114f1110000000000177edfffd9114f0000000000f77fbb9bdd011f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 7 9 0x2000000000080000200401000000000f776ffdfebf020f241000000000bf77deffeff113f000000000020040000102000000000fd77bff7eef020f3000000000ff777fffcff114f10000000007f777fffe7f114f000000000ff36fcf7c7f011f10000000001002000000020000000006d75ffbff7c120f22510000000000502828141410000000005a656d76b6b023f424111210000000003c77de7fe73013f11320000000004801240092010000000003676db3f659023f00000000002108421004200000000005677bdef73121f20000000007d57eebff75011f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 9 11 0x10000000008010801002020000000037b677defbd8120f0000000008010020000020000000037e67fdffbfe120f000000002ff775fffbff100000000100008000000023f411000000000180004000601000000001e776f3ff39f023f000000002ff777dffbff100000000100008000000023f1000000003ff75fffbbff114f111000000003fd75ffbebff114f41130000000007f75efffadf114f000000003fa77d5faaff011f341000000001af77feffde0110f1000000001f776ffffdf0114f0000000017f77afffdff100000000080004000000023f1000000000090000800241000000001f677fb7bddb023f1000000001bd77beb7def100000000042004008010020f1000000001ff76fffbdff114f0000000008421084200820000000007314e739ce7100000000008421084010031f000000000e777ebbbcff011f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 11 12 0x1002004000002000000004ff57fbff400120f000000001002004000002000000006ef57fbff7e0120f5000000006bd57faff5fc100000000100200500200020f000000007ff73ffff7ff114f000000007f771feff7fd100000000008040100002024f000000000080000200401000000007f776ffdf7bf020f000000004000000020042000000003ff77effd7fb020f000000005ff76fdff7ff100000000200010000000023f5112000000003ff737ff76ff114f1000000007ff73fffd7ff114f111000000000ff72ffff4ff114f0000000000004100002020000000007f73efff75f124f10000000003f73ffff7bf114f2000000005ed70edf563e011f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 12 13 0x200440880100200000000ddf33f77eec0120f23300000000204408010000200000000df93777eefdc120f100000000200400000002200000000dfe37f7feffc120f400000000dff3777feffd100000000000400800002020f244300000000dff37f7feffd010f00000000ffe77ff9efff100000000001000020000024f200000000fd87757beffe011f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 13 15 0x4400000001fbf77fef8000210f3000000008010020000002000000037be77dffbf80120f000000008010020000002000000037ee77dffbfe0120f00000002004000010020100000001ffb777febfdf020f3000000037ee75d7bbf77100000000811022040008020f00000003ffe57ff9bfff100000000001200020000024f23130000000000077dffbff5110f00000001eaf7777bbfbd011f000000004000010000002000000019ff77effdc00120f500000000400011000040200000001bf776efddfb0120f300000000404009010004200000001bfa776fedfda120f2220000000178803c445e22100000000875743ab81d5023f100000001bff277fa5eff100000000400508008100024f411200000000000400008000200000001bff277fe5eff124f22200000001df677beadf76011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 15 16 0x6bff77eff4000300000000400001002000220f000000000400001000003000000077bf77fef7000220f00000000040000104200300000007f9f77fef3dc0220f24100000006fdd73b777eef100000001002040080110020f00000000100200000801100000007eff57fbf77fe020f100000006ffd77bdf7fef100000001002000000010020f100000000400008000100200000000bff377ff6eff124f222000000067df76f1f6ddb011f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 16 17 0x40000300000300000007fbf77fce0000220f0000000000000030020030000000ffbf77fcefd80220f0000000200000800002020000000dffb777feffd8120f30000000200400800000020000000dff9777feffdc120f4330000000210000840000120000000defb577bef7de120f00000007ffe65ffcdfff100000008001100022000024f0000000040000000200410000000fbff77efedffb020f00000000100002000040200000000eff77dfeefbf124f243300000000003777feffd7110f00000007fb955efeef77011f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 17 19 0x1dfbf76fd80000300000002040010200000222f200000008010020000080200000037faf75ffbff00120f00000008010020000080200000037fef55ffbff7f120f400000008010100200480200000037f6f65fdbfb7f120f00000008010020000080200000017fef75ff9ff7f120f2220000001febf55ff9ff97011f00000017bff77efd0000300000000400001000000220f0000000004000030000030000001efbf77fcde000220f0000001fb7f77efddf00300000000400001002000220f0000000400801000004020000001bfe776ffdffa0120f20000000c018030040040200000013fe770ff9ff3f120f0000000080100000400810000001f7fe77dfdbff7020f44130000001bff776fbdffbf110f000000008010100002002000000017fe76ffdddff124f30000000000e77ffdffef114f00000016f6f73dbddfef011f = true := by decide +kernel
  have h20 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,31),(2,35)] 1 10999729779752960 0x2714322a25c0000 = true := by decide +kernel
  have h21 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,31),(2,35)] 10999729779752960 := Cheap.CC.cast (Cheap.CC.of h20) (by decide)
  have h22 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,31),(2,35)] 10999729779752960 0 45 0x7fb7f77ef7df00300000000400001002000220f0000001000004000010020000006ffdf73ff7fec0120f30000001012024040080020000006fecf53fb7f6e0120f0000001002004000010020000006ffd773ff7fef0120f0000001002004000010020000006ffdb73ff7fef8120f44330000006ffdf33ff7feff110f54241113310000003fe7b67cf6ff9e114f4330000006ffdf73ff7feff110f440000006dfdb727f6fedf100000000024048010120020f0000006ffdf73bf7feff100000010020040000100020f5330000004ff9f73ee7fcff100000030020000100100020f430000001002000100210420000006fbdf73e77defb120f30000001200404801012020000006dfdb737b6fedf120f44330000006ffdf73fe7feff110f310000001040004000210420000000fbdf73ef5defb120f43300000001fdf73ff7deff110f22243000000001fb77ff7fdfe114f222222222 = true := by decide +kernel
  have h23 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,31),(2,35)] 10999729779752960 45 71 0x2004000010000030000001ffbf77fe00000220f0000006084000010000030000000f7bf77fe60000220f00000077bff77ef70000300000000400001000000220f0000002004000010800030000005f7bf77fe77000220f0000002004800010000030000005fbb777fe7f800220f0000005fdbf77fe77c00200000020040000108000120f = true := by decide +kernel
  have h24 : Free.Cover 36 ([(23,19),(3,31),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h22)).app ((Cheap.HC.of h23))) h21
  have h25 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,31),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h24
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 20 21 0xbfbff77ee80000300000000400001000000220f000000200400000008003000000dfbbf77feff000220f000000200400002002003000000dff9f77fcffdc0220f4433000000dfbbd77eefddf8100000000040001000200020f30000000300200c0180102000000dcfb9573ee7dcf100000020044000000020030f453000000dffbf77faffdff110f430000000ffbf77feefdff110f330000000001002004000020000000002f75febfd7f120f210000000000377feffdfb110f000000bfbdd57faeff73011f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 21 22 0x200400000000003000000dffbf77fc00000220f000000400801000000002000001b7f7f67fdf0000120f000000200400009000003000001df7bf77f4ff000220f000000400801000004002000001bfd7f67fdff800120f000000200000001002003000001dffbf77fcffd80220f000000420801080104202000001bdf7b677defbd8120f441330000008042100842010820000017fbc63778dfef1124f000000420800000104202000001bdf7b677defbdf100000000004008000000030f3000000410821040080102000001bef7d67adf7bef120f3000000400801000000002000001bff7f67f5ffbff120f2000000f75bb27e5ffeff011f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 22 23 0x8010020000000020000036feff57fbe0000120f40000008004800010000030000035bfb777faf8000220f000000a004800010000030000035dfb777fafc000220f2000000200400001080003000003df7bf77faf7000220f00000088110220040880200000377eaf55fbbf700120f20000000010020000080020000037fefd57fbff7fc120f430000018010000080180320000027fcff17f3fe7fc120f22000003e87bd37fbffd7f011f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 23 24 0x200400000000003000005dffbf77f400000220f000001002004000000003000006bfdff37f780000120f30000002004800010000030000075dfb777f6fc000220f000001102204400810002000006efcdf33f77ee00120f3000001022004080010202000006fddfb3777eefd8120f20000075ff3677f6bfdde2000000200c8000140220120f4000001200400001012023000006dfdbf37f6fedfd120f50000000020000040000030000010010040000180320000067fcff17f3fe7fc130f24000000000004000010022000000001ff37f7febfd120f2000005bdefa17f7f7bfd011f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 24 26 0x500001feefff77dfe0000213f00000f73def73def0000300001084210040100000221f2555533300000f7bdef73def7800311f22552233333300000f7bdef63def7bde111f2300000400a0140080100a200001aff5fe33d7faff5120f2433000000037fe77dffbff7110f22230000000000077dffffbe114f00001fe7dfb63dff27be011f00000d7fbff77ef00000300000200400000000000220f200000200400000002000200000dffb7f77effdf00120f00000300600400803000200000cff9f737e7fcff0120f20000080140000400a0142000005febfd77aff5fe8120f2200000f7bf7577efff5ff011f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 26 27 0x100001fffdff778000000114f24000008110020400081002000037eefdd73bf77ec0120f4000018030060080080302000027fcff1773fe7fc0120f000008010020000080102000037feffd73bff7fef120f000008010020000080102000037feffd76bff7fef120f4433000003feffd77bbf7fef110f443300000000ffd77bff5fef110f2200001feffd772bbfdfee011f = true := by decide +kernel
  have h32 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,31),(2,35)] 1 8565272920491735920 0x76ddf657262ebb700 = true := by decide +kernel
  have h33 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,31),(2,35)] 8565272920491735920 := Cheap.CC.cast (Cheap.CC.of h32) (by decide)
  have h34 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,31),(2,35)] 8565272920491735920 0 71 0x1000077ffbff777000000114f00006639ce7314e000003000018c6318463000000121f100007fdfbff777fc0000114f00004210842100420000300003ded7bd677bdc000121f00004210842100421000300003def73d677bdef00121f0000300e0080300700e0300004000004000000000200000ff1fe3747f8ff00130f2300001000004000000020200006ffdff3777feffd0120f300001012024000090100200006fedfd9737f6fedc100000000000040000000030f500001002204400811022200006efddfb3377eefdd120f00001002004000010020200006ffdffb767feffdf120f330000000a014020010080200000ff5feb756faff5f120f000000220440001102203000007ddfbb7776efddf120f222223330000000007b777feff5f110f2211100000000001737fff6fd114f2 = true := by decide +kernel
  have h35 : Free.Cover 36 ([(23,27),(3,31),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h34)) h33
  have h36 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,31),(2,35)]) (mask := 0) (j := 27) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h35
  have h37 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 28 29 0x8421084200000000300005bdef7b56c000000121f10000efff7ff76e000000114f10000feff7ff76fe00000114f00008421084200800000300007b5ef7b56f700000121f1110000ffbe7ff74ff80000114f2233300000003ff776ffdbfbf110f222220000ce3ffdf76fff0df3011f = true := by decide +kernel
  have h38 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 29 30 0x100017ffefff750000000114f10001fbfefff75f800000114f0000041100920010000030001fb6eff655fe00000124f50000040000800010000020001fbeeff775fee0000124f0000400801000004000030001bff7bef75ffbf800120f0000400801000004000030001bff7def75ffbfc00120f230000002220000011020030000510801440880108020000aed5dab3576aed00130f0000410820040084108030001bef7def35f7bef60120f24432000001f7fef75fdbff7f110f333000000080100020040882000000077ee75dfabf77120f3132000000007f775feff3fd114f10000000000775ffffbf7114f00017b6f9af75edef7f7011f = true := by decide +kernel
  have h39 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 30 32 0x100037ffdfff730000000114f10003fefdfff73fe00000114f0000000600000000000030003fff1fff73fff0000124f40000c018030020080000200033fe7bcf71ff3f800120f200008010020000080100300037feff9f73ff7fe80120f00008010020000080100200037feffdd73ff7fefc120f00008110020400881102200037eefddf13f77eefd100000000200000000000030f200000018030020080180200000fe7fcf71ef3fe7f120f23000000000a0100280400200000003f5f63fd7baff120f110000000000f73fffe7ef114f10000000000773ffff7f7114f00037ef7b3d53efdbfe7011f = true := by decide +kernel
  have h40 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 32 33 0x10005fff7fff640000000114f10006fff7fff660000000114f30007f7f7fff67f000000114f10000001a00024000000020007fbe1fff43f800000124f2330000014028040000000020005febed7f27f5fe000120f2240002004008000000040020004ff9ff3b67fcff9f8100010000040000300000030f0000000000000020400830000044088100200040020001fbbf77e65ddfbbf7130f333200001fbff7f67ddffbff110f4342000000bff7f67fcffbff110f2320000000ff3f67fcef9ff100000000040000300200020f1000000000002000040002000000007ff47fff97ff124f10000000003f67fffdfbf114f0004f3fedfb65de6f7bf011f = true := by decide +kernel
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 33 34 0x210007fdeffff57fc00000114f10007ffaffff57ff80000114f230004000010000040000020003ff7faff57fbff000120f3200000000100000400001200000f7feff57ebff7fe120f320000008100200440801120000017eefd57b9f77ee120f320000000090100240400920000007f6fe57dafb7f6120f1000000007ff57fffb7ff114f21110000000000757fefbff5114f0007f5bfbff57ecff777011f = true := by decide +kernel
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 34 36 0x210007f7dffff37f000000114f0007ffdffff37ffc0000114f0000002200004000800020007ffd9fff33fff0000124f0001084010802108400020006f7bdef735ef78000121f30000010020000000000020007fefedff37f7fe000120f2300000140280000201402200007ebfd7f2775febfd100000000000100000000030f211000000000ff37ffe7eff114f10000000007f37fff7f7f114f10000000003f37fff7fbf114f10000000000337fff7ffb114f1110000000000127fff5ffd114f0007e7d87ff377dffe39011f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 36 37 0x10003ff7fffe700000000114f10006ff7fffe760000000114f10007bf7fffe778000000114f3110007fb6fffe57f800000114f20000140000400a01400020007ebfd7fa775fe8000120f33440007fbff7ee77dffbfe0110f340000040000000000400820007fbff7fe37dffbff6120f340000040000000000400820007fbff7fe67dffbff6120f33400007bdf7be775efbdf6100000020040002100208020f0000040180200600c0182000003fe7fc7797f3fe6120f000000088100220440882000001f77ee75ddbbf76120f210000000000077ffdfffc114f0002bbfdfee2775ffbfc011f = true := by decide +kernel
  have h44 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 37 38 0x211150006deffdfd778000000114f220000080100000400800020007f7faffd77bff0000120f2223440007f7feff577bff7fe0110f0000080100000400801020007f7feffc77bff7fec120f000008010000040080102000007feffd77aff7fec120f2000000018010060040102000000067fc779ff3fe4120f210000000000d77ffbffec114f00075fe2ff477eff77ec011f = true := by decide +kernel
  have h45 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 38 39 0x222333444400006bfd7fa775febfd0100000400001000004000020f32000010080100280400a0200000ff5feb755faff58120f20000000300200c0180102000007fcff97737e7fc8120f0000000200000801002020000007dffb777f6ffd8120f230000000000000801000020000000007b777feff58120f0006ffd7ffb77577ef78011f = true := by decide +kernel
  have h46 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 39 40 0x223110006fbdfff7360000000114f3330007dfbbff776ff80000110f33330007dfebff776ffc0000110f0000200400001002000020007dffaff776ffde000120f150000300600001003000020007cff9f73767fcff00120f340000000400001000004020007dffbff376ffdffb0120f400002404801012004040200001bfb7f6769fdbfb0120f000000140200500a01402000003ebfd772fb5feb0120f0000000400001000004020000001bff776ffdffb0120f00000000000010020040200000001ff776ffddfb0120f000000000000100200402000000001f776ffdfdb0120f0000ffaef7377bbdddf0011f = true := by decide +kernel
  have h47 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 40 41 0x2222334400008008020060040100200003fe7fcf70ff3fe60120f00004008000020040080300003ff7fef757fbff60120f00000008000020040080200001ff7fef75dfbff60120f2000000088010220440002000000f77ee75debbf60120f000000008010220440802000000077ee75dfb3f60120f200000000040000300200300000001faf77fcfdde0220f000000000080300600c0200000000fe774ff9ef20120f000000000000200400803000000003ef75ffbfb60120f0001ff5ffef765ef0be0011f = true := by decide +kernel
  have h48 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 41 42 0x2333400077faffdf73ff00000110f2300001012004048090100200076fedf5b737f6fe00120f00008000801000000000300000410000042084100200077bef79e73df7be80130f32100000410000042084100200077bef7d673df7bec0120f33442000008100020400080003000777eefdd63bf77ec0120f334400037feffdf73ff7fec0110f40000c018010060080180300003fe7fcf70ff3fe40120f3100000080100040480900300007f6fedf537b7f6c0120f50000000000000010420030000001ff9f77fedbdc0220f230000000000004008000020000000001f73ff7fe80120f0007dfbef17627fd7f80011f = true := by decide +kernel
  have h49 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 42 43 0x310006dfffdbf760000000114f330006efdffbf77e000000110f23330000400801002000000020006bf57faf75fe00000120f3340006ffdfbbf77feff800110f33540006ffdffaf77feffd80110f3115440000200080001080020030001dfdf3bf3477f7c80124f00007dffbbf776ffdf80300000200400001002000120f00000210802108421080300001def7bd675bdef00121f000000200000001083003000001dffbf77fcf7c80220f30000000000000010020030000000f7bf77feefd80220f000000000000001082003000000000bf77fef7c80220f0006e77fbaf755defe80011f = true := by decide +kernel
  have h50 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 43 44 0x22222222222530002104200410000000020005ef3df7b677d00000120f2350007bfffe7f77efffe00114f333440005ffbff7f27fdffb00110f3140000408400100102100030003bf7af7e71efdeb00124f0000004000010020040030001ffbff7f65fdffb00120f400000040000100200000300001fbff7f67ddffb00120f00000020040000100a0030000005ff3f77fe7f500220f20000000004000030000030000001ff3f77fcdfd00220f0000000000010020000020000000037f67fdffb00120f0000003fe7f31df5fb00011f = true := by decide +kernel
  have h51 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 44 45 0x2222250004008000020040000020003ff7fcff57fbff400120f350004040080100240400020003fb7f6fe57dbfb600120f0000008000020040080020001ff7feff55fbff600120f00006b5ac6b5256b5a003000014a529425294a400121f20000008000020040000020000007feff57faff600120f2000000000082104208002000000000f756fbdf400120f0002f4ffcff557ebfc00011f = true := by decide +kernel
  have h52 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 45 46 0x110004ffff9ff760000000114f130006dfffdff778000000114f22240000410801042080100020007bef7daf35f7bec00120f340004010010060080180020003fe7fcfd17f3fe400120f0000010000040080100020007feffdff17f7fec00120f200000f7bdef73def7800300001084010040108400221f40000002000000010800030000005fdbf77fe77c00220f0006db77dbd47df7fc00011f = true := by decide +kernel
  have h53 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 46 48 0x330003fbff7fe700000000110f2220000040000100200400020007fbfe7fe77dffa000120f2000004000010020040002000003ff7fe77d7fb000120f000000200400009000003000001df7bf77f4ff000220f0000003f3ff77efbd000300000000400001002000220f000000073ff77eff5000300000000400001002000220f0001e7fe7ff37f5b7000011f2330007f5ffbff77e000000110f20005ff7bbfe777fd8000100020080001008020000024f00077fffbfb75fffe800100008000000020001000023f00000a0100200500a00020007f5febfd57aff5800120f3500000210000041082000200017defbdf71ef7d800120f00000108021004210800300001ef7bde779def000121f00000200000000002000200000dffbff77effd800120f000000a004800000000030000005fbb777feff800220f000000000480001000003000000003b777feff000220f0006f77bbfb55ceff000011f = true := by decide +kernel
  have h54 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 48 49 0x25330007d7feffd778000000110f250000000800010000200020007fff6eff65fffc000124f34000777eefd573bf76000100008010022004088000020f000001febff77ebfc000300000200400001002000220f000000000020040080002000000feffd77bef6000120f300000000bff77effc000300000000400001000000220f0005defeef777fabc000011f = true := by decide +kernel
  have h55 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 49 50 0x3330007affdffb770000000110f10007fffdeff73fffc000114f0000200400001002000010007dff9ff776ffdc000020f0002f9f57ce23e7d4000100050608830541828000023f11100008010100202004000200077fe5eff03dff8000124f0000084010842108400030000f7bdef734ef78000121f3000000200400001000003000005ddfbf77f6fc000220f000000200400000000003000000ddfbf77fefc000220f0000000000400801000020000003dffb777fac000120f00000000040000100000300000001fbf77fef8000220f0007bffdef636f6b8000011f = true := by decide +kernel
  have h56 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 50 51 0x22255500068cfb4675233e8000100015300a98054c00000023f3440007dffbff776ffd8000010f200003ffbfff77bff8000114f00000f7bdef73def0000300001080210040108000221f2000000200400001080003000001dbfbf77fcf0000220f00073ffbef5778df8000011f = true := by decide +kernel
  have h57 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,31),(2,35)] 1 64873003565514752 0xe679a72d0900000 = true := by decide +kernel
  have h58 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,31),(2,35)] 64873003565514752 := Cheap.CC.cast (Cheap.CC.of h57) (by decide)
  have h59 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,31),(2,35)] 64873003565514752 0 71 0x2210000500001402000000020006aff5feb740000000120f2222230007fbf7fff67f800000114f23330007bef7fef75fe00000110f10007ffe7fff67ffe0000114f31150005fff6bff677ff0000114f21150007ff777fe67ffd0000114f0001002000000010000010006ffd7fbf77fef0000020f21155000410a608530429000010003ea51f5247a960000023f332111111525250007db17ed8776c70000013f0007ffb7ffe67ffe0000100000040000100010000024f31140003fef7ffd63ffb0000114f50000fff7fff66fff0000114f00000f73def73def0000300001084210040100000221f000000000100200400002000007f7fef75f7b0000120f000001f7bff77ebf0000300000200400001000000220f000000200400001000003000001d7fbf77fcf0000220f000000000100200400002000000f7fef75feb0000120f300000000040000100000300000017fbf77fed0000220f = true := by decide +kernel
  have h60 : Free.Cover 36 ([(23,51),(3,31),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h59)) h58
  have h61 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,31),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h60
  have h62 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 52 53 0x33300057feffdf700000000110f31150003ffaf7ff56ff80000114f31150007efebfdf57fbe0000114f10007ffeefff57ffe0000114f50007ffeffdf77ffa0000113f321520000000800040002000010006fee77f733fbc0000023f50007ffefffd77ffa0000113f3551155500004a4294a5214a00003000025294a5214a40000121f00000020000600000000300003fcffff17bfe0000124f000000a0048000100000300000f4ffb777eee0000220f0005ffaafd5772fe0000011f = true := by decide +kernel
  have h63 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 53 55 0x20007ff3ffff77ff00000114f0007ff9ffff77ff80000114f0007ffbf7fd77fe80000100000000002000100000023f0007ffbffbd77fe80000100000000002000100000023f20007ffbffff37ff80000114f20006ff1f79f36ff80000011f22110007ffdafff37ffc0000114f0000675032a019d4000010007988fcc5766280000023f10007ff9fffd37ffc0000100000000000400000000024f0007ffdfffe37ffc0000100000000000400000000024f10007ffdffff27ffc0000114f10003ffdffff33ffc0000114f5000058002b040560000030000279fd4f3729c0000124f300037fdefec637f80000011f = true := by decide +kernel
  have h64 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 55 56 0x7ff7fbfb77fd00000100000000004000200000023f0007ff7fefb77fd00000100000000004000200000023f211250004000200010000000030003f37df9f67cf00000023f0007ff7ffeb77fd00000100000000004000200000023f0001096884344250000010006f6177b433da00000023f20007ff7fffb77fd00000113f10007ff7fffe37ff00000114f10001ff7fffe75ff00000114f00000000100200400000200000f7feff57eb00000120f0000002004000000000030000005ffbf77fe00000220f0007ff7faa335ee00000011f = true := by decide +kernel
  have h65 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 56 57 0x30006feffffd760000000114f231150006f6ffdfd77b000000114f1110007feedffd73fe00000114f0007fefbffd77fe00000100000000002000000000024f0000020000000100000010007fcffbff77ee00000020f0002004000010020000010005febff7f67fc00000020f000336f59b524da0000010004c80a648532400000023f10007feffffd57fe00000114f510001c000380007000000300023ebfc7d738e00000124f331114100005ef7bde773c00000111f0006d6ebb7d537e00000011f = true := by decide +kernel
  have h66 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 57 58 0x1110007f5f7feb77fc00000114f150002812c409620400000100057cd2be615f000000023f0007fdffbef77f400000100000000010000800000023f22000088dc446622000000100075523ab9155c00000023f11500061cb30a510700000010001614cb1a658c00000023f1110007fd7fffa67fc00000114f311113550003bdef7bd637800000111f0000401084210840000020001bdef7bd657800000121f0007fdf6abf61fc00000011f = true := by decide +kernel
  have h67 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,58),(3,31),(2,35)] 1 32547026273151483904 0x1c3ae43f4328000000 = true := by decide +kernel
  have h68 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,58),(3,31),(2,35)] 32547026273151483904 := Cheap.CC.cast (Cheap.CC.of h67) (by decide)
  have h69 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,58),(3,31),(2,35)] 32547026273151483904 0 71 0x30003fbffff7700000000114f30005fbffff7740000000114f11100069bfed77758000000100010001008024000000024f10007ebffff777e000000114f10007f3ffff777f000000114f2211115550006bbbed7775a800000114f10007fbefff777f800000114f150007fbfefdf77e800000113f110001b8145c026e0000001000643e323f111800000023f0000010000040080000010007faffdff37f000000020f0007fbffedf77e800000100000000020001000000023f10007fbfff7777f800000114f150007fbfff9f77e800000113f000120202404048000003000050010a8021000000200068bded1715a000000134f3111111500060905c1203800000030001623a2cc645800000224f10000001200820000000030003fbadff753f800000124f00000021084210800000300007bdef7b567000000121f000021294a5210800000300001ad6b5a56b000000121f000008244784088000003000003dbb87376000000124f = true := by decide +kernel
  have h70 : Free.Cover 36 ([(23,58),(3,31),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h69)) h68
  have h71 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,31),(2,35)]) (mask := 0) (j := 58) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h70
  have h72 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 59 61 0x10005effffdf740000000114f1500076defb6f75a000000100008200410020000000023f110001010000804000000010006eebf7f573e000000023f10007effffdf37e000000114f0005efef7ff37e000000011f210007d7fffef77c000000114f110007f3fffe777f000000114f1110007f77dfef73f000000114f0007f7effbf77d000000100000000040002000000023f251112000775bfbed75f000000013f110007f77ffee77f000000114f3311111550001e7ff3cf567000000114f1150001f7ff7ef74f000000114f0003d36fbfe55f000000011f = true := by decide +kernel
  have h73 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 61 63 0x110007b7bff7f778000000114f20002132c09960000000010005acd2f66178000000023f20007b7fcffe778000000011f10007ddfffbf77c000000114f10007df7ffbf77c000000114f10007dfeffbf77c000000114f1150000c0e8607630000000100061f131f810c000000023f2120007dfffefe774000000113f0000040004800000000030000dbfffb776c000000124f0007dd6affe76c000000011f = true := by decide +kernel
  have h74 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 63 65 0x110006dfffdbf760000000114f10006f7ffdff760000000114f110006fff3dff760000000114f0006f7ff5ef760000000100000800210000000000024f0006fffed7f740000000100000001200020000000024f10006fffddfb720000000100000002000040000000024f0006d7f777b760000000011f211115500036845b46250000000100000738039400000000023f51112000775fbfaf570000000013f00077fffbdf750000000100000000400020000000023f100077fffefd770000000114f100077fffeff570000000114f00077f7bfdd570000000011f = true := by decide +kernel
  have h75 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,31),(2,35)] 0 65 71 0x1111110003daf7bde700000000111f0003bfdf77f700000000100004000880000000000024f0003fffcfff600000000100000002000100000000023f0003fffdeff600000000100000002000100000000023f1121100039dffcef700000000013f10003ffff7ff500000000114f0003fbdeeef500000000011f1110005bfdfbff340000000114f0005efdfbff340000000100000020400400000000024f10005ffeefff740000000113f1100051c888e454000000010000e275713200000000023f10005fffeeff740000000113f10005ffffbbf740000000114f0005ffdfbf7340000000100000020400400000000024f1110001fbffbf7700000000114f0005afedeb7700000000011f = true := by decide +kernel
  have h76 : Free.Cover 36 ([(3,31),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app ((h5).app ((h10).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app (((Cheap.HC.of h19)).app ((h25).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app ((h36).app (((Cheap.HC.of h37)).app (((Cheap.HC.of h38)).app (((Cheap.HC.of h39)).app (((Cheap.HC.of h40)).app (((Cheap.HC.of h41)).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app (((Cheap.HC.of h44)).app (((Cheap.HC.of h45)).app (((Cheap.HC.of h46)).app (((Cheap.HC.of h47)).app (((Cheap.HC.of h48)).app (((Cheap.HC.of h49)).app (((Cheap.HC.of h50)).app (((Cheap.HC.of h51)).app (((Cheap.HC.of h52)).app (((Cheap.HC.of h53)).app (((Cheap.HC.of h54)).app (((Cheap.HC.of h55)).app (((Cheap.HC.of h56)).app ((h61).app (((Cheap.HC.of h62)).app (((Cheap.HC.of h63)).app (((Cheap.HC.of h64)).app (((Cheap.HC.of h65)).app (((Cheap.HC.of h66)).app ((h71).app (((Cheap.HC.of h72)).app (((Cheap.HC.of h73)).app (((Cheap.HC.of h74)).app ((Cheap.HC.of h75)))))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,31),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h76
  exact h76

theorem seed31 : checkOwnerSeed 36 31 = true :=
  Free.cover_seed r36 (by decide) top31

set_option maxHeartbeats 0 in
abbrev top32 : Free.Cover 36 (Cert.seedSt 36 32) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 0 2 0x111000000000006ffcffff8114f1121000000000000220011001000000000016d5bf6add023f1000000000006844342a110000000000107ab8bd5c023f100000000000204a182701000000000014fb1a7d8d023f000000000016fffbfffd113f211120000000000127ff9bffc013f11000000000016ffc6bff8100000000000000310004024f11000000000016ffebffbd114f000000000006f6b9bfbd011f111000000000002ff77ffee114f10000000000067ff7fffe114f000000000006bf77ffee100000000000000880010024f000000000006fb77ffee100000000000000880010024f0000000000009614cb4a1000000000006696b34b4023f0000000000008040402210000000000067fbbbfdc023f1100000000000051f008f81000000000006ae07d702023f111000000000006fef7ffce114f0000000000023b7bdfee011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 2 3 0x26ef5dffeb100000000001000a20010024f1000000000036feffdffb010f000000000006614330e110000000000309e3ccf1a023f1000000000036ffcffffb114f000000000000100408021000000000036effb77f9023f11000000000036ffdfdbfb114f000000000036ee6f7bfb011f = true := by decide +kernel
  have h3 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,32),(2,35)] 0 0 23 0x1132000000000074ffefff77011f2112000000000036dff7fbf6014f2000000000056fffbfff7014f11211000000000072fdff7fb7014f11121000000000056fefff7f7011f11112000000000076fbbfddf6011f13100000000003421a10d002000000000040de4ef277021f300000000006613709b842000000000010ec876433021f11111111110000000000602048240130000000000049ea193d4224f31111000000000066bf7dfbe7011f13000000000036b3f59fa020000000000004c026013021f11000000000016f7ffbff5011f1113000000000006fb7fdbf6011f = true := by decide +kernel
  have h4 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,32),(2,35)] 0 23 71 0x14000000000036fff7ffb0211f33114111430000000000465f72fb94211f1113000000000066ff77fbb6011f13000000000072ffdffef7011f1140000000000767ffbffd7011f412000000000076affdfff5015f0000000000025413a09520000000000748bec5f62021f10000000000665772fb972000000000010a08d0460021f121000000000036fdffeff7011f2123000000000056fef7f7b7011f21123000000000002005002802000000000064f72fb975021f = true := by decide +kernel
  have h5 : Free.Cover 36 ([(23,3),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h3)).app ((Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (st := [(23,3),(3,32),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h6 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 3) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h5
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 4 5 0x10000000000b6ff7fffe8114f1110000000000e6ff5fffea114f10000000000f6bf7fffef114f410000000000b6ff9fffef113f0000000000b6ffddffef100000000004000200000023f5110000000000f4ff7fafef114f0000000000a6bfbdefef011f = true := by decide +kernel
  have h8 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,5),(3,32),(2,35)] 1 988035610319 0xe60b82f6cf0 = true := by decide +kernel
  have h9 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,5),(3,32),(2,35)] 988035610319 := Cheap.CC.cast (Cheap.CC.of h8) (by decide)
  have h10 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,5),(3,32),(2,35)] 988035610319 0 71 0x3000000000080180300402000000000036e7fcff80120f0000000000400d08018030000000001a6f2f7fe5e124f11111100000000010063a00c5430000000000100043000820000000000e40c1c8183134f1110000000001e6be7ddfcf100000000000000802010024f21000000000176dfbfffdf113f1100000000000429029c8110000000001f2c6f9635c023f41000000000176fbbfffdf113f1000000000176ffbfffdf113f220000000000008200410020000000001b67ddfbecf023f1000000000060002000182000000000196ffcf7fc7023f0000000000004000010010000000001f6bff7fedf020f4112000000000176ffbb7fdd013f000000000176ffbeffdf100000000008000400000023f4111113000000000160f5b4f2da100000000001202090104023f10000000001f6fefffedf114f111110000000000b6f2f7fe4e100000000004000000101024f = true := by decide +kernel
  have h11 : Free.Cover 36 ([(23,5),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h10)) h9
  have h12 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 5) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h11
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 6 8 0x1150000000007f2faffff5f114f21110000000007f65bfffb7f114f210000000007f6fbf7ff7f114f10000000007f6fbfffd7f114f20000000007f07fe7fd7d011f30000000003f4fdffffbf114f0000000002f6fb7fffbf100000000010000800000023f20000000002108421080230000000001e67bded7bd121f1110000000003e6fdfdfdbf114f20000000003f4fbf7ddbe011f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 8 10 0x211000000001fd6cffbfdff114f20000000000408000401020000000014a41a528d291000000000b12658d30c6033f410000000017f6fbfdfdff113f1000000001ff6efffedff114f2000000001ff6df9dedf7011f11000000000fe6f7ffdefe114f21000000000040000800012000000000fb4f7f7fefe124f22000000000400820040002000000000bb67ddfbeef023f43000000000df6bff7feff010f111000000000fe6f7fdeeff114f111000000000ff6f3fffc7f114f10000000003f6f7fffebf114f2000000000fe0ffd7ecbe011f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 10 11 0x410000000037d6ffdffbfc110f11000000003fe6dfffdbfe114f4411133000000001ef6bdef7bde111f2000000002ff6f7fbfbff100000000100008000000023f41000000002ff6f7fefbff113f1000000003ff6dfffdbff114f10000000007f6dffffb7f114f000000003fc6bf7adb7f011f = true := by decide +kernel
  have h16 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,11),(3,32),(2,35)] 1 69349338523124 0x3f12a6b025f40 = true := by decide +kernel
  have h17 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,11),(3,32),(2,35)] 69349338523124 := Cheap.CC.cast (Cheap.CC.of h16) (by decide)
  have h18 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,11),(3,32),(2,35)] 69349338523124 0 71 0x8000220000030000000037f6fddff000220f000000001002004000002000000006f74ffbff7f0120f000000001002004000002000000006fb4ffbff7f8120f0000000008000220040030000000077d6fddff3fc220f4113000000007bf2bf7ff7ef114f000000007bf6bf7ff7ef100000000040000800010024f4000000005ff6effff7ff113f1000000006ff4f7bff7fe100000000100200000001020f0000000052302818148c1000000002dc6d6e7e373023f433000000006ff4ffbff7fe010f111000000007ff2bff777ff114f000000006bf47fabf5fe100000000140280500201020f4112000000006ff6bdfdf7bf114f41000000005ff6effef7ff113f4113000000007df6bfbf77f7114f000000004210842100422000000003de67bdeb7bd121f2000000001202404800012000000006df4bfb7e6fe120f1000000001ff6bffff5ff114f222 = true := by decide +kernel
  have h19 : Free.Cover 36 ([(23,11),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h18)) h17
  have h20 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 11) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h19
  have h21 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 12 14 0x400001000000200000000bff6feffc000120f2100000000c0100100400c2000000013fc6fcff9ff0120f00000001fff6f7ffdfff114f41000000019ff2fa7fcff9100000000200401001006020f4300000001bff6feffdffb010f0000000069c034a09a701000000019636cb1f458f023f00000001fff6ffff5fff114f1100000000fff4ffff8fff114f000000007ff6ffffd7ff114f2200000000ff56f2bf47be011f000000009ff6feffcc00300000000400001002000220f00000000200408810020200000000dfb2f77eefd8120f200000000fff67effefff100000000000080000000024f00000000020040000100100000000fdf6bff7eeff020f44111133000000007bd6f7bdcf7b111f2200000000dfb6fcf7cf9f011f = true := by decide +kernel
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 14 15 0x280500a0100002000000007fa6f5fea000120f340000000008000020000030000000080100200000020000000367e6fddfba00130f1400000000220004400080200000003dcf4fbbf9f60124f30000000280400a0100202000000017fa6f5febfd6120f2200000002448022409120100000001ab76d5bf2adf023f4313000000037fe6fdfbbff7110f4343000000007fe6fdffaff7110f44113000000000082001000022000000007b54ff6bb7ed124f21000000000014ffffbffd114f00000002cee6f7fba5fd011f = true := by decide +kernel
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 15 17 0xfd3f6efcefb80200000000280010300400120f0000000200400800002020000000dffb2f7feffdf120f0000000400020000000020000000bfff4dffeffff123f00000000d390694834e410000000f2c669636cb1b023f0000000bfff4ffdeffff100000004000200000000023f20000000ffbf2df5efff7011f2100000001002000000000200000006fed6fbff7fe0120f1000000018030040040182000000067f86f9ff3fe0120f00000007fff2ffff7fff114f00000007ffd2dffb7fff100000000002400040000024f200000004000480001000300000003fff27ffd6fff124f100000003fff2ffff3fff114f200000007fcb2cffd3ffb011f = true := by decide +kernel
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 17 18 0x1f3ff6fefdd000300000000400001002000220f0000000000000824040030000001ff7f6f7d9fb00220f0000000400001000004020000001bff76effdffb0120f30000001bc770af1de3bc100000004388610e01c42020f220000001511028885444210000000aeaf47578babd023f410000000440001000204420000001bbf76eedddfbb120f000000008420084010843000000037bd6f7bdaf7b121f511300000001fbe6ff7ddfef114f4300000000020050080040200000000fd76aff5eebf120f333000000000076effdffaf110f20000001f7776bddd8fee011f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 18 19 0x30000000008000022040030000003fe7f6f7d9fa00220f400000000010020000080200000037fed6dffbff7c120f443000000000100220040803000000377ee6ddfbbf76120f31300000008210400001002200000037def25f7bef7d120f530000000042002100108020000002fbdf69efbef7d123f400000037fef6ddfbff7f100000000010020000080020f43300000007fef6dffb7f7f110f00000000030060080180300000000fcf69ff3ee7f120f22220000003fefc63dfb6ccf011f = true := by decide +kernel
  have h26 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,32),(2,35)] 1 10649048580251648 0x25d540d5d260000 = true := by decide +kernel
  have h27 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,32),(2,35)] 10649048580251648 := Cheap.CC.cast (Cheap.CC.of h26) (by decide)
  have h28 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,32),(2,35)] 10649048580251648 0 54 0x2004000000020000006ffdf6bff60000120f400000040101000200000300000037e7e6ffd70000220f0000007dbff6fef7c000300000000400001000000220f30000004400440020040030000003bf7b2ffd7fb00220f30000001200404801000020000006dfdb6b7f6fec0120f0000001002004000010020000006ffd76bff7fef0120f0000001202404801012020000006dfd96b7f6fedc120f43000000300200c010020030000004ff9e63fe7fcfe120f44330000006ffdf2bff7feff110f430000001080104200400820000006f7de4bdf7bef7120f40000006ffdf69ff7feff100000010000040000100020f430000006fddf2b777eefd100000000220440801100020f40000001200404801012020000006dfdb6b5f6fedf120f44000000100400c010030020000004ff9f63fc7fcff120f40000000002004000010020000002ffdf6bff3feff120f0000000002004000010020000000ffdf6bff6feff120f4300000000200440801002200000007ddf2bf776efd120f33300000000fdf6bff7eeff110f2333000000003df6bff7faff110f222223130000000000b6fff7dfee114f2222 = true := by decide +kernel
  have h29 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,32),(2,35)] 10649048580251648 54 71 0x1002004000000030000002ffdf6bff00000120f = true := by decide +kernel
  have h30 : Free.Cover 36 ([(23,19),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h28)).app ((Cheap.HC.of h29))) h27
  have h31 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h30
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 20 21 0x23000000200400800002002000000dfebf67feffc00120f000000200400800002002000000dffbd67feffdfc120f4000000000400800002002000000dffbf47feffdff120f42000000240080000202402000000dbfb766fedfdbf120f43000000202004808010023000000dfdbf27b6fedfd120f400000000100200000000300000080040080400a0120000005febf47eaff5fe130f0000002004008000020020000005ffbf67fe7fdff120f22000000ff8fd47ae7fe7f011f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 21 22 0x1f7bff6fedf0000300000000400001000000220f2430000008010020040080020000013fe7f4ff9ff300120f2413000000004000000020042000001bfb7f2fedfdbfb120f53000000408010020040083000001bf77e4fddfbbf7120f423000001bff7f6bfdffbff110f22000001f777f0bfdffefe011f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 22 23 0x8010020000000020000027feff4ffa00000120f0000008010020000000020000035feff4ffbc0000120f000000400800022000003000003bef7f6fd9fe000220f0000004008004c2644003000003bfe7f6b399ba00220f4300000080110220040080200000377eed4dfbbf77c120f0000008000000200480030000000090100000000920000037f6fe4fdbfb7f6130f0000008010020000080120000037feff47fbff7fe120f13200000008110220000800200000017eef4dfb9f77e120f230000000001f6ffbfffd7114f2000002deefd47fbdfdde011f = true := by decide +kernel
  have h35 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 23 24 0x440844002000003000006bbf7b2ff400000220f000005fdbff6fe7fc000300000200400001000000220f4000000002004000010003000006ffd7f2ff7fef00120f0000018030060040180020000067fcdf0ff3fe7c0120f242433000006ffdff27f7feffd110f42000000402004002014023000006bfd7f2bf5febfd120f4423000000102004400001022000006efddf2be77eefd120f2222000006fdf5e63e7fdb7e011f = true := by decide +kernel
  have h36 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 24 25 0x5ffbff6fe000000300000200400000000000220f00000dfbbff6feff8000300000200400000000000220f00000200400000002000200000dfebff6feffc000120f00000dffbff6feffd800300000200000000002000220f00000300600400803000200000cff9df2fe7fcfc0120f2300000200410020040084200000df7bed6defbdf78120f300000ddfbbf65eefddfb100000220440080102004020f43300000007bff6feff5ffb110f3413200000001f3f6fe7fdfcf114f330000000037f6fedfd3fb100000000080000200404020f000000000400801020042000000001bf67eefddfb120f2000007fabdd6deff55fb011f = true := by decide +kernel
  have h37 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 25 26 0x40080000000000300000fbff7f6fc000000220f000000400800000000003000017bff7f6fd000000220f00001df7bff6fcff0000300000200400001000000220f400000480901200400800200001b7f67e4fdbfb700120f00000020100400008040200001fdfefb2fdff7fb8124f300000400801000000008200001bff7fe4fdffbff7120f400001b7f6fe4bdbfb7f6100000480801200404809020f22000000008210400840082000000007de6bdf7aef7120f2000000000010000040082000000000fe6fdffbef7120f2000007f7f7b4bdffacfb011f = true := by decide +kernel
  have h38 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 26 27 0x20002400000000003000017ffdbf6fb000000124f500003fedfff6fbfe0000213f240000008110220000880030000377eafd4fbbf7000120f000008010020000080003000037fedfd6fbff7c00120f222222000037ef9f76fbefdf76011f = true := by decide +kernel
  have h39 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,32),(2,35)] 1 8958185519425195509 0x7c51de4475630df50 = true := by decide +kernel
  have h40 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,32),(2,35)] 8958185519425195509 := Cheap.CC.cast (Cheap.CC.of h39) (by decide)
  have h41 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,32),(2,35)] 8958185519425195509 0 55 0x4000480001000000300003fdfb7f6f6fc0000124f100007ff7bff6f7ff0000114f00004210842000420000300003deb7bd6f7bd8000121f00004210842000420000300003ded7bd6f7bdc000121f00001002004000010000200006ffddfb6f7fefc00120f5330000304600c010220420300004fb9f636e7dcfb80120f200001002000000010020200006fbdf736f7defbd0100000000084000200400030f00001002004000010020200006ffdff96f7feffdc120f23300001200404001012000200006dfdbfa6f6fedfda120f1511300007fff3ff4e7fffcff114f4543300006ffdffb677feffdf110f300001002004000010000200000ffdffb6f5feffdf120f4433000007fdffb6f77effdf110f2243330000003dffb6f7faffdf110f2433300000001ffb6f7febfdf110f200000000024040090000200000000fdb6b7f6eedf100000000000000000120030f22111000000000016b7fff6fd114f = true := by decide +kernel
  have h42 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,32),(2,35)] 8958185519425195509 55 71 0x100007dffbff6f7c00000114f00000200404000000000300007cffbfb6f7e00000124f00002d6b5ad6b5a00000300001004210042100000200004210842000400000031f = true := by decide +kernel
  have h43 : Free.Cover 36 ([(23,27),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h41)).app ((Cheap.HC.of h42))) h40
  have h44 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 27) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h43
  have h45 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 28 29 0x510000f7bf7ff6ef000000114f155115530000e739ce728ce00000300000802108421080000121f0000ef79def6adef4000300001084210042108000121f0000200400800002000030000dffbfb76effdff80120f330000300600400803000020000cff9fd36e7fcff80120f223330000dffbff36effdffb8110f23330000020440000102000420000ddfbbf56eefddfb8120f5523300004004000020060080200009ff3fe72cff9ff3f120f50000000400800002004020000dffbff766ffdffbf120f2222220000f7bdf9926fde79fb011f = true := by decide +kernel
  have h46 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 29 30 0x100017ffefff6d0000000114f151130001fb76ff76dfe00000114f50001402805000014000020000bfd7daf65febfc00120f30001e97d2ba4d4be9700300001682d0520b416800120f223330001bff7feb6dffbff78110f552200000008010000040080200003fb7f6f6dbdbfb7f120f444000000000400801402802000001d7faf65fcbfd7f120f2221111000000000036dff7fbf6114f00017f7fdbb6dbdee7f7011f = true := by decide +kernel
  have h47 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 30 31 0x110002fffddff6a0000000114f10003bffdfff6b8000000114f10003dffdfff6bc000000114f0000040200800000000030003f3fdff76bf000000124f10000202204240080000030003de9dfbd2bf600000124f5513515340001ef79def6bdef4000111f2340000a010008010020100200035febf576aff5fe00120f23332000007effdf6bf77feff110f3300000018010020040180200000007fcf69ff1fe7f120f233300000000fdf6bff7eeff110f1110000000000f6bbfff76f114f000296fdf7f6bd7dafef011f = true := by decide +kernel
  have h48 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,31),(3,32),(2,35)] 1 146817330140767055830 0x7f57fefe437abefd60 = true := by decide +kernel
  have h49 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,31),(3,32),(2,35)] 146817330140767055830 := Cheap.CC.cast (Cheap.CC.of h48) (by decide)
  have h50 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,31),(3,32),(2,35)] 146817330140767055830 0 71 0x1110007f7fafff65f000000114f210000040000800010000020007fb7bff767fe00000124f22330001002001002004020020006bfd7eaf65febfc00120f20001002000000010020030006ffdffbe67feffdfe120f110007fffbfff47fffefff114f31000200200c000030060030000ff9ff3f63fcff9ff120f400000020000000100200200007fdffbf677effdff120f32000003fbfff67fbfefff114f432000000dffbf67feffdff110f410000003bfff67ffbefff114f31200000000fef67fdfeffb114f23110000000000567ffbeff7114f10000000000067fffeffe114f = true := by decide +kernel
  have h51 : Free.Cover 36 ([(23,31),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h50)) h49
  have h52 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 31) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h51
  have h53 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 32 33 0x0 = true := by decide +kernel
  have h54 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,33),(3,32),(2,35)] 1 119291276510574341495 0x6777fbff43faeed770 = true := by decide +kernel
  have h55 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,33),(3,32),(2,35)] 119291276510574341495 := Cheap.CC.cast (Cheap.CC.of h54) (by decide)
  have h56 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,33),(3,32),(2,35)] 119291276510574341495 0 71 0x1110005ffefbff400000000114f1000effeffff4e0000000114f111000d7fefbff4f0000000114f1000ff7effff4ff000000114f1000fff6ffff4fff00000114f3543000440081100004000002000bbf77aef4dfbbf000120f30004008010000000080120003ff7feff47fbff7fe120f320000100210400841082030003ef7defb4b7bef7de120f3220000000410801000004120000037bef74efbdf7be120f3200000000d0100140200d20000007f2fe4fcaf97f2100000000000002004000030f10000000ffff4fffebfff114f100000000fff4ffffafff114f31110000000017f4feffbddf114f4131000000000774ffefbf7d114f11000000000074fffebff7114f = true := by decide +kernel
  have h57 : Free.Cover 36 ([(23,33),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h56)) h55
  have h58 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 33) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h57
  have h59 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 34 36 0x1000fefdffff2fe000000114f1111000bf7df7ff2ef000000114f1000ffddffff2ffc00000114f30008010020000000000020007fefedff2ff7fe000120f240008010020000000100020007feffddf2ff7fefc0120f340008410820002080100020007bef7def2df7bef60120f30008010020000000100220007feffdff0ff7feffd120f00000100200000801002200007effdff2f77feffd120f433000001000040080110223000002fddfb2f73eefdd120f2413200000003eff2fdff3fbf114f111000000000ff2dfff7aff114f111000000000010ffff3ffd114f000fe5fe7cf0f79fbefd011f = true := by decide +kernel
  have h60 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 36 37 0x11000020800c00000000002000f9f5ff3e2f8000000124f11000ff777ffe6ff000000114f13000fff6fffe6fffc0000114f400000600c000030000002000ff9fd3fe6fcff8000120f2000004008040020140203000febfd7f26f5febfd0100000002000008000000030f3300000600c0000100200c2000ff9ff3fe4fcff9ff2120f320000040000000200000820003fbff7fe6bdffbff6120f3220000240480800000004820000dbfb7f66edfdbfb6120f241100000007ffe6fffcdffe114f000000000040000a00002000000003fa6fff5fbfe124f4112000000001ee6ffddfdfa114f000fb7edff64af7ef9fe011f = true := by decide +kernel
  have h61 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 37 38 0x200084210840000000000300073def7bd6f0000000121f3000feeffffd6fe000000114f333000ff6feffd6fbe00000110f1354000df7baf7d6fbdf0000100020841000000000000020f3244000ff7fefdd6fbff7fc0110f0000080100000400801020001f7feffd6dbff7fec120f0000080300400c0180302000007fcff96f2fe7fcc120f00000001000004008010200000002ffd6fbff3fec120f3111000000003fd6f7fbf6fc114f0000000000000500a01420000000003d6faff5fa8120f1000000000000040000802000000000056fbfbff74124f00076efbfdd6deffb7b4011f = true := by decide +kernel
  have h62 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 38 39 0x1000efdffffb6e0000000114f31000ff5bfffb6ff000000114f4000012024000080100002000fedf5bfb6f6fe0000120f2334000feffddfb6f7fefc00110f225444000050080100000100002000faff5fcb6d7faff40120f3200000040080000200800300001fb7f7b6fddff3f8220f410000000040000100202020000000dbfb6f6fedfd8120f00000000f7b6fddfe3f8200000000080002200c00120f000000000400881102202000000000bb677eefcd8120f40000000007b6f7feff58100000000000008000020020f000ef7f7d5b6fdfeee78011f = true := by decide +kernel
  have h63 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 39 40 0x222224000020040000100200002000fdffbfd76effdff80120f2000020000000100200402000fdffbfe76effdffa0120f34000000040000100200002000fdffbff56effdffb0120f4000024048010120040403000fdbfb7f64edfdbfb0120f30000200000001002004020003dffbff76affdffb0120f340000200404008012020020000dfdbfb766fedfdb0120f300002200400011022040200005dfbbf76e6fddfb0120f300002000000010020040200001ffbff76ebfdffb0120f00000004000010020040200001ffbff76edfdffb0120f00000204400010022040200000dfbbf76eefddfb0120f00000004000010020040200000003ff76effd7fb0120f00000000100210420840200000003ef74efbdb7b0120f2000000000100300600402000000000676cff9ff30120f000cffe7bc54a0ff1f70011f = true := by decide +kernel
  have h64 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 40 41 0x2000ff7fffef6ff000000114f222233344000fbff7fed6dffbff60110f34440000600c0080100000402000f9ff3fe74cff9ff20120f2000000080000200400802000000f7fef6dfebff60120f000000008420084210803000000037ad6f7bdaf60221f300000000000020000080200000001fef6dffbdf60120f000bf7db3ed4f7ef9fe0011f = true := by decide +kernel
  have h65 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 41 42 0x23000deffffdf6c0000000114f222300000010000000080100200007feffdf6b7f7fec0120f20000009010024008010020000036fedf4bfb7f6c0120f10000000000000008010020000000ffdf6bff6fec0120f2100000000000000080100200000003fdf6bff7bec0120f00000000401084210840200000001bde67bded780121f000000000004408810002000000000df2bf77eec0120f0005ff3ffdf6e7be1ec0011f = true := by decide +kernel
  have h66 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 42 43 0x21000ef3df7be67d000000100010420001082000000020f2000100200100a00000002000ebf57faf65fe00000100004008000000100000030f34000102004000811002002000efddfbbf27eefdd80120f340001f9f7bbf6deffdf80300000600400001000000220f00000020000080100200200000fdffbf67eeffd80120f0000000fbbf6fefedf80300000000400001002000220f000000000000801002003000000003bf67feff980120f000000000010821042003000000000be67defbc80120f000df37ffbf2defefa80011f = true := by decide +kernel
  have h67 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,32),(2,35)] 1 6143386721313536 0x15d360af3de3000 = true := by decide +kernel
  have h68 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,32),(2,35)] 6143386721313536 := Cheap.CC.cast (Cheap.CC.of h67) (by decide)
  have h69 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,32),(2,35)] 6143386721313536 0 71 0x222222222222222223334440000010000040000100020005febfd7f2ff5fe800120f33354000000020040080100002000defbdf3b6f7defb00120f3000a0040200400a0140030005febfd772ff5feb00120f33244000002004000010000002000dfdbfb7e6fedfdb00120f3000004008000020040002000dfbbf77e2fddfbb00100020000001000200400030f3342000dffbff7f4ffdffb00110f3320000404811022064080030001bf37e6f49f9bf300120f3420000ffbff7f6efdffb00110f334000007bff7f6ff5ffb00110f000000400000002004003000003bff7f6ff9ffb00120f0000000400440020040030000001bf7b2ffddfb00220f00000000b7f6feffcf00300000000400001002000220f0000000000000020040030000000077f6ffdff300120f10000000020001000000030000000017f6efcffb00200000000000000100000030f = true := by decide +kernel
  have h70 : Free.Cover 36 ([(23,43),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h69)) h68
  have h71 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 43) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h70
  have h72 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 44 45 0x3113000f77dfeff2fd000000114f223334000bff5feff4ffbc0000110f35000400000002004000002000bff7faff4ffbff000120f4000408810002004008002000bf77ee7d4fbbf7600100000000002004000000030f000400800002004008002000bff7feef4ffbff600120f420004208400821000080020003df7bef746fbdf600120f00000080000200400800200003f7feff4fbbff600120f2000000400800022008003000003bfe7f6fd9ff200220f00000040080002200c003000000bfe7f6fdcff200220f20000000000020040080020000001feff4ffbdf600120f0000000000020040080020000000feff4ffbef600120f500000000010220400800200000003eef4dfbbb600120f0000000008000220040030000000067f6fddff200220f000ff1dfa6f67ba8b600011f = true := by decide +kernel
  have h73 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 45 46 0x230000010080140280000020007faff5fe2fd000000120f40008090000240000900020007f6fe9fd2fb7f6800100000001000004000000030f0007feffdef2ff7fec00100080100000400801000020f2420008410801040000100020007bef7dee2df7bec00120f33400020040080000a0040030001febfd7f2bf5fe800120f3000000079ff6feff5c00300000000400001002000220f00000000000400801000200000003dff2ff7fac00120f000000000004008010002000000001ff2ff7fe800120f0007fbff9ee6bff73800011f = true := by decide +kernel
  have h74 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 46 47 0x2353000400801000000000002000bf57faff4fe000000120f2333000000008010020060002000ff9fe3fe6fcff8000120f344000ffdffbbf6feffd800110f331150001a0140400d01a20002000e5dcbb9742ee5d800120f0000210802108421080030000def7bde66bdef000121f000005ffbff6fe7fd800300000200000001002000220f54000000400800000000003000000bfb7f6fecff800220f0000000fbff6fefed800300000000000001002000220f3400000007bff6feff5800310f500000000020041002000200000000bdf6bef7c800120f000ef7bebbf4ef6e6800011f = true := by decide +kernel
  have h75 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 47 48 0x3113000bafff77f6ee000000114f223344000ffbff6fe6fdffb000110f34000006004000030040002000ff9ff37e6fcff9000120f44000ff9ff3be6fcff9000100000600001003002000020f3000efbdf7bc67defb000100010020041082104000020f35000bffff7ff2effff000114f33440007fbff7fe67dffb000110f00000400001002004000200003bff7fe6f9ffb000120f00000dff3ff6feffd000300000200400000002000220f3000000401810000000003000001bf67e6ffd7f000220f000000003ff6feffc000300000000400001002000220f000fef6f63d27adfe000011f = true := by decide +kernel
  have h76 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 48 49 0x22243000ff7feffd6fb000000110f400000a0000200100a0002000ff5febfd6faff4000120f320000080080300400c0002000ff3fe7fc2f9ff2000120f20000080000200000800020007f7feffd67bff6000120f000006308c6218c620003000039ce7394e339c000121f2000f17febff27bbfe000011f = true := by decide +kernel
  have h77 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 49 50 0x21000fbffdfff6b8000000114f22222115000bffdd7ff6affc0000114f2000feffdefb6f7fec000100000000004008010000020f000080100000400800001000f7fedfdf6bff7c000020f1500025a812c4096a040001000da56cd2b6695b8000023f1311555000004080080001000003000f9bf5f366be6fc000124f000005fdbff6fe7fc000300000200400001000000220f00000000084400200000300000001f7b2ffdf8000220f0007a1ddece6ff7f8000011f = true := by decide +kernel
  have h78 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 50 51 0x221000ffff9fff67fff8000114f1000fdffbf776effd8000100002000000010020000020f00077fbbbf94dfee8000100088040402220110000023f0008000000020001000020007fffbffd4fffe8000123f333115544000def7bdef2bdef0000111f0007fffbfff67fff8000114f3150000020800408008000030003ddf3fbb63f778000124f00000040080002200000300000fbbf7f6fcdf8000220f000b7ff9f7923eff8000011f = true := by decide +kernel
  have h79 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,32),(2,35)] 1 104398784554991616 0x172e624346200000 = true := by decide +kernel
  have h80 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,32),(2,35)] 104398784554991616 := Cheap.CC.cast (Cheap.CC.of h79) (by decide)
  have h81 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,32),(2,35)] 104398784554991616 0 65 0x11000efff5fff6a0000000114f000f3ff7fef6d0000000100004000010020000000020f22222333000fbdf7fef6dfc00000110f000020000400008000002000fdf77fbf6ff700000124f000ffff3fff6ffff0000114f215000040004000200400002000fbdf6bef6defb0000120f0001000080004000000020000a5004280294000001000e5af72d7696bf0000033f000200400000002000001000dffb7f7f6ffdf0000020f344000fbff7fef6dffb0000010f000020040000100200001000fdff3ff76effd0000020f000f57f3eab67d5f000010000a804150082a00000024f3124000fbff7fee6dffb0000110f000000800010000200002000fff77ffe4fffd0000124f0007fff7fff67fff0000114f0003fff7fff6bfff0000114f00000000100002000000300007ff7eff6f5ff0000124f00001df7bff6fcff0000300000200400001000000220f00000df7bff6feff0000300000200400000000000220f000007e7fff6ff7b0000300000010000000040000223f000000f7bff6feef0000300000000400001000000120f00000077bff6fef70000300000000400001000000220f00000000110220400000200000037eef4dfbb0000120f00000000280010300000300000007d7f6efce0000220f = true := by decide +kernel
  have h82 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,32),(2,35)] 104398784554991616 65 71 0x222 = true := by decide +kernel
  have h83 : Free.Cover 36 ([(23,51),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h81)).app ((Cheap.HC.of h82))) h80
  have h84 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h83
  have h85 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 52 54 0x222155000258812c40962000001000da54ed2b669580000023f200001ddfbff6fcfc0000300000200400001000000220f000007cffff6ff780000300000010000000040000223f000000000400801000002000001dffbf67fcc0000120f0003ffdffef6f55c0000011f23000776efddf2bf000000100080100220440000000020f3114000ff7cffef4ffdc0000114f5000fffeffbf6fffa0000113f2000fffefffb4fffe0000100000000000200000000024f31000080008010420800002000f7bef7de4bdf60000120f00000004000280000000300003febfff47bfe0000124f000df7cffb34fbfe0000011f = true := by decide +kernel
  have h86 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 54 55 0x2211000ff7bdfff6bf000000114f15000ffdbdfff6bfc00000114f000108021084210800002000ef7b9ef72def00000121f000acdb466d2b368000010005320a99244c900000023f000002000000010000001000ffdbfbff6fef80000020f000fffbfdfd6ffe80000100000000002000100000023f31500052d3286904b4800001000a528d296694b00000023f34000ddfbbf776efd80000100002004008010000000020f321250005ebbaf5d47ae800001000a0005002280100000023f0000080210842108000030000f7bdef72cef00000121f5000007affff6ff780000313f000000000800002000003000000bff7f6ffc80000120f0007b5ba85f6ef680000011f = true := by decide +kernel
  have h87 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 55 56 0xfed7ffde6ff800000100001000021000400000024f000200400000002000001000dff3ff7f6ffd00000020f3332111112220006776b3bf49df00000013f1000fff7fffe4fff00000114f235115440000294a5294a520000030000c6318c6208c00000121f100007f7fffe6f7f00000114f000ffd7ff3f4c7f00000011f = true := by decide +kernel
  have h88 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 56 58 0x21000ff5ffffb6ff000000114f0000040000c0000000002000ff8ffff36ffc00000124f000ffdfbfef6ff400000100000000010000800000023f000ffdffdef6ff400000100000000010000800000023f2200000004408011000000200001dfbbf76ecc00000120f400000dffbff6fec00000110f000f74fbcff67cc00000011f2111000fd6fffbd6ff000000114f1000ffefbffd6ffe00000114f000ffeffbf76ffa00000100000000008000400000023f000200400000002000001000dfebff7f6ffc00000020f000420084200842000002000bdef7bde67bc00000121f0000041200a20000000030003faedff54bfe00000124f100007effffd6f7e00000114f00000000200400800000200001effdff2fd600000120f00000000200400800000200000effdff2fe600000120f5000006fdfff6ff600000213f000bf6fbb7e6b4600000011f = true := by decide +kernel
  have h89 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 58 59 0x2111000ff1ffff36ff000000114f1000ffaffff76ff800000114f000503a201d0408000001000af85d7e26bf000000023f0004e19250c0380000001000b1a6d8f36c7800000023f000ffbffedf6fe800000100000000020001000000023f511000ff3fffe72ff800000114f1000ffbffff74ff800000114f000001ffbff6fe000000300000200400001000000220f000df2ff4ff0ff000000011f = true := by decide +kernel
  have h90 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,59),(3,32),(2,35)] 0 0 51 0x225000f77fbffd6fe000000011f220002801400a0050000002000d37e9ff46fa000000021f1000012001004800000001000fe5ff6ff27f000000021f111000e63f35792fc00000020001940ca06403000000021f1130004043020800c00000010009f3cfde76f3000000021f111000440220100080000001000bb7ddfee6f7000000021f110003c29e14f027000000200043561eb0658000000021f310001010808400200000030002f2f7d7b6bd000000021f330001d3be9df4cf000000200002041420210000000021f50000f7bffff6ef000000314f000057f2ff96f400000030000200d006003000000021f313000000100080000000003000037e7ff36f9000000021f000000400800080000003000017bff7f6f5000000220f3 = true := by decide +kernel
  have h91 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,59),(3,32),(2,35)] 0 51 66 0x8045022800000000010005f3afdd76c0000000021f1000e63f35f92e0000000200009408a06400000000121f31000753be9df4e0000000200080440620210000000021f313000822c35612b000000020007853c29e048000000021f000242131090840000002000d95ecef6678000000021f3113000fc7fe7ff2fe000000011f10006013009804c00000020009f2cfd676b3000000021f10008004010009000000010007f5bfedf66f000000021f31131000ff4ffe7f63f000000011f12000004002800600000001000ff27fd3f69f000000021f112220009b04dc266130000002000447a23d10e8000000021f31000190848464230000002000e47727b92dc000000021f = true := by decide +kernel
  have h92 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,59),(3,32),(2,35)] 0 66 71 0x21130007f7ffbdb400000000111f000004202100000000001000bf3dfdef680000000021f = true := by decide +kernel
  have h93 : Free.Cover 36 ([(23,59),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h90)).app (((Cheap.HC.of h91)).app ((Cheap.HC.of h92)))) (Cheap.CC.zero (N := 36) (st := [(23,59),(3,32),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h94 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 59) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h93
  have h95 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 60 61 0x1000fedfffdf6fe000000114f000fefeff7f6fa000000100000000080004000000023f31000100400020400000002000aefbd7fd6be000000023f000a60cd206698000000100058f32cf9066000000023f000feffff776fa000000100000000080004000000023f11000fefbffdd6fe000000114f111111115000befe57df0ae000000114f0000000202004000000030001effdfdf69e000000124f00000dffbff6fc000000300000200400000000000220f000fedef6f52dc000000011f = true := by decide +kernel
  have h96 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 61 63 0x1000ebffff7f6e0000000114f000fbfdfdff6e8000000100000000200010000000023f000ea0755032a8000000100011f88afc450000000023f111000fbbfff736f8000000114f2111000fbfeff7f0f8000000114f000020000c0000000000300039ffff3f6b8000000124f000ebfddffa2b8000000011f11000f9ffff3f6f8000000114f1000fd7fffbf6fc000000114f15000fdf7feff6f4000000113f2000fdfff6ff6f4000000100000000100008000000023f1000fcffff9d6fc000000100001000020000000000024f111000fdefffbc6fc000000114f0000010004200000000030001defffbd6dc000000124f000f977e7fc6dc000000011f = true := by decide +kernel
  have h97 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 63 65 0x1110006ffefdff400000000114f1000efbffdff6e0000000114f150000e8807450200000001000e175f0ba680000000023f21000efffddff6e0000000114f0000000080004000000020004ad324690200000001000a52cd296680000000033f21000effffdfd6e0000000114f1000effffdfe6e0000000114f0006fbd5ef86e0000000011f11000e7ff7eff6e0000000114f2000f7ffdbff6d0000000100000000400020000000023f000f77ffeef6f0000000100000800010000000000024f1000f7bffee76f0000000100000400008000000000024f111000f7ffbefd670000000114f11100057fffaff670000000114f100037fffeff6b0000000114f000e7ff9eed630000000011f = true := by decide +kernel
  have h98 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 65 67 0x1000bdfff7ff680000000114f2000080084004000000001000b7fd7bfe280000000023f220000440022000000000020003bbfbddf480000000023f000bfffdfff680000000113f1000bffff5ff680000000114f1000bffff7bf680000000114f000bbfff76f680000000100004000880000000000024f10003ffff7ff600000000114f000bdfd9daf600000000011f000530c298604000000010008cf2d679680000000023f0005fff6bff6c0000000100080001400000000000024f20005703ab81440000000100088fc447e200000000023f2115000dfdeefef640000000013f21110001dfffbbf680000000114f000dffe6fe7680000000011f = true := by decide +kernel
  have h99 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,32),(2,35)] 0 0 64 0x113100077efbf7d600000000011f11120007bf7dfbe600000000011f10007dffefff600000000011f10002004000200000000030005f7bf37d600000000200000000c80000000000030f110007fdffeff600000000011f111110007b95dcbe600000000200004482241000000000021f1120003ffef7ff400000000014f00018084046000000000200067f73fb9600000000021f21111112000759facfd600000000011f11111120007fff7f7f600000000214f111123111110006bfb5fda600000000011f134110007bbfddfe600000000011f110007efff7ff200000000011f111111110007d3be9df400000000211f = true := by decide +kernel
  have h100 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,32),(2,35)] 0 64 71 0x31110003fbdfdef600000000011f0000921490a400000000200056deb6f5200000000021f1200066bf35f9200000000200009404a02400000000021f = true := by decide +kernel
  have h101 : Free.Cover 36 ([(23,67),(3,32),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h99)).app ((Cheap.HC.of h100))) (Cheap.CC.zero (N := 36) (st := [(23,67),(3,32),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h102 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,32),(2,35)]) (mask := 0) (j := 67) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h101
  have h103 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,32),(2,35)] 0 68 71 0x0 = true := by decide +kernel
  have h104 : Free.Cover 36 ([(3,32),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app ((h6).app (((Cheap.HC.of h7)).app ((h12).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app ((h20).app (((Cheap.HC.of h21)).app (((Cheap.HC.of h22)).app (((Cheap.HC.of h23)).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app ((h31).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app (((Cheap.HC.of h34)).app (((Cheap.HC.of h35)).app (((Cheap.HC.of h36)).app (((Cheap.HC.of h37)).app (((Cheap.HC.of h38)).app ((h44).app (((Cheap.HC.of h45)).app (((Cheap.HC.of h46)).app (((Cheap.HC.of h47)).app ((h52).app (((Cheap.HC.of h53)).app ((h58).app (((Cheap.HC.of h59)).app (((Cheap.HC.of h60)).app (((Cheap.HC.of h61)).app (((Cheap.HC.of h62)).app (((Cheap.HC.of h63)).app (((Cheap.HC.of h64)).app (((Cheap.HC.of h65)).app (((Cheap.HC.of h66)).app ((h71).app (((Cheap.HC.of h72)).app (((Cheap.HC.of h73)).app (((Cheap.HC.of h74)).app (((Cheap.HC.of h75)).app (((Cheap.HC.of h76)).app (((Cheap.HC.of h77)).app (((Cheap.HC.of h78)).app ((h84).app (((Cheap.HC.of h85)).app (((Cheap.HC.of h86)).app (((Cheap.HC.of h87)).app (((Cheap.HC.of h88)).app (((Cheap.HC.of h89)).app ((h94).app (((Cheap.HC.of h95)).app (((Cheap.HC.of h96)).app (((Cheap.HC.of h97)).app (((Cheap.HC.of h98)).app ((h102).app ((Cheap.HC.of h103))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,32),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h104
  exact h104

theorem seed32 : checkOwnerSeed 36 32 = true :=
  Free.cover_seed r36 (by decide) top32

set_option maxHeartbeats 0 in
abbrev top33 : Free.Cover 36 (Cert.seedSt 36 33) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 0 2 0x1000000000015dfeffffd114f1000000000015efeffffd114f2000000000015ffeffffd114f1000000000015fffb7ffd113f2000000000000010000042000000000015feffdff9020f1000000000015ffeffff9114f000000000015c7ef1ff9011f22000000000004100208002000000000001eefdf77e023f2000000000000a050502810000000000015fadafd6023f1000000000005fff7bffe114f21000000000005fff7fffa114f111000000000005dff7fbfc114f000000000005fafd9ff8011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 2 3 0x1000000000015ffdffff8114f211000000000025fbf7fffb113f000000000035fbd7ff7b100000000000004200080024f000000000035fbddff7b100000000000004200080024f00000000000505e202f11000000000030fa1d7d0a023f1000000000035ffdfdffb114f1000000000015ffdffff9114f000000000015ebf55ff9011f = true := by decide +kernel
  have h3 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,33),(2,35)] 0 0 27 0x121000000000035fdffeff7011f111000000000005300981442000000000070cfd67eb3021f12111123000000000074dbf6dfb6011f1111112000000000075fbffdff6011f1313134000000000055feaff577011f1113000000000075ffaffd77011f13113000000000075bfedff67011f312130000000000000c0060033000000000074b3f59fa4021f333120000000000757bfbdfd6011f3114000000000075bfedff67011f14000000000000008010013000000000011ff7feff4020f311130000000000057bfbdfd6011f = true := by decide +kernel
  have h4 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,33),(2,35)] 0 27 71 0x14000000000035ffefff70211f1000000000000000280103000000000055fbfd7fe4020f31111000000000045fe7ff3f6011f11000000000071ffdffef7011f000000000000000800402000000000074fff7ffb7021f211111000000000004420001b010000000000313dc9ee47021f11123000000000075bbfddfe6011f1113000000000075f7ffbff5011f = true := by decide +kernel
  have h5 : Free.Cover 36 ([(23,3),(3,33),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h3)).app ((Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (st := [(23,3),(3,33),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h6 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,33),(2,35)]) (mask := 0) (j := 3) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h5
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 4 6 0x10000000001b5feffffd8114f10000000001d5feffffdc114f0000000001800130000630000000000757ecfffd9124f210000000001f5fefff7df114f10000000001f5feffff9f114f10000000000f5feffffcf114f11000000000035fefeffdb114f0000000001957ffbf78b011f000000000084210842002000000000031def7bde8121f11110000000000f5bf5fbfeb114f000000000020001000082000000000015fd8fffc710000000000c000600020033f20000000000b5ffdfffef113f000000000075ff67ffed100000000008000900002024f220000000000000480024010000000000f1fb7dfdae023f1110000000000e5ff7dffaf114f1000000000005ff7fffee114f0000000000b5bdd5ffae011f = true := by decide +kernel
  have h8 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,6),(3,33),(2,35)] 1 2147870014618 0x1f417077c9a0 = true := by decide +kernel
  have h9 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,6),(3,33),(2,35)] 2147870014618 := Cheap.CC.cast (Cheap.CC.of h8) (by decide)
  have h10 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,6),(3,33),(2,35)] 2147870014618 0 71 0x80100200002000000000175effdff80120f111111000000000070240e4481300000000010402208004200000000028058d00b1a134f10000000003f57dffffbf114f10000000003f5bdffffbf114f0000000000110602208030000000003e4d9fddf3f124f10000000003f5f5ffffbf114f20000000002f5ff7fffbf113f110000000000d40a2a05351000000000221f515fa8a023f220000000001000480020020000000002b5fb5ffdaf023f410000000000a1024081281000000000254fd2f7e97023f0000000002004000010010000000001f5bff7febf020f111000000000045462223111000000000330b99d5c8e023f10000000003f5fdfffdbf114f4111113000000000375e5effcbd114f11111110000000001f5bd3ff787114f1000000000035fdffffbb114f11111000000000005fdd6ffba114f = true := by decide +kernel
  have h11 : Free.Cover 36 ([(23,6),(3,33),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h10)) h9
  have h12 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,33),(2,35)]) (mask := 0) (j := 6) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h11
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 7 9 0x200400800002000000000d75bff7fef0120f2000000000ff4f7ffdeff100000000000100002000024f51000000000bf5fd7ffeff113f51000000000040080004101000000000bb5f5dffaef023f000000000ff1f7f77eff100000000000408008000024f000000000f71f757feff011f1000000000100300400402000000000635cff9ff38100000000008000000000030f0000000005f5faffff7f100000000020001000000023f21120000000000042006100310000000007d0dfe96f74023f440000000006f5dffbff7f010f0000000005f5fefeff7f100000000020001000000023f1000000000080001000022000000000775fbeff77d124f1110000000007d5fbfbfe7f114f10000000001f5fbffff5f114f1000000000035fbffff7b114f0000000007b5fbeaf65b011f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 9 11 0x8010020000020000000017f4ffdff800120f21000000002fb5f5defbef100000000104008200010023f22000000000040002400121000000003eb5ff5bfbad023f000000000200400001001000000003df5bff7faff020f4411123000000001ef5bdef7bde111f1000000003ff5dfffbbff114f1112000000003df5dfbfebf7114f10000000003f5dffffbbf114f000000001fe5fd772bbf011f000000001000024008003000000000df5fdbff5c0220f11000000001fe5effefdfe114f2121000000000520c290614810000000018d53c6b9c35023f21000000001ff5efeffdff114f1000000000ff5effffcff114f000000001de5feaffcff011f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 11 12 0x44000000000000010020002000000002ff5febfd000120f340000000067f5ffbff700110f41000000000010020040082000000006fa5fdbfb7f0120f1000000007fd5bffff7fc114f1000000001000020000402000000006fe5bdfff7be124f11000000007ff4bffef7ff114f1000000007ff53ffff7ff114f220000000005c482e7417310000000072317918b48c023f22000000002004100200012000000005df1eefdf77e023f000000000540822441521000000007ab57d5bb6ad023f41113000000000080800140201000000005f556faeb7d7023f000000000200400001001000000007df5bff7f6ff020f41000000005ff5effdf7ff113f1000000000080001000022000000007f75bfefb7fd124f1110000000007f1bfff777f114f10000000001f5bffff7df114f2220000000037847a35b752011f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 12 13 0x100000000200400000000200000000dbf1ff7fef80120f100000000200400000000200000000def1ff7fefe0120f500000000200400810020200000000dfb1f77eefd8120f100000000fff53fffefff114f000000009400480025001000000006bf5b5ffcaff023f00000000400000002004100000000bff5feffcffb020f00000000bdf1deedef7e100000000420421020081023f111000000003ff47fffcbff114f200000000fab5bcefebf7011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 13 14 0x4400000001bef5feffdfe0110f00000000000000080100300000000420041000000200000001bd75bef7def0130f41000000013fe5f4ff9ff310000000040100200400c020f2510000000035a018d10d681000000014a55a52ed297023f000000017ff5bfefdfff100000000800040000000023f411300000001fef4ffdf9ffb114f21000000000035feffdffb110f200000001fe75f1ef9f7a011f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 14 15 0x10020000002000000037fe5fdffb000120f000000008090120200402000000037e65edfdbfa0120f00000003fff1bfff3fff100000000000400008000024f20000000298914849a6241000000016764b3b619db023f000000037fe5fddfbff7100000000801002000008020f41300000003fdf5ffbdbff7114f3000000008010020000002000000037fe5fdff3ff7120f000000000084210802102000000000f71def7bcef121f2000000037ef5b3dd3efd011f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 15 16 0x200000001202404801000200000006ded1fb7f6fe0120f400000000002004000010200000006ff55fbff7fe0120f00000007fff1bfff7fff100000000000400000000024f100000007fff1dfff7fff114f00000001082000200410200000006f7d4ebdf7bef100000000000104000000030f44300000006ffd5fbff7fef010f00000000400000002004100000007bff5feff5ffb020f00000004210042100421200000003def5bded7bde121f00000000440408800110300000003bbf1f77f3eef124f23000000000071ffff7ff7114f200000007fc758afd3ef3011f = true := by decide +kernel
  have h20 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 16 17 0x400800000020000000dffb5f7fec000120f4000000000000104c000030000000eeff5efb2e000220f000000001000104c080030000000fe7f5efb2f700220f4300000000100020e0000030000000fabf5df1ef780220f4130000000feff4fdfeffbf114f240000000bfff5ffbeffff113f444443111111323333000000039ce539ce739c111f513000000017ff5effeddff114f22220000000cf3f4dfbe5de6011f = true := by decide +kernel
  have h21 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 17 18 0x100000400000300000017eff5ffbd0000220f40000000020200050000030000001dcfd5ffadc000220f0000001faff5ffbdf000200000000100000400800120f0000000440801100200020000001bb775eefddf00120f43130000001bff65effdffbe110f0000001bff75affdffbf100000004008010000040020f0000001bff75eefdffbf100000004008010000040020f22311000000000005effdfdfd114f00000015b7e5befdfbed011f = true := by decide +kernel
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 18 19 0x2dfbf5efda0000300000002040010200000222f000000080100200000002000000377ef5dffbf000120f00000000000000c0080030000003feff5ff3bf600220f10000003fff55fffbfff0114f443300000037fef1dffbff7f110f300000018030040080180200000027fcf51ff3fe7f120f0000000400800002004010000003bff75eff9ffbf020f330000000a014008010080200000035feb5d7daff5f120f300000000030040080180200000007fcf59ff37e7f120f2220000002f6f716fdb73df011f = true := by decide +kernel
  have h23 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,33),(2,35)] 1 7564092731695104 0x1adf80945220000 = true := by decide +kernel
  have h24 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,33),(2,35)] 7564092731695104 := Cheap.CC.cast (Cheap.CC.of h23) (by decide)
  have h25 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,33),(2,35)] 7564092731695104 0 38 0x1002004000010020000006ffdd5bff7fefc120f40000000002004000010020000006ffde5bff7fefe120f410000000202404801010020000006dfdb1b7f6fedf120f0000000124502482049130000007edba4db75fb6e124f0000001042000100210420000006fbdf5bef7defb120f0000005fffe5dff7fffb100000020001000000004023f0000000200400001002010000007dffb5f7f6ffdf020f30000001002004000000020000006ffdf5bdf7feff120f440000004ff9f53ee7fcff1000000200400c0100300020f40000000002004000010020000006ffdf5bf77feff120f40000000002004000010020000006ffdf5bfd7feff120f500000018030040000180200000027fcf59ff3fe7f120f100000008030040040180200000007fcf59ff2fe7f120f00000004028050020140200000003fd75aff57ebf120f43300000003fdf5bff7beff110f22222231130000000003b5fbf7ff3e114f222222 = true := by decide +kernel
  have h26 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,33),(2,35)] 7564092731695104 38 71 0x100000c0000030000003feff5ff300000220f0000005fbff5fef40000300000000400001000000220f0000002000100000000020000005bffe5fff78000123f0000007ebff5fef7c000300000000400001002000220f0000000010001044080030000007fcff5efb3f400220f130000001202004001002020000006dfdb5b7f6fed8120f = true := by decide +kernel
  have h27 : Free.Cover 36 ([(23,19),(3,33),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h25)).app ((Cheap.HC.of h26))) h24
  have h28 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,33),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h27
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 20 21 0xfbbff5feef8000300000000400001000000220f000000200400800000002000000defbf57fefe000120f0000008010000040080030000007faff5ffaff000220f000000240080900202002000000dbfb756fedfd80120f4433000000dffbf57eeffdff110f44320000001ffbf57febfdff110f0000000004008000020020000000ffbf57feefdff120f43300000007fbf57fef7dff110f22130000000000008000200420000000001f57eefdddb120f000000fabbf5feea775f011f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 21 23 0x243000003fffdd5ffbffff4114f2222000003feffd5ffbff577011f0000004008010000000020000019ff7f4ffdc0000120f000000404801010000002000001bdb7f4fedfc000120f0000008010000042000030000017eeff5ff9de000220f2000001084010840108402000000f7bde57bdef780121f4000000000801000004002000001bff7e4ffdffbfe120f24440000000008010801042020000003df7b4f7d6fbdf120f4330000002ff5f4bfd3faff100000010020140080000020f2310000000000000000240420000000007f4fedfdb7b120f2000001dc7de1ffd3fe6f011f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 23 24 0x4ffbff5fe600000300000200400001000000220f000001002004000000002000006f7dff1ff7f0000120f000001002004000000002000006fbdff1ff7f8000120f2000005febff5fe7fc000300000200400001002000220f000001002004000010002000006ffd7f1ff7fef00120f2123000001042084000000422000006fbdf71ee7defbd120f4000001000004000010022000000ffdff1ff5feffd120f2333000000001ff1ff7fedfd110f22000006f0f7e5fe5ff9ee011f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 24 25 0x88010000240000030000057feff5fc800000220f00000208410020000000200000d77bef5def00000120f2400000dfbbff5feff8000310f00000200400000002000200000dff3ff5feffd000120f200000000400000002000200000dffb7f5feffdf00120f00000200400000002000200000dffbef5feffdfe0120f20000000100000400000030000080040000000a0142000005febfd5faff5fe8130f433000001ffbff5fedfdffb110f24330000000fbff5fefedffb110f222200000d7b76d5fed6f6f5011f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 25 26 0x480901000400000300001a7f6fe5fda00000120f00000081904000420000300001f766fb5fdbd0000220f00000400801000004000300001bfe7fe5fdffa000120f00000400801000004000200001bff7de5fdffbfc0120f5500000c0000300400c01820000137e6f85f9bf37e0100000080100000400800030f00001402805008014028200000bfd7fa5d5febfd7120f4433300001bff7fe5edffbff7110f4000000000010000040082000003ff7fe5fdbfbff7120f22200001ef6fdb5cdadefff011f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 26 27 0x1400003dffbff5fac00000310f00000080100010400000300003e7feff5eba00000220f00003defbff5fafe0000300000200400001000000220f00003dfebff5faffc000300000200400001002000220f000008010020000080002000037feefd5fbff7e00120f00000a0140200100a0002000035feb7d5faff5f00120f1300001b036064018130302000024fc9f11f27e4fc0120f43000008000020000000102000037feffd5bbff7fef120f43000008000020000000102000007feffd5faff7fef120f33113100000001d7f4faffdf5f114f22233000000000005fbff7fee110f00003ceee775baffd5de011f = true := by decide +kernel
  have h35 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 27 28 0x4210842100000000300001def7bd4f4000000121f1000077ffbff5f7000000114f00006b7bdef5b5800000300001084210042000000221f00004010842100400000300003def7bd4f7800000121f00004210842100400000300003cef7bd4f7a00000121f00004210842100400000300003dcf7bd4f7bc0000121f5500007ff9fff5f7fec000213f00001002004000010000200006ffdbfb5f7fef800120f00006f7bd6f5b5ef7b00300001084210042108400221f225300000022084180310420200006f9df2b477cef9c0120f300001012020040090120200006fedfd35b7f6fed0120f4433300002ffdffb5f3feffdf110f220000000280500200402820000000d7fa5f5febfd7120f24200000002004020050020200000001feb5d7fabf5f120f300000000002004018030200000000ff95f3fe6fcf120f2222113000000000011f7ff7efd114f000050ddb675f3ea265d011f = true := by decide +kernel
  have h36 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 28 29 0x8021084000800000300007bdef7b5ef000000121f00008421084000800000300007b5ef7b5ef700000121f20000fdfbbff5eeff8000300000200400001000000220f00000004000000040000300006008018020020000200009ff2fe75cff9e000130f0000ef7bd6f5adef7b00300001084210042108400121f25430000200400800002004020000df7bed75efbdf780120f0000200400800002004020000dffbfe75effdffa0120f40000000400800002004020000dffbff75cffdffbf120f2222220000fb3af4f5cffd57eb011f = true := by decide +kernel
  have h37 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 29 30 0x10001f7fefff5df000000114f0000000900010000000030001fdf6fff4dfc00000124f10001ff7efff5dff00000114f0000000140000800000030001fff6bff5d7ff0000124f113300014800a400520028003000037fb1bf58dfec000123f0000404809010024048030001bfb7f2f4dfdbfb00120f130001fffefff1dffffbff114f4500000400011000044088200001bf77ee5ddfbbf77120f2433000000008010020440082000000077ee5ddfabf77120f233300000000fef5dffbef7f110f3313333000000000f71def7bcef111f3111000000000035dff7fbf6114f20001f577bbf1ddfaaef5011f = true := by decide +kernel
  have h38 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 30 31 0x10002fffdfff5a0000000114f100037ffdfff5b0000000114f10003f7fdfff5bf000000114f0001003220040400000030002fecddff1bbe00000124f0000001200000000000030003ffcdfff5bffc0000124f251530000080004000200000030002f7ee7bf5bdfbc000123f2300009010024008080100300036fedf5b5b7f6fe00120f00008010020000080100300037feffcf5bff7fee0120f2445000000100400800803002000007cff9f53f67fcff120f2222000276def6f5bd7dbf6f011f = true := by decide +kernel
  have h39 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 31 32 0x80041000020000002000777fbeff57d000000124f1110007fafbffd57f800000114f2110007feebfff57fe00000114f2150007effbfdf57fbf8000114f222330006ffdffbf57feffd80110f20001002000000010020020006ffdffbd57feffdfc120f32000000a014000050020130000ff5febf55faff5fe120f320000007bfff57ff7efff114f21110000000007f17fff6f7f114f21110000000000f55fffebef114f0007f0fbebd55ff3ff4f011f = true := by decide +kernel
  have h40 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 32 34 0x1110007fef7ffd400000000114f2115000dfbf7bff4f7800000114f2000200000800002000002000dffbdf7f4ffdfc000120f2211543000000200004000080002000efed7dfd0fbfb5c00124f3000200000800002004002000dffbff6f4ffdffbe0120f50000000008000020040020000ffbff7f4efdffbff120f3000004008810022044082000003bf77e4fd5fbbf7120f3100000077fff4fff7dfff114f00000000080000200400200000007f7f4ffdf7bff120f10000000003f4ffffdfbf114f1110000000000f4bfffd7ef114f111000000000034fbffdf7b114f0007fbfddef4ef777fab011f = true := by decide +kernel
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 34 36 0x510017ff9ffff100000000114f1001effdffff1e0000000114f111001f5fdfeff1fc000000114f221130017ff9efff1dff80000114f223340000050080100200100020017faff1fe1fd7fa800120f22200000500a0100200100220000faff5fe1ed7faff5120f31000001080100000410822000006f7def1df7bef7d120f220000000020000080000220000007fdff1ff77effd120f1000000003ff1ffff7bff114f111000000001fd1fffb7dff114f21000000000080001000022000000000171ffef7fdd124f0016cfbf3ff1ef57f8df011f = true := by decide +kernel
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 36 37 0x111001f7f77ffe4f0000000114f2000020800400008000003001fde7ffbe5ff600000124f24000004008000020000002001ffbfe7fe5fdffa000120f2334001ffbff77e5fdffbf00110f3000004000000020040082001ffbff7fc5fdffbff4120f00000410820040084108300001bef7de5bdf7bef6120f2100000000ffe5fffdeffe114f1000000007fe5fffdf7fe114f21110000000007e5bffdf77e114f30000000000e5fffdffee114f001f3efcf7c5fd7fe36e011f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 37 38 0x21001fbeffffd5f8000000114f13001ffeefffd5fffa0000114f0008090120040480000030017f6f6dfd1fb7f0000120f24000100000000800080003000008210400041002002001ef7defb557bef7de0130f3322000037feffd5fbff7fec110f33324000007feffd5faff7fec110f4422000003feffd5fbbf7fec110f10000001fffd5fff9fffc114f100000000ffd5fffbeffc114f21000000003fd5fffbfbfc114f1000000001fd5fffbfdfc114f001f3fe3ff55fabde1fc011f = true := by decide +kernel
  have h44 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 38 39 0x2223000110200400881102202001eefddfb3577eefdd0120f31001ffdffff95fff7fff8114f3140000010220000881002020007eefddfb1777eefd8120f00001002000008010020200002f7defb5f3bef7d8100000080100000400800030f20000000200000801002020000003dffb5f7faffd8120f2001efff6ff1579fbeff8011f = true := by decide +kernel
  have h45 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 39 40 0x11001dfbbfff75c0000000114f2311001fdbdfff71fc000000114f2000020040000100000002001fddfbff75efc00000120f23000004048010120000002001fdb7b7f65edf00000120f4000220440801100200003001ddfabf774efdc0000120f0003dffbff75affdffb0100002004000010020040020f33100002c018030020240502000013fa7f45e9fd3fa0120f000000040000100200402000001fbff75efddffb0120f100000006004008010060200000019ff35e7fcff90120f100000000400001020040200000001bf75eefddfb0120f4115000000000000000200402000000000f75efbdf5b0120f000000000635ad6b5ad020000000009405294a420121f000000000004210842102000000000171def7bdc0121f001d4c6fff75bbdddcd0011f = true := by decide +kernel
  have h46 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 40 41 0x1001bf7fffef580000000114f2222331000004000010220440002001fbbf67ee5ddfba000120f23000040000000200400002001fbff7f6f5dffbff00120f3340008410000042084100020017bef7dee1df7bef60120f34000040000000200400002001fbff7fef1dffbff60120f0000400800002004008030003bff7fef59ffbff60120f52000042284000a1142080200003dd7baf556ebdd60120f0000000a0040280500a02000001f5feb5d7daff40120f300000008080120240400200000017f6f4dfd9fb60120f00000000000020040080200000007fef5dffb7f60120f00000003eef5fdbfb5e0200000000100002400a00120f000000002000421084202000000005ef5bdef73c0121f001b4fded6e1b7dd37e0011f = true := by decide +kernel
  have h47 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 41 42 0x3311130013def7bde500000000111f2223000180200400c01800003001e7fc7f9f53fe70000120f22334001f7fef7df5bff7f000110f3300000000000040080100200017feffdf59ff7fec0120f400008410801042080100200007bef7de5adf7bec0120f000000801000104c0800300001f7fedf5edb3f7c0220f000000100000400801002000007effdf5bf77fec0120f000000300400c01803002000001cff9f53fc7fcc0120f0000000010001044080030000007fedf5efb3f7c0220f00000002004048090100200000005fdb5b7f67ec0120f0016fdb37df5cd577fc0011f = true := by decide +kernel
  have h48 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 42 43 0x1000fdffffbf400000000114f22334000008210020800000003001ef75efbd57be00000120f2225000140280100201002802001ebfd7fad55febfd00120f0001006008018030060030000ff9ff3f45fcff980120f3000000220040880100002000000ddfbb577eefd80120f0000000000008010020020000000ffbf57feefd80120f00000000000080100200200000000fbf57fefed80120f000f7d4ffbd5dfeeef80011f = true := by decide +kernel
  have h49 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 43 44 0x3330019ffbff7f480000000110f23334001dfebff7f4ffc00000110f223334001dffbef7f4ffdfe000110f33344001dffbff5f4ffdffb00110f001dffbff7b4ffdffb00100020040000100200400020f300000040020000000000300028010400101282500200017dafb5f4bed7da00130f30000000000010020040020001ffbff7f4dfdffb00120f300008010020140280500200007faff5f4afd7fa00120f00000081904000420c00300001f7e67b5fdbdf300220f300000dffb7f5feffdf00300000000400000002000220f000000400001000004002000001bff7f4ffdffb00120f0000000000010020040020000003ff7f4ffdbfb00120f0000000012000440180030000001fe5f5fbbde700220f00000000000100200400200000007f7f4ffdf7b00120f0000000000010020040020000000007f4ffdffa00120f001afecef5b58cd97e00011f = true := by decide +kernel
  have h50 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 44 46 0x222240008010000040080000020017feffdfd1ff7fec00120f44000a0140080400a0000020005febfd7f0ff5fe800120f0000000000040080100020000007fdff1ff77ec00120f00000000100000c008003000000000ff5ff3ff000220f001faaffdfd4fff7f800011f2222333001bfd7feff5ff800000110f3355000008010000040080002001bf77cefd5fbbf4000120f3324001bff7fefe5ffbff600110f3331544400037fbf6ff56dfefc00114f00000000000002400a0030000003feff5fdbbf400220f000dcdfdefe57ffbfe00011f = true := by decide +kernel
  have h51 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 46 48 0x2233111554001bfdfb7fb16ff7e000114f10000040000000200400030000fbff7fe5edffb000120f00004210042100421000300003def7bd4f7bde000121f0000017f4fd5ff8ff000200000080302000500000120f0000000012000040000030000001f6df5ffbdf000220f000000000010020000003000000037fe5fdffb000120f001fefef7ff1e7ddb000011f2222235000042080100210020002000fbdf7b6f5defbd800120f000202400800012020002000dfdbfb7f4fedfd800120f2001bd5efb7f4ffeff800011f = true := by decide +kernel
  have h52 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 48 50 0x33001beffdffb580000000110f22334001fefbdffb5f7f80000110f5000014008050020100002001febf57fa5f5fe0000120f3344001febfd5fa5f5fe800010000000080500a000000020f324001feffdffb5f7fec000110f4001f6fedfda5b7f6c000100009010024048080000020f000010000040080100002001feffdffb1f7fec000120f000008401084210840003000077bdef71d6f78000121f000000000040080100002000007fdffb5f77ec000120f000001fdbff5febfc000300000200400001000000220f300000000100000c0000030000017deff5ff1fc000220f001b3fb5dfa1f71fc000011f224000008000020000080002001ff7febfd5fbff6000120f3454001ff7fedfd5fbff6000110f0000008010000002000030000037eeff5ffbde000220f0017dffe9ff5ffbfe000011f = true := by decide +kernel
  have h53 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 50 51 0x2333001f5ffbff75e0000000110f21001fffdbfff57ffc0000114f4001fdffbfb75effd8000100002000008000020000020f3112001f7ffbefd57dff8000114f000210802100421080002000def7bdef4bdef0000121f0000200000800002000030000dffbff75effd8000120f3300000000120004400000300000d7bedf5fabf8000220f0000001bbff5fefd8000300000000400001000000220f001b7bdbfbd4eefd8000011f = true := by decide +kernel
  have h54 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,33),(2,35)] 1 41111500178128896 0x920eb10c4d00000 = true := by decide +kernel
  have h55 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,33),(2,35)] 41111500178128896 := Cheap.CC.cast (Cheap.CC.of h54) (by decide)
  have h56 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,33),(2,35)] 41111500178128896 0 53 0x315000120002401048000002001adff35bf4eb7f0000124f2211145000400008000100000002001adff65bf4eb7f0000124f1001ffff77ff4ffff0000114f355000ffff7bff1fffd0000113f35000042004100210000002000fbdf79ef5defb0000120f000400800000004000001001bff77eff5ffbf0000020f3244001dbfb7f6f4dfdb0000100020040080100000000020f50000d8130320440100002001f27e4fc9593f200001000000000000200c0000030f3134001fbff7fef1dffb0000110f331111540007bbe7f7747eef0000114f10003fff7fff4bfff0000114f0000210042108421000020001def7bde55bde0000121f0000210042108421000030000def7bde56bde0000121f000000801000104c0000300001f77eff5edb30000220f00000df7bff5feff0000300000200400000000000220f000000000100200400003000007f7fef5df7b0000120f000000000100200400002000001f7fef5dfdb0000120f00000080100000400000300000077eff5ffaf0000220f000000001000104c0000300000017eff5efb10000220f = true := by decide +kernel
  have h57 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,33),(2,35)] 41111500178128896 53 71 0x2221001dfff7fff4c0000000114f13000060000180000000002001e9ff3fe75c0000000120f2222223000060040180100000002001f9df3fe75cfc00000120f21001fffb7fff4fff80000114f1001fffd7fff4fffc0000114f = true := by decide +kernel
  have h58 : Free.Cover 36 ([(23,51),(3,33),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h56)).app ((Cheap.HC.of h57))) h55
  have h59 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,33),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h58
  have h60 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 52 54 0x223114001feedffdf1ffa00000114f001fffdf7ff1fffc0000100000000000400000000024f001fffdffee5fff40000100000000001000080000023f3112001f7fdfefd1fdfc0000114f001fffdffff1fffc0000114f00006f5bdef5b5ec0000300001084210042100000121f00000000040080100000200003fdffbf57bec0000120f000000000400801000003000001dffbf57fcc0000120f000000dfbff5feec0000300000000400001000000220f001bfadf7ed1f3cc0000011f222001fffaffff5fff80000114f115001fefe7fdf5ffbe0000114f5001fffefdff5fffa0000113f334001f7feffdf5bff60000010f2200000000020040080000200001feffdf5bdf60000120f0000000012000040000030000006fedf5ffb60000220f00197fa7dd75f9f60000011f = true := by decide +kernel
  have h61 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 54 56 0x215001fff7bffb5ffd00000113f15001fff7ffbb5ffd00000113f1000fff7fffe4fff00000114f311400017f7fefe5ddf00000114f00003d7fbff5faf00000300000200400001000000220f500000000120004400000300000d7fedf5fab00000220f0000000010000040000030000007feff5ffa00000120f000fff7bfbf4dae00000011f2211001ffbbbfff57f800000114f15001fffbffbd5ffe80000113f220017ebbff9f5eff80000011f = true := by decide +kernel
  have h62 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 56 58 0x2221001fddffffb5fc000000114f15001ffdfbfef5ff400000113f22000b5dfbeff57fc00000011f22223001fbeffffd5f8000000114f111001feef7ffd4fe000000114f1114001ff6dffed5ffc00000114f1001ff6f7fed5ffc00000100000800010000200000024f001ffefeff75ffa00000100000000008000400000023f321520008082404100200000010017c6dbe3e5f1e00000023f2001ffeffff75ffa00000113f0000000400208000000030003fefbffd53fe00000124f0000008010000040000030000007feff5ff800000220f0010aed6f775bfc00000011f = true := by decide +kernel
  have h63 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 58 59 0x2111001ff1fffe75ff800000114f5000040000100000000002001fbbf7fef5df800000020f212001ffbfffd75fe800000113f001febfffd35ff800000100001000028000000000024f1115000fdbfffb74ff000000114f110007fbbfff757f800000114f0000400008800100000030003bbfff775be800000124f00000000801002000000200003bff7fe5f9800000120f000ff9f7df343b800000011f = true := by decide +kernel
  have h64 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 59 60 0x111001ef77ffee5e0000000114f111001ff4fffeb5ff000000114f000000200104000000002001ff75ffef1ff000000124f15001ff7fbfbf5fd000000113f11000500508021400000001001af5ad7ed4bf000000023f001fd3ffba75ff000000100002400058000000000024f12001ff7fffbb5fd000000113f11150005f7ffbef577000000114f10003f7fffef5bf000000114f000000010020000000002000037feffd5fb000000120f001ef679bfb53b000000011f = true := by decide +kernel
  have h65 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 60 61 0x2111000000080201000000002001eeeb7fdd4e0000000124f111111001f2f7fe5e5f0000000114f111000001400020000000002001fecb7fdd4fe000000124f15001fefdff7f5fa000000113f001fefeff7f5fa000000100000000080004000000023f00136038b014d80000001000c8fc64fe126000000023f000200010000800000003000102000100400000001001cedfe7ef53e000000033f000200400001000000001001defbff7f4fe000000020f001feffff3f5fa000000100000000080004000000023f15001eeeff7675ba000000100010100808040000000023f00060000c0001800000030001060422c08400000020018e9fb1d3162000000134f00000080100010000000300000f7feff5ec000000220f001a6dce72f1fc000000011f = true := by decide +kernel
  have h66 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 61 63 0x111001ebdfff7b5e0000000114f13001fbff7fef5d8000000010f0015a618d305680000001000a19e52cf090000000023f001fbffedff5e8000000100000000200010000000023f001fbfff5ff5e8000000100000000200010000000023f111001fbff7f7d4f8000000114f21001fbffff7f1f8000000114f001ebff47fc1f8000000011f2001fdffdeff5f4000000100000000100008000000023f001bdffe7bf5ec000000100040000840010000000024f001d8dfec6756000000010002520139009c000000023f111001f5fffebf1fc000000114f10007dffffbf57c000000114f0017dffcff717c000000011f = true := by decide +kernel
  have h67 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 63 65 0x111000edfffdbf400000000114f1001ebfffdff5e0000000114f1001efeffdff5e0000000114f21111125000864143200000000001000699634cb1a0000000023f001effff3ff5a0000000100000000800040000000023f1000efffddef5a0000000100100002000040000000024f0008008120102000000030016ff7edfa5c0000000124f000020002400000000002001edfffdbf1e0000000124f000ebef7beb1e0000000011f111001e7bffef75e0000000114f11001f3fefeff5f0000000114f1001f5fffeff5f0000000114f20014130a098500000000100036cf1f670f0000000023f001406180305000000001000b79e5fcf0f0000000023f1000f7ffdef75b0000000100100002000040000000024f2100007fffeff5e0000000114f001e1ff9ff55e0000000011f = true := by decide +kernel
  have h68 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 65 67 0x1110003fffd7ff500000000114f1001bfeff7ff580000000114f21001bffef7ff580000000114f001bfff9fff480000000100000002000100000000023f1001bffff77f580000000114f211222001bdef7bde500000000111f11001bfffdfef480000000113f111001bbfff77d580000000114f0013fecbf4d580000000011f001dff7efff540000000100000001000080000000023f0008dc446e20000000001001523ab91d5c0000000023f110018efff1d75c0000000100011000620000000000024f111001ddfffbbe5c0000000114f1001dffffbff1c0000000114f110005ffefbff540000000114f001dff6fff6140000000011f = true := by decide +kernel
  have h69 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,33),(2,35)] 0 0 62 0x1110017d7febff500000000011f111130010008084040000000020007eb3f59f000000000021f1111130017f3bf9df400000000011f11121120007df7efbf500000000011f121120013fddfeef500000000011f10013ff766fb500000000200040081904000000000020f121120017bfbdfde500000000011f12120017f9ff7fe500000000010f20017f7ffbff500000000011f21120017fbbfddf400000000011f13111110007fe3ff1f500000000011f11210013ffdffef500000000011f210015ffefff7500000000011f110000010000100000000030017fe7fffc500000000024f3111300173ff9ffc500000000011f110017efff7ff100000000011f131130007ebff5ff000000000011f = true := by decide +kernel
  have h70 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,33),(2,35)] 0 62 71 0x111130007ef7f7bf000000000011f1111120013fd9fecf500000000011f110015ffefff7500000000011f3311300167ff3ff9500000000011f131300177fbbfdd500000000011f111120013bfddfee500000000011f = true := by decide +kernel
  have h71 : Free.Cover 36 ([(23,67),(3,33),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h69)).app ((Cheap.HC.of h70))) (Cheap.CC.zero (N := 36) (st := [(23,67),(3,33),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h72 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,33),(2,35)]) (mask := 0) (j := 67) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h71
  have h73 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,33),(2,35)] 0 68 71 0x402020140000000001000bfd7dfeb400000000023f0008fc447e20000000001000703ab81d400000000023f000040000100000000002000fbff7fef400000000020f000aee055700000000001000511fa88f400000000023f000f7bdef3b400000000100008421084000000000021f1000ffffdff7400000000114f1000ffffdfff000000000114f000fff67db7000000000011f = true := by decide +kernel
  have h74 : Free.Cover 36 ([(3,33),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app ((h6).app (((Cheap.HC.of h7)).app ((h12).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app (((Cheap.HC.of h19)).app (((Cheap.HC.of h20)).app (((Cheap.HC.of h21)).app (((Cheap.HC.of h22)).app ((h28).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app (((Cheap.HC.of h34)).app (((Cheap.HC.of h35)).app (((Cheap.HC.of h36)).app (((Cheap.HC.of h37)).app (((Cheap.HC.of h38)).app (((Cheap.HC.of h39)).app (((Cheap.HC.of h40)).app (((Cheap.HC.of h41)).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app (((Cheap.HC.of h44)).app (((Cheap.HC.of h45)).app (((Cheap.HC.of h46)).app (((Cheap.HC.of h47)).app (((Cheap.HC.of h48)).app (((Cheap.HC.of h49)).app (((Cheap.HC.of h50)).app (((Cheap.HC.of h51)).app (((Cheap.HC.of h52)).app (((Cheap.HC.of h53)).app ((h59).app (((Cheap.HC.of h60)).app (((Cheap.HC.of h61)).app (((Cheap.HC.of h62)).app (((Cheap.HC.of h63)).app (((Cheap.HC.of h64)).app (((Cheap.HC.of h65)).app (((Cheap.HC.of h66)).app (((Cheap.HC.of h67)).app (((Cheap.HC.of h68)).app ((h72).app ((Cheap.HC.of h73)))))))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,33),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h74
  exact h74

theorem seed33 : checkOwnerSeed 36 33 = true :=
  Free.cover_seed r36 (by decide) top33

set_option maxHeartbeats 0 in
abbrev top34 : Free.Cover 36 (Cert.seedSt 36 34) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 0 2 0x13f7e7fffc100000000000000180001024f1000000000013ffbbfffd113f1000000000013ffadfff5100000000000000400008024f1000000000013ffefbffd114f1000000000013ffeffefd114f1000000000013ffefffbd114f1000000000003ffedffed100000000001000020000024f000000000013f7bdbead011f000000000000eae077701000000000003111f888e023f000000000001020008101000000000002fdfbf7ee022f110000000000020fc407e21000000000001703ab81c023f1000000000003fffddffe113f11111300000000000339ce731c100000000000084210842021f1000000000003fffdffde113f000000000003fbfadf5e011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 2 3 0x2c6816b401000000000031297e94bb023f000000000002074303b11000000000031f89cfc4a023f000000000010000800002000000000023ffe7fffb123f11000000000023fff77ffb113f1210000000000015c06ae03100000000002223f111f8023f1000000000033ffcffdf9100000000000000100002024f000000000033efcf3dfb011f = true := by decide +kernel
  have h3 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,34),(2,35)] 0 0 29 0x11123000000000073e7ff3ff1011f12000000000073f7ffbff5011f1112200000000002301580ac02000000000040fe27f137021f1122000000000071ffefff77011f220000000000008004002020000000000727ff3ff97021f12000000000063fffdfff7014f000000000073fffefff7014f1112111000000000033fddfeef7011f000000000020c546223120000000000533ab9d5c6021f21000000000063ff7ffbf7011f111111112000000000072cfd67e33200000000000100080040021f1000000000000082001023000000000063f35f9ab4200000000001004802401031f100000000003151ca8e442000000000042ae3571a3021f1131000000000033efdf7ef3011f11 = true := by decide +kernel
  have h4 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,34),(2,35)] 0 29 71 0x11113000000000033bdfdefe0011f1000000000053ffff7ff4214f11000000000062c3561ab020000000000013c29e146021f000000000021611b08d020000000000509ee4f727021f00000000001030c986442000000000062cf3679b3021f1300000000000048424212200000000007337b9bdc5021f12111000000000053defef7f7011f = true := by decide +kernel
  have h5 : Free.Cover 36 ([(23,3),(3,34),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h3)).app ((Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (st := [(23,3),(3,34),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h6 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,34),(2,35)]) (mask := 0) (j := 3) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h5
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 4 6 0x10000000001f37effffdf114f00000000015138889c5410000000000a2c757638b023f000000000173ffbbffdf100000000008000400000023f000000000173ffbfefdf100000000008000400000023f0000000001f37fdbefdf011f11000000000073ff7f7fe0114f11110000000000f3af7f7def114f10000000000f3fd7fffef114f0000000000917910af22100000000006286ed50cd024f10000000000f3ff7fbfef114f0000000000b3ffdfdfef100000000004000200000023f10000000000f37f7fedef100000000000080001000024f10000000000f3ff7ffeef114f10000000000f3ff7fff6f114f000000000073bdfd9c6f011f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 6 7 0x80100200002000000000273effdffa0120f10000000003d3fdffffbc114f10000000003f2fdffffbf114f0000000002108421080220000000001e36bdef7bd121f0000000002f3ff5fffbf100000000010000800000023f10000000003f3fdf7ffbf114f0000000002f3ff7dffbf100000000010000800000023f0000000002f3ff7f7fbf100000000010000800000023f111000000000013fd7fffad114f0000000002d2efd57fbd011f = true := by decide +kernel
  have h9 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,7),(3,34),(2,35)] 1 7979271730778 0x741d1a8365a0 = true := by decide +kernel
  have h10 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,7),(3,34),(2,35)] 7979271730778 := Cheap.CC.cast (Cheap.CC.of h9) (by decide)
  have h11 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,7),(3,34),(2,35)] 7979271730778 0 37 0x1111110000000007a3f9f77f3e114f11111110000000001c0b0389607300000000002148056900100000000060000000078034f10000000007f3dbffff7f114f0000000003f3727fef4f100000000040085801030024f0000000005f3faffff7f100000000020001000000023f0000000004a014500b281000000000353e9aff457023f0000000005f3febfff7f100000000020001000000023f0000000004300208010c20000000003c3fde7fe73023f0000000001002000000020000000006f3dffbff7f020f000000000203010180002000000000050e82c741710000000005a016d00b68033f0000000005f3fefeff7f100000000020001000000023f52110000000000508028401410000000003a27dd73e6b023f10000000007f3fbffbf7f114f111110000000007f2bbfed77f114f10000000007f3fbfffe7f114f11111111000000000163fbadff55114f111511000000000032bbfed77b114f2 = true := by decide +kernel
  have h12 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,7),(3,34),(2,35)] 7979271730778 37 71 0x500a014020020000000002735febfd70120f10000000000020c00410020000000007d1f3fbbe7c124f = true := by decide +kernel
  have h13 : Free.Cover 36 ([(23,7),(3,34),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h11)).app ((Cheap.HC.of h12))) h10
  have h14 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,34),(2,35)]) (mask := 0) (j := 7) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h13
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 8 9 0x5000000000080500a00002000000000573aff5fe00120f111000000000ff277ffeeff114f1000000000ff3b7fffeff114f12112220000000008421084200830000000006b1ad6b5ad6121f000000000140108008501000000000eb3ef5ff6af023f112000000000ff3f5ffdebf114f0000000007f2bddfdeff011f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 9 10 0x4113000000001bb3ef7ffde8114f111000000001ff0efffbdff114f1000000001af34febfd7f1000000000500a0040080020f0000000017f3fb7ffdff100000000080004000000023f25212000000001080f8447c22100000000075303ab81d5023f12130000000017c0fbe67df3100000000082204110008023f4113000000000ef3efdffcfb114f31113000000000033def7bdeb111f000000001fb2ef2f7cfb011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 10 11 0x111000000003fe2dfffdbfe114f1000000003ff2dffffbff114f000000000080000200401000000003f73effdfbbf020f0000000029b0145c0a6e1000000001643eb23f191023f000000003ff2dfff5bff100000000000120002000024f10000000007f3dffffb7f114f10000000003f3dffffbbf114f1110000000001f3cffff9df114f22000000003fe2ef7f7b1c011f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 11 12 0x3000000000042084100002000000006fb1f7bef600120f0000000010120240400020000000067e1fdbfb700120f1000000007fd3bffff7fc114f213000000007f73bfeff7fd114f10000000077f39efff7df100000000080001000020024f220000000000c2006100301000000007d31fe9ef74f023f000000002400920041002000000005a316d08b68c10000000001c200e70073033f41000000005ff3effef7ff113f1000000007ff3bfffd7ff114f1000000001ff3bffff5ff114f20000000027d39eeed5fe011f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 12 13 0xa0100280400030000000057e3fd7faf00120f4111111300000000fb137f6befe8114f100000000fff17fffefff114f00000000dff3fb7feffd100000000200000800002020f00000000bff3ddffefff100000000400020000000023f00000000a2a2d11168a81000000005d512eae8757023f400000000ddf3bf57eefd100000000200040880102020f1100000000500028000400200000000aff357fbabff123f100000000fff37fff6fff114f2200000000f7b1f99b6fde011f = true := by decide +kernel
  have h20 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 13 14 0x200008800000300000000dff3f77fc000220f00000000420041080100200000001bd73bef7def0120f00000000480020001200200000000008000400020100000001b773dbbfcddf033f41300000001bff3fedfdffb110f00000000404008000024200000001bfb3f6fadfdb100000000000001010000030f00000001084210840108200000000f7b1ef7b5ef7121f1000000001ff2ffffddff114f311000000000002bfffd7fe114f00000000ff73fbdb5dfe011f = true := by decide +kernel
  have h21 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 14 16 0x5bff3feff4000300000000400001000000220f00000001002004000000200000006bfd3fbff7800120f00000001002004000000200000006dfd3fbff7c00120f00000005ed73def73dc0200000002108021084200121f00000007ffd3ffff7ffc114f00000005a112c08968441000000025ee12f7617bb023f1300000001012020040010200000006fed3db7b7f6f120f0000000001f3ffff7fdf114f215000000000033ffde7ffb114f2000000059dd3ef7f7fca011f500000000200008800000300000002dff3f77f8000220f000000002000209810003000000039ff3df67a800220f5000000008210420000002000000035de3bdf7bc00120f0000000081102204000020000000376e3ddfbbf00120f200000000200008801000300000003def3f77f8fe0220f00000003fff1ffffbfff114f00000002004000010020200000001ffb3f7febfdf020f22310000000000100100000c2000000000003fcff9ff1120f0000000296f1f7ffbd7d011f = true := by decide +kernel
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 16 17 0x200400800000020000000defb3f7fefe00120f0000000200400800000020000000df7b3f7feff00120f24130000000002800050000a30000000fed63fdaeffb4124f24230000000dffb3f7feffdf110f0000000200400800002020000000dffb3f7beffdf120f40000000200408810022020000000dfbb377ecfddf120f00000003fff3fffebfff114f2000000000033fffefffb114f0000000fe3e3d7bcbff3011f = true := by decide +kernel
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 17 18 0x250000000440800100200020000001bbb73eefddf80120f0000000000100001000020000001fffe1fffcffff124f2521100000017ffe2dffddfff114f40000001bff73eefdffbf100000000008010000040020f0000000500a01000805020000001aff53eb7d7faf100000000000004000000030f0000000000300004000020000001fffc3ffe9ffff124f44130000001bff73eff9ffbf110f44330000000bff73effcffbf110f3000000000880002004402000000007772efddf3bf100000000000100000000030f20000001ff3f19e68f7ef011f = true := by decide +kernel
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 18 19 0xa00040c0100030000003f4ff3bf3bee00220f0000000022000480140030000003fd5f3fb7beb00220f300000008000020000080200000037fcf3dffbff40120f200000008000020000080200000037fef2dffbff7f120f200000037fef3ddfbff7f100000008010020000080020f300000008410020002080200000037bef3defbdf7b120f00000008010020000080200000017fef3dff9ff7f120f230000000000022040088120000000002f1dfbbf73e120f20000003fe5f27cf9f79f011f = true := by decide +kernel
  have h25 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,34),(2,35)] 1 19737205171109888 0x461ee22f1540000 = true := by decide +kernel
  have h26 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,34),(2,35)] 19737205171109888 := Cheap.CC.cast (Cheap.CC.of h25) (by decide)
  have h27 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,34),(2,35)] 19737205171109888 0 51 0x50000007ebff3fef7c000300000000400001000000220f0000001002004000000030000006f7df3bff7f000120f0000007fbff3fef7d800300000000000001002000220f0000000000002090100030000007fdff3df67ec00220f0000001002004000010020000006ffcf3bff7fee0120f40000001000004000010020000006ffde3bff7fefe120f410000002010400200804130000001fefb2fdf67fbe124f130000003006004000010020000004ff9f33fe7fcff120f42453330000006fddf3bf77eefd110f0000000400800002004010000007bff73eff5ffbf020f410000001100204000811020000006efdd3bb777eef120f0000001002004000010020000006ffdf3bfb7feff120f44430000006ffdf3bfd7feff110f0000001002004000010020000000ffdf3bff5feff120f1300000007ffb3fff77ffe114f300000000120200400901300000001edf1bfb7d6fe120f2222220000000002024040090120000000001f1bfb7f6be120f2222233000000000003bff7fefe110f = true := by decide +kernel
  have h28 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,34),(2,35)] 19737205171109888 51 71 0x20000880000030000005fdff3f7740000220f0000006fbff3fef60000300000000400001000000220f00000000200020900000300000077dff3df670000220f = true := by decide +kernel
  have h29 : Free.Cover 36 ([(23,19),(3,34),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h27)).app ((Cheap.HC.of h28))) h26
  have h30 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,34),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h29
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 20 22 0x3000001100110008010003000000efdee3ff5fec00220f4000000400001000004002000001bff7f2ff5ffbff120f53000000fffef3ffcffffb114f2222000001ff5ff3ff4ffc7b011f000000002000208810003000000ff9ff3df67e800220f3000000002000088010003000000ffd7f3f76fcf00220f4000000002400808012023000000dfdbe37f6fedfc120f443000000100400c00801003000000cff9f13fe7fcff120f4400000080140280000a0130000005febf17f2ff5fe120f130000001fff73ffedfffd114f43300000003fbf37fefbdff110f22330000000000037feffdfe110f000000ffb7e1ff6daf7e011f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 22 23 0x1febff3febfc000300000200400001002000220f000001100110008010003000002efdee3ff3fec00220f000001102110008010003000002efdae3ff3fef80220f430000008100220400081020000037eef91fbbf77e8120f43330000000feff1ffbef7fe110f400000000002204000810200000000efd1fbbf67ee100000000000000008001030f22222000003fedbb3ffbee17b011f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 23 24 0x1002000080000003000006fddff3f77fc000220f3000005febff3fe7fc000300000200400001000000220f000005ffbff3fe7fd800300000200000001002000220f243000006ffdf73ff7feff0110f2000001002001000010023000000400800002004002000006bfd7f0ff5febfd130f4533000006ffdff3df7feffd110f5433000006ffdff3fb7feffd110f3330000001fdff3ff7deffd110f222000007fcbf61db7c7bff011f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 24 25 0xddfbff3fefc0000300000200400000000000220f00000100200008800000300000efbdff3f67f8000220f300000100200008801000300000effd7f3f67fcf00220f4433300000002004008010000300000dfdbf93f6fedfd8120f300000210420040002104200000defbdf33ef7defb120f443300000dffbff3beffdffb110f433000001ffbff3fedfdffb110f22330000000000f3feffdfeb110f00000fdbf7d33eddf7ef011f = true := by decide +kernel
  have h35 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 25 26 0x2400000000200000800000300000400801000000000200001afb5fe3fd7f8000130f2400000000801000004008200001bff7fc3fdffbff4120f4433300001bff7fe2fdffbff7110f4300000000801000000008200001bff7fe3f9ffbff7120f30000000280000801400020000007d7fa3f5f6bfd7100000000004000000028030f222200001ff3ff92f9f7affc011f = true := by decide +kernel
  have h36 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 26 27 0x8090120200000002000027f6fed3da000000120f00000110211000800000300003e6fdee3fb700000220f100003ecf9fb3fb5e0000200000120600000a00000120f000001002000008000003000008010020000080002000036fcdfd3fb7f4000130f000008210420801082002000037def3d37bef7d00120f00000110211000801000300003eefdae3fb7fef80220f2300000a010020010020102000035febf53faff5fe0120f130000001102200008011020000002efdd3bbf37eef120f5300000001dff3fbffdf7f114f23000000000003fbffff7e114f00002f6df373fbfbdefe011f = true := by decide +kernel
  have h37 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 27 28 0x1022044080000000200004fddfbb374000000120f00000002004000000000200006ffdffb3f6000000120f400000100000000800000300007edfdff3f77c0000220f5000018030040040180002000067fc7f93f3fe7000120f3300001012024040000000200006fededb3b7f6fe00120f500007edfdef3f77fcfe0200000120200000801000120f400000002004000010020200006ffdffa3f7feffde120f4300001000004000000020200006ffdffb3d7feffdf120f4200001000004000000020200006ffdffb3e7feffdf120f2223300000003bff3f7ffbeff114f2333000000001fb3f7fefddf110f2211000000000013f7effefd114f00004fdf6ee3c7d6b8ed011f = true := by decide +kernel
  have h38 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 28 29 0x110000fdff7fb3efc00000114f50000ffb7fff3eff80000213f00008401084200840000300007bdef7b1ef780000121f0000204408810022000020000dfb3f772efdd0000120f0000200400800002000030000dffbef73effdfe00120f20000020440800102200020000ddfbbb73eefddf80120f222330000200400800002004020000defbdf33ef7defb8120f45400000004008080120240200005fdbfb7367edfdbf120f000000108002000042003000001ef7ff1efdfbdff124f2220000fd97e9b3e7df7efb011f = true := by decide +kernel
  have h39 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 29 30 0x1140001dffebff3d4000000114f100006008018010000000200018ff3fe73ce000000120f10000500a00400800000020001af75feb3d7f00000120f0000400801000004000020001bff6fef3dffbe000120f0000400801000004000020001bff7f6f3dffbff00120f20000400801000004008020001bff7fe73dffbff70120f430000400000000004008020000bff7fef3cffbff7f120f4332000003f7fef3dfbbff7f110f2311000000003f73dfeffbfd114f20001cf7ef373cfbefbf7011f = true := by decide +kernel
  have h40 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 30 31 0x11140001effdbff3b6000000114f0000081201020020000030003f6edfef1bfc00000124f210002ffbf7ff3bff80000113f00008010020000080000300037feefdf3bff7e000120f0003fdff3773bebfdf00300000200c08001402000220f200000010020000080100200037feffdb3bff7fef8120f00008020060080180300200027fcff9f23fe7fcff100010010000000000000030f442300003feffdf3bbf7feff110f430000000020000088110230000000fddf3bf75eefd120f230000000007f3bffff77f114f1000000000080001000022000000000073bfeff7ed124f20003eebef7b2bbfdef6e011f = true := by decide +kernel
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 31 32 0x10005fffbfff340000000114f1110007f5fbffb37f000000114f1310007fafbffd37f800000114f222430006ffdfbbf37feff800110f23200008020020040180300200067fcff9f33fe7fc80120f230001002200400811022020006efddfb9377eefddc120f42000000010420040002102000000defbd37bef7def120f310000003bfff37ffbefff114f00000003ffb37ff7affe100000000004000081001024f210000000000137fffeffd114f0005f1ffabd37febbfdd011f = true := by decide +kernel
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 32 33 0x1000feff7fff2fe000000114f1000ff7f7fff2ff000000114f2111000ff5f7fef2ffc00000114f2234000dffbf77f2ffdff000110f2430005febf97f2ff5fe800100080140280000800000020f22344000dffbfd7f2ffdff800110f2243000dffbff7f2ffdffb00110f0002000840000800210030001fff7bff2b7ffdeff124f33320000003ff7f2ffd7fbff110f33100000037ffd2fffbdfff114f100000007fff2ffff5fff114f1000000003ff2ffffdbff114f2000fe1ff17f2bff37bbf011f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 33 36 0x1001ff7effff1ff000000114f1001ffdeffff1ffc00000114f000400801000004000002001bff7f6ff1ffbff000120f23000400001000004008002001bff7fefe1ffbff7fe120f11000fffeffff0ffffbfff114f4200000000100000400800200007f7feff1f7bff7fe120f3320000008010000100280420000017faff1fe9fd7fa120f23111000000077ff1efff3dff114f00000003fff1ffffbfff114f100000001fff1ffff9fff114f31110000000007b1fff7bf7e114f10000000003f1ffffbfbf114f10000000001f1ffffbfdf114f111000000000001bfffb7fe114f001ff5ff3fe0f7cf1f1e011f = true := by decide +kernel
  have h44 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,36),(3,34),(2,35)] 1 853053255014185565182 0x2e3e7df7c3fb3dfbfe0 = true := by decide +kernel
  have h45 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,36),(3,34),(2,35)] 853053255014185565182 := Cheap.CC.cast (Cheap.CC.of h44) (by decide)
  have h46 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,36),(3,34),(2,35)] 853053255014185565182 0 71 0x1002fff7fffe200000000114f111003ef77ffee3e0000000114f111003f7f77ffe2f0000000114f111003fbb7fff63f8000000114f1000002000040000000002003ffc7fffa3ffe00000124f000020000400008000003003fdf7ffbe3ff700000124f2244002044008100000440002001fbbf776e3ddfbbf00120f000400000002020000003002004809000004048082001bfb7f6fc1fdbfb7f4130f4300000410800040084108200003bef7de3b9f7bef6120f24342000003f77ee3ddbbbf76100000000000022044080020f110000001fffc3fff9fffe114f111000000003fe1fffdbbfe114f = true := by decide +kernel
  have h47 : Free.Cover 36 ([(23,36),(3,34),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h46)) h45
  have h48 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,34),(2,35)]) (mask := 0) (j := 36) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h47
  have h49 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,37),(3,34),(2,35)] 1 875641806681610897400 0x2f77f89fd3eaafc7f80 = true := by decide +kernel
  have h50 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,37),(3,34),(2,35)] 875641806681610897400 := Cheap.CC.cast (Cheap.CC.of h49) (by decide)
  have h51 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,37),(3,34),(2,35)] 875641806681610897400 0 68 0x111003f7affff53f0000000114f1003ff6ffffd3ff000000114f300200c018010040080002001ff3fa7fc3f9ff0000120f3000208410801002080002003df7bcf7d2fbdf4000120f34000018020040040080002003fe7fcff93f3fe6000120f000008010000040080002003ff7febfd3fbff7800120f000080000200440080002003f77eeddd3bbf77c00100000811000000080000030f330000000000000400801020000f7feffd3ebff7fec120f31000008010400001082102000037defbd37bef7dec120f32000008014000040080142000005febfd3faff5fe8120f42000001002000048010103000002fedfd3fb3f6fec120f122000000210400040080002000000defbd37bef7dec120f311200000001efd3fdfbdfbc114f1100000000ffd3fffb6ffc114f1000000007fd3fffbf7fc114f15000000000013fffafff8114f = true := by decide +kernel
  have h52 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,37),(3,34),(2,35)] 875641806681610897400 68 71 0x1002ffeffffd200000000114f = true := by decide +kernel
  have h53 : Free.Cover 36 ([(23,37),(3,34),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h51)).app ((Cheap.HC.of h52))) h50
  have h54 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,34),(2,35)]) (mask := 0) (j := 37) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h53
  have h55 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,38),(3,34),(2,35)] 1 1162106514350249340776 0x3eff77b5b285ffef680 = true := by decide +kernel
  have h56 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,38),(3,34),(2,35)] 1162106514350249340776 := Cheap.CC.cast (Cheap.CC.of h55) (by decide)
  have h57 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,38),(3,34),(2,35)] 1162106514350249340776 0 71 0x111003efdf7ffb2e0000000114f1003ffd7fffb3fff00000114f34001012024000080000002002fedf5bfb3f6fe0000120f40000180300200c0080002003fe7fcbf93f3fe7800120f000410821002084108003003bef7de7b1f7bef700120f2243003feffdfdb3f7feffc0110f42000feffdffb2f7feffd8100001002000000000020020f0000108210020841082030003ef7defb1b7bef7d8120f320000100000000800002020001effdffb3d7feffd8120f320000108010020840082020000ef7defb1e7bef7d8120f300001002200000811020300006efddfb3f77eefd8120f00001022040008000020200000fddfbb375eefdd8100000000000080110200030f00000000040040880810200000000fbb3bf77e7e8124f10000000007b3fff7ff78114f1110000000000b2fff7dfe8114f = true := by decide +kernel
  have h58 : Free.Cover 36 ([(23,38),(3,34),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h57)) h56
  have h59 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,34),(2,35)]) (mask := 0) (j := 38) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h58
  have h60 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 39 40 0x222333003fdfdbff73effc0000110f2000020040000100200402003fdffbff33effdffb0120f3000000040000100200402000fdffbff72effdffb0120f200000004000010020040200001ffbff73edfdffb0120f00000000000010020040200000001ff73effddfb0120f1000000000373ffefffb0114f003dbbcfff32f9ffdfb0011f = true := by decide +kernel
  have h61 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 40 41 0x22000040080000200400002003fbfe7fef3dffa0000120f4000040080000200400002003fbff7fee3dffbff60120f00004008000020040080200003ff7fef3d7fbff60120f000000004000200420802000001f7bef3dedbdf60100000008000001000000030f100000000000000040080200000007fef3dffb7f60120f2100000000000000040080200000000fef3dffbef60120f003bffcffee3f7df2fe0011f = true := by decide +kernel
  have h62 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 41 42 0x30037effffdf300000000114f311003f6dfffdb3f0000000114f333003f77effdf3bf000000110f34003fefbffdf3ffb80000114f00040090000200080900200037f6fedf13fb7f6c0100008000100040400000030f3500008040000140280500200007faff5f2afd7fac0120f000000180100600c0180200003fe7fcf39bf3fe40120f3000000300400800803002000000cff9f33fe7fcc0120f5000000000000600c0180200000007fcf39ff37e40120f300000000002004088100200000000fdd3bbf76ec0120f000000000000400801002000000003df3bff7fac0120f3000000000080100a01402000000000573aff5fe00120f0000000000004008010020000000001f3bff7fe80120f003777bffdf36bef6b00011f = true := by decide +kernel
  have h63 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 42 43 0x222223444000180300200400001002003e7fcff1f33fe7fc00120f000100100000401803002003e7fcff8f33fe7fc80100008020020080000000030f33340006ffdffbf37feffd80110f20001002000008000020020000ffdffbf35feffd80120f20000012000008090120030000fedfdbf36f6fed80120f1300000028010080000280200000017faf35febfd00120f0000000000008010020020000001ffbf37fedfd80120f20000000003f3feffdf00300000000000001002000220f000fff5df2f34ff8ff00011f = true := by decide +kernel
  have h64 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,34),(2,35)] 1 507212109146486054656 0x1b7efb65f19cf59f000 = true := by decide +kernel
  have h65 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,34),(2,35)] 507212109146486054656 := Cheap.CC.cast (Cheap.CC.of h64) (by decide)
  have h66 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,34),(2,35)] 507212109146486054656 0 71 0x31001dffbff7f000000000110f2233003fbefff7f3fee00000114f3000200c010000060000020039ff3be7f0ff9f8000100040000000200000000030f3334003dffbf77f2ffdff000110f440035febfc7f2ff5fea001000a0140200100800400020f33000200080101202404003003dbfb7f4f2dfdbfb00120f33344001dffbff7f0ffdffb00110f0003997326618cb9970030000668cd19233466800120f30000000000010020040030001ffbff7f2dfdffb00120f00000040000100200400300001fbff7f2fddffb00120f000000c0100300600c00200000f3fe7f0fe9ff300120f10000004100200420840020000003ef7d2fbd77b00120f30000000020000880100030000001fd7f3f77dcf00220f00000000000100200400200000003f7f2ffdfbb00120f00000000200008801000300000001d7f3f77fcf00220f = true := by decide +kernel
  have h67 : Free.Cover 36 ([(23,43),(3,34),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h66)) h65
  have h68 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,34),(2,35)]) (mask := 0) (j := 43) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h67
  have h69 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 44 45 0x23003f3fffeff3f8000000114f22000400800002004008002003bff7fedf1ffbff600120f3000400000002004008002003bff7fefe1ffbff600120f3335200040090060200180a00200027f4fe9f13fa7f400120f0000008000020040080020000ff7feff1efbff600120f0000008000020040080020000077feff1ff3ff600120f0000008000020040080020000017feff1ff9ff600120f00000000a00040c0100030000003f4ff3bf3bee00220f00000000008210420800300000001ef71efbdd600120f000000000200048014003000000000df3fb7fe800220f003bbdefede36f5bdc00011f = true := by decide +kernel
  have h70 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 45 47 0x2334002ffdfdbff3feffc000110f3345002ffdfebff3feffc000110f2200000200000001000000200007dffbff3f6ffd800120f000000ffbff3feefd800300000000000001002000220f5000000002000088010003000000039ff3f77f8800220f400000001bff3feffd800310f003ff7fcbff1f7ef9800011f222240000020000000100200020007fcff9ff2fe7fcc00100080100400000001000030f33400007effdff3f77fec00110f34000000080100200400002000006f7def3df7bec00120f0000001001100080100030000006fdee3ff77ec00220f00000000011000801000300000007dee3ff7f6c00220f500000000dff3ff7fec00110f003beb7fdff2f7776c00011f = true := by decide +kernel
  have h71 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 47 48 0x33001ffbff7fe000000000110f224000000000090100000003002024040000020040002001fdbfb5f63edfdb000130f000400040000900010003001bfffb7ff16fffe000124f00000400001002004000200003bff7fe3f9ffb000120f2000005ff3ff3fe7fd000300000200400001000000220f0000008010120200400020000037f6fe1fdbfb000120f30000000200500a01400020000007d7fa3f5f6b000120f1000000002000009800003000000005ff3df67e000220f001fe7ff5ff1fb17e000011f = true := by decide +kernel
  have h72 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 48 49 0x2233000008000420841000002003ef7d6fbd37bef0000120f3000008200000841000002003ef7defbd37bef6000100000000002000008000030f324003ff7feffd3fbff6000110f4000008000020040000002001ff7feffd1fbff6000120f340000200400a00402000030000d7faff53ebfd6000120f2000001febff3fedfc000300000000400001002000120f00000000a00040c000003000000fe5ff3bf2fe000220f0000000000200400800020000000effd3fbfe6000120f003f9ff6fbd1ef8ee000011f = true := by decide +kernel
  have h73 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 49 50 0x2235002ffffcfff3bfffc000114f002fedfdbbb3f6fec000100101200404009010000020f335000000010040080180002003fe7fcff93f3fe4000120f2440000100000400000000030003effdffb3b7fec000120f20000000021100080000030000000ddee3ff7ec000220f003ebffcfbc3bf7ec000011f = true := by decide +kernel
  have h74 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 50 51 0x220037fffbdff1fffe8000100080000000200010000023f000020801080004200002003bdf7bef51efbd8000100040000000210000000030f5000020000080000200002001fdffbff71effd8000120f34540001dffbff73cffd8000110f00002000008010020000200001ffbff73ebfd8000120f00000dfbbff3feff8000300000200400000000000220f0000000020002090000030000007bdff3df678000220f500000000028050020000200000003fd73aff50000120f003f7bfbdfd1daf70000011f = true := by decide +kernel
  have h75 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,34),(2,35)] 1 86705989649301504 0x1340aa360f200000 = true := by decide +kernel
  have h76 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,34),(2,35)] 86705989649301504 := Cheap.CC.cast (Cheap.CC.of h75) (by decide)
  have h77 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,34),(2,35)] 86705989649301504 0 55 0x11003fff97fff2fff80000114f000040000100200400002003fbff5fef3dffb0000120f1003ffff6fff2ffff0000114f4000040000100200000002003fbff77ef3dffb0000120f003fbff7bef3dffb0000100004000010020040000020f34002ffff7dff3fffd0000113f3000000000100200400002003fbff7eef3dffb0000120f000100200000801000001003effd7fbf37fef0000020f3000040040080300600002003f9ff3fe73cff90000120f33111122003e7fd7cfb2f9ff0000114f114003fff77ffe2fffd0000114f310000020001002104000020007bdf7bef35efb0000120f40000fff7fff3effd0000213f00004000010020040000200003ff7fef3d7fb0000120f000000200500a0140000300003fd7faf35beb0000120f00000d635ad2b5ad0000300000210842108420000200001084210040100000131f00000180220004800000300000e77ddf3fa7f0000220f00000000010020040000300000077fef3dff30000120f00000000010020000000200000037fef3dffb0000120f100000000201000800000300000007dee3ff7e0000220f = true := by decide +kernel
  have h78 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,34),(2,35)] 86705989649301504 55 71 0x222221002ebdf7bef3c0000000100104000410020000000020f22223000000010120240000002003fb7f6fed3db000000120f221003fff77fff2fff00000114f = true := by decide +kernel
  have h79 : Free.Cover 36 ([(23,51),(3,34),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h77)).app ((Cheap.HC.of h78))) h76
  have h80 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,34),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h79
  have h81 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 52 53 0x2223111001002020040400000003000ffd69ffb13ff00000124f33111154003f77cdeef1fdde0000114f2115003000060000c00000003000ffde8ffb13ff60000124f33155001bb36d99b2ecda0000100040c82064103200000023f3500049ca24a51272800001001b634db1a2d8d20000023f35001fffefff73fffa0000113f003f7feffde3bff60000100008000020040080000020f001fffeffff1fffe0000114f5000080010220440000002000177eefdd39bf60000100000800000000000000030f00000000020040080000200007feffdf3b7f60000120f00003eefdff3f37e0000200000100200008800000120f003ded6cbb61d3fe0000011f = true := by decide +kernel
  have h82 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 53 54 0x222003fff9ffff3fff80000114f314003fdfdbfbf3ff7c0000114f23003effdffb737fec0000100000000040080100000020f0001008014028050000020000ff5febf15fac0000120f100000100204000a00000300007edf9fb3f75c0000220f0039f79bfe73d7fc0000011f = true := by decide +kernel
  have h83 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 54 56 0x3002fff7fffe200000000114f13003bff5fffe380000000114f1003ffd7fffe3ffc00000114f000100200000801000001003eff5ffbf37fe00000020f1001fff7fffe1fff00000114f200000000100200400000300001f7feff1fdb00000120f002bfd7ffbf1ddf00000011f2333003cffbff7f2e0000000110f333003defbff7f2fe000000110f315003fbbbff7f3fe800000114f1003fff97fff3fff80000114f003fff1dff83ffc000001000000a0007000380000023f003fffbfbfd3ffe80000100000000002000100000023f000080100000400800001003f7faffdf3bff00000020f11001fff3fffe1fff80000114f0007ffbffff37ff80000114f50000ffb7fff3eff80000213f0036ebb5bdf16ff80000011f = true := by decide +kernel
  have h84 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 56 57 0x2233100000010000040000000200377eefddf3b0000000120f1003ffcffffd3ffc00000114f1003ffe7fffd3ffe00000114f0037feff9ff3ff600000100080000200000800000020f20000040000a00000000020003faffff53bfe00000124f4000000010020040000002000006fedfd3fb600000120f000f7c7fb7f3bf600000011f = true := by decide +kernel
  have h85 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 57 58 0x33002efdffbff3e0000000110f111003ff8ffff93ff800000114f003ffdff7ef3ff400000100000000010000800000023f2000200400001000000001003dfdbff7f2ffc00000020f11003ffcffff93ffc00000114f11111450005edffbdb377800000114f00000100200000800000300000000400001000000200003cff9ff3fa400000130f300000008410020000000200001df7bef3dcc00000120f003ef9ff67b379c00000011f = true := by decide +kernel
  have h86 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 58 59 0x21003ff9ffff73ff800000114f000040000100200000001003fbbf7fef3df800000020f0029cb34a592728000001001630cb1a618d000000023f231150037fbfeff33df800000114f20000001000820000000030007fbefff717f800000124f001ff9f79fb27f800000011f = true := by decide +kernel
  have h87 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 59 60 0x22211003fb7bffef3f8000000114f31110037e7fefef3de000000114f1003ff5fffef3ff000000114f2200214130a090500000001001e36cf1f638f000000023f3212200274173a0b1d00000001001096884f4027000000023f1112002600330011800000001001977ccbbe25d000000023f1003ff7fffe73ff000000114f111003fd7fffad3ff000000114f1000802050140a000000030017f5bafeb15f000000124f31111200006318c6318c0000002000094a5294252000000121f1110000f7f7fef2ef000000114f000000010020000000002000037feffd3fb000000120f5000007f7fff3fe000000213f002aa5ffab51ca000000011f = true := by decide +kernel
  have h88 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 60 61 0x2001ac32c6192b0000000100252cd29e614e000000023f21003fef7ffce3fe000000100000080001000000000024f111001feff7fdf0fe000000114f10003effffdf3be000000114f00000002004000000000200006ffdffb3f6000000120f003beffe7ef1b6000000011f = true := by decide +kernel
  have h89 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 61 62 0x221111111003bdd6ffba180000000114f11000002100442000000002003edd6ffba1e0000000124f1003f5ffffbf3f0000000114f1003fcffffbf3fc000000114f1000000900412000000003003fdd6ffba1fc000000124f1003fdf7ffbf3fc000000114f000401084210840000002003bdeb7bde378000000121f2000512428921440000001003acd9d76c2b8000000023f214003e5ef7cbd3f8000000100008100142000000000024f003fdffbeff3f4000000100000000100008000000023f2112000000200010000000001003ddddefee37c000000023f15003fdfff6ff3f4000000113f003fdfffaff3f4000000100000000100008000000023f0008010000000000000010037deffdff3fc000000020f003fdfffebf3f4000000100000000100008000000023f31111125003bdef7bd6378000000111f10003dffffbf3bc000000114f00000100200000000000300005effdff3f4000000220f000a4d121b73b4000000011f = true := by decide +kernel
  have h90 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 62 64 0x111001b7fff6ff000000000114f1003d7fffeff3c0000000114f111003f3effefd3f0000000114f1003f5fffeff3f0000000114f003f7cffefb3f0000000100000200104000000000024f1003f7ff7eff3f0000000114f211003f7fdfefb3f0000000114f2001d1ef3ff93f0000000011f111003bbdfff7b380000000114f111003db7bedbf368000000100000800240010000000023f000404000201000000002000080004000200000001003b3bfdbdf2d8000000033f2003111f888f0400000001000eae075703a8000000023f111003fbdfff7a3f8000000114f00000008010020000000200003ff7fef3d0000000120f003bbfbddfe3f0000000011f = true := by decide +kernel
  have h91 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 64 66 0x10039ffffbff380000000114f111003d7ff7bff2c0000000114f2003deff7bdf3c0000000100001000420000000000024f1003dffffbdf3c0000000114f200397fe7fd73c0000000011f2003effbf7ff3a0000000100000000800040000000023f003effb7dff3e0000000100000040200000000000024f0028ca342512200000001001635cb9ae1c0000000023f15003effff7df3a0000000113f111111003aff3f5fa3e0000000114f10006ffffdff360000000114f10002ffffdff3a0000000114f001effb7bdb320000000011f = true := by decide +kernel
  have h92 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 66 67 0x10039ffff7ff380000000114f1003b7fbf6ff380000000100008000100000000000024f11000100008010000000001003affdd7fe280000000023f11003bffb77ff380000000114f003b7fff2ff380000000100008000900000000000024f002bfffd6ff380000000100100002800000000000024f2001bfffb7f7300000000100200004800080000000024f1003bffff7fe380000000114f0039ff97ae6380000000011f = true := by decide +kernel
  have h93 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,34),(2,35)] 0 0 63 0x110000100080000000000030002041020810000000020035cbee5f7200000000031f1000080001100000000003003777ffeef300000000024f111120037faffff5300000000014f210027ff7ffbf300000000011f11320035ffefff7300000000011f00210f0078430000000020016f0f787b000000000021f112110037ddfeeff300000000011f1111110037feffd7f300000000210f210001000800400000000020026ff77fbb300000000021f1220033ffdffef300000000011f00020e5072030000000020035f1af8d7000000000021f13300377ffbffd300000000011f110021ab0d5862000000002001614f0a78100000000021f110011afcd7e6100000000200064032019000000000021f1 = true := by decide +kernel
  have h94 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,34),(2,35)] 0 63 71 0x10017fffbfff000000000014f00210dc86e420000000020006f23791b000000000021f1130035ffefff7300000000011f130036e5f72fb100000000200001a00d00200000000021f1100060110d02200000000200317cef2f9100000000024f = true := by decide +kernel
  have h95 : Free.Cover 36 ([(23,67),(3,34),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h93)).app ((Cheap.HC.of h94))) (Cheap.CC.zero (N := 36) (st := [(23,67),(3,34),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h96 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,34),(2,35)]) (mask := 0) (j := 67) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h95
  have h97 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,34),(2,35)] 0 68 71 0x1000ffffbfff000000000114f111001bfdfbffb000000000114f1001f7ffbfff000000000114f1001fbffbfff000000000114f1001ffdeffff000000000113f21001fffcffff000000000113f1001ffffbeff000000000114f2000b3cdfe7f000000000011f1002efffdfff200000000114f0004010200c0000000001002bfe7dff3200000000023f000204001020000000001002dfbf7efd200000000022f00283f101f820000000010007c0ebe07000000000023f0006b4431a2000000000100294bbca5d200000000023f1002ffffdfbf200000000114f1002ffffdffb200000000114f111002feffdfdd200000000114f002eff73bb9200000000011f = true := by decide +kernel
  have h98 : Free.Cover 36 ([(3,34),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app ((h6).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app ((h14).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app (((Cheap.HC.of h19)).app (((Cheap.HC.of h20)).app (((Cheap.HC.of h21)).app (((Cheap.HC.of h22)).app (((Cheap.HC.of h23)).app (((Cheap.HC.of h24)).app ((h30).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app (((Cheap.HC.of h34)).app (((Cheap.HC.of h35)).app (((Cheap.HC.of h36)).app (((Cheap.HC.of h37)).app (((Cheap.HC.of h38)).app (((Cheap.HC.of h39)).app (((Cheap.HC.of h40)).app (((Cheap.HC.of h41)).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app ((h48).app ((h54).app ((h59).app (((Cheap.HC.of h60)).app (((Cheap.HC.of h61)).app (((Cheap.HC.of h62)).app (((Cheap.HC.of h63)).app ((h68).app (((Cheap.HC.of h69)).app (((Cheap.HC.of h70)).app (((Cheap.HC.of h71)).app (((Cheap.HC.of h72)).app (((Cheap.HC.of h73)).app (((Cheap.HC.of h74)).app ((h80).app (((Cheap.HC.of h81)).app (((Cheap.HC.of h82)).app (((Cheap.HC.of h83)).app (((Cheap.HC.of h84)).app (((Cheap.HC.of h85)).app (((Cheap.HC.of h86)).app (((Cheap.HC.of h87)).app (((Cheap.HC.of h88)).app (((Cheap.HC.of h89)).app (((Cheap.HC.of h90)).app (((Cheap.HC.of h91)).app (((Cheap.HC.of h92)).app ((h96).app ((Cheap.HC.of h97)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,34),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h98
  exact h98

theorem seed34 : checkOwnerSeed 36 34 = true :=
  Free.cover_seed r36 (by decide) top34

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2 := by
  intro i h1 h2
  interval_cases i
  · exact A325480Modular.seed25
  · exact A325480Modular.seed26
  · exact A325480Modular.seed27
  · exact A325480Modular.seed28
  · exact A325480Modular.seed29
  · exact A325480Modular.seed30
  · exact A325480Modular.seed31
  · exact A325480Modular.seed32
  · exact A325480Modular.seed33
  · exact A325480Modular.seed34
