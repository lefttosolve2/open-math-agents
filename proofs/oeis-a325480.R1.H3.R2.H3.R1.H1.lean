import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227235 (certificate checker and soundness lemmas)
-- Check the width-36 seeds 0 through 24 by covering all assignments of the remaining primes.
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
abbrev top36_0 : Free.Cover 36 (Cert.seedSt 36 0) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,0),(2,35)] 0 0 6 0x11112000000000003ffff7fde115f1000000000003eef77dde015f1000000000005ff7fffee115f000000000007dfffffee116f10000000000008000400410000000000055fefbfea026f1000000000005dffffff6215f2000000000007ff7fffe6014f2000000000007ffbffdf6011f110000000000006210843000000000000079def73c6222f2000000000007fbffff76014f000000000005ff1ef776111f000000000001084210801000000000006f7bdef7a023f1000000000005fffffbfc010f21000000000007ffeffffc114f211000000000000d0068034100000000000523e91f48022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,0),(2,35)] 0 6 27 0x2000000000007fbfffff6010f1000000000004200842101000000000003def7bdee023f000000000007bf7ffffe110f12000000000007ff7fffee110f000000000007bf7dfbee012f110000000000008000020010000000000077feffdfe021f111000000000007eff5fdfe015f000000000001020008100000000000006fdebf7ee124f000000000007ffebfffe016f22000000000007bffdffee012f12000000000003ffff7ffe015f12000000000006ffffdffe015f1111000000000007bfdff7fa015f2000000000005fffffbfe010f1000000000007ffbffdfe012f222112000000000005ef7bdef6013f2000000000000080001002000000000007f3fffe7e025f00000000000084210802200000000000773def7bc123f000000000000400000021000000000007b7ffffbc026f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,0),(2,35)] 0 27 33 0x3000000000004ffffffee015f11111000000000004bffe97fe015f120000000000073ffffffc015f100000000000777fffffe116f1110000000000042108021010000000000035ef7bdee023f1111100000000000523f3a47e015f000000000007bffefffe015f2000000000007bffefffc016f111000000000007dff6fbfe015f11000000000005f7fffefe114f2000000000007f77fffee014f2000000000007f7bffff6014f1112000000000005f7ffbffe014f2000000000007f7fff6fe114f2000000000007f7fffe7e114f1000000000007f77fffde210f000000000005f71e375e111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,0),(2,35)] 0 33 71 0x1111000000000003fefd7fde015f10000000000008401084210000000000057bdef7bc023f11000000000005ffffbf7e114f000000000005efdfbf7e114f = true := by decide +kernel
  have h5 : Free.Cover 36 ([(3,0),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app (Cheap.HC.of h4)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,0),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h5
  exact h5

theorem seed36_0 : checkOwnerSeed 36 0 = true :=
  Free.cover_seed r36 (by decide) top36_0

set_option maxHeartbeats 0 in
abbrev top36_1 : Free.Cover 36 (Cert.seedSt 36 1) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,1),(2,35)] 0 0 3 0x111000000000001020000401000000000016fdf7ffb9022f1000000000000100080000000000000017efff7ff1122f3000000000007dffffff8015f000000000017fe97ffd0015f1000000000007fbffdffc012f2000000000007ff7ffbfc012f12000000000001084210041000000000006f7bdef78023f1000000000007fb67ff6c015f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,1),(2,35)] 0 3 5 0x2000000000017ffbfffed116f000000000017fffffded116f000000000015ffbffded016f11000000000015fffffbf5010f000000000016fffffff5015f113000000000017dffffff4015f11000000000017f7ffbff5012f1111111111110000000000108421004010000000000077bdef7b5023f11000000000002108420003000000000015ef7bdef5023f1113000000000007ffffffb4315f00000000000404808090215f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,1),(2,35)] 0 5 15 0x2000000000017f7ffbffd012f2000000000016ffffdffd015f2000000000017fdffeffd012f1000000000015fefff7fd112f21112000000000017fef7f7fd112f113000000000013fffff7f5110f2000000000015bba7b774015f000000000015fffffbfd110f2122000000000007ff7ffbfd112f1123000000000015ffffdbfd110f000000000017fffffafd115f23000000000015fffffbf5110f2000000000015ad6b5ad4013f2000000000016fffffdfd010f2000000000017f7fffefd015f11000000000017f3ffff7d114f1211000000000017fbffff79114f000000000016f7bdef79013f111000000000017f5fffebd015f121000000000000421084010000000000017bde77bdc123f111000000000017fdffffd9010f1000000000017eed3fdd8015f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,1),(2,35)] 0 15 28 0x1004210840000000000006f7bdef78123f1111112000000000004008080102000000000002b77c56ed025f22000000000017fbffdffc012f2000000000017fdffffbd015f000000000017fefffffd010f1000000000002081820101000000000015f367dfed026f2000000000017ffbffdfd012f11000000000001000000400000000000016dff7ffbd122f000000000004210042100000000000013daf7bded123f000000000004210042100000000000013dcf7bded123f2000000000017ff77fffc115f3000000000017ffd7fff9015f000000000001000000400000000000016fff5ffbd122f2000000000017fff77ffc115f000000000002040010200000000000015fbf7cfdd124f000000000000400001000000000000017bff7eefd121f000000000002040010200000000000015fbf7eddd124f1000000000007ffe7fffc215f000000000017d9554dfc016f220000000000177ffbffdd012f1122000000000017efff7ff9012f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,1),(2,35)] 0 28 31 0x33000000000017bfffff3d110f000000000017afffffbd016f111112000000000012dffb5bfd015f1000000000007effffdfc115f1000000000016effffdfd115f000000000000000200402000000000017edfdffbd121f11000000000017efffeffd010f1000000000017effffd7d115f3000000000017effffdbd115f1000000000017effffdf5115f000000000006edeeef35016f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,1),(2,35)] 0 31 34 0x11111000000000005ffddbff9015f000000000004000001001000000000012ffdffefd022f2000000000016ffeffdfd110f11000000000000084210802000000000016f7bdef79023f000000000016ffcedff9015f210000000000137ffff7fd010f111111111110000000000004210042110000000000173def7bdc023f1210000000000177efff7fd012f1100000000000108421004100000000001677bdef79023f10000000000177ffbffdd112f10000000000010ac82159015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,1),(2,35)] 0 34 71 0x111000000000007fff7dffc110f113000000000007ffffff74115f000000000005ffb5bff4015f1000000000013fdfffff9010f1120000000000137fffeffd014f1000000000012fffffdfd010f2000000000013fd9fecfd012f = true := by decide +kernel
  have h8 : Free.Cover 36 ([(3,1),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app (Cheap.HC.of h7))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,1),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h8
  exact h8

theorem seed36_1 : checkOwnerSeed 36 1 = true :=
  Free.cover_seed r36 (by decide) top36_1

set_option maxHeartbeats 0 in
abbrev top36_2 : Free.Cover 36 (Cert.seedSt 36 2) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,2),(2,35)] 0 0 5 0x4210842002000000000033def7b5eb123f000000000037fffffdeb116f000000000002001010001000000000035ffefe5eb026f1000000000037fdffeff3011f2000000000037fefffff1010f2000000000037ff7fffe3014f121000000000036fffedff3014f1000000000037ffdffdf3214f1000000000017ffdffff1214f000000000037fc7bddf1111f1000000000007ffffdff8010f1111000000000000081001002000000000003f7e97ef9025f1111000000000007ff7ffff2110f000000000007ffb5fff2015f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,2),(2,35)] 0 5 11 0x421080211000000000037bdef7bda023f2000000000037effffdfb015f000000000007003800c01000000000030ffc7fe3b022f212000000000037fbff7f7b115f000000000027efff7f7b016f000000000021084210800000000000016f7bdef3b123f000000000027ffffffda016f10000000000377fffffdb015f111111111110000000000024000480020000000000242c7c858b025f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,2),(2,35)] 0 11 26 0x112000000000037edff7ffb012f2000000000033fddf7fbb015f000000000004200842101000000000033def7bdeb023f2000000000037ff7fffeb015f2000000000037ffbffff3015f122222200000000001084210842100000000002739ce7398023f112000000000000400008002000000000027bff5f7fa025f112222000000000017bf7efdfb014f2000000000037efff7ffb012f000000000000080000021000000000037f7ffbff9022f2000000000036ffffdffb015f20000000000377fffeffb015f000000000000401084211000000000037bdef73da022f12000000000037ff7ff7eb014f2000000000017fffbf7fb014f2000000000037bffdf7fb114f111000000000037ffdff5fb214f3000000000033fffff77b110f1000000000017fefff7f9111f000000000037fc78d579111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,2),(2,35)] 0 26 31 0x2112000000000017bf7efdfb114f1000000000027dffffbfa114f000000000035dffffffb216f000000000004000842102000000000033def7bdeb022f1000000000037dd7ffffb210f2000000000036dfffdffb014f1000000000025de7fddfb111f1222000000000037efdfbf7a014f11112000000000037f7ffffeb110f000000000037e77efceb015f000000000020000080101000000000017fbff7feb021f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,2),(2,35)] 0 31 34 0x4008011000000000035ffbff7fa021f1000000000036dfffdffb115f11000000000006ffffdffa115f0000000000000c4400081000000000036d3bafff2026f11111111110000000000377ffffef3110f100000000000240004800200000000001137b326f2025f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,2),(2,35)] 0 34 71 0x10000000000177fffbff8110f11111000000000017ffffbfe8110f0000000000177f7aefe8015f3000000000026ffffff7a115f1111111000000000027ffffdff2110f1000000000026ff2ddfe0015f000000000000210842100000000000013def7bde8123f1000000000021004210801000000000012f7bdef7b023f111211000000000003f7e97ef9015f = true := by decide +kernel
  have h7 : Free.Cover 36 ([(3,2),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app (Cheap.HC.of h6)))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,2),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h7
  exact h7

theorem seed36_2 : checkOwnerSeed 36 2 = true :=
  Free.cover_seed r36 (by decide) top36_2

set_option maxHeartbeats 0 in
abbrev top36_3 : Free.Cover 36 (Cert.seedSt 36 3) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,3),(2,35)] 0 0 6 0x110000000000008004004020000000000777ef9ff97022f1000000000077b7ffffe7110f11000000000000002004002000000000077bdddfbe7022f11000000000037fdfffff3010f11000000000037e9fe7ff3012f12000000000017efffffd5010f2000000000017f7ffffe5010f11000000000007fffbfff4114f000000000017c7ffbff4012f1000000000006ff7ffff6110f11111000000000007ff7fffe6110f000000000006f9f7dfe6012f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,3),(2,35)] 0 6 13 0x1000000000040020800002000000000037fde7eff7022f23000000000077affff7f7114f1000000000057befff7f7012f3000000000067f7fffbf6114f2000000000077ff7ffbb7014f000000000067ff7ffbf7012f1000000000077ffbffdf7012f10000000000737ffffef7110f11000000000010204080020000000000067dfbf6ef5123f2000000000073ffd7eef5012f2112000000000077effff777014f000000000041000000212000000000034ffeef756022f22000000000077fdfffeb7014f2000000000077feffff37014f2000000000076fcf7ffb7012f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,3),(2,35)] 0 13 23 0x2000000000077ffbffdf7012f2112000000000000004000202000000000035ff9effc7025f211000000000057efeff7f7015f13000000000076bff7fef7111f1000000000076fff7ffb7012f2221000000000076fdfbf7e7014f22000000000077bffdffe7012f2000000000077dffefff7012f000000000010204001022000000000067dfbf7ef5024f111111110000000000177fcbbfe5015f11000000000004081000402000000000073f7cfcfb7024f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,3),(2,35)] 0 23 29 0x80042000000000077efff7ff3022f000000000000000040022000000000077f7ffbff5022f000000000000000020012000000000077fbffdff6022f13000000000077bdffff77010f11111211000000000073acfdd676015f22000000000057fefff7f7012f13000000000037ff7fff77016f000000000010000004002000000000067ff7ff977022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,3),(2,35)] 0 29 32 0x100000000002108401084100000000005677bdef73022f10000000000777fbfffd7014f0000000000777ff9ffd7012f111111111111111000000000007bff7fef6111f0000000000003100188020000000000508ea84754025f1000000000075dffefff7112f11000000000077defefff7112f11111000000000077dffeff77112f10000000000404020201020000000000359a9ecd47025f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,3),(2,35)] 0 32 36 0x2000000000073ff7ffff6010f000000000000210842100000000000073ded7bde7122f14000000000073fffffef7116f000000000000010000202000000000073fe5dfcd7022f411000000000075fffeff77114f1000000000015fffffbf5110f1000000000005fffefff6114f000000000065ffefff74012f2000000000076ffffffb7115f4000000000076fff7ffa7012f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,3),(2,35)] 0 36 71 0x1112000000000037ffdffdf0115f11000000000037ffdfffe0114f00000000000081020400200000000003752cdfbe0024f1000000000057ffefeff4114f000000000000010088802000000000057feff6774022f2000000000067ff7fffb6315f000000000000421080201000000000067bdef7bd6022f11000000000067ffffffc6116f000000000067ff7ff9e6012f = true := by decide +kernel
  have h8 : Free.Cover 36 ([(3,3),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app (Cheap.HC.of h7))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,3),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h8
  exact h8

theorem seed36_3 : checkOwnerSeed 36 3 = true :=
  Free.cover_seed r36 (by decide) top36_3

set_option maxHeartbeats 0 in
abbrev top36_4 : Free.Cover 36 (Cert.seedSt 36 4) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 0 3 0x1113000000000027ffffff6b015f1000000000017feffffe9010f000000000037fbcfff69015f1000000000015f7ffffed210f11000000000017ff7fffed214f12000000000013ffff7fed014f1000000000015fa7e7eed111f000000000007dfffffee115f1211000000000000421084200000000000007bdef7b8e123f000000000007ddf6fbae015f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 3 7 0x11110000000000f7ffffbfaf115f10000000000010000200020000000000f4fdde9fab025f0000000000f5ffffffcf015f10000000000f6efffffcf110f111110000000000f4beff97cf015f00000000004023411a002000000000017dcbee5e4021f400000000007777ffffe7210f2000000000077fb7fffe7214f12000000000077ff77ffe7214f12000000000073ffff7fe7014f000000000004210842000000000000073def79de7222f1000000000077ffbffde7011f1000000000077f7ffff67210f4000000000077f7ffffc7210f0000000000577af35d47111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 7 9 0x1111110000000000004210840110000000000f7bdef7ace023f30000000000777ffffee7110f20000000000f7d69ffac3015f110000000000d7fbff7f6c011f0000000000e7ffffff6e015f1130000000000e77fffff6f115f10000000000f7bffdff6f012f1111111111111111110000000000004210840110000000000f7bdef7b4e023f3000000000075ffffff67215f100000000008000100002200000000004402088041025f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 9 23 0x11220000000000f5ffefff6f012f30000000000f7ef77ffef214f0000000000f7fff5ffef216f30000000000f7ff77efef214f30000000000f5fff7feef215f000000000007fff7ffee216f0000000000302421800000000000000c7cbd46eee121f1230000000000000004002020000000000f73ff9ffcf122f2220000000000b77efdfbe7014f0000000000f7fffeffef015f220000000000f7efff7feb012f110000000000f3ffff5fef014f0000000000f7f7ffdfef210f0000000000020000008010000000000f5ffefdf6f022f0000000000f7ffffdfaf015f0000000000f3f7efdfaf014f130000000000f1fffff7ef110f21000000000080001000022000000000075bfefb7ed025f2000000000077fffffbef016f110000000000f6ffbffdef112f1110000000000d6effbddef015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 23 32 0xb77fffffe8216f10000000000d77f7fffec214f0000000000e77fffffee216f10000000000f577ffffef210f0000000000f777ffffef210f10000000000f77f7fffef214f0000000000f77fdfffef216f120000000000f37fff7fef014f000000000085734f7fef111f10000000000f7bffdffef012f0000000000000004008010000000000f7dffbff6f021f000000000084210842000000000000073cef7bdef123f000000000084010842001000000000073d6f7bdef023f13000000000077f7fffbef015f130000000000d7f7fffeef015f0000000000020000400020000000000f5c7ffb8ef025f120000000000f7fbfeff6f015f120000000000f7feffffcf015f20000000000f7ff7fffee010f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 32 36 0x10000000000f37fff7fef115f20000000000f3dffff7ef110f20000000000f3feffffcf015f120000000000f3fffdffe7116f10000000000f3ffff7faf115f21000000000033ffff7feb115f000000000000210842000000000000003def7bdee123f0000000000f35ef9ff8a016f1110000000000008010000010000000000f57feffdef021f0000000000000100402020000000000d5eefbbdcf025f0000000000e6ffffffee316f30000000000f2ffffffcf015f1111130000000000f6ffffff67115f0000000000e2fbfc5f6f015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 36 39 0xa7ffffffe8316f10000000000b3ffff7fe8110f11211110000000000a3edf57da8015f0000000000000210842010000000000d7bdef7bcc023f110000000000d7ffff3fec110f0000000000000800010010000000000d7b7fb7eec026f1110000000000e77fffdfee110f1111110000000000e17efd2fce015f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 39 71 0x110000000000777ffeffe0110f1111111111000000000077fffeff60110f11000000000077effdffa0011f00000000000008000100200000000003731a6e620025f = true := by decide +kernel
  have h9 : Free.Cover 36 ([(3,4),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app (Cheap.HC.of h8)))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,4),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h9
  exact h9

theorem seed36_4 : checkOwnerSeed 36 4 = true :=
  Free.cover_seed r36 (by decide) top36_4

set_option maxHeartbeats 0 in
abbrev top36_5 : Free.Cover 36 (Cert.seedSt 36 5) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 0 3 0x21000000000037bfdfffdb115f2000000000037ffbffddb012f000000000021084210800000000000016f7b9ef5b123f000000000037ffffefdb010f2000000000035fffffbdb116f1000000000037fdffff9b110f1000000000017ffdfffd9115f0000000000373fbbeb99016f1000000000007feffffdc110f1111000000000007ffcdffd9015f11111000000000007ffffffce016f000000000007df73fbce015f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 3 7 0x1f7dfffff9f110f20000000001f6fff7ff9f112f30000000001f7dff7ff9e016f1111115000000000077fffffecf016f0000000000f5d77fbacf015f11000000000037fff6ffd0014f1000000000057feffffd4214f000000000067ffffffd6216f0000000000018092a00400000000000727f6d5fd3225f000000000040000020003000000000000461084030000000000037b1ef5bd4232f1000000000001000408102000000000076fdfbf7c7023f2000000000077feffffd5010f11000000000077fffeffd7014f000000000077ffffefd7010f1000000000017feffffd5214f000000000003f0baefd5111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 7 9 0x177fffffed0116f230000000000040010204010000000001f3f7efde9f024f10000000001f7f5fffedf115f0000000000421084200800000000001b5ef79ded7123f10000000001f7f7fffadf115f000000000153f5fdfadf016f10000000000f7bfffff40110f10000000001d7bfffff5c110f0000000001e7ffffff5e115f0000000001f7bfffff5f010f220000000001e7fdffff5f115f20000000001b7ff7fff5f116f11120000000000f7fffff75f015f113000000000027ffffff5b115f0000000000c7b959f70b015f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 9 11 0x1213000000000177fffff3df115f0000000001f79ffef3df015f10000000001b7ffbffdd8312f130000000001f7bffffddd015f1120000000000f7fff7fddf116f110000000001f7ffbff5df112f3000000000037fffffdd7115f20000000001b6afb7d5d6015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 11 15 0x1020008100000000001f7eedfbf5e124f30000000001f5fffdbfdf115f0000000001f7fefdbfdf016f3000000000040080108802000000000135f77ed750321f000000000140040810001000000000035fbf7cfdf024f20000000000400801000820000000001b7f7fe8fd7321f0000000001000800000210000000000f7f7ff8fdd022f0000000001f4ffff9fdf015f0000000001f7ffffefdf010f1110000000000200842108410000000001d6f7bde75b023f111111111110000000000040812004010000000001f3f7edd79f024f110000000001f7ffbff5df012f30000000000f7fffff75f115f0000000001f7fffff79f015f3000000000073fffff7d7110f20000000000000800010020000000000d4209a8413025f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 15 27 0x11120000000001f5fdffbf9f015f0000000001f7feffffdf015f220000000000421004210820000000001b56f7bded7123f50000000001e7df7fffdf216f0000000000421004210800000000001b5ef79ded7123f0000000001004210040110000000000f7bd6f7bde223f30000000001f7ff7ffdde110f30000000001f7ff7ffede110f000000000002100421082000000000035ef7bded3123f30000000001975f7d7cda016f122220000000001f7efdfbf5e014f220000000001f5ffefff5f012f210000000001020400100000000000000f4fbf7efdf124f0000000001000800000210000000000f7f7f7bfdd022f120000000001b4fff79fde015f20000000001d7fffbffdf015f20000000000f7fffdffdf010f11121120000000000f7fffd7fdf010f30000000000f7ffff77df015f20000000000e3bfdd77db015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 27 32 0x20000000000840108421010000000001735ef7bdcf023f11110000000000100421084200000000001e77bdef39d123f10000000001f77ffbfedf112f10000000000177ffbffdd112f00000000017756efeadd015f20000000000000008010020000000001f5bff7fedf121f110000000000000008010020000000001f7bff7bedf121f2000000000017bfffffdd115f000000000175bfeeb7dd015f30000000001f7dfff7bdf115f30000000001f7dfffbbdf115f3000000000007dffffbde115f0000000001f7dfff3fde016f0000000001f7efffffdf010f000000000021004210800000000000156f7bdef50123f11211000000000002000040002000000000175f5efbe9d025f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 32 34 0x210000000000000008010010000000001f5bff7fedf021f11110000000000108421004210000000001e57bdef79d023f10000000001b1bff637de015f30000000001b6fffffdd8015f30000000001f27fffffdf215f30000000001f2dfffffdf215f10000000000202002109420000000001d6d7bdef4b122f20000000001f6faffffdf214f20000000001f6fcffffdf214f110000000001f6efffbfdf210f10000000001e6ffffdfdf010f110000000001f6effffedf210f10000000001f6efffff9f210f0000000000005002800420000000000f6affd7fcb021f111000000000036ffcfffd9014f0000000001b651fe8e8b111f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 34 39 0x20400102001000000000197bf7efdd8024f0000000001b7fff7ffd8115f0000000001004210840010000000000b7bded7bd8223f10000000001b7fff7bfd8115f10000000001b7fff7fdd8115f0000000001b7ff75bdd8016f111110000000000010842108400000000001d6f7b5ef58123f110000000001d7ffffbf5c110f0000000000d7ffffffcc016f000000000117fb63ff4c015f0000000001e3ffffffde116f1110000000001e7ffff7fde116f110000000001e3ddfd7b9e015f0000000001f3ffffefdf010f0000000000000080000210000000001f3ff7fefdd021f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 39 71 0x120000000000f7ffbffdc0012f110000000000008200104020000000000f57d9faf80025f1000000000137fffeffd0110f111000000000004210842100000000000173d6f7bdc0123f111111111000000000177fffeff50110f00000000013353a76a50015f = true := by decide +kernel
  have h11 : Free.Cover 36 ([(3,5),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app (Cheap.HC.of h10)))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,5),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h11
  exact h11

theorem seed36_5 : checkOwnerSeed 36 5 = true :=
  Free.cover_seed r36 (by decide) top36_5

set_option maxHeartbeats 0 in
abbrev top36_6 : Free.Cover 36 (Cert.seedSt 36 6) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 0 5 0x10000000000f77fffffaf315f111111000000000017ffffffad215f0000000000773d6fe7ad015f1000000000075dfffffb7210f11000000000077ffdfffb7215f112000000000037ffff7fb7010f000000000077fffff7b7215f1000000000077dffffdb7210f4000000000077dfffff37210f000000000075ebcd7537111f0000000000377fffffbb115f000000000037fdffffbb010f11110000000000040000800020000000000337d5f6fab025f000000000001000800000000000000016fff7ffbd122f1000000000000200010001000000000007dfefefbe026f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 5 9 0x421084200810000000003b5ef7bdeb7023f10000000002f7fffdff20010f1000000000377fffeff30010f10000000003f6fff7ff3f012f111111111000000000037bfffff3b110f2000000000012000240002000000000264e3cd9c39025f110000000001f7cfffff9f110f11110000000001f7effffb9f110f10000000001f7efffff1f110f0000000000000800010020000000001e7d2fdfa1f025f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 9 11 0x111111131000000000077fefffbaf115f20000000002f7cd5ff9ab015f10000000002f7ffbffda0312f110000000003f5ffbffdbf112f11111000000000080100000001000000000377effdfdbf021f130000000003d7fffffcbf015f10000000003f7ffbffd3f112f3000000000036fffffdbb110f0000000002e5e1ddbc3b015f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 11 16 0x10000000003f7bfff7fbf215f1110000000003f3ffff7bbf114f0000000001f7ffff7f9f215f3000000000003ffff7fbe114f0000000002f7bdef7b9e013f2220000000002f7f7ffbfbd012f0000000000421084010810000000003b5ef7bdeb7023f2220000000003f777ffefbf114f12230000000000377fffefbb114f0000000001004210842110000000002d6b5ad6b1a023f10000000003d7fefff7bc012f10000000003f6fff7f7bf012f1111110000000000421084010810000000003b5ef7bd6b7023f3000000000377fffff3bf015f30000000003f3fffff6bf110f10000000000100002000020000000003c693f8d23f025f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 16 28 0x50000000001f7f7fffe80114f10000000003e7f7fffebe114f311120000000003f7f7fff6bf114f30000000001e773def7bd113f000000000082001020810000000000375fb6fdf3e122f000000000081020008101000000000376f9fbf7af024f0000000003f7fb7bffbf016f220000000003b7fdffefbf012f1220000000003e7ff7ffbbf012f222220000000003e7dfbf7ebd014f220000000002f7ffdfffbb015f111110000000003f7fff7fbbf315f000000000037fff7ffbb315f20000000002b7dfd7fbba015f20000000001f7fffbffbf010f0000000000210840108410000000003d6f7bdef3b023f0000000003f7dffeffbf114f20000000003f7dffeffb7012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 28 33 0x1211110000000001004210840110000000000f6bdef7b9e023f1000000000076fff7ffb7112f1000000000176feafdf95015f211111120000000003f77ffefebf110f110000000002100421080200000000001e77bdef73d123f1130000000000777fffffb3115f0000000001f5783eaf07015f20000000003f7bfffffbd016f0000000003f7dfffffbf010f2222222000000000021084210841000000000394e739ce33023f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 33 36 0x802108421000000000003735ef7bdaf123f111110000000000210842100410000000003d2f7bdef3b023f0000000003f35bff6b3f015f000000000204081020001000000000171f7efdfb0223f0000000003e5ffffffbe215f0000000003f1ffffffbf215f110000000003f5ffdfffbf215f120000000003e5fffdffbf014f110000000003f5dfff7fbf210f0000000003f5fffff7bf215f10000000003f5dffffdbf210f0000000002040810200000000000001f1f7efdf3f223f10000000001f5dfffff9f210f5000000000055ffffffb7216f3000000000361ebcc7515111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 36 39 0x3b7f7ffffb8215f110000000001b7fdffff98214f0000000003b7f7feff98011f0000000003d3ffffffbc116f11111110000000003d1f9fb3f3c015f22111320000000000421084210810000000001a56b5ad6b4023f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 39 41 0x110000000002f5fffdffa0110f111110000000002f7feffdfa0011f000000000274ffcf9fa0015f1111000000000337effdffb0111f11110000000000042108421000000000003735ef7bda0123f1111112000000000377fff7feb0116f111112000000000177ffffefb0015f1000000000373fffff7b0010f11000000000004081081002000000000000250004a0025f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 41 71 0x1d7ffffff80016f1111000000000080005000002000000000156fdabdf80025f = true := by decide +kernel
  have h11 : Free.Cover 36 ([(3,6),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app (Cheap.HC.of h10)))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,6),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h11
  exact h11

theorem seed36_6 : checkOwnerSeed 36 6 = true :=
  Free.cover_seed r36 (by decide) top36_6

set_option maxHeartbeats 0 in
abbrev top36_7 : Free.Cover 36 (Cert.seedSt 36 7) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 0 3 0x20000000000377fdfff7b115f0000000000001000c0002000000000037efdf3f7b022f1111111111110000000000014080a0402000000000014a43a521d025f1000000000007fdfffe7e014f000000000000040020001000000000007fbffde7e022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 3 5 0x11120000000000f77fffbf6f014f0000000000f7bff5bf6f012f11000000000057ffffef74310f11000000000073ffffef77310f110000000000100421084230000000000677bdef735023f11111111111000000000004210042103000000000073def7bd67023f1112000000000037ffff7f77010f11111000000000077fffdfb77015f1111000000000077ffffef57310f000000000077ffffff67316f11150 = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 5 9 0x220000000007777ffffe7f116f1110000000007f77ffffa7f110f0000000000003000000020000000007f34edffa7f022f0000000003f6ffffff3f115f0000000003f7dfffff3f115f110000000000420800400410000000003b5f6dfbf3b026f2000000000017ffffff3d115f0000000003f6df97ff3d012f10000000001f76fffff5f110f20000000001f3dfffff5f115f0000000000420084210810000000001b5ef7bde57022f1110000000001f74bdbff5f012f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 9 12 0x110000000007b7ffff7778010f20000000006f3fffff77f115f0000000001004210842100000000006f6bdef735e323f11110000000007f7efffd77f114f10000000007f7effff37f114f10000000007f7effff57f114f1000000000112000001002000000000620bdfbd06f024f10000000006f7f7fffb60114f0000000007e7fffffb7e015f1220000000004200000000020000000002c7ff7ffb6e022f0000000007b7fffffd78015f10000000007f6fbfffd7f114f20000000007b7ff7ffd7f115f123000000000037fbfffd7b114f0000000007b6ff3ffd6b012f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 12 17 0x12111110000000000108420084200000000000677bdef735123f0000000007d4bfee5f77015f30000000005f6ffff7f40114f30000000007f7efff777f014f420000000005f7efff5f7b012f000000000084210802003000000000373def7bd00122f220000000007f777ffbf7f114f20000000002f7f7ffbf7d012f11000000000080040040012000000000777fbcf9f7e022f20000000007f7efffe77f014f0000000000400200000020000000007b7edffef7f022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 17 26 0x11120000000000020801040020000000003f4f5fe7a7f025f211110000000005f7ceffe77f015f20000000001000000004000000000006f7fd7fff3f124f20000000007e7fd7ffb7f012f20000000007f7ffbffd7f012f12120000000005b7fedfff6f015f20000000007f5ffefff7f012f50000000003b7fff7ff78110f50000000003f6fff7ff7f110f11220000000007b6ffe3ff3e012f220000000007f77ffbff5f012f10000000001004210842110000000006f3bded7b5e323f1111112000000000772fbbd7d5e015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 26 32 0x2110000000007f77bffff77010f1110000000001f77ffffe5f110f0000000005f75afbff5f012f0000000007f7beffff7f110f10000000000f7bfffff6f110f0000000007f7befdff6f012f0000000004000001000820000000003f7dffeff77022f21220000000005f7efdf7f7b012f0000000001000000400220000000006f7f7ffbf7d022f421110000000001020088102020000000000f5f975ee5f024f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 32 34 0x210000000007f4fffffb7f110f120000000007b5ffefff7f216f20000000007b5ffff7f7f010f10000000003f5fffeff3f114f0000000000f5ffffff6f115f00000000000000a0000120000000005f4fe4f7f2e022f0000000001020400102020000000006f4fbf7ef5f023f0000000000200842100400000000003d6f7bdef3b222f1000000000036ffff7f7b114f0000000007f6fff7ff3b012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 34 36 0x2000000000000002001000000000000773ffdffe70122f10000000000401084210830000000007b1ef7bde77023f20000000007f37fffff7b015f110000000002108021084230000000005e37bdef73d023f1120000000007f3fff7ff77116f111111110000000001f3ffffff5f015f1000000000033fdffff7b010f1100000000022011100808000000000014140a0a050225f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 36 38 0x10000000003d7ffffff3c116f0000000000000100080020000000007d7eefff73c022f0000000006e7ffffff60115f11111111111110000000000e7ffffff6e115f11000000000600130009002000000000026e8137408025f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,7),(2,35)] 0 38 71 0x10000000000002821000020000000003f7d3deff00022f1111150000000001f7fffff740016f110000000001c000e000402000000000037e81ff400025f110000000000000800400020000000006f777dfbf60022f000000000401084210001000000000356f7bdef70022f11000000000777feffdf70011f1000000000377fffeff30110f000000000757fbffdf30012f0000000005b7ffffff40116f0000000004001020400000000000003b7eddfbf78223f0000000007b7ffffef78310f0000000003b7ffffff38116f0000000005b7fdffef38012f = true := by decide +kernel
  have h12 : Free.Cover 36 ([(3,7),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app (Cheap.HC.of h11))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,7),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h12
  exact h12

theorem seed36_7 : checkOwnerSeed 36 7 = true :=
  Free.cover_seed r36 (by decide) top36_7

set_option maxHeartbeats 0 in
abbrev top36_8 : Free.Cover 36 (Cert.seedSt 36 8) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 0 7 0x84210802101000000000373def7bcaf023f000000000084044004201000000000373fbbfba9f026f10000000001f3ffdffedf211f20000000001f77fffeedf014f10000000001f7f7fff6df214f10000000000f7f7fffecf214f30000000000077ffffede210f000000000000403a020000000000001f3bfc5e4ce121f10000000000f6fffffeef116f111111110000000000b6df57daea015f4000000000077f7fffee7010f000000000077f7fffef7115f000000000002108420080000000000035ef7bdef3123f2000000000004002000000000000000003ffdffefe122f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 7 10 0x10000000007f7ffbffc00112f1122000000000ef7f7fffcff116f11110000000001f7ffbffcdf112f20000000006d7e6dbfcdb015f10000000006f7bffffe60110f1000000000777bffffe70110f210000000007e7fdfbfe7e115f10000000007f5ffeffe7f112f0000000004001020400100000000003f6efdfbe7e124f110000000007f7b7fffe7f110f1110000000000004000001010000000007f7bffdfe6f022f10000000002040810004010000000005f3f7efde3f024f000000000084210840101000000000773def7bc6f023f12000000000664e3cd9c79015f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 10 13 0x3000000000fe7ffffee7e015f1211000000000ff7ffffaeff110f000000000fe577fdaeff015f1000000000bf77ffff680210f000000000010842100402000000000de77bdef680122f3000000000ed7fffff6e0215f000000000f77fffff6f0216f000000000843108420881000000000794ef7bd674222f3000000000ff7bffff6fd015f1000000000204001020402000000000df3f7efd6bf023f000000000100401084212000000000ef7bdef72de022f1000000000210842100422000000000de77bd6f6bd122f1000000000ff77fffe6ff210f000000000857a5e7e6ff111f000000000ff5fffffaff110f2000000000180000808001000000000e75fff7f2ef026f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 13 19 0x2111000000000ff7fffaf6ff115f1000000000fd79ffbf2ff015f000000000421084010841000000000bd6f7bdee7b023f222000000000010808404201000000000be75f7afad7022f000000000200100000041000000000df7efff7efb022f000000000084210802000000000000b73def7bc80123f11211112000000000b55ff6bbeed015f10000000007f7feffde00111f2110000000007f6feffdedf015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 19 29 0x2000000000ff7effffedf010f21111000000000010000040081000000000fe7f5ffbef7021f1112000000000ff7f7fff6ef110f3000000000ff7f7fffcef110f13000000000037f7fffeeb110f1000000000e67a5cdf4b9015f2000000000ff7fbfffef7010f22000000000fb7fdffeeff012f122000000000fe7ff7ffaff012f1120000000007f7ffeffeff010f15000000000b77fff7fef0110f213000000000ff6fff7febf012f1111111000000000ff7ffb7fcff012f222000000000d26e7a5dcf4015f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 29 32 0x400200000000000ef77ffbfec0122f211000000000ff57ffffeff110f112000000000ff37fdffeff012f111112113000000000e607dcd0eb9015f22123000000000ff7bffff6fd115f20000000007d7befdf6ef012f223000000000ff6dffffaff114f2000000000ff7d7fffebf110f2000000000ff7dff7faff114f23000000000ff5dfffbeff014f30000000003f7dffffabf114f23000000000af6d7f6beb5012f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 32 37 0x2000000000000000400401000000000fe7fffbfe3e026f21000000000fe3fffffef6116f1000000000ff3dffffef7116f12000000000ff3ffff7ef7116f1000000000013ffdffefd212f0000000007e3dfbf7efd114f3000000000ff4fffffeef115f3000000000bf5fff7feff010f30000000003f5fffffeaf115f000000000050829414a01000000000fa47d63ea1f022f3000000000df6ffffdec0115f000000000000000020041000000000ff6feffdefb021f2000000000ff6ffbfdeff115f2000000000ff2ffdffeff012f0000000008421080200810000000007b4ef7bdef7023f000000000ff6fffefeff015f1000000000ff6ffffceff115f2000000000df6fe9aeef7016f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 37 41 0x1000000000ed7ffdffee0115f000000000000000008401000000000ed7fffff6a0026f2000000000f77fdfffeb0015f000000000f77fffbfef0116f25000000000357fffffeb0016f0000000008009120400010000000007776cdbbab0026f0000000000021084200800000000003b5ef7bdeb0223f000000000400000022001000000000bb7ffffdcb8026f1000000000f57f7fffef0215f1000000000fd7bffbfefc115f1000000000fd7fffb7efc115f000000000842108420081000000000795ef7bdaf4223f000000000042108420081000000000395ef7bdeb4223f000000000f57bfff7abc016f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 41 71 0x10000000005f7ffffbe00115f1000000000777ffeffe00110f10000000007b7ffff7e00010f11120000000007f7efffee00116f1111110000000007f6fff7fe00012f1110000000007d7ffffbe00010f1000000000505e4a1bc00015f1000000000af7f7fffe80214f10000000002204808000000000000008d7b5f7fe80121f1000000000df5ffbffec0115f10000000008421080200010000000005b5ef7bdec0023f20000000000108421080030000000001e77bdef680023f000000000df5ffebee80016f = true := by decide +kernel
  have h10 : Free.Cover 36 ([(3,8),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app (Cheap.HC.of h9))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,8),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h10
  exact h10

theorem seed36_8 : checkOwnerSeed 36 8 = true :=
  Free.cover_seed r36 (by decide) top36_8

set_option maxHeartbeats 0 in
abbrev top36_9 : Free.Cover 36 (Cert.seedSt 36 9) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 0 3 0x21111000000000037edfd5dfb012f2000000000017f7fff9fd014f41000000000017f7efbdfd012f111111111111111000000000000040020002000000000007fbffddf6122f110000000000000200010010000000000008de044f0025f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 3 4 0x111000000000067ffffedf6310f1110000000000100421084230000000000677bdef5b5023f12000000000077bfffbdf5015f112000000000037f7fffdf7215f111111111111111111111000000000077effffdd7010f111000000000004210840103000000000003def7bde6223f50 = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 4 8 0x20000000007b5fffffd7f215f1110000000007f7bfffdd7f110f10000000003f7bffffd3f110f0000000007f5efefdd3f012f0000000003f6fffffdbf115f10000000003f7fbfffdbf115f10000000003f6bbf7fdbf012f10000000001f1fffffddf115f0000000001f7effffddf010f130000000000008024000120000000001f56fcbfdda022f120000000000f7fffbfded014f0000000000f7fffdfdef316f30000000000f7bff9fde7012f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 8 12 0x410000000017f7ffffe500310f1000000001fd7effff5fc114f110000000007d7eefff5ff012f000000001f77fffff9f0115f22000000001df3fffff9ff116f11000000001df7ffffd9ff116f2000000001f63ff7fd9fb012f4000000000f77fffffcf0116f1000000000ff37ffffcff110f000000000210840108421000000000de77bdef4bd022f2000000000ff7fffbfcfd014f0000000000421084200820000000001b5ef7bdcd7122f000000000900000000002000000000273ffdbfcdf022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 12 17 0x400200000082000000001bf7dffefdf7022f1000000001df7fffb7dc0314f2000000001fb7dfff7dff110f112000000001df7cfff3dfb012f2000000001084210800100000000000f73d6f7bdef122f2000000001ef7f7ffbdfd012f1000000001ef7bfffdde0114f220000000017f7fbffddff014f2000000001e77fbffddfe012f22000000001df5ffffedff115f0000000008420084210810000000017b5ef7bccf7022f2000000001fb5edffedff012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 17 24 0x3000000001af7ff7ffd80114f223000000001be7ff7ff9fe012f000000001ff7ffbffdff012f2122000000001ff3fedffcfb012f000000000002000000802000000001ff5ffeffd7f022f000000001ff6fff7fdff010f2000000001bf7fbf7fdff110f000000001ff7fff7edff010f2000000001ff6fbf7edbf012f15000000001bf7fffbf5ff016f2000000001002080104002000000000ff5e7faf1fd025f12113000000001ff5ffdcfdef015f1150000000002f7fffdfdbf110f2000000001ef1ff7cfdbe015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 24 31 0x2000000000040810004081000000001fb73efdf9f7023f2000000001ff7bffff5fd115f10000000000f7bfffddef114f000000000000021084212000000000037bdef79da122f0000000017f7bffdf5eb012f2000000000ff7dffffcfe115f0000000006004001000820000000019f79ffefcf7022f3000000001df7effbfdc0314f22000000001df7efff7dfb012f000000000421004210840000000001bd6f79ded7b122f000000000102410040022000000001ef5b6dfbdfd022f22000000000017fbfffdfd214f2000000001f77fbffddfc012f422000000001db7fdffedff012f2000000000020001010081000000001fd7deefedf7024f1000000001ff7f6fffdfd110f2000000001fd7d6fff5ff012f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 31 33 0x2000000001ff6effffdff110f1000000001ff6ffdffdff110f120000000001f6fffffddf110f000000001ef6ef97fd9f012f23000000001df77fffbdc0114f1000000000081020008102000000001f767dfbf5ef023f31000000001bf77feff5ff111f10000000001f77fffeddf310f000000000100400040002000000000cf73f7bb5df022f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 33 36 0x2000000001ff3ffdffddf115f5000000001bf3fff7fdff010f1000000001ff3fffbf5ff110f2000000001ff3fffff5df115f1000000000ff3fffff4ff110f000000001ff3ffd3f4ff012f0000000008401084210020000000015b5ef7bdcc0122f23000000001f75fffffde0115f1000000001ff5bffefdff114f141000000000ff5fffefcff114f10000000007f5fffefd7f114f000000001c75bfe7fc7f012f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 36 38 0x11000000001fd7fffbf5fc314f000000000100200000002000000001ed7defff5fc022f221000000001f67fffffdd0116f1000000001fe4fffffdfe210f1000000000000002000101000000001fe5bfdefdee024f12000000001fe5bffeddfe014f1000000001fe7f7ffddfe110f1112000000001fe7fffbfdde116f11000000001084210840100000000000f63def7b9ee222f10000000007e7ffffdd7e110f10000000000010209900c2000000000764b1506152022f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 38 41 0x5000000000ef7fffbfc00314f41000000001eb7fffdfde0110f1111000000000002044810202000000000a95f3b3e9c0024f1000000001b77ffbffd80312f000000001004210840100000000000f53def7bde0123f11111000000000f77fffffcf0016f0000000002108421080010000000001677bdef5b0023f100000000004103040c102000000001b14bc1bf080024f11000000001fb7fffbfdf8115f2000000001fb3fffdfdf8014f1000000001084210800101000000000f33def7bde8022f000000001fb7ffffedf8215f000000001fb7fde8adf8012f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,9),(2,35)] 0 41 71 0x4110000000008226081100020000000003d49f7ecc00024f4110000000017f7fffbfd00314f0000000000c192024c0000000000013366cd9b100224f111000000001bf7dfeefd80012f111111000000001df7ffbfedc0312f1000000001df7ffbff5c0312f1000000001c200e14050000000000001d5c0eae040225f = true := by decide +kernel
  have h13 : Free.Cover 36 ([(3,9),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app (Cheap.HC.of h12)))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,9),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h13
  exact h13

theorem seed36_9 : checkOwnerSeed 36 9 = true :=
  Free.cover_seed r36 (by decide) top36_9

set_option maxHeartbeats 0 in
abbrev top36_10 : Free.Cover 36 (Cert.seedSt 36 10) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 0 7 0x100521080201000000000277adef7b90222f000000000000100200001000000000377effdfbbf021f0000000000100080000000000000001e7ff7ffbdf122f000000000077fffffbe0215f10000000000f3dffffbef214f2120000000000f7ffffbbef116f10000000000f7ffbff9ef012f000000000021084210841000000000052d6b5a96b023f1000000000075ffffbbf7014f000000000075fffffbf7110f1000000000037dffffbfb115f41140000000000157efdfbf5213f000000000015fffffbfd110f231000000000000880440221000000000007737b9bdc022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 7 11 0x400801000001000000001bf77feff9ff021f1000000000ef77ffffae0110f000000000fd7fffffafc115f2000000000f777ffffaff116f211000000000ff7ffffeaff010f3000000000ed777dbeafb015f000000000777fffffb70215f10000000007e7dffffb7e214f50000000005f3fffffb7f216f0000000004200842100420000000003d6f7bdeb7b122f50000000005f7bffffb7f216f0000000007f7dffffb7f214f220000000006f7ffdffb7b014f14000000000037dffffb7b214f0000000007629fdbfb7b111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 11 12 0x150000000033f7fffff300116f1000000000210842100403000000003ce77bdef3a0123f000000003f77fffff3f0215f000000000200842100423000000003de77bdef3bc123f000000003ff3fffff3ff010f111111111111000000003ff7ffffe3ff310f1000000000100421080211000000000ef7bdef72de323f12233000000000002000040002000000002261044d2089025f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 12 14 0x21000000003fd6ffffdbfc115f3000000003ff6ffefdbff115f12000000000040000202401000000003b97ffe9d8bf026f000000003bf7ffffeb80110f3000000003ef7ffffe3e0015f12000000000421004200843000000003bd6f7bdeb7b123f2000000003fe7ff7febff012f000000000004000001001000000003ff3ffdfeaff022f000000000421084200840000000003bd6f7bdcb7b123f123000000003af6775fcaeb015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 14 19 0x2100421080210000000001ef7bdeb7bde123f1212000000003ee7ffddfbfb015f2000000001ff7fffefbff016f000000002040810200080000000001fb77efd7bf7124f221000000003ff1ffffbbff114f3000000003ff7dfffbbfe015f1230000000017f7ffffb9ff115f30000000000f7dfffbbef214f000000002f73def7b9ef013f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 19 27 0x223000000003f77fbffdbfe012f3000000003ff7fdfffbfb010f2000000003ff7fefffbfd010f000000002004000010021000000001ff3ff7febfd021f2000000003ff7ffbff9ff012f132222220000000008421084210810000000016b5ad6b5ad6023f1000000001ff7dff7f800214f3000000002f77fff7fa00215f50000000014000020000030000000023f7ffd7eb00120f3000000003d77fff7fbc0215f000000003f77fff7fbf0215f000000000040000000012000000000220004420081000000003d96ffb3dbf6034f2000000003df7dff7fbff216f2000000003ff7df77fbff214f1000000000100000000041000000003ef7ffd7fbfb024f3000000003ff7dff7bbff214f000000000084210042102000000000373def7b9af122f3000000000576df17bbbe111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 27 30 0x222000000003ff7cffff9ff014f22000000003ff7dfff7bfe115f330000000000040020010010000000039f3cfde7af3022f0000000008420084210820000000037b1ef7bdaf7123f3000000003ff76ffffbdf110f3000000003ff7ebfff9ff115f2000000003ff7eefff9ff115f0000000001004210800110000000000f7adef7bde223f1000000000037efff7bfb112f000000003ff36afffbdb016f22113000000003fd7f7fffafc015f111000000000040000100200000000003fb7f7f6fbdf121f1130000000003f7f7fffbaf110f000000000000000040022000000000077f7ffbbf5122f11000000000000800010002000000002d1775a3eab4025f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 30 34 0x22000000003ff5f7fffbff110f000000003ff5fdfffbff110f000000003ff5ffffebff110f0000000000004210802110000000000f5bdef7bce223f000000003d75f5ffebef016f000000002040810200080000000001fb67efdfbf7124f2000000000210042108422000000003de37bdef3bd123f3000000003ff57fffebff115f000000000102000810201000000003ef57bf7ebdf024f2000000003ff77ffff3fe116f0000000000100421084220000000001e77bdef39d123f40000000000f77ffffaef110f000000000010304000851000000003ee14bbff34a026f1000000000000000000421000000003ff7affffbbd026f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 34 37 0x6218c6318c610000000039c6739ce338023f21000000003fd3ffff7bfc114f1000000003ff3fbff7bff114f11000000003ff3ffff5bff114f000000003ff3fffff3ff110f1000000000003ffff7bfe114f000000001802c03601b010000000027513ac9d24e022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 37 39 0x3000000002fb7fff7fa00115f3000000003fb7ffff7bf8110f2000000002fb7fdff79f8016f3000000000401004210003000000001bd6f7bde800122f0000000000100080000010000000037c7ff7ffb00221f2000000003dd3fffffbfc216f000000003fd5fffffbfc210f2000000000400084200843000000003bd6f7bdeb78022f1000000003fd57ffffbfc210f2000000003fd7cffffbfc214f2000000003dd7fbfffbfc216f5000000002fd7ffdffbfc010f000000003fd7fffbfbfc014f000000000401084010842000000003bd6f7bdeb78022f11000000003fd7dfffebfc214f1000000000fd7dffffafc214f30000000017d06bd8eaec111f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 39 42 0x35f7fffffb00116f11000000003df7fefffbc0116f110000000000020000400020000000035f5d6bfbac0025f4000000003cf7fffffbc0016f000000002000421080200000000001e77bdef7bc0323f11111111000000003ef7f7ffbbe0012f1000000001ef7fffff9e0016f100000000040020a000002000000003074ce0e99c0025f1000000003f67ffeffbf0114f2000000003f77ff7ffbf0215f000000003f77ffffdbf0215f0000000003421a10d0801000000003c25e16f0b70022f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 42 71 0x12000000001ff77ffef800315f1000000001ff7dffff800015f1000000001ff7fffef800015f000000001ff61bfef800016f0000000009400328000020000000026b7fcd7fa00025f150000000033f7ffffeb00310f000000002100421080000000000001677bdef7b00323f111111110000000000421080210030000000037b5ef7bda00023f1110000000001004210800000000000006f7bdef7a00323f000000001352d36a5a00215f1000000003be7ff7ffb80012f11000000003bf7ff7dfb80115f210000000003f7ffffeb00310f000000003be7ffbddb00016f = true := by decide +kernel
  have h13 : Free.Cover 36 ([(3,10),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app (Cheap.HC.of h12)))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,10),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h13
  exact h13

theorem seed36_10 : checkOwnerSeed 36 10 = true :=
  Free.cover_seed r36 (by decide) top36_10

set_option maxHeartbeats 0 in
abbrev top36_11 : Free.Cover 36 (Cert.seedSt 36 11) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 0 3 0x11000000000036fffff5fb010f111111111110000000000200c1006082000000000006a38351c1025f411000000000010080040001000000000007f4bfb7fd022f111111111111000000000001000400002000000000006cac8b53e024f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 3 6 0x40000000001b3fffff7d8115f20000000001f7fdfff6df014f20000000001d7ffffb7df010f0000000000108004000020000000001a77dfbb7df022f0000000000f7fefff7ef116f0000000000014002000410000000000f6befdf7eb022f34000000000077effff7d7010f2000000000077f7fff3f7014f2000000000077fbfff5f7014f312000000000073ffffb7f7210f11000000000077effff7d7214f000000000002108421002000000000035ef7bd6f3122f1000000000017ffeff7f5114f00000000000080008001000000000005102881440200000000000660730390132f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 6 8 0x50000000003f5fffff77f216f120000000005f7fefff77f014f20000000003f7ffeff77f216f30000000007f5fceff777012f40000000003f2fffff7bf210f140000000003f7ff7ff7be010f20000000003f3fff7f7bf210f10000000003f7dffff5bf110f0000000003f6fb77f5bf012f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 8 10 0x210842100401000000001d677bdef5b0222f1000000000200000000402000000001d77ffbff5bf022f441000000000f77fffef6f0010f111000000000210042100421000000000de77bdef6bd023f111111111111112200000000096224b5125a015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 10 14 0x41000000007f77fffbd7f0314f2000000007ff7fbffd7f7010f0000000008421084010800000000077b5ef79d6f7122f42000000005f77fbfdd3fe012f000000007fb7ffffe7f8310f1000000000102040800202000000007ef5fbf7c7df123f2000000007fb7fdffc7bf012f1000000003ef5fffff3e0110f1000000003fd5fffff3fc110f1000000003fe7ffffd3fe010f1141000000003ff5ffffb3ff110f000000003ec7ff7cb3ff012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 14 18 0x43000000007ff3fffdf7fe114f220000000077f3bffdf7ef012f2000000007f77ff7ef7ff110f2000000006ff7ffdef7ff010f000000000040080000202000000007fb7f7fee7df121f2000000000400200000082000000007bf7df5ee7d7022f42000000006ff6ffff77ff115f1000000000200300000042000000006df6cdff77fb022f1000000007ef3ffffb7e0210f5000000005f77ffffb7f0116f10000000008008400020000000000077f77bfdb5ff124f2000000007e77f7fdb7fd012f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 18 24 0x220000000000421004210800000000007b5ef7bd677122f000000007fe7ff7ff37f012f23000000006ff5ffbff7fe111f0000000008102000810220000000077e75fbf76fd123f2000000007ff57fbff5ff012f22000000007ff3ffdff6ff012f1110000000000020000008000000000001f5ffeff75f122f000000000a040800204020000000061f3f6efd79f024f445000000007bf3fff7f7ff110f5000000007bf5fff7f7ff110f11425000000003bf7fff7f3ff110f13000000000007fef7f7fe212f000000000000020400002000000006ef1f8f3a3de024f442000000007fb7fffbf7f8114f2112000000003b36fdbbf7ef014f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 24 29 0x211223000000007bf7efddb77e014f000000000100000040022000000007ef7f7ffb7fd022f000000004010802100403000000003de77bdef780122f000000000102000810202000000007ef5fbf7a7df123f000000000080000020012000000007d77fbff97fe022f2000000002100401084210000000005ef6bdef73de123f11111000000000400000001002000000006bf675ff32ff025f2411121000000007cf7be7fd73f015f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 29 31 0x22000000007ff7bfbfd7ff114f000000000880000200102000000005777bfbdf7ef022f222000000000100000400803000000007eb7dffbf778121f111000000000080000020011000000007f77dbffd7fe022f111122000000001ff7dffff5fe115f000000000084010842002000000000073def7b5ef023f0000000000108421004010000000000075bdef7bd223f0000000017b54bdaa5ed015f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 31 34 0x23000000007f75fffef7f0114f210000000007f5fffff37f110f000000000004000800002000000003f71ffe7f77f022f222000000007ff6fff7f7fd116f40000000003f2fffff7bf210f000000005fd6fff7f7bf012f24000000007ff777fff7ef010f112000000007ff77ffbf7fd014f2000000007ff77ffef7fb115f4000000007ff77fffe7fe116f20000000000377ffff7fb115f000000006ff775bae7db012f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 34 36 0x7ff3ffdff7ff110f11000000001080210802102000000006f73def7b5ef122f2000000007ff3ffd6b6ff012f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 36 37 0x2141000000004200842100403000000003da77bdef7b8123f11111111111000000001fe7ffbff5fe012f2000000000fc7fffff6fe015f111000000000080004800242000000005125a892d448025f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 37 38 0x41000000007fd3ffffb7fc110f411000000007fd7ffff97fc110f0000000077d3fe7fd7fc012f = true := by decide +kernel
  have h14 : Cheap.hClass 36 [23,11,13,5,7,17,29,31] 5 [(19,38),(3,11),(2,35)] 1 2214072533120 0x2038101c0800 = true := by decide +kernel
  have h15 : Cheap.hRange 36 7 [23,11,13,5,7,17,29,31] 5 [(19,38),(3,11),(2,35)] 2214072533120 0 71 0x2144112000000007f37fffff3f0015f1111000000001084010842103000000006f33def7b5e8023f11112000000003fb7ff7ff7f8010f1111115000000006fb7ffffd7f8016f11000000003fb5fffff3f8010f000000001fb7fffff5f8015f1111000000000002108421003000000000035ef7bd6f0023f = true := by decide +kernel
  have h16 : Free.Cover 36 ([(19,38),(3,11),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,29,31] := Cheap.node_cover (Cheap.HC.of h15) (Cheap.CC.of h14)
  have h17 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,11),(2,35)]) (mask := 0) (j := 38) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl h16
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 39 44 0x112000000007777ffbff700014f10000000077f7fff9f700314f0000000000220000000020000000077d5afbdf700022f1000000000000608140002000000007bf79f3eb780022f1000000007cf7fffbf7c0110f1000000000000108080002000000007cf5ef7f77c0022f112000000007ef5f7ffb7e0012f222000000007f77dffff7b0010f1000000000000100200400000000007f77efedf7b0121f5000000007b77ffffd7f0216f1000000000f77fffef6f0110f000000000000420000402000000002f7799efd6b0022f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,11),(2,35)] 0 44 71 0x1000000000402081000002000000003bf4f7eff000022f000000000081000840002000000005f76fff7b400022f112000000006ff7bfffd600014f11111000000000402002850000000000006ad5ab56a400224f = true := by decide +kernel
  have h20 : Free.Cover 36 ([(3,11),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app (h17.app ((Cheap.HC.of h18).app (Cheap.HC.of h19)))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,11),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h20
  exact h20

theorem seed36_11 : checkOwnerSeed 36 11 = true :=
  Free.cover_seed r36 (by decide) top36_11

set_option maxHeartbeats 0 in
abbrev top36_12 : Free.Cover 36 (Cert.seedSt 36 12) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 0 3 0x2000000000037cfffeffb214f11000000000000080100001000000000037e7fa6ffb022f10000000000177ffbeffd114f2000000000017cfffeffd214f00000000000600000000200000000000008004000100000000001167ffaffd032f111111111000000000004108208401000000000002475d23ae025f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 3 6 0x2410000000000800000020010000000001777efbeddf022f000000000077ffffefe0210f213000000000077bffd6fef012f111140000000000777fffeef7010f11000000000040000100202000000000037f7feefd7021f111111111111000000000077ffffef77210f1100000000000640c72063115f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 6 9 0x2000000000fd7fff7eeff115f12000000000004002000002000000000ff3ffd3eefe022f0000000007e7ffffef7e115f2420000000007e7ffbfef7f115f10000000004210842000400000000003d6f7b9ef7b122f30000000007f7ffffcf7f210f10000000007b7ffffee7f116f0000000007e4ffaace7f012f0000000002f7ffffefa0115f10000000003b7dfffefb8110f30000000003f6ffffefbf115f0000000003f7bfffefbf115f134000000000017dfffefbd110f000000000004000004002000000000292bff7ebad022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 9 13 0x4000000007ff3ffffe7ff110f5000000007bf7bfffe7ff116f1110000000000108421004220000000001e77bdee79d122f2000000000220011080842000000005dd3be69674b022f50000000037e7ffffebfe216f2000000003f75ffffebff115f20000000037f7ff7febff216f000000000000060000002000000003fe5f97febff022f1000000001ff7f7ffedef010f1000000000000000000212000000001ff7f7bfedde022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 13 15 0x500000000dfb7ffffaff8116f100000000ffc7ffffaffe110f500000000dff3ffffafff116f200000000f7f6ffffafff115f300000000010008020002200000000fea2f7fdaff5022f400000000020408100040200000000fd73f7efcfb0123f21122000000000800000040002000000007777f9ef8ffa022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 15 19 0x400000000421004210842100000000bde77bdae7bd022f1200000000eff77ff3efdf012f4500000000bff7fffd6fff115f00000000080040000012200000000d7f7bffd6fed022f00000000210042108400100000000d6f7bdee6b00322f4100000000fff7fffe6fff310f100000000ff77fffeafff110f5000000007ff7fffecfff116f23000000001ff5fffeedff114f200000000f3f7dffe05f7012f00000000fbf7ffff6f80310f00000000fdf7ffff6fc0310f1200000000fff6f7ff6fff114f2200000000200004000001200000000d9f7e3ff6ff8022f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 19 27 0x2200000000421080210842200000000bde77bdec7bd122f200000000ef77fbffcffe012f2100000000210040108421000000000def7bdef4bde122f00000000ffb7fcffcfff012f00000000002000000800200000000ffd7feffe7ff022f500000000bdf7ff7fefc0110f22300000000fde7ff7feb7f012f300000000fdf7ffbbefff010f200000000fff7ffbbedff012f2000000008004000001002000000007ff3ffdfeefe022f2000000000077ffefeff7210f00000000200010000800200000000dfd7efefe7f7025f00000000dff7fff7ec00310f245000000001bf7fff7edff110f200000000dff6dff7edbf012f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 27 31 0x4200000000210002108421000000000def7b9ef6bde122f200000000fff7bfdfeffd115f200000000fff7bff7effd115f200000000fff7bffbef7f110f13300000000002000108800200000000f797bbc167ed022f300000000bbf7dfffef80114f300000000bff7dffeefff114f000000000002040800201000000000075dbf7efd7223f00000000000004080000200000000fbf7dbf6eff7022f2300000000fdf6efffefff215f00000000040000204081200000000fbf7efdf2f7e123f000000000037efffeffb210f00000000fdf6efff6ffb012f2000000008421004200803000000007b56f7bdef70122f11000000008421004200843000000007bd6f7bd6f7b122f2200000000fe77e3ff2ffd012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 31 36 0x221500000000eff3ffdfefff010f4000000000ff3ffffeef7116f3000000003ff3efdfeef7012f21200000000fff5ffff6ffb116f000000007ff5ffffe7ff310f100000000010000002020200000000bef5ffef475f022f221500000000fbf6fff7efff010f2000000000006ffffeffe210f00000000def6ff77efbe012f21300000000eff77ffbefdf012f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 36 39 0x200000000ffb5ffffedf8115f100000000ffb5fdffeff8012f100000000ff57ffffaff0110f11000000004210842100402000000003dc77bdee7bc022f00000000ff57eeffe7fc012f100000000ff67fff7eff0114f111150000000037e7ffffebfe216f00000000ff67ce7febfe012f = true := by decide +kernel
  have h11 : Cheap.hClass 36 [23,11,13,5,7,17,29,31] 5 [(19,39),(3,12),(2,35)] 1 112151041673600 0x6600330009802 = true := by decide +kernel
  have h12 : Cheap.hRange 36 7 [23,11,13,5,7,17,29,31] 5 [(19,39),(3,12),(2,35)] 112151041673600 0 71 0x400102040001000000007b77efdfa000324f100000000004210842100300000000f735ef7bce00023f11100000000ff67ffffeff0310f111112112242000000007b56f7bdef70013f1111111200000000bf77fffdeff0015f1100000000ff77ffffaff0310f100000000ff77fbffcff0012f212222000000003b56f7bdeb70013f000000003f77fffdebf0015f11000000000377dfffefb0010f31 = true := by decide +kernel
  have h13 : Free.Cover 36 ([(19,39),(3,12),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,29,31] := Cheap.node_cover (Cheap.HC.of h12) (Cheap.CC.of h11)
  have h14 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,12),(2,35)]) (mask := 0) (j := 39) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl h13
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 40 43 0x11000000007bf7ffffe780116f00000000000030810000200000000fbf5cb7ee780022f00000000fde7ffffefc0115f100000000fdf3ffffe7c0010f00000000fdf7fff7efc0115f00000000000010008800200000000fde3eff767c0022f00000000f6f7ffffef00310f00000000fcf7ffffefc0015f11111111100000000005480aa4040200000000f4817a40ad20025f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,12),(2,35)] 0 43 71 0x4004102000002000000003ff3efdfe000022f100000000b7f7dfffe800114f00000000000300100000200000000b7f4ffefe800022f400000000dff7ffefec00310f000000000001400a00002000000005ff6bfe5ec00022f11000000008010000100002000000006fe77ffaee00022f00000000e7f7ffffee00310f100000000f7f7ffbfef00310f00000000040040130800200000000e3f73face700022f = true := by decide +kernel
  have h17 : Free.Cover 36 ([(3,12),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app (h14.app ((Cheap.HC.of h15).app (Cheap.HC.of h16))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,12),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h17
  exact h17

theorem seed36_12 : checkOwnerSeed 36 12 = true :=
  Free.cover_seed r36 (by decide) top36_12

set_option maxHeartbeats 0 in
abbrev top36_13 : Free.Cover 36 (Cert.seedSt 36 13) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 0 4 0x4000000000057bfffdff4214f40000000000773fffdff7214f2000000000077feffdff5010f4000000000067ff7fdff7210f111000000000042108401000000000000035ef7bdeb7222f4000000000077bfffdfd7214f10000000000577e575f93111f21111111000000000037feffdfdb111f000000000000020001001000000000000402000102000000000025b996dccb035f32000000000007f7ffdffd210f2000000000007ffff9ffd210f1000000000017e7ff8ffd012f34000000000007fbfedffe012f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 4 8 0x3f7ffffdf00215f0000000000401084010810000000007b5ef7bde77022f20000000005f7feffdf7f014f10000000003f5feefdf7f012f40000000003e6ffffdfbf210f140000000000020000102010000000003f4fff7cf97022f0000000001004210840120000000000f73def5bde122f140000000001f77ffbdbdf012f0000000000e7ffffdfee010f4000000000027ffffdfeb210f1000000000017ffdfdfed114f0000000000000000100120000000000054002080010000000000e2bffdc7e8032f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 8 11 0x1000000003d77ffffdbf0116f1000000003fe5ffffdbfe110f141000000003ff5ffff5bff110f2000000003f67ff775bf7012f1000000001fe6ffffddfe110f112000000001bf7fff7ddff010f0000000008421084000810000000007b5ef7bdcf7222f4000000001fe7ffa7dcfd012f2000000000bf3ffffdeff215f114000000000ff7fbffdef7010f1000000000ff39bdfdeff012f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 11 16 0x45000000017ff7fffb5000314f100000001fdf7fffb5fc0314f400000001fff7efff5fdf010f5000000003ff7ffff57ff116f2000000007df7efff57fb012f4500000001dff3ffff9fff116f1112200000001fef3d5ff9f7d012f2200000000ffe7fdffcfff210f000000007ff7ffffc7ff110f4200000000ffb7fdffc7ee012f212000000007ff5fffed7ff014f3000000007fd7fefed7bf012f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 16 19 0x45000000017f77fffbdff0115f2143200000001ef777bf9df9f012f2500000000fef7fffddfe0116f500000000fff5fffddfff116f2000000017ff7bffddfff014f4200000001f6f5bff5dfef012f5000000017ef7fffedfe0116f5000000017f77fffedff0116f100000001084210040108100000000f7b5ef7adef7022f5000000017ff7fffadfff116f00000000421084200842000000000bde77bdec7bd122f200000000040020008008200000001fa76df7a4f77022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 19 25 0x2200000001ffd7feffd7ff012f2200000001ffe7ff7fdbff012f4300000001ff77ffbfdfd0114f200000001dff7fdbfdfff110f1200000000ff77fcbfddff012f221000000002ff7ffdfdbff110f2000000017ff3ffdfdaff012f2200000000400200000080200000001bff5ffefdf7a022f44300000001fef7fff7dfa0315f2111111500000001fbf7fff5dfff110f4500000000f7f7fff7cfff016f5000000001bf7fff7ddff110f222000000000a100040800020000000134e42b350d5b024f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 25 29 0x2224200000000fdf7efff1ffb012f223300000001fef7f7ff9ffc012f300000001fbf6fbffdfff215f00000000008000000001200000001ff76fbffdffe022f4121111113000000001ef7fdffddff016f2000000000010000040002000000000067fdff9ff7121f300000001b3d7d9ebccf5015f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 29 31 0x22000000009020008102242000000016d57bf7edddb024f22211111214000000001ff7dfffddfe115f310000000080404020001020000000127b393d9c9ec025f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 31 32 0x242400000001ffe77fffdffa115f300000001fbf57fffdfff215f300000001fdf77ffbdfff010f300000000eff77fffcfff216f4000000007ff77fffd7fe116f310000000000677fffdff7210f00000000010008000000200000000ece577fbc7d7022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 32 33 0x22000000008420084210803000000017ad6f7bdcf60123f00000000100421084210100000001ef72def79de0023f1200000001fff67fffdff7115f1111111111110000000018200c100608200000000c65263291194025f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 33 36 0x2224100000000108021084210000000001ef72def79def123f00000000108021084210200000001ef735ef79def123f111111111110000000073b239dd1cee015f24200000001fff5ffbedfff114f200000001f7f5ffefdfff010f200000001fff5ffff5ffb116f33300000001bfb5ffaf5f73012f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 36 39 0x300000001f7b7ffff5f00110f100000000421004210840100000001bda77bded7b8022f1100000000ffb7ffffcff8010f0000000007b7ffffdf78116f10000000000b7bfffdfe8214f00000000000420000100200000001f7b25df7ce68022f2100000001ff57ffefdff0114f100000001ffd7fff79ffc110f4000000003fd7ffffdbbc116f00000000000201020800200000001ef55fef5d3fc022f00000000400001000004000000001bfe7fe7fdffa221f100000001ffe7fffddffe110f000000003fe7ffffdbfe110f00000000000000088000200000001ffe7ff555bfe022f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 39 40 0x10020000200000000ff77effdc000121f100000001ff37ffffdbf0115f100000000400102040810000000001bf767dfbd7e0123f1200000001ff77ffbfdef0116f100000001ff77fff7dbf0115f00000001ff77fffbdff0014f200000001ff77fffddbf0115f00000000ff337bb1dff0012f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 40 43 0x108401084200300000001eb73def79d80022f100000001fbf7fffecf80310f00000000090002000000200000001f2f7ddfedf80022f4110000000005f7fffbdf40110f00000000000010008000200000001f5f7edff5f40022f4400000000200042108400000000001cef7bdef5a00323f41100000000200042108420000000001ded7bdef5bc0323f500000001fee7fffbdfe0314f00000000108021084200300000001ee73def79de0023f11111100000000001000000400100000001fee7ff7fdbe0022f141200000001fef7fff7dfa0315f00000000200042108420000000001def7bdee5bc0323f1400000000fef7ffffcfe0310f000000001ef7ffffdde0016f110000000002f7ffffdfa0315f10000000000f7feffdfc0211f0000000060c183060c00214f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,13),(2,35)] 0 43 71 0x11100000000040081224000000000000dbb76edd8000224f1000000013ff7feffd000311f411110000000024c1800440000000000011b366cd99000224f41400000001020408300000000000000b9f3e7cf9800224f00000000000100080000200000001dff6fff7dc00022f11111110000000081c040e000002000000016c17b60bda00025f41500000001f7f7fff9df00314f00000000224000181000200000000d5b7bfe5cf00022f = true := by decide +kernel
  have h16 : Free.Cover 36 ([(3,13),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app (Cheap.HC.of h15))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,13),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h16
  exact h16

theorem seed36_13 : checkOwnerSeed 36 13 = true :=
  Free.cover_seed r36 (by decide) top36_13

set_option maxHeartbeats 0 in
abbrev top36_14 : Free.Cover 36 (Cert.seedSt 36 14) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 0 10 0x400102000810000000001bf7efdfbd7e124f1000000000bf7f7ffbe80115f22000000000f77feffbeff116f000000000084210802101000000000f73def73cef223f0000000008421084000820000000007b5ef7b9ef7123f000000000bd7feff1eff016f0000000001000800000200000000006f7f7ffbf7d122f000000000084210802100000000000373def7bdaf123f0000000001004210840110000000000f7bdef3bde023f11000000000067fdffbfe0211f33333000000000042108421081000000000031ce739ce7023f4000000000075ffffbff7115f22000000000004210802100000000000003def7bdee123f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 10 13 0x30014400800100000000fcf7ebbfa7ff026f1000000006fd7ffffb600210f5000000007bd7ffffb780210f5000000007dd7ffffb7c0210f000000004200842100422000000003de77bdeb7bc122f5000000005ff3ffffb7ff216f20000000077f7dfffb7ff215f1000000002100401084211000000005ef7bdef33de022f12000000007fd7ff7fb7ff210f000000000102040010202000000007ef5fbf7a7df023f1000000007fd7fffdb7ff210f1000000007fd7ffff37ff210f5000000005ff7ffff97ff216f33330000000069e3cc7515d6111f4112000000003ff5f7ffbbff110f11000000000084210802101000000000f73def7b8ef223f3000000001fe7d3fdba7f015f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 13 16 0x4000000002100421000000000000039ef7bdef3800323f00000001000000400000000000002dff7ffbf3c00322f11121100000000010000080002100000003fef7f7f73ffd022f111000000008102040010201000000037ef5fbf72fdf024f113000000000fb7ffff3eff110f2222000000028eb2d1d71a3a015f4400000001fbf7ffff9f80115f211200000001ffe7ff7f9fff110f112000000007bf6cf7f99ef015f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 16 19 0x3fdf7fffbbfc0110f300000003ff77fffbbbf0015f2300000003fff77ffbbffe016f11222000000008000100002002000000037d576fabadf5025f500000002bff7fffdb800116f00000002108421080210100000001ef33def5bde8223f00000003ffe7fffdbffe115f500000002fff6fffdbfff116f200000002fff77ffdbfff116f500000002fff7f7fdbfff116f00000002108421080210100000001ef73dcf5bdef223f322200000003bfa675fdbd73016f00000000004200080001200000003ffb5fff6bffe025f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 19 24 0x2108421080210000000001ef73de77bdef123f2200000003fdf7ffbfbff7015f2200000003fef7ffdfbffb015f23200000001f7f7ffefbfbf016f1444400000000000004002000100000003ff77fbf79ff0022f500000003fbb7fff7bff8110f111111100000000020040000100000000003fdf7bfe7beff121f500000002fff7fff3bfff115f123000000003f77fff7bbff015f122220000000000008000100020000000073150e62a1cc025f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 24 31 0x2200000000020000080100300000003f9f7bff7be80121f400000003fff73fffbf7f110f100000000020000080100000000003fdf7bf77beff121f1213000000017bf72f7fa5ef015f300000003fff7dfffbffe016f300000003fff7efffbfdf010f24200000003fef7f7ffbfe0112f111000000001084210800101000000000f73d6f7bdef223f2330000000336f7e6dfbcdb015f22222222300000001084210842108100000002b5a56b5a96b5023f2200000003ffb7fdffafff012f4241121200000003d6f7fadfbf5b015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 31 34 0x22111200000003fff5ffff3ffb116f000000000084210802100000000000771def7bd6f223f100000000008000100002200000003cf71f9ef3f3d025f00000000408002040800300000003bd76fdfbb7c0124f2300000003fff6f7ff9fff115f400000003fff6ff7fbffd116f100000000fff6ffff8fff115f000000001ff6ffffbdff110f200000003fdb6f77fadf7016f222400000003fff57fffbffe116f00000000008000002001100000003ff777bff9ffe022f13000000037ff77ffbbfff015f23300000003d7d57afbaf5f015f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 34 38 0x2141125000000037fd7fffebffc016f1300000003bed5f7dabef8015f21400000003ffe6ffffbffc016f1200000003ffe7fffbbfde116f214000000007fe7ffffb7de116f00000001ffc6bff997fe015f2222223300000001ef73def7bdef013f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 38 41 0x2108421080200000000001ee73def7bde0123f4214111111200000002100421000210300000001ef73def7bde0123f100000003ff77fffebff0110f11000000001f77ffbfbdf0012f33000000024f17c9e2b930015f200000003ffb7efff3ff8110f200000003ffb7feffbf78116f200000003ffb7ffdf3ff8110f200000003ffb7eedfbdf8016f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 41 44 0x1200000003f7f77fffbe00010f200000003f7f7feffaf00310f1410000000092301246020000000000364c76c98ad00225f2400000000220404408080200000003d9f3fb3e3f00025f5000000037df7fffbb000110f00000003008421880200300000000ed73de77bc00222f0000000021004e108400200000003d8f7b1ef3b80322f100000003fd75ffffbfc0214f00000003fdd7ffffbfc0210f200000003fde7fffdbfc0014f1500000002fdf7fdffbfc0010f2000000037df7feffbfc0010f100000000fdf5ffffafc0214f33000000036947bcffacc0111f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,14),(2,35)] 0 44 71 0x120000000181840c6000000000000007e63f31f8000222f00000002108421080000000000000ef73def7a000123f0000000377f7ffffb000215f1000000021080210800003000000016f73def7b000022f000000001020008100003000000036fd7bf7eb000023f2000000035ff7fbffb000014f11000000037ff7effdb000114f5000000017ff7ffff8000310f000000006043021810002000000031730b9c58000022f00000002081241030800000000001b7e5befcb000225f00000003d7f7ffffbc00116f11100000000000084001000200000003d7777aefac00025f100000003eff3fdffbe00115f00000003eff5ffffbe00015f200000003eff1ffff3e00016f = true := by decide +kernel
  have h12 : Free.Cover 36 ([(3,14),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app (Cheap.HC.of h11))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,14),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h12
  exact h12

theorem seed36_14 : checkOwnerSeed 36 14 = true :=
  Free.cover_seed r36 (by decide) top36_14

set_option maxHeartbeats 0 in
abbrev top36_15 : Free.Cover 36 (Cert.seedSt 36 15) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 0 4 0x1114000000000036ffff7ff7210f1000000000040000100202000000000037f7fe7fd7021f11111114000000000076ffff7f77214f14000000000037ffff7fe7210f3000000000000241428410000000000060c1830604224f1000000000017fdff7ff8110f2000000000000000002101000000000017efff7deb022f10000000000177eff7ffd110f1000000000000080040001000000000017777f3ffd022f113000000000000000100801000000000007fbfe5f7a022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 4 7 0x41111000000000084200842102000000000373def73daf023f111111000000000090004800242000000000027f8177c0b025f0000000001b7ffff7fd8210f440000000001f67fff7fdf214f10000000000100000000810000000001a57ffb7fd7022f10000000000f7bffd7fef012f311140000000000040800000010000000000c102060808200000000003285f077e6034f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 7 11 0x44000000003fb7fffe7bff210f000000000010008000002000000003de7ff7e7bff022f1000000001ff7ffbf7dff012f1000000000eb7ffff7ee0210f3000000000004002000012000000000ef3ffdd7efe022f0000000004210802100420000000003d6f7bd6f7b022f0000000000020012000020000000000100404200010000000007e5fba95f7f032f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 11 14 0x500000001eff5ffff5fff116f4000000000ff7bfff5eff114f3200000000008004000001200000001ff75fbff5e6e022f500000000f7f7ffef6fff116f000000000037ffff6ffb110f00000000004002000000200000000ffb7fdef6ffb022f41000000007f77ffff76f0016f2000000007ef5ffff77ff115f5000000007ff6ffff75ff010f111111230000000001f6ffff77df214f33000000000077efff77f7114f2000000000000400100002000000003f74adc87785024f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 14 18 0x100000007f7f7fffd6f00310f100000007fee7fffd7ffe110f400000007fff7bffd7f7f010f500000006fff7ff7d7fff116f22200000007f7e7bf7d7eed012f4400000007fff7dffe7ffe015f100000004210040100421100000003def7bdee7bde022f5000000037ff7fffe3fff116f2000000028000040000012000000057bf7d1fe3ff6022f411300000003fef7f7f73ffd012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 18 21 0x500000006f7f7ffef6000110f4200000005fff5ffef7fff115f2200000006bff5ffef7f6f012f444500000003fef7fff77fe0116f500000007fbb7fff77ff8110f200000006fff5fff77fff115f00000000408002040810100000007bf76fdf377ef023f11222222000000000014008001002000000069ea0bd775e8a022f4200000007eff77ffb7fff215f1500000005fff7fefb7fff116f2000000008001000000002000000076ff66efb7fdf022f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 21 28 0x2000000008421004210802000000077b96f7bd6f78122f5400000003fff7f7fe7fef110f2300000007feb7f7fe3ffd012f212300000007ff77fb7f5ffe012f00000007ffb7fdff7ff8010f00000000408100040810200000000bf76fdfb67ef123f00000007ffb7fdff6fff012f400000007fff7deff7ffe015f40000000001f7feff7fdd110f00000004002000100800200000003ffd7deef77df022f42200000005ffe7ff7f7bff012f4400000006fff7ffbf7dff012f200000004210042100421000000003def3bdcf7bde222f24000000077ff3ffdf7efe012f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 28 32 0x222400000007fff37fff7ffb115f11300000007eff77fdf7fff010f130000000001b77fff7fdf210f0000000020c001020418200000007c6336e5d7ac7024f2400000007fff3bfff7f7f110f200000007fff7bffd7f7f110f40000000000f6bfff7fef214f00000007f7f3bffd7fef012f223200000007fbf7dffe7fe7012f22111214000000000077efff7ff3112f00000007dbd7edef76f7015f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 32 34 0x2222400000007ffe5ffff7fee115f400000007fff5fbff7ffb116f400000007fff5fdff7ffb116f400000007fff5ffdf7ffb116f400000003fff5ffff3fef115f00000004402000100080200000002af05f9cf3f7f022f2200000004210040100421100000003def6bdef7bde022f00000000000000040002200000007fff6fff37ffd324f0000000000200842108420000000003d6f7bd6f3b122f00000000000004002000200000003dff6f9f75fbf022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 34 37 0x2300000007f7e7ffff5f00110f100000007ffa7ffff5ff8110f000000008421004210841000000077bc6f7bd6f7a022f500000007bfe7ff7f7ffe010f200000007ffe7ffef7f7e115f1000000007fe7ffff57fe110f4000000003fe6ffff7bfe214f00000005f7a7f76f73fe012f22200000007bff2ffff7fff216f200000007fff3dfff7fdf115f2400000001fff3ffff5ff7116f000000002100421000211000000001ef3bdef7bde222f34000000000002ffff7ffe214f000000077df2dfdf5afe012f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 37 39 0x7efb7ffff7e00110f00000000421004210840100000007bda77bde77b8022f100000000210042100420100000000deb7bdef6bd8222f00000007efb77dff6ff8012f21200000007ffd7f7ff3ffc110f00000002108420084210200000005ef53def73dec022f00000007ffd7fffb7ffc314f4000000007fd7ffff76fc115f300000000200002000400200000003dfd7e4fb73ec022f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 39 42 0x400000007fdf7efff7fc0012f1400000000000008004000200000007fef7f5bf3fe0022f500000007fb77fffb7f80314f500000007ef75ffff7ff0215f1200000007ff77ffdf7ef0116f00000004210042100420100000003de77bded7bd0222f400000001ff77ffff5bf0115f1000000001f77fffe7df0110f00000007fb75fbdd5df0012f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 42 46 0x441400000000004085871400200000006dbb37a586800024f00000004000082040000200000003eff77dfb7e00022f100000000000054024400200000007f7f6abfd3b00022f44000000000000200100003000000077bf7dffe7000122f500000007f3f7fffb7f00314f500000007faf7fffd7f80010f111111400000000000020010000300000007fbf7dff67f80122f415000000000bf7fffb7e80314f40000000172e5cb972e00214f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,15),(2,35)] 0 46 71 0x200000003fff7fffb0000215f400000005fff7fffb4000215f4400000006fff7f7bf6000012f0000000008040020000020000000777f3ffdf7000022f11141100000002015500aa00002000000059ea2cf516000025f = true := by decide +kernel
  have h15 : Free.Cover 36 ([(3,15),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app (Cheap.HC.of h14)))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,15),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h15
  exact h15

theorem seed36_15 : checkOwnerSeed 36 15 = true :=
  Free.cover_seed r36 (by decide) top36_15

set_option maxHeartbeats 0 in
abbrev top36_16 : Free.Cover 36 (Cert.seedSt 36 16) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 0 11 0x3ff7fffefbff115f000000001ff3fffefdff214f1000000001ff7ffdefdff214f000000000ff7fffefcff214f00000000007003801c001000000001f83fc1ee0ff022f000000000100421084202000000000ed7bdee7adc323f1000000000100421084212000000000ef7bd6e7ade323f000000000100421084212000000000ef7bdee78de323f000000000002108420082000000000035ef7adef3123f000000000fd7bf7efcfb114f000000000421084210002000000000356f7bcef70122f000000000777fffeff7f110f0000000003d7fffeffbc016f0000000003f7effeffbf115f40000000003f7f7feffaf010f1110000000002108420080200000000001e77bdef6bd223f0000000003d7e5fafcbf015f310000000001f77efeffdf114f320000000001f7fedeffdf114f310000000001f7fefeff9f114f30000000001e77bdef79d113f0000000000f7fffeffef115f000000000077fffefff7115f22000000000007fffefffe115f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 11 15 0x421300000000000100002000200000003fef4ffde9ffb025f442100000001ffe5fffedfff110f2500000001dff7ffbedfff010f133200000000001000800400100000000bf65fb2ed97e022f1112100000000fff7fff6efff110f00000000fff7fffaefff110f2200000000ff177fe2effc015f000000000100421084001000000005ef7bdee7000323f000000005ff7fffef7ff116f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 15 18 0x4420000000ffef7dffcffff110f0000000ffff7ffecffff215f20000000008064000403210000000db7f19fecbfcc026f4114500000007bef7fffe7fe0116f00000007ffb7fffe7ff8110f211200000007ffb7f7fe7fff110f11500000003fff7ffde7fff015f200000007fff7fff67fef316f500000001eff7fffe5fff016f112222000000068eb2d1d65a3a015f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 18 21 0x430000000fffd7ffeeffbc016f1120000000100802000040220000000edf57dbeafb7d025f100000007ff77fff60000316f10000000fbff7f7f6f800014f3320000000fff777ff6ffff210f0000000ffff7fbf6ffff214f50000000bfff7ffd6ffff015f33000000000377fff6ffbf210f300000007bde77bd6f7bd113f11120000000000100002000020000000ffbc7ff78ffef025f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 21 25 0x120000000210842008421000000000def735ef6bdef123f240000000001f7fefeffdd110f0000000bf7f77efeefdf015f441210000000200100000040000000000dffe7ef7efbff122f1110000000000040000100220000000007f3ff7eef7d121f2000000075bf6eb7edd6f015f2300000007fbf7ffbeff80115f50000000f7fd7ffbefffc216f22300000007fff7ffbcffff115f1220000000421004210842110000000b5ad6b5ac6b5a023f442112220000000400008000100020000000aeef75ddeebbb025f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 25 31 0x2230000000ff7f7bffcffef012f22211200000001fff7dffedffe115f1200000002fff65ffecbff015f2300000007fff7effeffdf010f22111330000000100002000040020000000ebbe7d77cfaef025f22200000008004002001000100000007ff37f9fecffe022f0000000421004010842110000000bdef7bdee7bde023f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 31 33 0x222200000007fff6fffe7ffd116f000000001ff6fffefdff110f30000000fcfb6fffe7df7016f2220000000ffdf77ffeffc0214f00000008421004200840000000007bda77bdef7b8122f50000000f7ff37ffeffff216f30000000fff775ffeffff210f00000008440100802110200000007bbf6777edeef024f130000000f7ff77fbeffff216f30000000f7ff77ffaffff216f400000003fff77ffebeff110f300000000ff777ffeefff210f4000000003ff77ffefaff110f40000000001777ffeffdf210f30000000000777ffeffef210f0000000dadb353baabcf111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 33 37 0x210000000fff67dffefffe210f20000000fffe7ffeeffde116f20000000000009000000410000000dffe74feeff7a026f30000000ffef3fffef7e0110f0000000ffff3fdfeffff215f000000007ff3fffef7ff110f0000000000004000002210000000ffef3bdfef7dd026f222111200000000008004000001100000001ff75fbfedffe022f4000000007ff5fffef7fb116f100000005eff4bdfe97bf015f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 37 39 0x244240000000fffb6fffefff0015f0000000421000210842010000000bdeb7bdee7bd8023f11213000000005fb7fffef7f8215f33000000055fb6abf6d578015f210000000fefd7fdfefe00314f120000000fffd7ff7afffc114f2200000007efd7bf7efdf8114f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 39 40 0x4210042108000100000009de77bdee4000323f20000000fdf77fffefc00315f0000000fff75fffefff0210f0000000fff77bffefff0110f0000000008004402201000000000ff7779bfcdfe0122f0000000fff77fbfefff0110f0000000fff77ff7efff0110f00000008421084200840100000007bd677bcef7b0223f0000000fff77fff6fff0110f000000000210842008401000000003d677bdef3b0223f30000000cdf759b66fbe0016f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 40 42 0x40000000421004210840010000000bdc77bdee7bc0323f0000000421004210840000000000bdcb7bdee7bc0323f10000000421004210840010000000bdcf7bdae7bc0323f120000000ffdf7fff6efc0310f10000000efd37dfa6fbc0015f44420000000210042108420010000000dee73def6bde0023f30000000ffed7fffef7e0115f110000000002000000800030000000ffcf7effe7fe0022f111111110000000006f7fffcff60110f000000000242004840002000000065c14cb829960025f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 42 45 0x20000000081401028020020000000f6eb7edd6fc00025f00000004210042100000200000003d6f7bdee0000323f44150000000ff3f7fffeef00310f00000008401084200800300000007b5e77bdef700023f11111111100000000210042108400000000001d6f7bdee5b00323f10000000042108420000030000000035e77bdef700223f00000001e1d63c3ac700215f4110000000ffb77dffeff80112f11120000000ffbf7ffeeef80310f000000002100421080001000000001af7bdee7b80323f00000008000100002000200000006eb76dd6edb80025f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 45 51 0x8002100040000000000003ffd6fffa8000225f0000000020800410000000000000ddf77fbeec000225f150000000efff7ffb6e000112f00000000060020c0000020000000ef9b7df36e000025f15000000077ff7ffeef000016f000000040e0291c0500020000000b71756e2ea000025f0000000100020050000010000000488244122080020000000a37d1be8cf000032f0000000fd7f7fffefc00115f0000000108021084200030000000ed7b5ef7adc00023f0000000408002040800030000000bd7e7dfbe7c00024f0000000210842008400030000000dcf73def6bc00023f20000000fdff7fff6ec00310f10000000040000c00000020000000f97a7f2f4fc00025f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 51 71 0x500000005fff7fffa0000016f00000001004210840000300000006f7b5ef7a0000023f1111500000007fff7ffec0000116f00000000004000080000000000005f7a5bef40000225f = true := by decide +kernel
  have h15 : Free.Cover 36 ([(3,16),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app (Cheap.HC.of h14)))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,16),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h15
  exact h15

theorem seed36_16 : checkOwnerSeed 36 16 = true :=
  Free.cover_seed r36 (by decide) top36_16

set_option maxHeartbeats 0 in
abbrev top36_17 : Free.Cover 36 (Cert.seedSt 36 17) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 0 5 0x30000000000000210842120000000000f7bded7bce022f14000000000003fffdffee214f0000000000f73ffdf7ee012f3111114000000000077f7fdfbf7014f4000000000077fbfdff77110f3000000000021084010801000000000016f7bdef73222f0000000000121000000000000000000658f6c7b63122f0000000000009008800010000000000376ff57ffb022f3111111113000000000011104888240000000000002c9356498125f34000000000007effdffbe211f000000000000044020001000000000007bbbddfbe022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 5 9 0x810004081000000000fb77efdfaf0223f0000000008421084200820000000007a5ef79def6122f4000000000ff3fffdfefe214f000000000040810004080000000000fb77e7dfaf7223f110000000004210840100410000000003d6f7bdee7b222f333000000000300800000221000000000ca37f55fe14022f420000000006f77ffdff7f210f40000000007f7f7fdff6f010f0000000000021210010010000000003f565edfe7f022f120000000000010028000010000000003f6ff95ffbe022f0000000001004210840120000000000f73ded7bde122f120000000001f7fff9ffdd014f40000000001f7effdfedf110f0000000001002041000010000000000f75db8fedf022f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 9 13 0x400000000f7f7ffedefff010f00000000fff7fff5efff110f00000000fff7fff9efff110f500000000bff7fffdcfff215f00000000004002000000100000000ffb7fde1cfff022f5000000003fd7fffdf7fc215f000000000421084010841000000007bd4f7bde77b222f2000000007ef7dffdf7ff210f1000000007fd5defdf7ff012f24000000003ff7ff7dfbfe010f000000003fe7ff7dfbff012f4000000001ee7fffdfdfe210f000000000040810004080000000001fb77eddf9f7223f000000000000044000001000000001fe7fb9dfdff022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 13 16 0x100000007fdf7fff97fc0010f00000007fef7fffd7fe0210f11200000007fcf7efed7ffb012f00000000210042108400100000003daf7bded3b80322f2200000003f7d7fffdbffc115f1000000000421084010841000000007bd6f7bda77b222f300000003fad7f7fdb7fd012f100000001ff67fffddff0110f200000001eff7fbfddfff116f000000008421080010841000000017bd6f7bdcf7b022f3300000001ff77fbbddfbe012f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 16 19 0x50000000fbff7fff9f800314f50000000fdff7fff9fc00114f50000001deff7fff9fe00116f0000001020400100040810000000fdfb77ef9fbf7223f50000001dfff7fbf9ffff116f200000007fff7fff97ffd114f20000001f8ff77bf97fdf012f400000008420084200842200000007bde77bdcf7bc122f20000000bfff5fffcffff114f20000000f7ff77ffcffff116f00000008421084200842200000007bde75bdcf7bd122f00000008421084200842200000007bde77bd4f7bd122f320000000ffbe55ff4ffb7012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 19 20 0x45500000007fff7fff10000314f150000001f7ff7fff5e000310f4150000001efdf7fff5ffc0115f150000001bffb7fff5fff8116f10000000a420085210842300000015bde77ad4f7bc023f20000001efff3fff5ffff115f150000001bfff6fff5ffff116f30000001ffff77ff5fffe016f111150000001efff7fff1ffff115f50000000efff7fff4ffff115f500000006fff7fff57fff115f300000000fbf7fff5efff110f222223000000000084210042002000000000073def5bdef123f220000000638806b506103014f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 20 24 0x50000001dfef7ff7dc000114f20000001fbfe7ff7dfffe110f30000001dffe7ff7dfbff012f44000000001ef7ffbdfdff210f0000001efff7ffbdfdff012f40000001f7ff7ffdde000310f50000000ffdf7ffddffc0116f0000001ffef7ffddffe0010f50000000fff77ffddfff0116f20000001bffe7ffddfffe115f250000000ffff5ffddffff116f20000001bfff6ffddffff115f20000001f7c60ffddfeff012f230000001ffbf7ffedef80310f2220000001fbbf5ffedff6f012f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 24 29 0x23400000017fff3effdffdf110f2330000001ffdf3effd7ff9012f0000001ffef7f7fdffe0010f0000001084210040108400000000f7bd6d7bdef7b122f0000001084210040108400000000f7bd6f5bdef7b122f00000000100000000400200000003eff7f7fdbbff124f30000001ffef7d5fdbffd012f4210000001000800000200000000000fff57fbfddffc122f10000000210842008421010000001def73daf5bdef023f110000000004210840100410000000003d6f3bdef7b223f3300000017f5d3faedfd76015f300000016fff7fdfd0000110f2200000017ffb7fdfdefff012f400000008401084210840200000017bde77adcf780022f220000001bfdd7fefdf7ff012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 29 33 0x2240000001ffff6dffdfdff110f0000000102040010204010000001efdf2f7eddfbf023f20000001ffff6fff5fff7115f40000000007f6fffdff7d116f30000001bdff6d7f5ff3f012f0000000004000010020030000001febf77fedfc00121f220000001ffff77fddfffb115f20000001ffff77fedfffb115f40000001ffff77ff9feff110f0000000000210840108410000000001d677bdef5b222f0000001fefe77fc9ffdf012f230000001ff7f7bffdffef012f22224000000000007dffdeffe114f0000001ff9f7dffcfff6012f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 33 36 0x22240000001ffff3fbfdfff7116f30000001bfff3ffddffff015f300000002fff3fffdbfff216f400000000fff3fffdeffe114f4000000000ff3fffdfefe214f4000000000073fffdfff6114f30000001a7ff3fbddaef5012f240000001ffff57ffdfffb116f40000001ffff5bffdfffb116f140000001ffff5fbfdfbff110f0000000108401084210800000001ef7b5ef69def7122f3000000003ff5fffdf7ff215f4000000001ef5fffdfdff210f0000000000408100040800000000007b57efdfb77223f0000001fbff52bedf57f012f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 36 38 0x210000001ffdd7fffdbfc0110f40000001fffd7fbfdffbc116f50000001f7fd7fefdfffc010f00000003ffd7fffdbffc110f5000000003fd7fffdf7fc215f0000001bfdd7fafdb7fc012f2210000001fbfe7ff7dfffe010f0000000108421080210810000001ef7a5ef79def6022f300000003f7e7fffdbffe015f20000001d7fe7ff79bbfe012f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 38 40 0x240000001fff37fffdfef0116f10000001fff75fffcfff0110f10000000108420084210010000001ef735ef79def0022f211400000003ff77effdbfb0111f230000000fff35aafd9bf0012f441230000001fdfb7ffddfc00114f241140000001fffb3fffdfff0016f20000001fffb6fffdfdf8115f1111150000000f7fb7fffcfff8016f0000000008021084210820000000077b5ef79d6f0123f140000000000b3fffdffe8214f30000000a82b26adcf3e0014f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 40 44 0x20000000421004210840020000001bd6f7aded7b00322f120000001ff7f7ffedef00310f40000001ff7f7a7edfb00012f0000000210840108420030000001deb73def5bd80022f20000000ffbf7fff8ff80314f0000001ffbf7dffcff80012f120000001ffdf7fefdff40114f400000007fdf7fffd6fc0310f00000000fdf7fffdefc0115f1000000003df3fffdfbc0214f0000001ffdf7eefd6bc0012f2240000001ffef6fffdffe0110f50000001bfef7f7fdffe0010f20000001ffef7fbfdf7e0115f200000013eef6f3fdbfe0012f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 44 45 0x244140000000100000040000000000001e6ff7ffbdf000322f50000001faff7ff7df800010f11111111111111150000000feff7ff7dfe00015f1150000000fef77fffcfe00010f1500000003eff7fffdae00310f11000000000c6318c430003000000006394e739c600223f1000000000421084010003000000000bd6f7bdec00223f0000000002e001700000015f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 45 49 0x1004210840000030000000e7bd6f7bde000222f0000001ebff7fffde000116f10000001efff7fefde000116f40000000022000400000020000001e15f7fabde000022f110000000000040220000020000001f7cf3fdddf000022f0000001dbff7fffdc000115f10000001fbff7ff5df800110f00000003bff7fffdb800115f0000000000020019000020000001dbff5ffc4b800022f450000001f9ff7ffbdf800110f1110000001fdff7ffbdfc00110f0000000401004210840020000001bdef7bde57800322f500000001dff7fff9dc00314f0000000f9ff2bfb5dc00012f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,17),(2,35)] 0 49 71 0x8800400000020000000ff777fbfc0000022f500000007fff7fff80000314f500000017bff7fefd0000311f1111000000020441912000000000000059b366cd90000224f4110000001bff57fefd8000012f100000004000001000000300000019ffd7fefdc000022f114400000004410080048000200000019bad36fd90000024f = true := by decide +kernel
  have h17 : Free.Cover 36 ([(3,17),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app ((Cheap.HC.of h15).app (Cheap.HC.of h16)))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,17),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h17
  exact h17

theorem seed36_17 : checkOwnerSeed 36 17 = true :=
  Free.cover_seed r36 (by decide) top36_17

set_option maxHeartbeats 0 in
abbrev top36_18 : Free.Cover 36 (Cert.seedSt 36 18) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 0 14 0x408102000810000000001bf76fdfbd7ef124f00000000084210802108100000000f7a5ef7bcef6223f2000000000a4081004204100000000f5a77efbad7b026f2000000007fd7fffbf7ff115f1000000003ef7dffbfbe0115f21000000003ff6dffbfbff115f3000000003df77ffbfbff116f0000000008102000810210000000037e7dfbb7afd024f1000000003ff7dffbf3ff115f332000000003e767fbbf3b3016f1000000000ff77ffbfc00211f2000000001fd77ffbfdff214f10000000003d7fffbfdbf214f000000000100200044800000000000ef75ffbb93f121f310000000001f7effbfedf010f000000000ff77ffbfedf112f2230000000001f77ffbffdf112f22222 = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 14 16 0x1000000400000200000002fff7ffbb0000321f100000007eff77ffb7e00211f500000007f9f7fffb7f80210f00000001084230802100000000006f6b5cf7b5ee0222f500000005ff77fffb7ff0216f00000004081000400102200000003f7e7dfbb7efd023f200000007ffd7fbfb7fff214f500000005fff7fdfb7fff216f3000000077ff7fffa7fff215f4000000007ff7fffb6fff215f000000002201104802442000000005df6efb375bb121f340000000005f7fffb7f7f210f300000003ea77d9fa637e111f00000002008421080200200000001ef73def3bc00123f2100000003fef5fffbbfe0115f00000003fff5fffbbfff115f200000003ffd7dffbbfff110f00000002108421080210200000001ef73def33def123f33200000003e6f5dffb37ee016f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 16 19 0x4210042100000100000013def7bde90000323f20000001084200840108420000000f7bd6f7b9ef7b123f100000001084210800108100000000f7b5ef79def7223f00000001000020000400200000016ffe6dff8dbff025f120000000fdf77fffafff0115f1130000000fdff7ffeaffff115f50000000f7ff7fff8ffff116f4000000000377fffaffbf110f20000000fef67fde8ffbd015f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 19 20 0x10000001ffff5fff00000310f50000002f7ff7fff20000215f5000000377ff7fff30000215f50000003d7ff7fff3c000215f0000003f7ff7fff3f000215f40000003ffef7fff3fde0016f50000003dffd7fff3fffc216f20000003fffd77ff3ffff214f150000000200840100421020000003def73def3bdef022f50000003dfff7ffb3ffff216f200000003ffd7fff3bfff214f33333000000057ed71fb3be1b111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 20 21 0x11450000003dff77ffebfff0115f1150000003ff7f7f7ebffff110f500000037fff7ffabffff116f133220000003f3d67e7a9fcf5015f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 21 24 0x3dfff7ff7bc000216f50000003efdf7ff7be000210f0000003fbff7ff7bf800110f0000003fffd7ff7bfffc214f30000003ffdf7ef7bffff210f33000000188100200009880000000243ed7cf7bd667121f0000000010020000080110000003feff5ffbbf7fe021f00000000421084010000300000037bde77bda0000123f400000004210042108000100000039def7bdcb4000323f00000008021084010800300000037bde77bdaf000123f0000002480000100000000000001b7fe7fedbfffe126f10000000080040000010000000003f7ff3fbdbfeff122f0000000421004200842110000003bdef7bdcb7bde023f1300000008421004010802300000037bde77bd2f7bd123f00000000421084010842300000007bde77bda77bd123f2000000111380c0022711100000020ac672bc158ce027f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 24 31 0x230000001ffff7bffbff7f010f220000000210840108421000000003def73d6f3bdef123f330000000020000400008020000003e9ff7d3fbfa7f025f150000002bfff7f7fa0000110f500000037bff7f7fb0000114f0000003bfff7f7fb8000110f0000003dfff7f7fbc000216f50000003b7ff7f7fbf000110f5130000003bfef6f7fbfde0110f30000003fff97f7fbfff8214f0000001084010042108420000002f7bd6f7b9ef78122f10000001084210042108400000002f7bd6d7b9ef7b122f0000001084210002108420000002f7bd6f7b9ef7b122f30000000004210042100420000000003d6f7b9ef7b122f3000000217e9797bbfe5f111f0000000100200000801010000003effd7fbfb7fef021f100000028000008400000100000017fff7f6bbffff026f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 31 33 0x22240000003fffe6fffbffde016f1130000001fbff6fff9ffff015f21100000037e7e6fcf9df9f015f2222121111112333330000000010000200004020000003949f7293ae527025f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 33 38 0x2221120000003fffd7fbfbffbc116f113330000003bcfc779f9ef3c015f30000003fffe6fffbdffe110f0000000210840108421010000003def63def3bdee023f40000003fffe7effbffde116f330000000100000008000010000003effe6cff3ff76026f0000002108421080210800000001ef7b1ef7bdef7123f222240000003ffff5effbfbff110f00000008010020000080100000037fef5df7bff7f221f334000000000075fffbbff7114f0000001ef7b5ef7bdef7013f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 38 41 0x20000000000030000004010000003ffef4fffbf7a0026f244250000003ff777fffaff00314f40000003fff73fffbf7f0010f40000003fff75fffbfbf0010f110000000421000210842010000003bde77bdeb7bd0022f20000003fff77ffdbfef0116f0000003fff77ffebfff0114f50000003dff77fff3fff0216f0000000108421080210010000001ef735ef79def0222f3334000000000157fffbffd0214f300000018004006003000100000027073039c1ce00022f200000002040010200000100000039fbb7efdb8000324f20000003fffb77ffbff78116f20000003fffb7ffbb7ff8110f0000002108021080210800000001ef7b5ef5bdef0123f2300000033ffb77f9bfdb8016f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 41 43 0x20010000200000005402201500a8010000003abbd5deaaf500032f0000003ffdd7fffbffc0110f40000003ffde7fffbff40015f50000001efdf7fff9ffc0016f10000000400008040100020000003bfdc77fb8efc0025f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 43 46 0x150000001f9ff7fef80000311f0000000000020010000030000003f9ff5ffebf800022f0000000040000100200000000003f9f77fefbdc00321f111000000005fd7fffbf400214f0000001f9f76fdfbf400114f11150000001feff7fff9ee00310f0000003fefc7fdf9fe00015f50000003f77f7fffbe000310f50000003fb7f7fffbe800310f50000003fe7f7fffbee00310f0000001080210842100010000002f73d6f7b9ef00023f0000000420004210840010000003bd6f7bdeb7b00323f0000000040000100200000000003fb7b7fefbdf00321f111110000000421004210840010000003bd6f7bdcb7b00323f50000003ff7f7ffe3ff00110f450000000017f7fffbed00310f10000000007f77ffbfe00212f0000001100922012440000000002e2225c440b800225f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 46 53 0x20060600c0000020000000ff9f1ff3a0000025f00000004210042100000000000031def7bdeb0000323f00000020408002000000300000017bf76fdfb0000024f1100000035fff6bffa0000215f110000000040808810000020000003bbe7777cb8000025f00000004210042108000100000039d6f7bdeb4000323f10000000001404028000020000003df6b7bed3c000025f2000000009804c022000000000003e67f33f99e000222f000000084010842100003000000373de77bdaf000023f11120000003f7ff7ffdbe000310f20000003f7ff7fff3e000310f000000042c008581100000000003b50b77a12e000225f0000001886318c63180010000002739c67398e000023f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 53 71 0x421004210000000000001bdef7bde80000223f = true := by decide +kernel
  have h15 : Free.Cover 36 ([(3,18),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app (Cheap.HC.of h14)))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,18),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h15
  exact h15

theorem seed36_18 : checkOwnerSeed 36 18 = true :=
  Free.cover_seed r36 (by decide) top36_18

set_option maxHeartbeats 0 in
abbrev top36_19 : Free.Cover 36 (Cert.seedSt 36 19) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 0 3 0x32000000000027eff7fffb214f1000000000033eff77ffb012f000000000004210042100000000000013def79ded222f00000000000008104800200000000000450a004041000000000013a74793f9032f000000000000421084200000000000007b9e77bde322f134000000000007fbf7dfd6012f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 3 6 0x100000000410000000001e7fff7fbdb224f1000000000017ffb7ffdd114f0000000000008004100010000000001f77ff3ebdd022f40000000000f7bff7feef011f1130000000000f7bbf5f7ef012f1000000000004210042100000000000053def7bde4223f1111000000000004210042100000000000073cef7bde7223f11111111111111114000000000037fff7ff77016f1000000000077fff7ffe7016f000000000004210042100000000000013def7bde5223f00000000001480424025215f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 6 10 0x4000000001fb7fff7fdf8115f14000000001ff6fff77dff110f5000000001bf7fff7bdff210f0000000017b7ffb73dff012f4000000000ff3fff7febf315f11000000000ff3ffd6feff012f41120000000007b77ff7ff7f116f10000000000400001002020000000007b7f7f6ff5f021f1140000000007e7fff7df7f010f1410000000007f6ffd7fb7f011f200000000000000800004200000000037667578b7a024f000000000004210042101000000000373def7bda0222f30000000003f77ff7ffbf115f40000000001200001000010000000002567ff6ff3f022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 10 12 0x1084210042103000000006f53def7b5ec222f140000000077f7ffe7f7ff010f43000000001001800020002000000006fd67ee7d5fb022f000000000200842108422000000003de77bd6f3bc022f14114000000003ff7ff77fbfe010f10000000001004210800120000000000f7bde77bde122f0000000000004000010010000000000f7bff7faef221f32000000003fe79a37fbcc012f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 12 13 0x44400000000ffb7fff7eff8310f00000000ffd7fff7effc110f00000000210040108421200000000def7bde76bde022f00000000fff7ffb7efff110f00000000108421004210100000000ef73def5adef222f00000000fff7fff7afff310f000000003797fdb5afff012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 13 15 0x4400000003fbf7fff7af80310f000000000102040010201000000007ef5fbf7a7df223f00000000010008000002200000002faf7f7f7b7fd022f14200000001fbd7fff7dffc115f111111111000000001084210040101000000000f73def79def023f22000000000002108401082000000000015ef73def5123f0000000046002300118020000000131c498e24c71025f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 15 17 0x4440000000210840100421030000000def73def6bdef022f45000000037ff7fff6bfff116f40000000000f5fff6ffef114f20000000ef9f7dfe6bfe7012f4500000007bfd7fff77ffc116f1500000007eff7ffd77fff010f44430000000001f7bff77ebe211f00000000020010000004200000007ddd7ef977fbb022f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 17 20 0x450000003dfff6fff3ffff116f20000003ffdf77ff3ffff110f300000003fff7fff3bffd114f300000000fff7fff3effd114f230000000001f7fff3ffdd114f0000000006000000000020000003fe9f67ff3a7df022f441150000001fbff7dff5ffff115f150000001fbff7fff1ffff115f20000000ff7f71df1ffef012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 20 23 0x430000007ffdf7ffb7ff80315f50000005ffef7ffb7ffe0116f20000007efcf7ffb7fdff012f430000007fffb7ffd7ffe8114f20000004a5294a5014a52300000035ad635a56b5ad122f42220000007f7fb3ff47fcfb012f50000007dfdf7ffe7ffc0115f500000077fff7fbe7ffff116f0000000040220000008020000007fbdd5fbe7ff7f022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 23 28 0x444300000003f7f7f7f7bfff015f000000000084210042101000000000173d6f7bdcf222f4000000000017f7f7fbfd114f0000005dfef7f7f7bfdd012f450000007dff77fbf7fff0110f24000000000007fbf7fdfe114f0000006fff77fbf7dffe012f420000002040818104081020000005fbb767cf3e7ef024f0000001020408002040800000006fdfb76ef5fbf7123f20000000400200000080020000007bffd7eef5f7ff022f40000000421004210840010000007bcef7bd677a00322f50000003fffe7ff77fffe116f150000003ffff7ef77ffff116f220000007defe7cf777bff012f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 28 31 0x250000005ff7f7bff7ff00110f250000006ffff7bfd7ffff016f30000001fbff7bff5ffff015f0000000007f7bff7ff7f110f30000007bf3f7bfd5ff6f012f4421100000001084210840108100000000f7b5cf73def7023f200000000fff7dff7effe115f000000000000000100082000000000017dff6fff5122f0000004418220c11060820000002b27d593e2c9f5025f44211112000000000004210042101000000000003cef7bdee223f000000400020001000082000000375fd3afe5d7f6025f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 31 34 0x40000007f7ff5fff7e000310f240000007ffff5fbf7fffb116f40000007ffff5ffe7fffb116f40000000007f5fff7fb7f110f0000007f3ff5fbe7ff7f012f240000007ffff67ff7fdff110f20000007ffff6fef7fdff110f20000007ffff6ffe7fff7115f40000000003f6fff77fbf114f0000007fdff67ee7ffbf012f220000000ffff77ff6fffb115f0000000000377ff7fffb115f0000000010000004202020000003feff77ff2dfdb022f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 34 37 0x200000001ffe7fff7dffe110f40000000003e7fff7ff7e210f00000002000002a0040020000007cffe7fd57db7e022f24220000007ffff3ffd7efff310f20000003ffff3fff3ffdf115f00000001020008100040200000000fdf3f7e7dfbf123f000000001080210042100000000006f73def7b5ef122f20000007f2ff3ffd3d6ff012f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 37 39 0x2220000007fffb7fdf77ff8110f100000000fbb7fff7eff8210f00000000000020800000200000077bfb7dd77eff8022f240000007fffd7f7f7ffbc116f50000007f7fd7fef7fffc010f0000001084010842108430000006f7bd6f735ef78122f0000001084010842108420000006f7bd6f795ef78122f120000003fffd7fff3ffbc116f000000001084210042101000000006f53def7b5ec222f10000000000001000000420000007bffd7e643f6f8022f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 39 42 0x21111120000007ffdf7ff77efc0310f10000000421004210840000000000bdcf7bde67bc0323f110000005218210c1486000000000296494b3425980225f0000002000000800400020000005ffef7f7f7bfe0022f22100000001ff77fff6dff0110f0000000400000800000020000006bff77f3f7dff0022f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 42 46 0x40000000001010000000020000007f5ef6fff7fc00022f130000003feff77ff7fe00010f150000002feff7fff3fe00314f40000007fefe73ff3fc00012f420000000200001020400010000007df3f7efd7bf00323f40000007ff7b7fff7ef00310f140000001ff7f7fff5ef00310f50000000ff7f7fff6ef00116f0000000410120020000020000005ae3a5bfd4ff00022f241410000000001004210840000000000002f7bde77b00323f00000000081020408100000000079f3e7cf973e00224f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 46 52 0x4400000067fff7fff30000215f00000002040010200000000000079fbf7efd78000224f0000001000000004000000000006dfff7fff3c000225f0000007efff7ffb7e000115f40000007efff7ffa7e000012f444411111411000000467f637fb1b000215f4411111114110000002a0115008280000000000443e223f111800225f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,19),(2,35)] 0 52 71 0x410000003fbff7fef00000211f400000006081030600000000000059f3e7cf940000224f0000000100000040000000000006efff7ffb60000222f = true := by decide +kernel
  have h19 : Free.Cover 36 ([(3,19),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app ((Cheap.HC.of h15).app ((Cheap.HC.of h16).app ((Cheap.HC.of h17).app (Cheap.HC.of h18)))))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,19),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h19
  exact h19

theorem seed36_19 : checkOwnerSeed 36 19 = true :=
  Free.cover_seed r36 (by decide) top36_19

set_option maxHeartbeats 0 in
abbrev top36_20 : Free.Cover 36 (Cert.seedSt 36 20) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 0 15 0x2400000003fed7ffefbfe0110f4000000007fd7ffefb7ff110f000000008001c044000e10000000376f63fabb7f1026f200000001f7f7ffefdfff110f250000000077f7ffeef700314f0000000077f7ffeff7ff110f333000000000400800002001000000003bf77deff9ff221f330000000000008000020010000000000077feff9fe221f000000001ef7bdef7bde113f20000000017f7ffeffdff110f000000000080000000020000000000f77ffeffefd125f000000000100420084201000000000677bdef7b50223f2000000000777ffefff7d115f0000000000020000008000000000003f5ffefff3f122f000000000080000000022000000000177ffefffdd125f0000000000f5ffefffef115f30000000000f5ffefff6f112f000000000000420084211000000000017bdef7bd4223f000000000077ffeffff5115f222 = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 15 17 0x41240000000fdff3ffeeffbf115f20000000fff77f7eeffff110f0000000108421080210810000000ef7b5ef6adef7023f300000007eff7ffee7fff015f10000000fbfd3f7ea7eff015f42200000005fff5ffef7fff215f400000007fff7efef7fdf010f220000000420e1070838411000000039d14e8e7473a022f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 17 18 0x4140000001f7ff7ffede000310f50000001feff7ffedde00016f10000001ff7f7bfedff00012f50000001effb7ffedfff8116f40000001fffd7ffedffbc016f150000001efff77fedffff116f50000001dfff7dfedffff215f11150000001efff7ffe5ffff116f130000000fdff7ffecffff015f3333320000000000800000000220000001a67074ce0e99c025f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 18 21 0x3ffff7ffe00000314f50000001ffff7ffe40000314f50000002ffff7ffe60000314f10000007fbff5ffe7f800211f500000077dff7ffe7fc00216f0000000421004200840000000007bdaf7bde77b80222f0000000068000d0401a020000007f97d7f2e3fe5c024f5214400000002080001040000300000000010040008020100000079d6f73ce37bde232f33330000000f9bd77fe7edf5111f4210000003ff7f7ffeaff00314f22123220000001ef7b5ef6bdef7013f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 21 24 0x500000077fff7ff600000216f000000081020400000003000000d7efd7bf6c0000123f5000000f7fbf7ff6fff80216f2000000efffe7ff6ffffe115f3000000effff77f6fffff115f3230000004048000000001000000001fb3e77f6feded121f45000000fe7ff7ffaff000312f225000000fff7f6ffafffff210f5000000dffff7f7afffff116f22320000008c6310c6218c6300000006318c6318c6318123f44145000000effff7dfcfffff116f112222000000fe5ef7cbcff97b015f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 24 28 0x44000000108421004210800000000ef79d6f7adef40123f3000000ffff77f7effbf0015f11240000000001e7f7efffdf016f000000000000420084211000000000077b5ef7bd6223f3000000ffb577f6affed5015f0000008421004200842100000007bdef7b9ef7bde123f5000000ff7ff7fdefe000310f2000000010000004002001000000fefbf7fdaffd80322f115000000effff7fd6fffff015f50000003ffff7fde7ffff115f3333000000ff6bb7ed67fdae015f4142000000421080200842102000000bdef73dee7bdef123f1200000004210042000421100000003def7bcef7bde223f230000009bf7f37eee6fdf015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 28 31 0x800000200100000000fff7f3bfedffef122f33000000fffff3bfefffdd016f44333000000001200004000481000000ffedf7ddafffb7024f33330000006318c6118c6318100000018c6318c6318c6023f22000000ff7ff7efeffdff015f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 31 34 0x210840108421081000000def7b5ef6bdef7023f5000000b7fff6ffe80000115f220000008421004000842110000007bdef6bdef7bde223f4000000fffff6feeffffd116f330000009fffb6fceffdf7016f444222114000000fffff77deffffb115f4000000fffff77eeffffe116f40000000ffff77feeffbf315f3333300000020200404008080200000098c7f318ee631f025f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 34 37 0x22441115000000efffe7ffcffffe016f124000000003fe7ffeffbde116f130000007ebec7d7c9fafa015f220000008421004200840010000007bdaf3bdef7b80223f4000000fffff37feffff7116f4000000fffff3fbeffff7116f000000421080210842100000000bdef73dea7bdef123f00000000108021084210200000001ef73dee79def123f3300000077fbf37bafdfdb016f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 37 39 0x25000000fbffb7ffef0000110f5000000feffb7ffe7e000114f5000000ffdfb7ffe7fc00114f000000fff7b7ffefff00210f0000008423004201840000000007bd8b7bdee7b80222f5000000f7ffa7ffeffff8216f2000000ffff377feffff8214f1500000037ffb7ffebfff8216f33000000000100460084201000000001eb7b9ef79d8222f333000000dad3a73feb3d90111f223000000feffd7ffefa000110f4000000ffff57ffeffef0115f2000000ffffd7fbebfffc114f22000000ffffd7ffafbffc110f333000000eaff57faafd5fc012f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 39 41 0x2222000000fffef7bfeffde0116f23330000007bdef7bdef7bc0013f224440000008421004200840010000007bd677bdef7b00323f44000000ffff67ffefffd0016f4000000ffff75ffeffef0116f1113000000dfff77feeffff0015f2000000ffff77ffcffef0116f1500000001ff77ffefbff0215f333300000020000400008000200000041f6603ecd07d0025f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 41 43 0x4111250000007ffbf7ffe7f780116f13000000002000040000802000000fedb97db63fb00025f5000000ffbdf7ffebf800110f10000000421004200840010000001bdcf7bded7bc0223f2000000040510002028801000000fbb8e6ffcdc740026f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 43 45 0x2000000ffaff5ffeffe00012f2000000ffeff6fdeffe00115f0000008421004200840010000007bcef7b5ef7a00323f2000000ffeff4f7ef7e00016f441000000fff3f7ffefff00110f000000fff6f7ffefff00110f0000008421004200840000000007bd677bdef7b00323f11111111100000003000061000c002000000f0d2561a4bc300025f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 45 50 0x1000000500002000140000000000adfff5bfee8000225f414000000001000020000000000000beeff7ddeee000225f40000008421004200000000000006b5ef7bdee0000323f000000842100420080000000000795ef7bdef4000323f5000000ff5ff7ffefe000310f11115000000fe7ff7ffaff000312f41000000ad5df5bbaeb000215f4150000001fbff7ffede800310f0000000008000900000020000007fb7e7f6edf800025f440000008401004200840000000007bd6f7bdef7800323f1141000000001ff7ffaff800312f000000000200044000002000000bed5f7daaef800025f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,20),(2,35)] 0 50 71 0x150000007ff7f7bfe00000012f0000005000020000000000000002dfff5bfe00000225f110000000009400128000020000009ff6b3fec00000025f40000000110002200000000000009eeff7ddec0000225f1000000efbff5ffee0000012f1000000001802030000002000000efa7f5f4ee0000025f411000000010000004000000000000f6fff7dfaf0000322f1000000f7ffb7fdef0000012f4000000b6eff7ddee0000215f1000000fafff77fef8000114f5000000fbbff7f7ef8000014f2000000ebfff5ffef8000014f40000001800c0060000000000000e2bf35f9af8000222f = true := by decide +kernel
  have h16 : Free.Cover 36 ([(3,20),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app (Cheap.HC.of h15))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,20),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h16
  exact h16

theorem seed36_20 : checkOwnerSeed 36 20 = true :=
  Free.cover_seed r36 (by decide) top36_20

set_option maxHeartbeats 0 in
abbrev top36_21 : Free.Cover 36 (Cert.seedSt 36 21) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 0 5 0x4000000000037ffdfffe0214f0000000000108401084200000000000e76bdef7ad222f000000000000480200401000000000077a7ddffaf022f0000000000108401084200000000000667bdef7b5222f110000000000108401084200000000000677bdef3b5222f5000000000077dfdfffd7216f000000000076ffd77bd7111f000000000000000200022000000000000108480001000000000037ef597ff9032f000000000000080040002000000000002310110001000000000015c6deaffd032f4000000000000a400240010000000000055bdfdbfe022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 5 9 0x40000000101000000000fb3ffdffeef224f0000000000200a8840001000000000fd3f557beff022f0000000000401084210820000000007b5ef5bde77022f20000000000102000000010000000007e5dfcfff7f022f0000000000010000040010000000003f67fdffbbf221f40000000000b7ffdfffaf214f0000000000010208000810000000003f67dd7ffa7022f21111120000000000106908348410000000001239695cb4a025f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 9 12 0x41000000000522030000081000000006ad5fcd7f7f7022f000000000210840108421000000003de77bdeb3bd222f3000000000010018002001000000003fe7fe5fb9fb022f000000000400100040810000000001bf7ef9fbd7e223f4000000001f77ffdefdff010f000000000000000200211000000001ff7ff9cfdde022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 12 14 0x400000001eff7ffdf9fff210f00000000008204000011100000001ff75fbdf9fee022f4441100000000084010842108200000000f7b5ef5bcef7023f11111111000000003ff7ffdfebff110f13200000000aad5554eaab7015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 14 17 0x4130000000fffb7ffdeffe8014f1150000000f7ff7ff9effff116f50000000dfff7ffdaffff016f50000000f7ff7ffdcffff116f5000000077ff7ffde7fff116f00000000421084000842000000003bde77bdeb7bd123f000000089020408002242000000076997b6183ddb024f00000001084210042108100000006f7b5ef5b5ef7022f100000000210042100421200000000def7bdcf6bde122f300000000022210000004200000007fdd5ef1f6feb022f3200000003eff7efdfbfff210f1400000003eff7ffdf3fff210f300000000010008020002200000003feb7e3dd3efd022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 17 19 0x40000000421004210840010000003bcef7bdcb7a00322f50000002ffef7ffdbffe0114f00000008421004010842300000037bde77bdaf7bd022f50000003dfff7fddbffff116f300000001fff7ffdbdffd114f330000003eeef77ddbdddf012f50000000ff7f7ffddff00216f450000000ffff7bfddffff216f3220000000280000000000020000001d73f7bfddffea022f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 19 22 0x45000000f7ffb7ffcffff8116f5000000f7fff5ffcfffff116f5000000fdfff6ffcfffff115f13000000ffbfb4efcfff7f012f44450000007beff7ffd7fe00116f50000007bff77ffd7fff0116f0000000421004210842110000007bdef6bdc77bde322f0000001084210042108410000006f7bd6f795ef7b022f50000007bfff7fbd7ffff116f0000000210842100421000000001def73ded5bdef122f500000002fff7ffd7bfff115f23320000004400003100080020000001b4f76c2d5a1bf022f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 22 25 0x44000000210842008421081000001def7b5ee5bdef7022f50000017ffff7fcdfffff116f50000017ffff7fe9fffff116f23300000004102200000801200000179efd5ec9df6fc022f44425000001bffff7ef5fffff116f3000000002ff7ff5ffbff210f000000000004000010022000000001ff3ff5fedfd121f2000001dddfe7ef5ff9fe012f45000001f7fff7df9fffff115f2222000001fefff7df9ff57b012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 25 29 0x444223000001bebdf7efdf7ffb012f4215000000fffff7f5dfffff115f33000001dffef7d5dfbffd012f425000001fbffb7fbdffff8215f122333000001efff37f3dbddde012f00000084210040100000000000173def7bdcf0000322f0000008421004010842020000017bdeb7bdcf7bd8122f5000000fffff77ddfffff116f433000000004000011000002000001f7bfb77c8feff7022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 29 31 0x444122212000001fffff7bedffffd115f121314000000000077bfdffff5115f0000000900048002400120000013679933ccd9e66025f42000000421084010842103000001bdef739ed7bdef122f130000000bfff7dfdeffff215f400000007fff7dfdf7fbf110f33330000017ffbf797de6af7012f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 31 34 0x24000001ffffb5ffdfffe8115f4000001fffff4ffdffffb116f4000000fffff5ffcffbff110f300000001eff5ffdfdfff210f3000001ffbfb4ffcfdf7f012f20000001ffff6ffddfff7115f3000000022000000800402000001fddff6ffd5dfbf022f2300000003fff77fdf7fff215f000000001000000400202000001ffefd77fdb7fdf022f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 34 38 0x22000001084200840108401000000f7bdc77bdef7bc022f4000001ffffd7fedfffbc116f40000007fffd7ffd7ffbc116f23000001f3ffc7fed7f6fc012f2200000008420084000842300000007bde77bdef7bc222f300000003efe7ffdfbffe210f3000000020000008004002000001f9bfe7ff5ebbbe022f24000001ffffb3ffdfffd8115f4000001fffff3fddffff7116f000000000080210842102000000000f73ded7bcef122f000000400000300000002000001bf7fb3cddffeff022f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 38 41 0x22000001fbfef3ffdfffe0215f400000007fef7ffdf6fe0310f000000000000421084202000000001ef7bdcf79c0122f0000003000804800488020000018ffe73b7df3560022f224225000001ffdf77ffdefc00110f000001084200840108401000000f7bd677bdef7b0222f15000001fdff77fbdffff0010f4000001ffff77fedffef0116f4100000001ef77ffdfdff0210f000001e51f63fadf9ff0012f24000001ffffa7ffdfff78116f15000001fbffb7fddffff8215f33000000000002000100002000001f7ffa57ddeeef8022f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 41 46 0x110000007fdff7ffd7ec00310f000000044000250008002000001fb9ff6dad7f400022f3000000000000800448002000001ffeff77fdba600022f2000000008000000020003000001ff77f7bfdfdf00024f2000001fff7f7ff5fef00310f0000000421004210840020000001bd6f7bdcd7b00322f10000000037f6ffdffb00211f000000001400040080002000000ffe3f7bb5d7b00022f224140000000ffbf7ffdeef80310f0000013ff3f7dfdeff80012f45000001fffcf7ffdfefc0115f000000040000000100001000001fbfdf5ffdeffc0024f000000c000001008800020000013bfcf5efd77fc0022f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 46 55 0x14000001bfbff7fed80000211f44000000020400000000000000000ddfbf7efdc0000224f000000001080040800002000001efef77fbd60000022f41000000010000004000000000001f6dff7ff9f0000322f115000001e7fff7dfdf0000010f1114000001e799f7ccdb0000215f000000100000000400000000001ebfff7ffdb8000225f220000000020104080000020000013ddfe7bf5fc000022f4000001fefff7ff9fe000212f11410000008306001810000000000007c79f3e7cf9000224f440000008402021010000020000014bbdf5efcff800022f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,21),(2,35)] 0 55 71 0x1410000000281014080000000000006d7eb6bf400000225f11111110000004000200010000000000012be7d5f3c00000225f = true := by decide +kernel
  have h17 : Free.Cover 36 ([(3,21),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app ((Cheap.HC.of h15).app (Cheap.HC.of h16)))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,21),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h17
  exact h17

theorem seed36_21 : checkOwnerSeed 36 21 = true :=
  Free.cover_seed r36 (by decide) top36_21

set_option maxHeartbeats 0 in
abbrev top36_22 : Free.Cover 36 (Cert.seedSt 36 22) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 0 17 0x8421084200842100000007bde77b9ef7bd023f333333332000000077bd6f7bd6f7b113f00000000020000000008000000003fdf7ffbfbff7125f4200000001fdf7ffbfdff7115f24000000005ff7ffbef400314f000000005ff7ffbff7ff110f0000000008102000810200000000037e7dfbf7afd124f220000000002000000000800000000005f7ffbfff77125f2221000000000077efbffdf7014f000000000077ffbffdf7112f3000000000037ffbffdfb112f331133000000000016f7bdef79113f4000000000007fdbfeffe012f33000000000007fbbfd7fe112f000000000000202000001000000000007df9fe7fe026f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 17 19 0x442100000008010000000080200000037fef7dfbbff7f021f2200000008000100002000200000034ffd69fbbd3ff025f50000001eeff7ffbdfe00116f50000001fdff5ffbdffff210f560000000020000008004020000001fdef6d695ffa0020f000000001ef7d69dfde0010f0000001ffef6d69dfde0010f000000002000000800402000000005ff6d695f7bf020f1000000001ff7d69df5ff010f000000007ff6d69de5ff710f0000001fbef7d69df7ff413f20000000210840008420010000001def73d695bdef022f0000001020408000040800000000fdfb7769dfbf7223f0000001efff7f79dffff116f400000007dff7ffbd7fff210f000000002040810004082000000005fb77ebdf3f7123f30000000040004008200200000001faff5bf9557fc121f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 19 21 0x44425000000f7ffb7ffaffff8116f15000000bffff7fdafffff015f500000077fff7ffa7ffff116f12122000000beef37dda6fbbc015f50000006efff7ffb60000211f0000004002000001000000000003bfdf7ffb68000324f10000007f7df7ffb7f000214f0000007fdff7ffb7fc00210f0000001484210a02100000000006b6bd6f5b5ee00222f50000005fffb7ffb7fff8216f0000000002000000000800000007ffdf5ffb7fff7224f0000000100000000020010000007efff6ffb7fdff221f50000005ffff7ffa7ffff216f334000000007ff7ffb7f5ff211f333330000006b4fb4ffa4f64e111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 21 24 0x443000003ff7ff7ff3fe000310f5000003ffaff7ff3ffe00110f45000003effff6ff3fffff115f110000008421004010842110000037bdef7bd2f7bde023f23333000000020000400008002000003f46bf68d3fd1af025f444000001fffef7ff9ffde0016f3000001ffffe7ff9fff7e015f11220000000200004000080020000017dfae7bf1df7eb025f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 24 27 0x4000000000114000008a010000037ffee3fbbff75f026f5000002fefff7fda00000311f50000027ffff7fdb00000116f5000003befff7fdb80000311f000003fefff7fdbfe000311f5000003df7ff7fdbff000216f5000002ffeff7fdbffe00116f0000008421004010842020000037bde77bdaf7bd0122f5000002fffff5fdbfffff116f333330000023e6f75fdbfb7d6111f44441150000037ffff7eebfffff116f2233000002df77d3eebb7ddf015f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 27 31 0x3000003fffff7bfbffffd016f42230000000200100080040010000037dfbe7df3efbf7022f2000001020400002040812000002fdfbf6ef9fbf7e124f33000001fffff6efbfffb7016f40000000421004210000010000037bdef7b5a00000323f4444112000002ffffb7f7bffff8115f2000002ffffe7f7bffffe115f4000003fffff6f7bffffd016f11220000000084210002108400000000f7bd6f7bcef7b123f300000001dff7f7bfdfff210f400000000fff7f7bfefef110f3323000001000020000400002000000339d8673b0ce76025f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 31 32 0x225000003dfdff77fbffc00216f2000000102040010204002000003efd7b77ebdfb00123f5000003ffdef77fbfffe0210f25000003ffdfd77fbffffc210f5000003ffdfe77fbffffe210f4000003fffff57fbffffb115f4000003f7fff75fbfffff215f5000003ffdff76fbfffff210f5000003ffdff777bfffff210f000000000200000000080000003fffdf77dbffff7224f3000003ffdff77ebfffff210f4000000006100000308042000003f79ef77f3cf7fb125f5000001dffff77f9fffff216f50000005ffff77fb7ffff216f334000000007ff77fbff5ff211f330000037dc685441757fc111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 32 34 0x424000000010000000002001000003fefdf5ffbffdc0322f4000003ffffb5ffbfffe8115f140000007ffff5ffb7fbff110f300000017fff5ffbdffff215f34000000000075ffbffdf7212f30000016ffda5ffb5bff6015f42221150000037ffff6febfffff016f2333000000002000040000802000003f747f6e8bfdd1f025f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 34 36 0x30000035ffff3ffb00000115f3000000000001000800002000001ffdef2d697fc00021f222000001effe73d29fdfe0011f0000000000020010000020000000006f1d68fff60021f000001ffdef3d29fff60012f0000008010020000080030000037feef1d69ff7e0521f000000021080000842002000003bdee73d6b7bde0123f000000040002800800000000003fbfef176b7ffe0425f0000010604001020c0801000002f9faf3ee9f3f60324f000000421080210842102000003bdef73dab7bdef123f22000000002000000800403000000005ff2d697f7bf020f000000001ff3d69ff5ff010f000000007ff2d69ff5ff410f000000001002000000010000000006ff1d69ff7fe521f000000007ff3d6bff7ff014f2222000000006f73deb7b5ef013f0000000008122000830210000000077e1debf74fd224f20000037ffef3fbbff7df016f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 36 39 0x2108421080210800000001ef7b96f7bdef78123f2225000003ffefd7ffbfbe00110f2000003fffdd7ffbfffc0214f3000003f7ffd3ffbffffc215f000002108401080210840000001ef7bd4f7bdef78122f3000003f7ffd7fbbffffc215f333300000357e9d1fbbfe5f8111f22123000001ffffe7efbffffe015f111000000001fe7ffbffdfe212f40000000007e7ffbffd7e212f10000008000000002000020000033f57e7eabcfd5e025f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 39 42 0x2000000000000400801001000003effdf7bfb7fec0021f22000000200000080040003000003dfdef7f7bfbc00122f125000000f7fef7ffafffe0016f223000002318c631886318000000014a5294a5294a40123f0000004210042100000030000033def73deb00000122f000000021004210800002000003bdef73deb00000122f000003dfff77ffbc0000216f25000003fbff77ffaf8000114f5000003ff7f77ffbef000110f5000003ffef77ff9ffe00010f000000408100040810202000003bf7e75fbb7efd0023f000000204000020408102000003dfbf76fdbbf7e0023f50000001fff77ffbbfff0216f33000000000421080210801000000007b56f7bde770222f330000030b6f74ffbb63d0111f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 42 44 0x50000037ff7f7ffa00000110f4444115000003fff777ffbfef00310f000001084200842108003000002f7b5e77b9ef700023f000000408100040810003000003bf76f5fbb7ef00024f1000000081020008102003000003f7e7d7bf3efd00024f12000003fff7f7fbbfef00310f0000008421004210840000000037bd6f7bcaf7b00323f5000000fff7f7ffafef00310f1100000000210042108400200000003d6f7bdaf3b00323f10000000004210802100030000000073d6f7bde700223f3000003255764aaac9500215f2234000003fffbd7ffbffe80015f12000003fffbf7f7bff780116f333000000210842108421001000001ce7394e739ce00023f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 44 49 0x8421004210800010000037a5ef7bdaf6000322f10000008421004210800010000017adef7bd8f6000322f000000204102081040002000003de3ef1f78fa000022f4414000003ff6ff7ffbfe000310f125000003fe7ff7f7bff000312f2000003ff7ff7fdbfe000310f14000000002a000500000020000033f05e7e0bcf000025f25000003f6bff7ffbf0000312f11330000008418108b021000200000363a7e474bd8800025f421120000003fdff7ffbbfc00110f00000003dff7ffbfbc00210f000000001000020000002000002efcfd5f9bbbc00025f000000420084210842001000003bdef73deb7bc00023f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 49 54 0x11110000004028000500000000000039fd1f3fa3c0000225f000000036013009800000000003ec9fe4ff260000222f4000000000001000800003000003f7dff6ffb70000022f5000003f6f7f7ffbf0000312f133000003e7ff77fabf0000112f000000408102000800003000003b77ef5fab70000024f11400000020020400000000000000397d1f3fa3e0000225f410000008080101002000000000033b7fe7efbc8000225f1411000000004000010000000000001fdbff7fe9fc000321f50000007cfff7ffb7c000312f4000001bdfeb7ff96c000215f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,22),(2,35)] 0 54 71 0x108421080000002000001ef7bd6f7800000023f1000000080121002000002000002f7fcd6ff800000025f50000032ffff7ffb00000314f150000033ffff7fbb00000314f0000024312109080000000000012ced676b300000222f110000000080001000000000000033f7fe7efb80000225f = true := by decide +kernel
  have h16 : Free.Cover 36 ([(3,22),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app (Cheap.HC.of h15))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,22),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h16
  exact h16

theorem seed36_22 : checkOwnerSeed 36 22 = true :=
  Free.cover_seed r36 (by decide) top36_22

set_option maxHeartbeats 0 in
abbrev top36_23 : Free.Cover 36 (Cert.seedSt 36 23) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 0 4 0x31000000000010000004001000000000063ff7ffbf7222f000000000010000004000000000000065ff7ffbf7222f11111111131000000000042100421000000000000035ef7bded7123f14000000000016ff7ffff5115f0000000000000000a040000000000004081020400200000000000112244891134f4000000000037df7ffffa210f1000000000007ff77fffa114f000000000000100080001000000000037cf7f7ffa022f120000000000177f7fbffd014f4000000000000000200101000000000017f77dbfe5022f4000000000000040020001000000000007f37fdffe022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 4 8 0x40000000007b5ff7fff7f116f10000000002040800204020000000005f3f76fdf3f023f0000000007f5ff4fff7f012f000000000037ff7fffbb114f0000000000010008000020000000000000000600010000000003f6ff779fbb032f1113111111110000000001f7ff7fff9f015f14000000000077ff7fffd6210f4000000000017ff7fffdc210f000000000017fc0bfe05015f40000000000404102080010000000000b7ba7df7ef022f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 8 11 0x2084000010021000000001f63ff7febfc221f1000000003ff4ff7ffbff110f14000000000df7ff7ffaff116f20000000008004000200010000000037e6af7fdaf7022f33000000001ff7ff3ffdfe210f000000000100000000401000000001ef7ff7ff9bf224f2000000000000002000801000000001bf7ff1ff977022f433111111114000000000ff6ff7f7eff014f111000000000ff7ff3ff6ff215f30000000001f7ff7ffede210f420000000004654e3f16d9014f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 11 14 0x102040000204100000001efd7bf7eddfb223f200000000008005000001100000001ff77fa7edefe022f400000000084210042108100000000f7b5ef7acef7222f00000000fff7ff7f6fff110f00000000008000000420200000000204102000000100000000db36fd7e6bdf032f5000000003fb7ff7ff7f8210f000000000401084210842000000007bd6f73de778022f3112000000001000002800081000000006f87fc57f7f5022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 14 16 0x500000007bfb7ff7f7ff8210f500000007bfe7ff7f7ffe116f000000000080800000401000000000a0010024004200000007f5276f7d3fbb032f40000000108421004200030000000277b5ef7b9000223f41400000003ff77ff7fbef0016f1300000003fff77f7fbffe016f111200000003f7f7ff77bfff115f114000000003fe7ff7fbbff212f1222000000026e6737339b99015f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 16 19 0x32000000001000c000002020000003fefd73f7befdf022f450000001ef7f7ff7dff00116f420000001fbff7bf7dffff115f0000000102040010204020000001efdf3f76ddfbf023f2220000001fe7f6b77dffe6012f40000000108421004210810000000ef7b5cf7adef7222f20000000000000100008010000000ffbf7de7eff77022f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 19 21 0x2000000fff7f7bf6fffff110f2000000004002000000802000000ffbff5bf6fef7f022f44440000000020000000100210000007fdff3ff77effd221f20000006ffff6ff77ffff215f50000007bfff77f77ffff116f150000007efff7ff37ffff115f50000007efff7ff67ffff115f50000003efff7ff73ffff115f24000000007bf7ff77f7ff110f23000000400c000801001820000002d53f27322e727022f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 21 25 0x444000000420084200842003000007bdef73de77bc00122f5000007ff7ef7fe7fffe0110f000000421084200842102000007bdef53de77bdec122f50000077ffff7fa7fffff116f423000000004210842100422000000003de77a5ef7bd022f000007fb4ed7fa7f17ff012f45000003efffd7ff3ffffc215f2000000002040000200002000003fedf97ff3dfdff022f45000001bffff3ff5fffff216f5000001fbfff7bf5fffff115f50000007bfff7ff57ffff115f222000001ff7ff3bf57fede012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 25 27 0x1000003fff7f7fb000000114f4442000007efff77fb7ffff0215f22300000000200400000002100000000dff3fb7feffd221f33000002cfff77fb6ecdfe012f45000007ff7bf7fd7ff000114f132000000080041000010002000007777fb6bd7fe7fb022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 27 29 0x245000005fffdf7ef7fffc0115f332000007bfedf7ef7f7ffa012f445000003bffff7f7780000310f1000007dffef7f77c0000112f4445000007fb7ff7f77ff000110f44000000421080210842103000007bdef73d677bdef023f115000003fffff7f57fffff116f1400000001fff7f77fdfef110f20000000003f7f77fffbf015f22240000000800004000000420000050475f3856fde82024f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 29 32 0x4000007fffff7777ffffe116f000002001080000400202000005ffef77777bffdf022f420000008421000210840000000077bd6f7bd6f7b00122f40000001ffff7bf7dff7f110f40000000000f7bf7fffed115f000002fff7f7bf7dffef012f4441000000421084010842102000003bdef73de37bdef122f000000421084010842100000001bdef73de57bdef122f24000000000077df7fffb7214f0000077ff3f7cf1efff7012f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 32 34 0x2242000001084210042108421000006f7bde57b5ef7bd022f4000007fffff5bf7fffef115f230000000bfff5ff7effff114f3333000007ed9ff53f6efc7b012f2222000002108420084210840000005ef7bc6f73def7a122f5000007effff6f77fffff215f20000003ffff6ff7bfff7115f20000000ffff6ff7efff7115f20000000007f6ff7fff7e210f4000000000076ff7fffb7214f000004082040000800402000003e3d3a6f772ff37022f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 34 37 0x3000007bfff67ff7ffff0216f4000007ffffe7df7fffde116f4000007ffffe7fe7fffde116f400000003ffe7ff7fbfde116f0000000a0000000004402000007f5ff67de7fbbbe022f24000007ffffd3ff7fffbc016f44000001fffff3ff5ff7ff110f00000000084210042108100000000f7b1ef7bcef7222f3000007ff7fd3f75feeff012f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 37 39 0x24000007ffffb3ff7f7ff8110f2000007ffffb7fd7fffe8316f40000007fffb7ff77ff78116f00000000080210042108300000000f7b5ef7bcef0222f000000000000200000102000007f7ffb3dd77efe8022f24000007ffffd6ff7fffbc116f43000007bfffd7fe7ffffc216f00000001084210042108100000006f795ef7b5ef4222f310000000007d7ff7fbf7c110f1000000000017ff7fbff8110f000007fbffd6be7f7778012f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 39 42 0x22111114000000003df7ff7ff7c0210f10000008498424c21260020000035b45a5a256d140025f24400000001fef7ff7fdfa0114f000000204020080040002000007df3ed7f73f9fe0022f22000000421004210842102000007bdef73da77bde0122f400000001ff77ff7fdef0116f000000000400000000802000007efeb77fb7fdf70022f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 42 45 0x2212000007ffeff7fb7fde00116f440000003feff7ff7bee00310f000000000420011000002000005dfebd77a2bfe00022f25000007fff7b7ff7f7f00010f1000001084210042108001000006f7b5e77b5ef700023f1440000000ff7f7ff7eef00310f000005183400410246000000002e5c3972e5cb900224f25000007ff7bf7ff7fd000115f40000008421004210840000000077bdaf79d6f7b80322f300000000102040010200300000007ebd7bf7e7d80223f0000077f6bf7df7e7f80012f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 45 50 0x22445000003fdfff7f77fc000310f444000000180041040800002000004e5fbb6e3178000024f44000007fefff7ff3be000012f21000002100420084210003000005ef7bd6f73de000022f000004210842000420001000003de77b5ef7bd000022f0000000000048420200020000077f7fb26b5fd000022f2000007ffbef7ff7ff800110f000000000002011000002000007dfbef5fe6ff800022f2250000007fdff7ff77bc00116f3000003ffdff6ff77f400012f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 50 58 0x41000000224081120000000000004ddbb76ed400000224f000000008820400000002000006ff77d7bf600000022f10000076ffff7ff700000215f000005bffff7ff400000116f4000000000200100000002000005bffdf7ef380000022f000000100000000400000000007cffff7ff780000225f14000000004480042000002000007efb377fb5c0000022f145000003f7eff7ff7f0000310f114000001000400102000000000002f5ebd7af5e0000224f5000006ebfff7ff600000314f415000007fb7ff7bf7f8000014f50000001bfef7ff7d8000214f000000200100084000000000006daf6f7b73d8000222f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,23),(2,35)] 0 58 71 0x15000003effff6ff000000314f000000000c20000000002000003ffd3d6ff000000022f = true := by decide +kernel
  have h20 : Free.Cover 36 ([(3,23),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app ((Cheap.HC.of h15).app ((Cheap.HC.of h16).app ((Cheap.HC.of h17).app ((Cheap.HC.of h18).app (Cheap.HC.of h19))))))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,23),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h20
  exact h20

theorem seed36_23 : checkOwnerSeed 36 23 = true :=
  Free.cover_seed r36 (by decide) top36_23

set_option maxHeartbeats 0 in
abbrev top36_24 : Free.Cover 36 (Cert.seedSt 36 24) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 0 11 0x320000000037f7fefffbdf115f000000000020000008000000000001fd7fefff5ff122f2000000000ff7fefffefd110f10000000007b7fef7ff78014f00000000003000800c0010000000007c77e7ff37f222f0000000000140000800020000000007e3fefd7f7f024f40000000007f5fefffb7f010f000000000024002009001000000000053fedff677222f0000000007b77efdfb77114f20000000001f7feffffdf115f310000000000f3fe7fffef114f32310000000000f7fe7ffdef114f000000000073def7bdef113f1000000000000000020040000000000017feffdef1220f000000000077fefffff5110f00000000002318c631881000000000014e639ce73023f22 = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 11 19 0x20000001ffff7fefbffff116f0000000210842008421000000001def73def5bdef123f0000000400200000080000000000bffd7fefef7ff122f00000004210042100400200000003d6f7bcef7b00323f0000000001004210040120000000000f7bcef7bde123f00000007f7f7feff7fdf115f00000000204080020408000000003dfb77efdbbf7124f00000000080000000020000000001f7f7feffdfdf125f00000000200400800002100000000dff3fe7feffd021f44000000001ff7feffd400211f1000000007fb7befff7f8114f4000000007bf77efff7ff116f4000000007ff7befdf7ff114f4000000003ff7befff3ff114f2000000005fb77efdf3f7114f = true := by decide +kernel
  have h3 : Cheap.hClass 36 [23,11,13,5,7,19,29,31] 5 [(17,19),(3,24),(2,35)] 2 11344851316678968 0xc000080003020000002842150842a1080 = true := by decide +kernel
  have h4 : Cheap.hRange 36 7 [23,11,13,5,7,19,29,31] 5 [(17,19),(3,24),(2,35)] 11344851316678968 0 71 0x44440000007efff7fef7e000015f441450000007f7f77fef7fff0210f11130000007ffff77ef7ffef316f20000007ffbf7bef7ffff110f1110000000421004010842120000007bdef7bce77bde023f11111000000008000000000021000000007ff7fef7effd220f22000000003ff7fef7fbfd210f4000000001bf7fef7fdff110f22222 = true := by decide +kernel
  have h5 : Free.Cover 36 ([(17,19),(3,24),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,19,29,31] := Cheap.node_cover (Cheap.HC.of h4) (Cheap.CC.of h3)
  have h6 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,24),(2,35)]) (mask := 0) (j := 19) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl h5
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 20 23 0x5000003affff7febe0000314f5000003fedff7febffc00112f2000003f7ffb7febffff8115f5000003f7fff77ebfffff115f500000017fff7febdffff115f22000003efdfb77ebdfbf7114f2000000400801000000001000001bff7f6fedffbff021f4113000000ffffb7feeffdf8015f5000000f7fff7eeefffff116f150000007ff7f7fee7ffff110f2222000000ff6f37ece7fdbc015f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 23 26 0x144300000fffffb7fcfffdf8015f1222200000000800010000200200000ddf6fb3ecf77dbe025f00000084210042100000100000773def7bc6f0000323f441423000007fffff6fe7ffffd016f1115000007bffff7fc7fffff015f223222000007f46bf68c7fd1af015f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 26 28 0x500000dfff7f7f6c00000214f500000f7f7ff7f6fff000216f000008102040800200003000007ef9fb776fdf800223f200000fffd7f7f6fffc00214f500000f7ffef7f6ffffe0216f500000fff7f77f6fffff0210f500000fff7fb7f6fffff8210f000008421084200842101000007bdef7356f7bdef222f00000004002000000800000000ffbffd7d6fff7ff221f50000077ffff7f67fffff216f50000017ffff7f6dfffff216f33334000000000037f6fffff9210f00000dff1e37565d5ff3111f100000dffbff7fac00000311f200000dffeff7fafffe00116f400000ffffff77afffffe016f2300000110888440222111100000cef67733ad9dece022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 28 31 0x244200000084200002108420200000f7bdef7bcef7bc0122f2000007ffffd7befffffc115f00000084210002108421200000f7bdef7b4ef7bde122f334000000007ff7befff77f110f3300000001000000400200100000edaf6d7b6bdb5ed022f2200000bfffff7defffffe016f2500000bdffff7eefc0000310f222000007ffffb7eefffff8116f22222200000294a5214a5294a510000094a5294a4294a52023f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 31 33 0x122400000fffffd6fefffefc015f113300000200004000080001200000c77ff86fef1dffe025f2222200000040000000000100200000fbffff37efffeff120f3540000003ffff77ef7feff110f34000000001ff77efffdfd210f3000007bdef735ef7bdef113f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 33 36 0x2500000ffffff1fefffff7116f40000007ffff3fef7f7ff110f300000004048100202428100000ffafb70fed7dbc7026f00000fbffff5fef80000015f22000008004000001000802000007ffbff5fcefff7f122f20000007ffff5fef7fffb116f20000003ffff5fefbfffb116f300000004220000211000100000fba5df5fcd2efef026f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 36 39 0x300000fdfffb7f6fffff8215f00000002000000010020100000ffdffb7f6feffd8021f22300000f7bffd7fef00000112f21100000108420084210840100000ef7bdc77adef7bc023f400000fffffd3fefffff4016f2000003ffffd7febfffbc116f150000003f7fd7fefbfffc210f50000001f7fd7fefdfffc210f5000000077fd7feff7ffc210f300000a5ffd43fea97ff4015f00000effffe7fee00000115f222000008102040000204081000007efdfa77efdfbf6023f23000001fbffe7fedffffe015f2210000000003e7feffff9e214f200000ef7bde77adef7bc013f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 39 43 0x200000084010042108400100000f7bdaf7bcef7800323f0000000421004210840010000003bdaf7bceb7b80323f10000000ffbf7defeff80112f300000fff5bf7fefadf80016f24400000ffff5f7fefffb00116f4112000007fffdf7fe7fff80315f440000001ffdf7fefdfbc0116f300000f7df1e7be3df7c0015f00000040000000010000100000fbff6f7fefeff00325f100000003fef7f6ffbfe0112f00000211000010880800100000deef6f7ee77b7e0026f222400000fffff37fefffef0116f00000108421004210840300000ef7bd677adef7b0023f0000000210042008421030000001def73def5bde0223f4000000003f77feffdbf0211f000007efdf377efdfbf0114f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 43 45 0x200000200000080000000300000d7feff77ef00000122f00000084210042108400100000f7bccf7bcef7a00323f112000000420084200842003000003bdef73deb7bc00123f3300000002000040000800200000e7dedc7bcb9f600025f22100000ffbf7d7feff8000012f13200000f7ff7f6fefffd00010f11400000001b7f7feffdf00211f00000000f7f7feffef00010f0000042360846c108d00200000bc0977012ef0200025f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 45 49 0x8421084200840000000007bcef73def7a000123f2111300000202244044880000200000dbd59b7aa36f000025f0000080411008a2010002000007fbaef774dfe800025f2500000dffdff7fe800000110f21111115000001ffdff7fe9ffc00110f50000007fdbf7fef7fc00010f14000000001ff7feffd800311f000004c008900013000000000012ed625dac4b800225f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 49 54 0x41000000000a0000400000200000f9ff5f3febc0000025f1100000feffff7defe0000010f000007effff7fe7e0000115f00000400008200100000200000beefb75de6e0000025f500000bf6fff7fe800000312f41500000ff6fff7fefd0000016f1111100000bf7fff7f6ff0000310f1400000b96bf73d6ee0000215f121100000002000000800000300000ff9ffe7fe7f8000022f114400000d6bffa57ef58000015f0000060024c0449800002000009fddb37ba67c000025f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 54 58 0x4140000089009520000000020000052ff4a5fe800000025f000008102040800000000000006efdfb77ee00000124f400000200400000000000100000d77bff7fef00000321f11111100000f7ffff7f6f00000116f00000120022400400000000000e133dd266b00000225f22332330000042108421080000010000039ce731ce700000023f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,24),(2,35)] 0 58 71 0x10000077efff7fe000000312f110000061128c22400000000000012ed725da000000225f1111000008000100000000002000003ffd677fa800000025f = true := by decide +kernel
  have h20 : Free.Cover 36 ([(3,24),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (h6.app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app ((Cheap.HC.of h15).app ((Cheap.HC.of h16).app ((Cheap.HC.of h17).app ((Cheap.HC.of h18).app (Cheap.HC.of h19)))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,24),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h20
  exact h20

theorem seed36_24 : checkOwnerSeed 36 24 = true :=
  Free.cover_seed r36 (by decide) top36_24

end A325480Modular

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H1 := by
  intro i hi
  interval_cases i
  · exact A325480Modular.seed36_0
  · exact A325480Modular.seed36_1
  · exact A325480Modular.seed36_2
  · exact A325480Modular.seed36_3
  · exact A325480Modular.seed36_4
  · exact A325480Modular.seed36_5
  · exact A325480Modular.seed36_6
  · exact A325480Modular.seed36_7
  · exact A325480Modular.seed36_8
  · exact A325480Modular.seed36_9
  · exact A325480Modular.seed36_10
  · exact A325480Modular.seed36_11
  · exact A325480Modular.seed36_12
  · exact A325480Modular.seed36_13
  · exact A325480Modular.seed36_14
  · exact A325480Modular.seed36_15
  · exact A325480Modular.seed36_16
  · exact A325480Modular.seed36_17
  · exact A325480Modular.seed36_18
  · exact A325480Modular.seed36_19
  · exact A325480Modular.seed36_20
  · exact A325480Modular.seed36_21
  · exact A325480Modular.seed36_22
  · exact A325480Modular.seed36_23
  · exact A325480Modular.seed36_24
