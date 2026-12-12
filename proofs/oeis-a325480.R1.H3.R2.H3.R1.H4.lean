import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227235 (certificate checker and soundness lemmas)
-- The certificates below cover width-36 seeds 46 through 70.
-- Every block is checked by the kernel before it contributes to the cover.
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
abbrev top36_46 : Free.Cover 36 (Cert.seedSt 36 46) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 0 16 0x7aff7ffff7800115f1211000000002080041000002000000078d73f9af7800025f00000002108421080000100000001af73def7b800023f100000001bdf7feffd800311f110000000010248a059000000000001add275ba4800225f00000000bf77ffffe800310f11000000008001900020002000000003f764fefc800025f11140000000008d2011a40000000000003325de64b000225f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 16 19 0x11100000009002120002000200000016bfd2dffb5800025f50000000ebff7fffc0000116f0000001f9ff7fffdf800115f20000001fbff3fffdf000010f120000001dbff7fbfdf800010f500000007bff7fffd6800310f500000003bfd7fffdb800010f0000000400108000100020000000b9fe17bfd2800025f00000002040010200000000000009bbf7efde8000324f50000000fb7f7fffee800310f1150000000fbff7fefee800310f50000000fbff7fffce800310f10000000002000040000000000000bb5e77ebce800225f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 19 22 0x411000000000500008000002000000ffbad7ff5bf800025f000000080210842108000000000f7bde77bcef000123f4414150000007f3ff7fff7e000310f11111111150000007fbff7f7f7e800310f1150000003fbff7fff3e800310f50000000f3ff7fff6f800016f1300000003b7f7fff7b800015f100000001bff7fef7d800311f000000061f10c3e21800215f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 22 25 0x3211000007ffbff7fe7ff800010f20000000c000180003000200000df3b3b67e77c800025f4000007f7bff7ff7f0000210f000007ffaff7ff7ff800110f111000003ffbff7ff3ff800110f22000000018500302000002000007b628f6cd1ed800025f00000108021084200000300000277bde77b900000222f25000003dfbbf7ffbff800116f000000421084010840001000003bdaf73deb7b800022f20000004002021010800020000033eb9f5cfae7800022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 25 28 0x1000021080210840000003000056f7bde773000000223f500007dffbff7f6c00000211f00001004210042100000200006f7b9ef7b5e00000023f00007ffbbff7f7ff8000010f100000102040010204000000007efdbaf7e7dfb800324f1100001084210042108000100006f7b9ef735ef7800323f24212000060402c000581000000000053b90a77214e800225f32200000108002100042000200003eb79fd6fbfad800025f300001084210040108000200000f7b1ef7bdef7000322f00000200000001002000000001dffbff3fcffd800321f40000040c206101081800200000bf31f92fcd7e000022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 28 31 0x32122000060000c0001800000200039fddb3f3be7f7000025f3320000fffbbff7dfff8000315f230001ffffaff7dfff7800015f40000ffffbff75ffff800315f12400017fbaaff75dfee800015f3320000f7fbbff7efff8000116f20000f7ff9ff7effff800116f150000f7ffbff7affff800116f5000017ffbff7edfff800116f220000294a1294a529480000000c6318c6308c63000123f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 31 32 0x350007ffdfbff77f7c0000210f40007ffb7bff77fff0000110f40007bffbbff77fff8000116f40007ffbf3ff77ffff000110f0004210802100421080000003def79de77bdef000123f30007ffffbbf77ffff000016f40007bfffbdf77ffff800116f40007ffbfbef77ffff800110f40007ffbfbfd77ffff800110f23000003bfbff77fbff800110f22222220000489000824480000000003b74318553a18c000126f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 32 36 0x333002108021080210800002001ef7bdaf73def00000123f000000200000000080000003fffdfbef3ffff7800125f4000dffffbff2fffff800116f00001084210040108000100000f7b9ef3bdef7800323f000000003ff3fffff000110f001f5fbfbef2fdfff000016f1500007fffbff5f77ff800210f222001042000000410220000000fbdffbfb5b63dd000121f32140003f7ffbff6bffff800015f00000200000001002000100007dffbff6f6ffd800321f22000020000400008000002000ddff5bbf6b77fd000025f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 36 39 0x3320077fffdbfb7ffffc000115f4005fffffbdb7fffff800116f222000042000800010800002006fadfdb5b7beb7f000025f4005bffffbfd780000000210f3007ffeffbfd7ffe00000114f32006fffffbdd7fffff800116f3007fffffbfc7fffdf800215f22222007bdef7bdc77bdef000113f33243005ffff7bfe7ff7f0000210f22222200084210842108421000100739ce739c6739ce000023f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 39 43 0x3000008000002001000001007ff7f7bbf5ffef0000222f000020000000008000002007fdfffbbe7ff7ff800125f5000003ffbbf7ffbfe800310f30000001fbbf7ff7df800115f2007dfff7bbe7ffbdd800016f33311420006ffffbdf77ffbf800110f444005eeffb9df77bbfe800015f006318c630846318c0001001ce7398e739ce73800023f334007fbdffbf77ffc00000110f3007fffffbf37fffdf800215f2222250000001fbf77ffedf800114f22006f7dffbf37d69d9800111f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 43 44 0x333222232325007ffffbb7f7fff78000016f1111002108421004210840003005ef7bda773def7b800023f30077ffffb7b7fffff800015f3007bffffb7d7fffff800015f130007efffb7f77ffff800015f00001084210042108000000002f7b96f7b9ef7800323f415000003ffb7f7ffaff800110f4444441000a000100002800000020054209a841350826800025f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 44 47 0x222004210840100420000002003dee7b9ef7bde00000123f215007fffff97f7ffffb800116f1000408100040810200000001bf7ef9fb57efdf800124f41500000fff9ff7febff800110f41007e3eef87d5f8fbb800015f224400060000800018000000200797fbf2ff7e5fef800025f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 47 49 0x25007ffffebfd7fffde000116f000080020004001800001007b7ffcbfd3ffe7e000026f22223235007fffff1ff7fffbf000115f5007fffff2ff7fffef000116f000421080010842100001007bdef73de77bdef000023f5007fffff3f77fffef000116f4500007fff3ff7f7fef000116f41141000022000440008800002007849bf0937e126f000025f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 49 50 0x2220000100000400000000020077effdbfb700000000121f23007feffdbff7fa000000110f115007ffff5bff7fffb0000116f115007ffffdaff7ffff4000015f1115000ffffdbff6fffbc000116f30007effdbff77fffc000015f50003fffdbff7bffbc000116f4144400002200044000880000200074ce0a9941d338000025f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 50 53 0x2315007fffe7bff7fffc0000215f2007fffefbdf7dffe0000110f320007ffefbff77f7e0000210f500003fafbff7fbfe0000314f300084200842108420000100739ce739c6739c0000023f235007fffd7bff7effc0000110f5007ffff7bf77efff0000110f5000ffff7bff6efff0000110f500001ff7bff7edff0000110f100000037bef7fffb0000315f0077efd7bf76fdfb0000114f222311110002108021004210800000005ef7b9ef73def0000123f414005f6fabadf57dbe8000015f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 53 65 0x7cffffbff7c0000000115f007cffffbff7e0000000115f33007f77ffbff5f0000000112f000008000002000000000007fb7ffbff5f8000000122f000000040080100000001007fdffbbf77ec000000021f000421080210840000000007bcef7bde77a000000123f3007ff7ffbff5ff000000112f2000421080210840000000007bdcf7bde77bc00000123f2007ffaffbff7ff800000010f111111000010000200004000002007beadf3d53efa00000025f2233006dfd7fbff7fef00000111f002000000000008000000005fffbfbff7ff780000120f234007ff7dfbff5ffec0000112f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,46),(2,35)] 0 65 71 0x1003ff7ffbff000000000112f12005f7fffbff000000000015f1111000108420084000000003005ef7bdaf7000000000023f1005ffeffb7f400000000012f005fffffbfe400000000110f001f3f73a7e400000000015f240075ffffbff700000000115f2005bffffbff780000000110f001102110000000000000004cfdeebff400000000220f005dffffbff7c0000000110f = true := by decide +kernel
  have h18 : Free.Cover 36 ([(3,46),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app ((Cheap.HC.of h15).app ((Cheap.HC.of h16).app (Cheap.HC.of h17))))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,46),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h18
  exact h18

theorem seed36_46 : checkOwnerSeed 36 46 = true :=
  Free.cover_seed r36 (by decide) top36_46

set_option maxHeartbeats 0 in
abbrev top36_47 : Free.Cover 36 (Cert.seedSt 36 47) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 0 20 0x30000007f6ff7fff7e000310f11140000000a0000408140000000000756bd7af56b000224f0000000010008000000020000003f6ff77ffbf000022f10000001f7ff7fff9f000015f0000000f7ff7fff9f000215f4150000000f7df7fffaf000314f11000000081022458200002000000046d55b87cf000024f4000000077ff7fffb7000215f441110000000102000810200000000000079f3e7cf9000224f1000000017fe7fff7d000110f1000000007fe7ffffc000110f000000000084040000002000000017f73fbf7c000022f000000000044420000002000000007fb3bdffe000022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 20 26 0x2100421080000003000015ef7bd6f5000000222f200001ffe7fd7fdfff000110f000000082041000150002000017f75f96fdfea000022f500000bfe7ff7feffe000310f00000002001400e00000000000ffc7fe3fe1ff000222f000000020410000010002000007fd7be7ff7fe000022f4000000520002000800002000003ac7ff5ffb7f000022f41450000002f7ff7ffdbf000116f000001fd7ff3dfdbf000012f000000100000000400001000000ed7ff7ffebc000324f4000000084200842100003000000f73de77bcef000022f15000000ff7ff7ffafe000310f00000000000000a000000000000fc7fe3ff0ff000222f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 26 29 0x4002200020800020000ffbf7dd7efdf7000022f31400001084210002108000100006f7b5ef7b5ef7000323f00000001000000400000000000ffe7ff7f6bff000322f0000011a306090a340000000072e54b97265cb000224f200003bfd7ff7fbffc000310f500003ffd7ff7ebfff000110f00000014008000002000200003fe97f77ebffd000022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 29 31 0x3f7ff7ff7bf000000115f2220003f7ff7df7bffff000115f1220000020000040080000020003f4ff74f3bf3df000022f1150001ffef7ff7dfde0000016f50001fffb7ff7dff78000016f111500007ffb7ff7d7fff000010f2220001124209214490a00000000cd296694934a5000225f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 31 34 0x1001f7eff7ff5f0000000110f5001ff7ff7ff5fe000000210f44001effff3ff5fffff000116f42001f777f3ff5bfeff000012f4000fdbff7ff6ff800000115f4000f7ffe7ff6ffffe000116f2000fff7f5ff6fffff000110f0000002040800204000030000005f3f76fdf3f000123f2000000000084002000002000ffbfe5f72ffd7b000022f20000020010400004000020007fdff6fb77fbbf000022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 34 37 0x102040800200000002007ef5fb77e7df000000123f43007ff7ff77e7ffffd000110f40077ffff7fa7fffff000116f40017ffff7fe5fffff000116f4000bffff7fe6fffff000316f2000050020000008000002007fa7fd77a4ff7ef000022f24003f7fff7df3fffff000115f4003dffff7fe3fffff000116f40005ffff7ff37ffff000116f222002000000000000040002001fefff7de37fdea000022f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 37 38 0x3fffff7fd000000000210f31003dffff7fd7c0000000210f312500000fff7fd7feffb000110f22002d7ffb7fd7fc5ff000012f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 38 39 0x11110008421004210840000010077bcef7b96f7a00000223f21120077fff77fb7ffff0000115f20077ffff7db7fffff000115f110008421004010842100010077bdef7b96f7bde000023f114121422002ff8177c03fe05f000015f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 39 43 0x3320003ffff7bf7bfffd000115f244006fff7f7bf79f7ef000012f324410077ffbf7df7efff3000012f2005ffffd7ef7ffffc000115f2000400200000080040002007bffdd7ef6f7ffb000022f0008421004210000000030075bdef7b56c0000000222f0008420004210842000010077bdef7b56f7bc0000222f4000fffff7f75fffff000115f4224002000000000300000002005dffef7f75caefd000022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 43 45 0x2233007fdf7f6ff7f7f00000114f002108020084210800002005ef7bd6f73def00000123f222112001fffff6ff5ffff7000115f4000204080020408100002003df9206f95bf5ef000024f33322000421084010842100001007bdef735e77bdef000022f5007fffff77e7ffffe000116f20007ffff77f77fffb000115f440000000020000008100020057fe7b55e73ff5e000022f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 45 48 0x25007ffff73ff7fffd0000115f24444007ff7f73ff53f6ff000012f3315007fffff5f77fffbf000215f10008421004200842100030007bdef5bd6f7bde000022f4445000000035ff7fffbb000314f007dfbff5e66ffe73000012f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 48 50 0x2235007ffffd7ef7fffbc000116f5007ffffd7fe7fffec000216f5001ffffd7ff5fffbc000116f4006fbf7d7ee5ff7fc000012f433007ffdfe7ff7fdc00000110f5000ffffe7ff6fffde000116f4400007bfe7ff7f7ffe000310f500001ffe7ff7fdfde000116f4000008004000000000002007fd1fe3ff6e5bfe000022f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 50 52 0x223235007fffd77ff7ffec0000116f5007ffff67ff7ffef0000116f004a529425214a52000010035ad635a96b5ad0000222f5001ffff77ff5efff0000110f50001fff77ff7cfff0000110f00001294252148520000100000d635ad6b5ad0000222f4440000000210008084000020056fb946fb55d680000022f22222007ffffb7fd7fffb8000215f00000102040010200000200000ef97bf7eedf8000323f45000000fb7ff7ffe78000116f400010000000000040000200766efb7fd7fe698000022f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 52 55 0x25007ffdbf7ff7ff400000116f5007fffbe7ff7ff780000116f4007effbf7df7fff80000010f4440010000040000000000010067fdbe3df7eb780000022f2007fffdf7fb7fff80000215f000020400102040800001000fdf9f7ef4fbf40000223f000400000100080000002007bffdf7eb6f7fc0000022f22007fffef7f77fffa0000215f500003fef7ff7fbfa0000314f000010020010100000002007defed7f67ebfe0000022f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 55 58 0x2001000004000010000002006ffdbf3ff7fec00000121f0008401004210840000000077bdef6bd6f7800000222f40007fdff7ff37fc00000110f3000000000020010000002003ffdbf6fd776c00000022f23005ffeff7f7400000000114f24007ffeef7ff5ffe00000110f12007ffeff3ff5ffe00000110f001020400102040000000006fdebf5ef5fbe00000223f001084210042108000002006f7ade77b5ef600000022f0008421004010840000010077bcef7bd6f7a00000222f50003feef7ff7bfe00000314f4000020000050220000001001ddeeb178799e00000022f2210000100421004210000020001ef7b5ef79de00000322f00000102040010200000100007e7d7bf7e7d00000323f006eff7f7bf7d7f00000012f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 58 63 0x14000100000000400000001007ebfff7fe7b8000000224f000400000080000000001007bbffd7f27f8000000022f24003fdffe7ff7fc000000210f000000000010080000001005fdffe7fe7f4000000022f000100000000400000001007eedff7ff7be000000224f000200842100420000002003def7b5ef3bc000000322f0008000020000000000010077edff5ff3fe000000022f34007ff3ff7ff7ef000000116f1001002000000010000002006ff5ff3ff7fe000000021f4001ff7ff7ff5fe000000210f002001000000000000002000862020000800000001005780f53ff57f000000032f2000000802003000000001007dfb7f5ff4ff800000022f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 63 67 0x1007bdfff77f780000000110f000000002001000000002000100200500000000001007adfdf5af680000000032f4001dffff7ff400000000210f007dfbff7ff7c0000000010f12003dffff3ff7c0000000210f0058021000800000000010005f9cf3f77c0000000022f2007efff77ff7a0000000214f4007effff7fb7a0000000214f0008060020004000000010076f9f75fb7a0000000022f2114007f7fff7fd6f0000000116f00084210042100000000100373def7bd2f0000000222f006f7ff97fd3f0000000012f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 67 69 0x1004fffff3ff400000000010f0008421004200000000010065bdef7bd600000000223f1111111111120005008200400000000020048476423b200000000025f30074ffff7ff700000000214f420076fdff7ff700000000214f11110010204001020000000000067dfbf7cf500000000223f10077ffff6f7700000000110f40037ffff7fb700000000210f00410000100000000000000005002001400000000200348da46d2300000000132f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,47),(2,35)] 0 69 71 0x3000002001000000000002003f7dff6ff000000000022f12005ef7ff7ff400000000214f42005ffeff7f7400000000014f1000000040410000000001005fe4fb73e400000000022f = true := by decide +kernel
  have h20 : Free.Cover 36 ([(3,47),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app ((Cheap.HC.of h15).app ((Cheap.HC.of h16).app ((Cheap.HC.of h17).app ((Cheap.HC.of h18).app (Cheap.HC.of h19))))))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,47),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h20
  exact h20

theorem seed36_47 : checkOwnerSeed 36 47 = true :=
  Free.cover_seed r36 (by decide) top36_47

set_option maxHeartbeats 0 in
abbrev top36_48 : Free.Cover 36 (Cert.seedSt 36 48) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 0 19 0x211150000003efff7ffbae000314f50000000cfff7fffae000116f00000008004002000000000000010008004002000100000026eb3759bac000232f0000000004040081800000000001efbf3ff7c6000225f0000000efbf7fffee000114f140000000089044822400000000000e72f3979ca000222f111111500000006bff7ffdf6000116f500000006fff7ffb76000312f1400000006ee97ddd26000215f1500000002bff7ffff2000016f00000000040000810000000000002fbf3ff7e2000225f1500000000fff7ffb7c000312f000000008a011140000020000000075b6eeb7c000025f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 19 23 0x3defff7ffbc0000116f0000008421004210800000000037adef3bdaf6000323f20000004004000081000000000039efbf3ff3e6000225f5000001defff7dfdc0000214f1000001fe7ef7ffdfe000114f5000001fefef7dfdfe000214f000000421080210840003000001bcef73ded7a000022f5000001fefff7d7dfe000214f42000000080040020000001000001d67eb3f59fa000222f2000000108401084200002000000ee7bd6f7ade000023f000000004000010020000000000febfe7feefc000321f000000fcffc7ffefe000016f50000003efff7ffb00000312f0000005efff7fff40000215f0000000204001020400000000007cfbf3efd7a000324f4500000006bff7fff76000016f0000000004000080000000000001efbf3ff766000225f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 23 27 0x32400003bfeff77fbffe000310f4200000404202101080000200001beadf56fab7c000022f00001fdefff7fdfc0000110f1100001ffefff7bdffe000110f400000000900010000000200001fdc6ff3adff6000025f4500000ff6fff7febf0000312f500000ffef7f7febfe000312f500000bfefbf7feffe000310f115000003fefff7fe7fe000310f44200000022200444008000000000f94d1f2ba3e4000225f0000008421004210800010000077acef7bd6f6000323f110000043006860050c0002000003cee971dd2f2000025f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 27 31 0x20003dffeeff7bfffe000116f200020c0400302020000010001f3faefc79fdf6000026f3310000108401004210800010001ef7adef79def6000023f20001fbfef7f7dfffe000310f00002108421080210000300001ef6bde75bdee000023f120000bfbed7f7dafee000015f100008102040000204000000007efcfb77efdfa000324f4000088109102022040002000073ee6e75edcfa000025f400001ffefff7f0000000212f00001004210042100000200006f7adef7b5e00000323f00001084210042108000000006f7adcf7b5ef6000323f00001084210042108000000006f7adef3b5ef6000323f2300000000fff7f7bfc000312f00003f7efdf3f7efc000114f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 31 36 0x4003dfffefdf3ffffe000116f000280080010004000001003d7ff6fde3ffbfe000026f33332124220017d7bebdf5efaf6000012f32000fff7eeff6ffffe000110f4000f7ffef7f6ffffe000116f22000008000000400000001000fd7fee7f6bfff2000026f350007fffe7ff77ffde000216f50007fffefff37ffde000216f400000b805c026017000010007e47e23f11fc8e000022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 36 39 0x24007f7dfeffb7f0000000115f002101080800420200002001efef6f7b3bdfde000122f0000000014000000a000100777ffeebb3ffff4000026f33335007ffffaffd7fff78000016f4007bfffe7fd7ffffe000115f10000421084010842000000007bdee7bd677bde000123f244005beefa7dd76fbbe000015f33334007ff7eeffe7fffe0000110f40077fffeff67ffffe000116f24006cfeeeff67f77fe000016f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 39 42 0x22003fffdefdf7fffc0000115f244007fefdefdf3ffbf6000015f333007ff3fefef7ff800000115f000210842000421080000003def7adef3bdef6000123f0000108420004210800000001ef7adef79def6000123f005f7bfefef3dfffe000016f33340041420a1050820000001003e95f4ef277d000000221f4007ffefeff77fde00000210f33007ffffebf77fff7e000215f5007ffffefb77fdffe000210f000421084010842100002007bdef6bd677bdee000022f5007ffffefe77fffde000216f002881440a0051028000200577ebaf557aefd6000021f0001084210042108400020002f7bcef739ef7a000122f00000400000000100000200007bfeff77f7efe000124f000008421004210840002000037bcef73daf7a000122f500000ffeff77fefde000216f000000421004210840002000007bcef73de77a000122f5000003feff77dfbfe000214f00000002100421084000300000004ef73def72000122f001df67eb857b23f6000111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 42 46 0x3335007ffffe5ff7fffee000115f4003ffdfedff3ffffe000010f2000003fedff7ffbfe000110f44000400200100080040001007bcbde5ef2f797a000022f002040800204081020000005fbf7eedf3f7efc000124f32333001084200042108400000006f7bdaf7b5ef7b8000123f000200400001002000000007dffbef776ffdfe000121f130007effef7f77fffe000015f20001fffef7f7dfffa000115f4440057b9faf7375ee7e000015f4007dfdfefbf7ffc00000110f30000fffefbf7eff7e000110f4007ffdfefbf7efffc000016f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 46 49 0x3333322115007ffffe6ff7fffee000116f115007ffffe7f77fffee000116f30077fffe7fb7ffffe000015f14500001ffe7ff7fdfee000116f44450000007e7ff7ffb7e000312f4000100002000040000002007849be0937e126e000025f3332004210840100421080001003def7a9ef7bdef6000023f3003ffdfebff3ffffe000010f44500003ffebff7fb7fe000110f40074ffde9ff3d3ff6000015f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 49 51 0x220007fffafff77fff8000115f50000fffafff7eff78000116f2007fedfafff76fdf8000016f2231250001fffcfff7dffbc000116f40001000020000400000020066dffcdbf79b7fc000025f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 51 53 0x2224007fdbeefff7ff800000212f112007fffeeff77dffe0000110f210001ffeefff7dffe0000110f440057dbeafb755f6e0000015f333335007fffe6fff7fffc0000216f001084200842108400000006f7bd6e7b5ef7b0000222f2007ffff6ffb7fff70000215f000061000c00018400002007f9ef6f3d7fe7b0000024f001084200842108400000006f7bd6f7a5ef7b0000222f5000ffff6fff6fffd0000216f41000084200842108400003000173d6f7b1cf7b0000222f200003ff6fff7fbf70000215f00001ff6fff7fdff0000210f5000000f6fff7ffaf0000211f00000076fff7fff70000215f500000036fff7ffbb0000211f0037c7e6ef86d9e30000111f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 53 58 0x2007ffdfefff7fdc00000110f224007ffcfefff5ffc00000110f000010000040080000002007feefcffb7f7e00000021f14007ffefeffe5ffe00000110f40007fefefff57fe00000110f400301880cc06602000001000fa47c23e11f400000022f004210042100400000002003d6f7adef7b0000000123f2007ffb7efff7fe800000116f004210042100420000002003dee7adef7bde00000123f4007fff7ebff6fff00000110f000210042100421000002003def7adef3bde00000123f40001ff7efbf7dff00000112f400007b7efff7f7f00000310f000100508000068000001007e7a2e3ff3d1700000026f210077ffbefff7dff80000115f2007fffdefff7fff40000116f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,48),(2,35)] 0 58 71 0x23005fdffefff400000000112f222001084200842000000000006d7bdef7b5c0000000123f0008000000002000000000076fffefff7c0000000125f22007fdffefff7fc000000112f3007fcffefff7fe000000112f344003f77feffd7f0000000211f30008100040810200000020077e7debf76fd000000023f34005ff7feffb7ff000000016f350000f3fefff7ef000000310f006f73def7b5ef000000113f003ffbfefff000000000110f340077dbfefff700000000211f3007ff3fefff7ff000000110f4007fdbeefff7ff800000211f4007fdbfeffd7ff800000211f500003bfefff7db800000214f0027e3eeffd7fb800000111f = true := by decide +kernel
  have h14 : Free.Cover 36 ([(3,48),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app (Cheap.HC.of h13))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,48),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h14
  exact h14

theorem seed36_48 : checkOwnerSeed 36 48 = true :=
  Free.cover_seed r36 (by decide) top36_48

set_option maxHeartbeats 0 in
abbrev top36_49 : Free.Cover 36 (Cert.seedSt 36 49) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 0 23 0x5000003fcfff7ffbbc000216f000003fcfff7ffbfc000212f00000000a004010080002000001fd5ff3fedf4000022f44000000edfff7ffebc000215f11111111110000000100000040000000000007cfff7ff97c000322f110000002d79b6cf52c000217f40000002dfff7fffbc000215f000000000800c001000020000001df7f73ffcc000022f0000000100000040000000000000cfff7ffbec000222f00000000060010000000200000005f9f7efff4000022f500000001fef7ff7f8000014f00000000010228000000200000001fef5d77f8000022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 23 28 0x4500007ff1fff7f7ff0000110f111500007ff9fff7b7ffc000110f44000050a10a0400500000200002e54c5f1b68fc000024f4200003fedff77fbffc000012f41000008040000403000001000007f9fef7bacfc000325f200002241910220490000200001cbc6e75cab4c000024f200001bfdbff7fdffc000310f00000008004000004000200001ff5bfb7fdff8000022f00000034002000020000200000fc9ffd7fefdc000022f000002000090000000002000005fdff67ff7fc000022f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 28 31 0x333140003f7fdfff73fffc000115f400003bfdfff7bbffc000310f200000000804000010000200017efd77b73bfcc000022f40001effdfff6de000000214f40001ff6dfff7dff00000314f12220001ef7dfbf7dffc4000012f320000104042000308800020000eebdbdf7ecf54000022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 31 33 0x34000f7fbdfff6fff80000116f400017ffdfff6dfffc000116f000004002040000800002000fbbbddfb6dff7c000022f33340007bfddfff77ffc0000116f0001084010842108000010006f7b5ef735ef70000222f20007effdbff77fffc000115f10000421084010842000010007bded7bd677bdc000022f40007bffdfff67fffc000116f40001bffdfff75fffc000116f2222000042001000008400002000798d5abd65e714000022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 33 37 0x3002108401084200000003005eb7bdef63d8000000222f14222007f3ffdf7e6ff3f4000012f334003f7ff5fff3ffff0000115f3003ffffd7ff3ffefc000215f22003f6ff57ff3fbdfc000012f3000100401084210000001001ef7bdef71de000000222f2001fbffd7ff5ffffc000115f2001ffbfdbff5ffffc000310f1001ffefdffb5ffffc000110f40001fefdfff5dfffc000110f222001fb7fd3fb5df2fc000012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 37 39 0x320077ffbdffb7fff80000115f4007ffbf5ffb7ffff0000310f2222000000200000080000002007eff95ffb6e5dfc000022f4007f7fbdffd7f0000000114f34007bfdfdffd7ffc00000115f3007fffbdffd7ffe80000215f2007efff9ffd7ffff8000315f44007bfffdfed7ffffc000115f22007f5db8fed7feff4000012f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 39 40 0x34007fbefdff77f8000000114f4007fbbfdff77ff800000110f4007fbfedff77fffe0000110f002108401004210840000005ef7bcef73def78000122f4003ffffdff37ffffc000116f00000100000000400000300003efdff77fbbfc000124f442000000c00000000080002007dbb2cff37fbd34000022f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 40 43 0x1000800000200100002006fff7dfbf7dffec000022f3243007effddfdf7fff80000110f2440077ff9dfdf7effe4000012f3132111114005ffffdfee7ffffc000115f30007fbfdfef77fffc000310f114440008004400220011000020015fd08fe857f428000025f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 43 47 0x335007ffffdb7f7fffdc000115f2001ffffdbff5fffbc000216f445000000fdbff7fbefc000210f005ff7fdb7f5fbafc000012f24000004000041000800002007ffbbddfb6fff74000022f335007ffff9eff7ffff0000115f50007fffdeff77ffbc000216f4003ffdf9eff77ffbc000012f34006feffdf7f600000000114f333001084210042108000002006f7b5cf7b5ef700000122f00008100040010204000100077efdf3f76fdf8000223f43000003fdf7f7ff7fc000310f44400477e7df7f73f71c000012f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 47 51 0x22004081000400102000000003f7ef9fbd7efdf8000223f2000000008000042000002007f7bf97fd7fadf8000022f3222001084200842108400002006f7bd4f7b5ef7b0000122f5007ffffcffb7fffdc000116f450000000cfff7fffac000314f000000000000000240002006d5ff4ffb7ffbc8000022f30008421000210842000020077bded7bd6f7bdc000022f40000100000040020000020077effd7bf3ff9fc000022f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 51 54 0x233440004000001000800000020068ffddfef7e7f80000022f2007fffedffe7ff7e0000115f000200000080840000002007dffedff677bfe0000022f5007fffb5fff7ffe80000116f5007ffff4fff7ffef0000116f50001fff5fff7dfbf0000115f50000fff5fff7efef0000116f444000106003040020400002007ef9b4cfb7cdc90000022f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 54 58 0x2007ffdfcfff7fdc00000010f004000081000840000001003ffdf4eff77bc00000022f24007ffeedfff7fbe00000210f12007ffefdffd7f7e00000115f002000000800400000001005f7eedf3d7bfe00000022f34007dff7dfbf7fff00000010f50001ff7dfff7dfe00000215f000004000000800000002006ffb7dfbf75ff00000022f35007fffbdfdf7fbf80000210f0007ffbdfff77ff80000110f50000ffadfff7eff80000314f0021000000000000000020056ffbdfdf76ff80000022f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 58 62 0x3001084200842100000002006f5bdcf7b5ec000000022f000108401084200000001000ed7bdef72dc000000222f007fdf7cfff6fc000000012f4007beffdffd780000000110f30000010080061000000010079eefd7ff1ee000000022f002100401084210000000005ef7b5ef73de000000222f2007ff7fdfbf7fd000000014f45000077fdfff6f7000000214f000000401084210000003000037bdef73da000000222f0008000040020100000010077f7f5bbf5d2000000022f3007fbbfdfff7f8000000110f5007ffafdfff7f7800000116f1004081000400100000000003f7afddbf7ef800000223f2007ffbfdffb7fb800000210f3000081000400100000000000f7afdfbf6ef800000223f500001bfdfff7f9800000210f000002800100800000001007eb87d9ea67d800000022f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 62 66 0x3134007dfffdfb77c0000000110f40009fffdfff6c0000000014f000042010810000000002001004081122400000001006db8f4c24480000000034f4007efffdfd77e0000000110f000028080040000000001007ed7f5ff37e0000000022f131111000040000010000000001007f3ffdff67f0000000222f13100200210010000000000000000c004600200000002004a70e5387290000000135f4007fbdfdfef7f8000000014f33007fbdfddfe7f8000000012f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,49),(2,35)] 0 66 71 0x2108401080000000001001ef7bdef5000000000222f0008122012000000000010037edddedd000000000022f000005004800000000001005ffafdb7f400000000022f1000000804400000000001006fff79bbf600000000022f110000400000100000000000077bf7dffe700000000221f0001000000400000000020076fff5ffb700000000021f140067fffdff7700000000015f40077ff7dffb700000000014f0077ed75fb3700000000111f000004205102000000001007bfbddaef580000000022f = true := by decide +kernel
  have h16 : Free.Cover 36 ([(3,49),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app (Cheap.HC.of h15))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,49),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h16
  exact h16

theorem seed36_49 : checkOwnerSeed 36 49 = true :=
  Free.cover_seed r36 (by decide) top36_49

set_option maxHeartbeats 0 in
abbrev top36_50 : Free.Cover 36 (Cert.seedSt 36 50) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 0 22 0x1f9fff7ffdf8000115f1000001fb7ff3ffdf8000112f11000000000300004000002000001f97cf7af9f8000025f0000008044222101000020000007bbbd5deee8000022f40000000021004210800010000007b5ef7bde70000323f1114000000011000a200000000000003a6fe74df48000225f000000294a5294a10000100000012b5a56b5a8000023f50000001bdff7ffbd8000010f10000000021004210800010000001bdef7bde50000322f0000000009204900000020000001bd6d6b6f58000022f0000000022000440000000000000bddf7fbbe8000225f11500000003bff7fffd0000116f000000028001500100000000000017fe4affc0000225f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 22 27 0x334500003ffbbff7fbf78000216f00000421084010840000300003bdaf7b5eb7b8000022f44000002101080800400002000015eaaf757bab8000022f1000017fafff7fd000000312f00001080210040000000000000e7bdef7bde00000323f2110000008021004010800000000017bdef7bdcf0000323f2000016fbeed7fddb8000015f4000007fafff7fe000000312f200000ffbfef7fefd8000010f1000000082801840000002000007f3d6f67adf8000025f4000001fbfff7ff400000310f000000402000040100000000007bbd7f7fb7e8000324f2000007f9ffe7ff7f8000012f4000003fbfff7df7f8000310f44000005fbf7e7df3f0000114f5000003ebfff5ffbf8000015f000000080020000000001000003f3ffd5ffbf8000026f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 27 29 0x8421084200840000100007bdaf7b5ef7b8000023f1000077fbfff7f7000000110f5000079fbfff7f7c00000310f500007afbfff7f7e00000310f100007fdbfef7f7fc0000112f211111144440000204024000481000000000449b9893f3120000225f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 29 31 0x40003dffbfff7b4000000210f50003effbfff7b6000000210f12120003fbfbfdf7bfff8000310f20003fbfbff77bfff8000310f40002fffbfff73fff8000315f24400004000080001000000200038bf9f1773e2f8000025f3310001ff7bfbf7dff00000112f40000ffdbfff7dffc0000315f0000108021004210000010001ef73def79def0000323f10001020000100040800030000fdfbf7e7dfbf0000024f111114000000010000004000001000001fafff7df9f8000322f420001000260004c00000020000b75096e212dd0000025f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 31 36 0x210802100421080000003def7bdef3bdef0000123f3331211112222001fb8ebf715fee38000015f334000f7ffbffb6ffff8000116f0000084000004200000010007d7bbffb6bdff8000026f33330007fffbeff77fff0000015f11300000ffbfff77dff8000115f2400000020000400008000200074fdbe9f37d3f0000025f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 36 38 0x3333212006ffffaffd7ffff8000116f5007ffffb7fd7fffe8000016f1224420063bef877d78efb8000015f33320077ff7bffe7fff00000116f4007ff7f9ffe7ffff8000110f004210802000421080001003def7bdee7bdef0000023f4007ff7fbffa7ffff8000110f220055ff79fea7fbef8000016f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 38 41 0x223323224003def7bdef7bdef0000013f33004210802100400000000003dcf7bde77bc000000222f31220000084210042108000020000f7b9ef73cef78000122f22250000001bff77fffc8000110f2001fdbfbfb772adc8000111f333333323007ffffaffb7ffdf8000215f34005ffffbf7b7ffff8000116f12222000000080000020000003000007f3ffb7fd7f8000122f422002d6b5ad6b5ad6b0000013f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 41 46 0x332223222003def7bdef7bdef0000013f002108420084210800003005ef7b96f73def78000123f10000003beff77ffb8000112f000000400000020080001007fffbb6ff7fdfb0000026f33345007bffdbf7f7ffec0000110f1004210802000421080001003def7bd6f7bdef0000022f000040000000010000002007fbffbf7d7feff8000124f000084210042108400000000f7bdaf7b4ef7b8000122f500007ffbf7f7f7ef8000110f4400412a095042825400000003a51d2869474a38000122f210000007bfbf77ff78000214f007dfffbfbf7fff78000010f32240077ffbbfdf7efff0000012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 46 48 0x33334007ffdfb7ff7f7c00000210f4007ffefb7ff7ffc00000215f0008420004210842000020077bdeb7bd6f7bc0000122f5007ffffa7ff7fff78000216f5007ffffb6ff7fff78000216f004210c12100629080001003def3a5e779d6f0000222f002108421080210800002001ef7b96f73def78000022f5000ffffb7ff6fff78000216f50000fffb7ff7eff78000216f4500001081010042808000100006f7a5ef7b56f0000222f500000ffb7ff7fef78000216f000000082100461080000000000135ef7b9ed0000322f5000000037ff7fff70000216f006bd8ea6f72e6fd0000111f3225007ffffbbf77ffff0000116f200001080210042108000000002f7b9ef7b9ef0000322f4004022011000804400001003dd5eaaf757bab8000022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 48 52 0x335007feff3fff7f6000000210f5007fff73fff7f7f00000210f45006ffff3dff7ffbf0000010f350003fff3fff7b7ff0000210f35000000f3fff77fef0000214f003def73def7bdef0000113f222211007ffff97ff7fbff8000110f1110000200100000040000000000dff8fff7efbf8000322f4500000019fff7ffed8000115f4006bf7397ee7afdc8000015f25007ffff8fff7fffd8000116f001084200042108400002006f7bdaf7b5ef7b8000123f5000ffffafff6fffd8000116f42007fdff8f7f6ffe78000016f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 52 58 0x80000020010000000007f7dfbffd7fec00000122f004210802100420000000003dee7bdef7bde00000123f35007ffd7bfff7fbc00000115f5007fff7bf7f7fbf00000115f5007fff7bffe7fbf00000115f40001ff7bfbf7dff00000112f4007efd7bf7e7dfb00000114f000200000801002000001007dffbbf7f6ffd80000021f5007fffdbfbf7fff40000216f000100000000801000001007effdbfbf77fec0000021f210008420084210800000020077b5eb7bd6f7000000123f5007fffabfff7ffd80000116f5007fffe9fff7ffde0000116f12007fffebfef7dffe0000110f2144006fe7a9fcf5bf9e0000015f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 58 69 0x210057fffbfff700000000115f22221005f7ffbfff770000000115f22000080000020000000000007f6ffbffd7fe000000122f4004200806100400000001003d677b9ef7b0000000222f5007fd7fbfff7f4000000210f14007ff7fbfbf7f7000000210f002000000000800000000005ff7fbff777f000000224f004211802100c20000000003de67bdeb73d000000222f50000f7fbfff7e7000000210f4000037fbfff7f3000000210f007f57fbbb37eb000000111f2006ffbfbfff600000000110f5007ffbbbfff7f7800000116f000421004210840000002007bdaf3bde77b800000023f114000100002080040000002002efbb1df76bb800000025f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,50),(2,35)] 0 69 71 0x102000810000000000003efdfbf7e000000000124f1005fff7bffe400000000114f000020002080000000000005fdffbdf6400000000121f = true := by decide +kernel
  have h14 : Free.Cover 36 ([(3,50),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app (Cheap.HC.of h13))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,50),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h14
  exact h14

theorem seed36_50 : checkOwnerSeed 36 50 = true :=
  Free.cover_seed r36 (by decide) top36_50

set_option maxHeartbeats 0 in
abbrev top36_51 : Free.Cover 36 (Cert.seedSt 36 51) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 0 25 0x4001020400000003000003f7efd7be000000223f500000ff3fff7fef70000016f415000000f7bff7feef0000311f000000004002004000000000007f2bfd5feaf0000222f00000082021000000000200000775fde7ff7f0000022f400000007fff7ffbe0000115f000000000100080400002000003f6fef7f7ba0000022f000000100000000400000000001e7fff7ffdb0000225f000000010000004000000000000f6fff7ffaf0000222f4400000067fff7fff30000215f00000001000000400000000000036fff7ffbb0000222f410000000088204000000020000001677d7affd0000022f1111000000020101008400000000000057eb6bf5a0000225f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 25 29 0xdff7fff7ec000000110f40000ffb7fff7eff80000110f110000d7b7fde7efff0000012f4200007bf5fff7f7ff0000310f1400007bf7fff5f7ff0000310f44400000160010100000000200005e95fef0f78f0000022f500003be7fff7fbfe0000310f21000008000000090000002000037e7ff73f2ff0000022f200001fb7fdf7fdff0000115f400001bf7ffb7fdff0000310f000008000000008000002000017f7fdb7fd7f0000022f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 29 32 0x4210042100400000000003dcf7bde77bc00000122f10007feb7fff77fe00000110f20007bff3fff77fff0000116f50007fff7eff77fdf0000010f420007fcf3eff76ffb0000012f0002108421000200000000001ee73def7bde00000322f14220000101020100000000020003eee7d7e7bfbc0000022f0000108421004000000020001cf73def79c000000322f0000008004000001000020001df77fbf7dffe0000022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 32 33 0x1000ffbe7fff6ff800000314f2000efff7dff6ffff0000315f4000f7ff7ffd6ffff0000116f222000ffbf7dfd6faf70000012f = true := by decide +kernel
  have h5 : Cheap.hClass 36 [23,11,13,5,7,17,29,31] 5 [(19,33),(3,51),(2,35)] 1 17735310642267029504 0xf6207b103d8800000 = true := by decide +kernel
  have h6 : Cheap.hRange 36 7 [23,11,13,5,7,17,29,31] 5 [(19,33),(3,51),(2,35)] 17735310642267029504 0 71 0x140017bff7fff500000000115f001bfff7fff580000000316f1111111115001ffff6fff5fdff0000010f112000ffff7ff75ffff0000015f1111141442222 = true := by decide +kernel
  have h7 : Free.Cover 36 ([(19,33),(3,51),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,29,31] := Cheap.node_cover (Cheap.HC.of h6) (Cheap.CC.of h5)
  have h8 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,51),(2,35)]) (mask := 0) (j := 33) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl h7
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 34 38 0x5007f7ff7ffd7e0000000210f4007bfff3ffd7ffff0000316f002108420084210800001005ef7b5ef53def70000022f000008000000020000001007ff7f7fbd7fdff0000024f000210842100421000001001def73ded5bdef0000322f2222007f7ff3ebd5f2fd0000012f40077fbf7ffe7ff800000116f40077fff7f7e7ffff0000116f3000077f7ffe7f7ff0000110f000040020000048000002007fbbf5f7e7f37f0000022f000200842100420000002003def73def3bc000000322f000210842100421000001003def735ef3bdef0000322f222000400000000010000002003beff77ff3fcd70000022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 38 42 0x40077fbf7fdf700000000114f2003fffb7fdf7fff80000115f45007efff77df7fffb0000110f4003ffff7bdf7ffff0000115f20077ffb73df7efff0000012f3222007bffd7fef7f6ff0000012f34003feff7ff77fe000000116f2006ffdf7ff77ffc00000115f212000000000000100100002007dede7ef77ebfe0000022f1005fdff7ffb400000000110f1000421004210800000001007b5ef7bda770000000222f2007fdff6ffb7ffff0000110f4005ffff7ff37ffff0000116f222005e7ff6ff37bddf0000012f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 42 47 0x2212007ffff7bfb7fffd0000115f140000c0002000300000002005f3f679fb7cfdb0000025f5007ffff6dff7fffe0000115f2007ffff7dfd7fffe0000115f002004000001000800002005ffbf6dfd6fff70000022f210077fdf7eff7ffc00000110f000421000210842100001007bdef7ade77bde0000022f0001084200842108000000006f7b5ef735ef70000122f44003ffdf7aff77ffa0000012f3224005ffef7f7f7bffd0000012f000421004200842100001007bdef7b9e77bde0000022f0000421080210842000000007bde77bd677bd0000122f3000017f7fbf7fdff0000114f001000800000200100002006fff77fbe75dfe0000022f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 47 50 0x223007ffdf5fff7fbc00000110f1007ffff1fff7fbff0000110f400004000001000a000002007f1df1ffe7ff1f0000022f225007fffe6fff7fff60000115f2007ffff6ffe7fdff0000110f30005fff6fff77fff0000114f40000000040004800000020077dfe6bfe737bf0000022f2000420004210842000001007bdef73de77bc00000022f15007ffff77ef7fffe0000116f24500001ff77ff7fdfe0000116f44007feef77cf3f5dd0000012f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 50 54 0x30014a5014a5294a000000006b5a56b5a56b500000122f5007fffc7fff7ffbc0000116f15003fffd7fff3fefc0000115f500000057fff7fef40000115f000400000100080000002003bff47fcf3f7f40000022f22000200000080040000002005dfbe7ff77fbfe0000022f25007ffff3bff7fffd0000015f004210802100421000000003def73cef7bdef0000122f1004210802100421000000003def73ded7bdef0000122f44000100000000008000002007e7ff3a7d7fe6f0000022f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 54 57 0x232240003faf7fff7bfe00000310f0000100200000000000020055eef5f7f7bfe00000022f2212007fff77fbf7fbf00000115f50001ff67fff7dff00000314f000000020004000000002006f7f71fbf3dff00000022f2150001ffb7fff7df780000116f50000fbb7fff7eff80000310f0077ffb7fdf7cff80000012f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 57 58 0x2211111003ffdf7fff3ffc00000110f1140005008281414080000020068bc745e322f000000025f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 58 60 0x204001020400000001007df3f7ef57bf000000223f0002040010204000000010005f3f7efd73f000000223f1000017f7ffe7fd000000110f001000044002000000002006ff7f3bf757d000000022f22211112007ffbe7fff7ff000000015f111111111200097bc4bde25e800000015f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 60 62 0x204001020400000001007dcbf7efd7bc000000223f5007fdef7fff7ec000000210f11000401004210840000000007bdef6bde778000000222f12007fdff7ff76fc000000115f007fce96f777fc000000012f11007eeff7fff7e0000000015f000421004210800000001007b4ef7bde770000000223f11111113006feff7dff7fe000000010f1112000fcff7fff6fe000000015f144500002ff7ffd7fa000000110f005a2d6516b68a000000015f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 62 66 0x4100080800000001007dfbe7ff7740000000022f4007e7ff7ffb7e0000000212f111000200400001000000002007cffb7f7f6e0000000021f14003efff7ffb3e0000000112f11000018202040000000002007e65d2d7a380000000024f00080000000200000000100777ff3fff5f0000000024f007f7ff7fef7f0000000110f4007f7ff7fe77f0000000110f4007f7ff7fed7f0000000110f007f7ff3fe57f0000000012f311007fbff7ff77f8000000110f4007fbff7ffe7e8000000210f4003fbff7ff73f8000000110f0007bff7fff778000000016f4007ebfd5ff6358000000012f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 66 68 0x140056fff7fff400000000315f10067fff7dff600000000010f11100042100421000000000000735ef7bde700000000223f110077fbf7fff700000000010f11111111110010008000000000000020067ff77fbf700000000022f11110077fff7ffe700000000016f1100003044182200000000215f114007bbff7dff780000000014f32007bffd3d6f780000000012f = true := by decide +kernel
  have h20 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,51),(2,35)] 0 68 71 0x1000100000040000000000003efef7ffb000000000222f1111111003f7ef598d000000000014f10057ffe7fff400000000114f000204001020000000000005df3f7efd400000000223f1111000010a001040000000010057e643f6f000000000022f1124006ffff7ff7200000000214f000000202000000000001006ffd57db7600000000022f = true := by decide +kernel
  have h21 : Free.Cover 36 ([(3,51),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (h8.app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app ((Cheap.HC.of h15).app ((Cheap.HC.of h16).app ((Cheap.HC.of h17).app ((Cheap.HC.of h18).app ((Cheap.HC.of h19).app (Cheap.HC.of h20))))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,51),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h21
  exact h21

theorem seed36_51 : checkOwnerSeed 36 51 = true :=
  Free.cover_seed r36 (by decide) top36_51

set_option maxHeartbeats 0 in
abbrev top36_52 : Free.Cover 36 (Cert.seedSt 36 52) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 0 26 0x84210040000000200000f6bdef7bc000000323f4500001fcffff7fdbc0000016f300001fedfff7fdfa0000314f1411440000002ffff7fdfa0000014f00000ecdbb76edda0000214f00000eeffff7fee00000314f00000c8400240020000020000026bffd3fede0000022f14000000024016040000002000007edbfa1fb760000022f414000001efbff7febe0000211f1140000004018200c1000000000001abe7d5f3ca0000225f000000004006000800002000000efbff1ffe60000022f440000006efff7ffb60000212f0000000100000040000000000002efff7ffba0000222f40000000ffff7fff80000215f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 26 31 0x12008000012000020003fecff7f7bfec0000022f250001ffeffbf7dff60000010f0000040008000000000020001fb6ff3f7dffe0000022f30000108421004210000020000ef2bdef7ade80000322f0000420080210842000030000bdef7bd6e7bc0000022f0000210840108420000030000dee7bde76bde0000022f0000000800010000000020000efa7f9f6effe0000022f4000010a0010400000000200006f4ffef3f7ee0000022f1400000084000020000000200003f6bff77dbfa0000022f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 31 34 0xfffeffff400000000214f35001fffefbff5ff7e0000215f4000002000100000000002000ff5efbef5ffee0000022f1000ffb6ffff6ff800000110f2000fdfe7fff6fffe0000115f2000fdfefbff6fffe0000115f14000f7fefffe6fffe0000116f22000ffbe79fe6fdf60000012f3330007fdeffff77fc00000214f20007efcffff77ffc0000115f100008421080210840000100077bcef7b56f7a0000022f300003feffff77bfa0000314f200000000002010000000200059dcfef976bfa0000022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 34 37 0x4005f7fefffe7f0000000214f23007fffedffe7fbfe0000010f40005ffefffe77ffe0000115f2001000000100400000002006f3fedfee73f7e0000022f34003dffeffbf3fffe0000116f122000150088000022800002003aafe779f3fdc20000022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 37 40 0x200000000040000002007dffefff77fbfe0000022f4005fff6fffb7fff00000116f4005fffeff7b7fffe0000116f000100080000020800002007eff67f7b7fdf60000022f1003fefefffd000000000110f4004fffefffd600000000214f4005f7fefffd7f0000000214f2007effebffd7fffe0000315f2007bffedffd7fffe0000115f14006fffefdfd7fffe0000116f4006fffefff97fffe0000116f222002f7fe95f97feae0000012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 40 44 0x3007effeff7f7e0000000015f0008400084210840000010077bdef73d6f7800000023f5007fffebf7f7fff60000016f11111444002000000000001000002001efdebf7675b0e0000024f24007dbfeffbf7f8000000110f224006fbf6ffbf7dffc0000012f3324003fffeffd77fffe0000115f240057ffaffd77edfe0000012f34007f7fcffef7fffc0000110f000002000000008000000007ffdefdef7ff7e0000124f2300007beffef7f7fe0000310f000002000000002000002007bfdcfdef7b7de0000022f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 44 48 0x222007fefef7ff3ffde0000012f25007fffe7bff7ffde0000216f2001fffefbff5fffc0000115f44007ff7e7bff5ffae0000012f2112400082004100208000000200779bebcdf5e6fe0000025f334000c6108c6318c400000100739ce729c673800000222f24003bbdefeff77ffa0000012f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 48 51 0x2003fffebfff3f7fe0000110f4000080000020010000002007f7febffd3f6fe0000022f22345007fffedf7f7ffee0000115f5007fffedfdf7fffa0000116f2007fffedff77ffee0000115f2007fffedffe7ff7e0000215f44000080000000001000002007c3fecf567ff6a0000022f232007fffeeeff7fdfe0000110f5007fffeeffd7fffc0000116f44000001000040000000002007f9eeeef97ff9e0000022f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 51 54 0x325007fffcbfff7ffbc0000116f15007fffcfff77ffbc0000116f24007bdfcbfe77f6fc0000012f001000000004000000002006effe7fff3e0000000124f22225007fffe6fff7ffbe0000115f0008420004210842000010077bde77bd6f7bc0000022f14007bffe7ffb7fffe0000316f5007fffe7ffe7ffee0000116f2001fffe7fff5ffee0000116f500003fe7fff7fbfa0000314f400000102040010200000100000ee5fbf7eede0000323f4002400c00b00000000002005a932664a5f8be0000022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 54 57 0x33005f7eeffff7f0000000214f235007ffaeffff7fd800000116f4007ffceffff7f7c00000115f2007ffeeff7f7ff600000215f0003feeffff7bfe00000314f0001feeffff7dfe00000314f005f50eff7f79fe00000012f1001fff6ffff4fff00000110f001000000400200000002006fff6ffbf5dff00000022f33005dffaffff7c0000000214f000421084010842000002007bdea7bde77bd80000022f2007fffafffe7fdf80000115f5003fffaffff3ff780000116f5001fffaffff5ff780000116f0003ffaffff7bff80000314f40000000800010000000020075ffa7fde0aff80000022f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 57 59 0x2412006ff9efdff6ff800000012f324110007fdeffff77fc00000214f44000100000001020000002001efdeeaff671c00000022f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 59 61 0x32005fefef7ff7fe000000214f4007fefefff97fe000000110f4001fefeffff3fe000000214f4000000200100000000001005fefcf7eb3fa000000022f311000842008421080000000007795ef7bd6f4000000223f1111111144000042008421000000003000035ef7bd6f7000000223f4005201290094800000002000d14868a4345000000125f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 61 64 0x1000000040020000000001007f7eebffd7f0000000022f34005fafeffff7f8000000214f11114002000810204080000002005daf2e6df360000000024f31111140000108008400400000010000c0006000300000002005f0c6f8637c0000000035f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 64 69 0x3004100810640000000001002cff6ef9b600000000022f311110077ffefffe700000000116f0000080400400000000000010204081020000000020062d5ab56a500000000134f2005bffeefff780000000214f000080001000000000002001000204102000000001006b7fceaef580000000032f1100000000004080000000200089488102040000000100756b67679700000000034f4001effeffff3e0000000214f3000000080041000000002007effe7ffb260000000022f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,52),(2,35)] 0 69 71 0x310000c2001000000000001003d3defcff000000000022f11001003080184000000000004fbce7de7000000000125f = true := by decide +kernel
  have h16 : Free.Cover 36 ([(3,52),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app (Cheap.HC.of h15))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,52),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h16
  exact h16

theorem seed36_52 : checkOwnerSeed 36 52 = true :=
  Free.cover_seed r36 (by decide) top36_52

set_option maxHeartbeats 0 in
abbrev top36_53 : Free.Cover 36 (Cert.seedSt 36 53) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 0 24 0x10000075ffbf7ff700000114f1000002004000010000000000005dfbff7de7c0000321f0000011209904c00000020000064df267937c0000022f1150000005efff7ffb40000312f000000004604088000002000001dfb9b3f7340000025f0000008421004200000010000005bdef7bdc00000323f244000000183060c18000000000000c5cb972e5c0000224f500000097fff7ffec0000314f211100000003201100c800000000000d49fa4fd240000222f00000004210042100000100000053def7bde40000323f111150000005bfff7ffd40000116f50000001bfff7fff00000116f00000052000240000000000000005fe94bfd00000225f0000000100421080000030000001ef7b5ef780000122f50000001dfff7bff80000014f00000003021010c0000000000001cf5e7af380000222f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 24 26 0x84210040000000200000f5bdef7bc000000022f24111450000019ffff7fddc0000314f00000040020010000000200000f967db3ed9c0000022f000007dffff7fe000000115f22100000010000004000000300000fcfff77fafc0000022f1220000079def73def40000013f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 26 27 0x33100003bdffff3fb800000214f500003edffff7bbe00000210f500003f9ffff7bbf80000210f200003fdfbff7f3fc0000014f500003fdff7f7fafc0000215f200003fdffbf3fbfc0000214f1200003fd7fff6fbfc0000014f00000409084210840000300003bd6f7b56b780000222f500003fdffff7abfc0000210f500003fdffff7f3bc0000216f500001fdffff7f8fc0000215f500000fdffff3fafc0000214f5000007dffff7fa7c0000215f1000000dffff3fbec0000214f00000a9fb3f2606c0000111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 27 29 0x401084200000000300007bdef7b5e0000000123f210000108421004210000010000ef5bde77adec0000323f0000108421004210000010000ef5bdef3adec0000323f500000bdffff7eefc0000310f00007ddffe73eefc0000016f500005fdffff7b4000000210f000042108421000000003000035cf7bd6f7000000123f00007bdffff7f7800000310f11500007bcffff7f7fc0000116f00004210842100400000300003dc77bd6f7bc0000123f0000084010842108000030000779def73d6f40000023f111111111200005fdffff6f7fc0000015f00007fdffff7b7fc0000010f100007fdffef7e7fc0000112f00000081020400100000300001f5efdf3f5ec0000124f1000007dffef7f77c0000112f24000053052a60a54c0000015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 29 31 0x320003ff5ffff7bff00000110f0003ffcffff7bffc0000110f10003ffdfffe7bffc0000110f00003fdffff7bbfc0000110f20001f74ffbe7bb7c0000016f30001ffdefff7dffc0000015f20001efdf7ff7dffc0000116f0000040800204080000010001fbd7efd79f7c0000024f0001020400100040000030000fddbf7e7dfbc0000124f20001ffcffef7dffc0000110f0000208104000040000000001df5efb77dfbc0000122f30000005efff7dff40000115f40001fbde6677dff00000016f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 31 33 0x5000fffdff7f6ffbc0000216f000200400000002000001000dff9ff7f6ffdc0000021f333310000420084210840000010007bdcf7bd677bc0000023f211111130007efdffff57ffc0000115f0002108421000210000010001ef5bdef73dec0000323f1444200038ec971d52e380000015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 33 36 0x34003fbfdffff3b8000000210f1002108421080210000003001ef69def73dee00000123f3003fff5ffff3fbf00000015f1002108421080210800000001ef79de773def40000123f1112222003bba5f7743eee80000015f13001ffddffff5efc00000015f001084010840108000000000f7adef7b5ef600000123f1212001effdfbff5fffc0000116f11100008401084010840000000077bdef7b56f780000123f222001dfc4bbf8577f00000015f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 36 39 0x33320077ff9fffb7fff80000115f22007fdfdeffb7fffc0000110f40077ffdffdb7fffc0000115f2220076df96fdb7edbc0000012f14006ff7dfffd7ff000000116f4007bfbdfffd7ff800000115f2114007bffdfff57fffc0000115f100001fdfff57fdfc0000115f222007f72dfee57fdc80000015f20046318c6300c000000000038ce539ce720000000123f2007fff5f7fe7fffc0000115f2007cffdf7fe7fff80000016f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 39 41 0x2007bffdffef780000000212f4007affdffef7e0000000212f004210842000421000000003def5bded7bdec0000123f005affdffed7fffc0000016f4006fffdfff5600000000016f007effdfff77e0000000015f4003f7fdfff77f0000000116f007fbfdfff77f8000000110f212006fff5fff77fff00000115f3007fffddff77ffec0000015f11111122220000000100000040000010000005eff77ffb40000322f006e395dc727b8e40000015f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 41 44 0x340079ffdff7f7c0000000110f24007befdff7f7fe000000110f11000102040010204000000007efddbf5e7dfbc0000124f0000c611846308c400003000039ce7394e7380000023f500007fdff7f7f7ec0000110f240079afdf35f7e6bc0000015f30008021080210800000020077bdcf7bd6f0000000123f435001effdffbf57fec0000111f007ebfdffbf5fffc0000016f3333311000421004010842000003007bded7bde77bdc0000123f1111000421084010842000000000bded7bde67bdc0000123f11124001aee935dd66bb80000015f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 44 49 0x34007effdefff7fff40000016f322225007fffdd7ff7ffbc0000216f15007fffdf7fe7ffbc0000216f5001fffdf7ff5ffbc0000216f20007ffdf7ff77ff80000115f000003df7ff7ffbc0000216f5000001df7ff7ff9c0000216f5000000df7ff7efec0000114f0040880823003000000000038755558e54f8c0000121f322222224004a5294a5214a500000100318c4318c6318c0000023f12100005081021410100000100002f5edde3e7ec0000024f2007cffdf9ff7f3fc0000015f40077ffdfeff300000000214f30000019feff7ffdc0000314f0077ffdfeff7ffdc0000010f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 49 51 0x23007fdfdbfff7f4000000110f5007fffd9fff7fff40000116f004210802100421000000003def5adef7bdec0000123f000102000810204000000007efddbb7e7dfbc0000124f004210802100421000000003def5bd6f7bdec0000123f5001fffdbfff5fff40000116f2000fffdbfff6f7fc0000110f240000000000200100000030000005bffd7fef40000122f007f9fd8b7f4ffc40000016f12215007fffd9fff7ffdc0000015f1130007efddfff77ffc0000015f2100007fddfef7f7fc0000012f4004dfdd9bfb737f40000015f = true := by decide +kernel
  have h13 : Cheap.hClass 36 [23,11,13,5,7,19,29,31] 5 [(17,51),(3,53),(2,35)] 1 54043264247922688 0xc00010000000000 = true := by decide +kernel
  have h14 : Cheap.hRange 36 7 [23,11,13,5,7,19,29,31] 5 [(17,51),(3,53),(2,35)] 54043264247922688 0 52 0x11111115007fffd7f7f7ffbc0000115f42007dffd7fbf7fff40000010f13005fffd7fef7fffc0000015f111000001004000084000003003ffed7bff3f7bc0000125f000421004210842000000001bded7bde57bdc0000123f130007efd7fff77ffc0000015f150001ffd7fff7dfbc0000115f0000ffd7fff7effc0000110f300007bd7fff7f7fc0000310f11444000001004210840000003000000d7bde77bdc0000123f400000004210042100000100000053def7bde40000323f1 = true := by decide +kernel
  have h15 : Cheap.hRange 36 7 [23,11,13,5,7,19,29,31] 5 [(17,51),(3,53),(2,35)] 54043264247922688 52 71 0x3232222223007fdfd7fff7bc000000210f1225007ffdd7fff7ff800000115f21 = true := by decide +kernel
  have h16 : Free.Cover 36 ([(17,51),(3,53),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,19,29,31] := Cheap.node_cover ((Cheap.HC.of h14).app (Cheap.HC.of h15)) (Cheap.CC.of h13)
  have h17 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,53),(2,35)]) (mask := 0) (j := 51) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl h16
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 52 56 0x333007f7f5fffe7f0000000115f22007fff5efff7fdf00000010f2007fff5f7ff6fff00000110f1000102040010204000001007efd5bf7e7dfb00000024f001084010802108000001006f7b5ef7b5ef700000223f3003fff5fffe3fff00000115f5001fff5ffff5fef00000116f500003f5ffff7faf00000116f00763f5e37b1fbf00000016f002000040000000000002004fff9bfff600000000125f007eff9ffff7e0000000115f2007fff9feff77ff80000110f002000040000800000002005fff9bff777ff80000125f00001f9ffff7fdf80000315f006eff9fef77fdf80000016f3007dffcffff5c0000000115f44000000088000000000001007effc77bf760000000221f3007fffcfffe5fffc0000115f4007cffcfffe7ff7c0000016f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 56 58 0x2221007fdddefff7fc000000012f3007ffcdffff7efc00000115f004000001000800000000003ffdd7eff77fc00000122f11123007bfddfffd7ffc00000015f110007fddfeff77fc00000012f30003fddffff7afc00000115f0000008421004200000000000055bdef7bd400000323f000fdcd1fb963f400000015f000100000400000000001006efedffbf600000000221f5007ffed7fff7fde00000116f2007ffeddfff7fde00000116f3007ffedeffd7ffe00000115f0008000020040080000020077fedfdf73ff600000121f2100000edfffd7fee00000115f50000029ffff7ffa00000315f006ffed4ff77f6a00000016f = true := by decide +kernel
  have h20 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 58 63 0x80210842108000000200779dcf7bd6f0000000123f0008021084200800000020007bdcf7bd6f0000000123f000004000002200000001007f9bdffff4d8000000026f111111007f9f1ff3e7fc000000015f00024294a5210a00000020001ad4b5ad6b4000000122f007fefdffff7be000000110f4006ff7dffef600000000114f4007f77dffff7b0000000210f000200081020400000002007df3d7efd7bf000000023f0008000000002000000020077f7defff7df000000024f0008100040810200000000077e7dfb776fd000000223f000006000080000000002007ff1dfff37ff000000024f1001ff7dfbff5ff000000012f30000f5dffff7ef000000015f006f73def7b5ef000000113f3007ffbdbfff7ff800000110f001080010842108000000006f7bdef3b5ef000000223f2007efbdbfbf7df800000016f = true := by decide +kernel
  have h21 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,53),(2,35)] 0 63 71 0x8100040800000000000037efdfbf7000000000124f001000004000000000002004ffddfbff400000000021f1000020000080000000002005fdfdbff7400000000021f000010020000000000002005fefddffb400000000021f1005ffdcbffb000000000015f2320077efdffff300000000214f11200777fdfeff700000000014f40077dfdffbf700000000014f0076efcbebf700000000111f2007bffdffef780000000112f1007dffdffff3c0000000115f11007edfdffff7e0000000115f11110002ffdffff7a0000000115f006e9fddd3f7a0000000015f00001000408100000000100036fdfbf76b0000000223f007f7fdffff7b0000000110f = true := by decide +kernel
  have h22 : Free.Cover 36 ([(3,53),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app (h17.app ((Cheap.HC.of h18).app ((Cheap.HC.of h19).app ((Cheap.HC.of h20).app (Cheap.HC.of h21))))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,53),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h22
  exact h22

theorem seed36_53 : checkOwnerSeed 36 53 = true :=
  Free.cover_seed r36 (by decide) top36_53

set_option maxHeartbeats 0 in
abbrev top36_54 : Free.Cover 36 (Cert.seedSt 36 54) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 0 25 0x100000ebffff5fee00000010f00000200400000000000000000d9fbff7fef80000321f00000fbbfff7fef80000314f11211100000fbbfff776f80000314f00000408224112080000200000a93d496a4f00000022f000003bffff7ff000000116f1000007befff7ff780000116f11110000008421004210000010000073bdef7b5680000323f1000000048400900000002000002ba3b5747680000025f000002100042000800000000001afffb5ffb00000225f45000001bffff7ff180000216f000000043021810800000000001bacfd67e900000222f000000003480068000002000000bfcb77f9680000025f0000000421004210000000000002bdef7bde00000323f10000002108401080000030000001ef7b5ef700000023f0000002fffb5fff00000215f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 25 29 0xc0081800030000020000f3bf7e77efc80000025f300007bbffff7f7800000214f500007fbbfff7f7780000216f00000204001020400000300007dbbf7e7d7b80000023f11500007fbfffd777f80000210f1000008021084210800000000077bdef72d6f00000222f500007fbffff7d7780000216f00007fbffff7e7f80000214f1000003bfbff7f7b80000314f00000086210043100000000000139def7b4c80000322f00003bbbf1d2c7980000111f111100000201204020080000200003cbecf97d9f00000025f11400001fbfebf7fd780000015f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 29 31 0x20003ffbfdff7bff80000315f20003dfbfeff7bff80000116f0003ffbffef7bff80000215f0003f7bfcef7bff80000016f10001080210840108000030000f7adef73def00000123f130001bfbffff5dff80000015f0000010100200000000020001fe2effc5dff80000025f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 31 33 0x2000210802100421000001000def3bdef6bde80000023f2000f7fbdfff6fff80000116f3000000021084210800001000001bdef72ded00000223f4000fdfb9fef6ffc80000016f10007f7bffff77f000000210f0007fbbffff77f800000110f1111111300077fbffff37ff80000015f14440000000c000100000000200077303ee607dc80000025f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 33 36 0x3ffbffff3bff80000214f300017fbffff3dff80000115f22000200004821002000000003dffbfb7d29d980000121f3000108021084200000001001ee7bdef71de000000223f1001ff7bfbff5ff000000112f001084010840108000002000f7b9ef7b5ef780000123f5001effbfffb5fff80000116f20006ffbffff57ff80000116f30003ffaffff5bff80000115f00000421084010800000000000b9ef7b5ee780000123f001343100c901880000010004a48ff32526780000026f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 36 39 0x2108021084210800000005ef7bdef33def00000123f111210008421084010840000020077bda77bd6f7b80000123f111122001dfea3bfd477f80000015f333007fffbdffe7fdf80000215f000c210846008420000020073deb7b1e77bd80000122f13007fffbfff67fdf80000215f000fffbfffe6fff80000214f0001ffbfffe7dff80000214f2222003dffbdf666ddc00000111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 39 43 0x18c631886318c0000010067398e7394e7380000023f3332003ffdbffdf7ffc00000115f2003fffaffdf7fff80000115f002108020084210800001005ef7bded73def00000022f4007effbffd77fff80000110f2220035fdafed776bf80000012f14005f7fbffef7f0000000115f21114003f7fbffef3fff80000110f222005f779beef37dd80000015f33334006ffebfff77ffe00000115f2006fffafff77fff80000115f12007fbfbff777fff80000110f4003fffbffd77fff80000116f4000fffbfff75fff80000115f22220005002801400a00000010050f687b435a1e80000022f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 43 49 0x220077ffbefff7dff80000015f2222113005fffbf7ef7fff80000015f2144007ad7bf5af7eb580000015f1007bffbfdff780000000214f007ff7bfdff7ff000000214f000040000800010000002000080001002020000001007f3fafc7f5fcf80000034f45006fffbfdfb7ffb80000110f50007ffbfdff77fb80000110f500000bbfdff7fef80000310f007bf7afdfb77ef80000014f1334007befbff7f7fe000000110f45007bff3ff7f7ffe00000110f000200000001002000000007dff9ff7f6ffd80000121f11001084210042108000000006f7b9ef7a5ef780000123f1224000002000040000800002007bad1f75a3eeb00000025f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 49 51 0x3007fffbb7ff7fff00000116f3007fffbbdff7fff00000116f2000000080000004000001007fffb35ff7ff980000026f225007fffadfff7ffe80000115f5007fffb5fff7fbf80000110f2001fffbdfff5ffe80000115f11002fffa5fff4bff80000015f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 51 53 0x2220008400084210840000030077bdaf7bd6f7800000123f5007fffa7fff7ffd80000116f11125000fffaffff6ffd80000116f45000003affff7ff780000310f40037dda6fbb4df700000015f4007dffb7fff740000000210f007fffb7bff7fff80000214f002108021084210800000005ef7b5e773def00000222f5007fffb7ffd7ff780000216f000001000000800000000000108221084310800003000ef695ef724ef00000232f0003ffb7fff7bff80000214f0000080000040000000010001000210800108000030000f7b5ef73def00000232f500001fb7fff77df80000210f5000003b7fff7ff380000216f000000021084210800003000001b5ef73ded00000222f007dffb7b7d69d980000111f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 53 57 0x2001020000102040000001006fdebf7ef5fbe00000024f110000febffdf7efe00000012f002010040200804000002005beebb7dd76fa00000025f222225007fff37fff7fef00000116f1113003fff3ffdf7fff00000015f21100003f3ffff7fbf00000115f44002e6f35cde6b9b00000015f001084010842108000001006f7b9ef7b5ef780000023f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 57 60 0x7df7bffff7c0000000214f4007fb7bfffe7f8000000110f001084010842100000002006f739ef7b5ef000000022f5007ff7b7ffe7ff000000110f007ff7bf7ff7ff000000214f1000200000100000000001002100021084210000000005cf7bde673de000000232f001ff7bffff5ff000000214f000ff7bffff6ff000000214f0000000210842100000030000f7bdef73ce000000222f1000077bfffe7f7000000110f007db79757f4e7000000111f000102000810200000001007ef9bbf7e7df800000024f4007fdbbefff7ff800000012f007ffbbfeff7ff800000215f2007ffbbaeff7df800000016f5007ffdbdfff7ff400000216f2007ffdbffef7ff400000216f2007ffdbfff77ff400000216f007ffdbfffe7ffc00000214f5000001befff7ff800000311f004300110821008000000003cfdacf646ff000000121f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,54),(2,35)] 0 60 71 0x2005fffbffff400000000115f22007bffbffff780000000115f001020008102000000000006ddfbf7ef5c0000000124f2007f7fbffff7f0000000115f007fbfbffff7f8000000115f0001080210842000000010006d7bdef735c000000222f007fdfbffff77c000000110f007feebffff7fe000000215f00006fbffff7f6000000215f00000ca00000e40000001007fe21ffff712000000026f = true := by decide +kernel
  have h14 : Free.Cover 36 ([(3,54),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app (Cheap.HC.of h13))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,54),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h14
  exact h14

theorem seed36_54 : checkOwnerSeed 36 54 = true :=
  Free.cover_seed r36 (by decide) top36_54

set_option maxHeartbeats 0 in
abbrev top36_55 : Free.Cover 36 (Cert.seedSt 36 55) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 0 28 0x200007f6fffd7f7f00000314f40000280540020110000000000577abfd5f6a00000222f00003f6ffff7fbf00000115f100000002060000000000200003f6df977fbf00000022f10000177ffbf7fd000000114f000000080040a0000000200001777ffb75df00000022f500000f6ffff3fef00000314f0000000c002010000000200000f73ffd3eef00000022f10000033ffff7ff000000116f0000004280140800000020000033d7fe3f7700000022f1110000011200009120000000000026ddbb76e900000224f40000016ffff7ffd00000215f40000006ffff7ffe00000215f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 28 30 0x100421004000000010001cf7bdef79c000000222f150000ef7ffff7cff00000116f40000001011000000000020001df6feaf7cfb00000022f150000bf7ffff6e8000000210f110000fb7ffff7ef800000010f411120000ff7ffbf7cff00000012f111110000204410220810000000000032b81d5c0e00000225f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 30 32 0x40007bd7ffff77fc00000116f20007ef5ffff77ff00000115f120007fd5feff77fe00000012f111110001020008102040000030002fd7bf7e79fb00000024f11111110000100421000210000000000ef7bdef7ade00000323f11100010202814100a0000020000a17850b428500000025f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 32 36 0x4003fdf7ffff2fc000000210f4003fef7fffb3fe000000214f5003fff7f7ff3fef00000010f1000ffd7ffff2fff00000110f2003fcf7f7ff2ffd00000012f5001fff7dfff5fbf00000010f1001ffe7fffe5fff00000110f2000008004000001000002001ff77dbfe5fde00000022f3000f777ffff6ff000000116f5000ffb7ffff6fe800000216f110007df7ffff67ff00000115f0000100421004210000010001ef7bdef69de00000322f4000000000000480000002000ff37fdff615f00000022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 36 38 0x111111112007bff77ffd7fff00000115f14006fff7fff57fff00000015f4005fff7fff97fff00000016f12003bff7fffd3fff00000115f2222000ffa07fd03fe800000015f33440077fe7fffe7ffe00000116f5007fff7dffe7fbf00000010f122003fba7df7e7f7700000012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 38 41 0x2007f7f7ffef7f0000000110f001020408002040000002006fdf1f7ef5fbf00000123f2007eff77fef7fff00000315f22007b7f57fef5f7f00000012f34006eff7fff77e0000000115f000200100000040000003007dff6dff77fbf00000122f1111222220008182040410200000020066e75d362691700000024f2220077ff7fbfb7fff00000115f3007fff7fdfb7ffd00000114f2003fff7fffb3ffd00000114f222007eff779fb3e5f00000012f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 41 45 0x121124001000080004000000002004fdf67efb3f7d00000025f002001000000400000002005ffe7ff7f7bff00000022f4003fff7ffbb000000000214f32112007dff7dfbf7fff00000110f1222001f7c7ddbf7efc00000014f30077ff7ffdf600000000210f4003fff3ffdf7fff00000115f000421084010842000000007bde77b9e77bd00000122f4003fff7ffd77fff00000115f20000002000000110000020077ff1ff977eee00000022f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 45 51 0x22222005f3f7bffd7fef00000012f25007ff77dfff7fb000000110f40008400000100080000020076b77dffe7fb700000022f24007fdf7efff7ffb00000012f320008421004210840000000077bd6e7bd6f7b00000122f240000000000008100000020077ef7e7ff37ed00000022f000008000002000000002007f777fbff5f0000000122f124007f7f7fbfb7dfd00000015f1000210040100421000000000def7bdef6bde00000122f4007ffb7fdff6ff700000012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 51 53 0x223007fbf6fffb7f8000000214f12007fff6fff77fbf00000215f00003f6ffff7fbf00000314f0075bf6fef77fbf00000012f2224007fdf77fff6fc000000210f25007fff777ff7ffb00000115f5007fff77bff7ffe00000116f3007dff77fbf7fff00000010f12007fff77ffb7fbf00000215f5003fff77fff3ffe00000116f5001fff77fff5ffe00000116f50007ff77fff77fe00000116f44002001000100000000002004e8e7738b179f00000022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 53 57 0x21000420080210842000003007bde77bde77bc00000022f150003fe6ffff7bfe00000314f4000004002000020000002005ffa7f17f7bd600000022f210028000002001000000020017ff3dfdf7eff00000022f2223005fff4ffff7fff00000014f111001084010842108000002006f7b5ef735ef700000123f3000fff5fffe6fff00000114f0003ff5ffff7bff00000110f4300001b5ffff7fdf00000310f0001420000040000000020072ad4daf72adf00000024f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 57 59 0x7ffb6ffff7ff800000110f11001080210842108000000006f7b5ee7b5ef000000122f007ffb7ffdf7ff800000110f2000ffb7ffff6fb800000215f0001fb7ffff7df800000110f4007ffb6ecdf6df000000012f22002000100000000000001005ff56ffff7ff000000324f11004210042100420000000003ded7bd6f7bdc00000323f4114007bfd7fffe7ffc00000316f440000004000000400000020076f53bd167db800000024f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 59 62 0x1007ddf7ffff6c0000000210f004200042100400000001003dcf7bdef7bc000000222f4007fd77ffff7f8000000215f11001084010842100000001006f5b5ef7b5ec000000022f11007dc61ef7f7fc000000012f414003fef7f7ff7fe000000010f2003fef7ffff3fa000000215f1000fef7fffd6fe000000110f007f6f6f7ff2fe000000012f22114005ff77fbff7ff000000010f2001ff77ffff5fb000000215f40000100421004200000010000277bdef7b9000000322f0076f737bff5eb000000012f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 62 65 0x412007eff7bffb7e0000000214f12007eff7fff76e0000000210f007eff7fffb7e0000000014f004008000000000000001002ef772ff37e0000000022f400777f7ffef700000000110f14007f7f7fff97f0000000214f00777f7bffd7f0000000012f331007fb77ffff6f8000000210f11000000080100200000002007fbf77fee7d8000000121f002fb77cffe7f8000000012f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 65 68 0x31100777f7fbff700000000014f40077bf7fff7700000000010f10077df7efff700000000012f11113400777f7ffef700000000010f100108421084000000000200077b5ef7b500000000023f00400041000000000000000060c18306000000000200011224489100000000134f1005bff7feff400000000211f000008001000000000002000000200100000000001005bf75feef780000000032f1007d7f7ffff6c0000000210f411210001ff6ffff780000000314f000000000304000000001007d3f6efc7380000000022f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,55),(2,35)] 0 68 71 0x14003bff7feff000000000211f4003fff7fffa000000000214f000420080000000000001003bdd77efe000000000022f4005eff7fffb400000000116f11005fff6fff7400000000114f44001bff7feff000000000211f0008410008000000000010056be7f777000000000022f14006ffd7fbff600000000011f3000020000040000000001006fde7fbbb600000000022f = true := by decide +kernel
  have h16 : Free.Cover 36 ([(3,55),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app (Cheap.HC.of h15))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,55),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h16
  exact h16

theorem seed36_55 : checkOwnerSeed 36 55 = true :=
  Free.cover_seed r36 (by decide) top36_55

set_option maxHeartbeats 0 in
abbrev top36_56 : Free.Cover 36 (Cert.seedSt 36 56) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 0 27 0x3100003afffff7bbe00000310f000000d0068030000000200003e2ff1778be00000022f100001ebefff7fde00000110f100000000002001000000300001efbffd7fce00000022f1200001efff7f7bde00000012f100000200100000000000300001cffeff77de00000022f100000008000100000000200001ea3e7f47ce00000025f00000002040010200000000000efdfbf7eec00000124f40000008421004200000000000065bdef7bd600000323f1111000006fffff7f7600000015f40000069fbed3f7400000215f000000520002400000000000002adfff5bfa00000225f15000000bffff77fc00000314f000000412201104000000000000becdf66f800000222f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 27 29 0x33111332000018c631846300000000000c6318c6308c00000123f500003afffff7f0000000310f115000078fffff7f7c00000310f100001084210042000000000006e73def7b5e00000323f200007efff7f7b7e00000012f11111141000004004080000000002000010b7b216f6400000025f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 29 31 0x100037efff7f7b0000000112f10003fefff7f3bfe00000112f000108200000010000001000276dffff3bee00000026f50001eefffff7dc000000216f10001feefffd7dfe00000214f10000108401004200000020001ee7bdef79de00000022f50001feffeff7dfc00000010f20001fefff7d7dfe00000214f10000200862108420000000001def79dc75bc00000222f30001fefffff3d7e00000215f0001fefffff5dfe00000210f0000200842108420000030000def7bde74bc00000222f00007efffff7d7e00000215f400003efffff7d3e00000215f0000008004000000000030000067ffbf7df600000121f5000002fefff7dfa00000114f0001eeef86d1c3200000111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 31 34 0x1ffe7ffff5ffe00000210f000400001000004000001001bfe7feff5ffa00000021f000420084210842000000000bdef7bde67bc00000123f330007befffff778000000016f10007eefffff77e000000115f0007febffff77fe00000110f111111112422400060eabc1f578200000015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 34 38 0x3007ffefbffd7ffe00000114f2001004802401200000001006f7a7bdbd6dee00000022f335007ffe7fffe7fee00000016f000420084200842000000007bded7bde77bc00000123f113003f7effffe3ffe00000015f22002000040000800000002004efe59dfe33be00000025f22003deefffff3fe000000116f002108421080210000002001ef63def73dee00000123f002040810200080000000001fbe76fdf3f7e00000124f002108421080210000000001ef6bdeb73dee00000123f20005fefffff37fe00000116f22003f6e77fbf37ba00000016f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 38 40 0x11007dfeefff77c0000000012f007efeffff77e0000000015f1121111114003ffefff777ffe00000116f1140077feffff67ffe00000016f222124006ca85d9523b2a00000015f34005feeffffb7fe000000116f007ffcffffb7ffc00000115f4007fdef7ffb7ffe00000110f2007fdefdffb7ffe00000110f2220077ecf5ffb76fa00000016f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 40 47 0x22007ff6ffbff5ffe00000012f2004210840100420000000003dee5bdef7bde00000123f22000200004000080000002007cfedf9ff3f3e00000025f002108420084210000001005ef6bdef73dee00000023f1212007bfeeff7f7ffe00000110f111222007d9eefb3f5f6600000015f4005ffefff3f400000000012f2000080000020010000001007f7efbfbd7fee00000022f0000020010004000000010007fcffebf73fe00000022f2005fdefbfbf77f600000015f004080020400102000000003f7efdf9f7efc00000124f002000048000002000001005ffefb7ef7ffc00000026f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 47 51 0x22005ffefbfff77fe00000015f000420084210842000000007bdef5bde77bc00000123f22007fdefefff7ffa00000012f22002004000010020000002005ff8ff7fe7fdc00000121f21003ffeef7ff7fee00000110f0008421004210840000020077bce77bd6f7a00000123f0008421004210840000020077bcef73d6f7a00000123f1001ffeff7ff5fee00000110f2000ffeff7ff6fee00000110f0000040000100200000020000faff7fe7ede00000121f1000006ff7ff7fe600000110f4004400200620010000001003b9cc771d4ee200000026f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 51 52 0x2225007fdef7fff7ec000000110f2115007ffed7fff7ffa00000016f11115007ffef7fbf7efe00000110f13006ffef7ff77ffe00000015f32007efef7ffb7fde00000112f000420004210842000000003bdef7bde37bc00000123f1114140060000400018000000020003c8c079300f200000025f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 52 54 0x20008421004210840000020077bccf7bd6f7a00000022f2007ffedfdff7bfe00000110f5003ffedffff3bfe00000110f50001fedffff7dde00000216f5000006dffff7bf600000110f50000009ffff7ffc00000314f0040a082000000000000000375e5d5ff3df400000121f2225007ffee7fff7efe00000010f3007efeeffdf7ffe00000010f1211003fece7fdb4ffa00000015f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 54 57 0x2222245007ffe77fff7efe00000010f11112000ffe7ffff6ffe00000110f4444002e6e35cde6b9a00000015f23007efebffff760000000110f223007ffebbfff7ffc00000015f004210840100420000001003dee3bdef7bde00000023f3007bfebff7f7ffe00000010f10000000002001000000000007febffdf76fe00000122f414005e9ebbd3f77a600000015f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 57 59 0x32311120003fafffff7bf800000310f100000084210042000000100000a7bdef7bc800000323f006bbafd7777ae800000015f30008401084210000000020075bcef7bd6c0000000123f13007ff8fffff7df800000015f1111210007fcffeff77fc00000012f00007cfffff7f7c00000015f005df0fbbe3777c00000015f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 59 61 0x22007beefffff780000000016f004200842100420000000003dee79def7bc000000123f11240001eefffff7de000000116f40063eefc7df78e000000015f33333007ff4fffff7f7000000215f3007ff67ffff7f7000000215f000420084210840000000007bd6d7bde77b000000222f1000082048804180000001007f74e377f3e7000000225f2007ff6ff7ff7f7000000215f000004000001000000002007ff2ffdff6ff000000021f2007fd6fffbf7ff000000014f000420084010840000003007bd6f7bde77b000000222f2007ff6fffef7fd000000216f1003ff6dffff3ff000000014f001ff6fffff5ff000000210f50001f6fffff5df000000210f0035d45758f1df000000111f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,56),(2,35)] 0 61 71 0x2004080020400000000000001f7efdfbf400000000124f000084210842000000001006f7adef7b400000000023f10077feffffd700000000115f000020084210800000003001bdef7bde500000000222f007bfefffff580000000110f1007dfeffffd7c0000000115f000420084210800000000007adef7bde760000000123f1007f7effffd7f0000000115f2007fbefffff7f0000000116f15007fdcfffff7f8000000016f112007fdefffdf7bc000000116f11007fcceff9b5fc000000015f = true := by decide +kernel
  have h15 : Free.Cover 36 ([(3,56),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app (Cheap.HC.of h14)))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,56),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h15
  exact h15

theorem seed36_56 : checkOwnerSeed 36 56 = true :=
  Free.cover_seed r36 (by decide) top36_56

set_option maxHeartbeats 0 in
abbrev top36_57 : Free.Cover 36 (Cert.seedSt 36 57) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 0 27 0x1100000010108000000000200003defad77fbc00000022f100000dffbff7fc000000311f100001d7fffb7fdc00000014f114114000008109060c000000020000054f2b163d800000024f111100000d082684124000002000000b7d153e8800000025f10000000a2010010000002000005f5d7e7fe400000022f44000001fefff7bf800000012f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 27 30 0x20000fd7ffff7dfc00000315f10001fdfffff3dfc00000010f100007dffbff7d7c00000114f0001fd7ffbf3d7c00000012f20000fdeefff7efc00000314f0000fdffdff7efc00000215f000000c403000000000020000fd3adcf7efc00000022f4500007dff7ff7f6c00000010f5000079fffff7d7c00000310f00000038190002000000200005dc766f7d5c00000022f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 30 32 0x10007f5effff77f000000314f10007f5ffeff77fc00000012f11110000010008000000000030003fc7ff7f7bfc00000122f114111111111114440002000901048080000000000cc00660033000000225f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 32 36 0x1000080000000000002002fbdf7fff3f8000000124f3003fedfffff3ee000000215f2003dfdbffff3ffc00000116f003ffddffff3ffc00000110f003ffdff7ff3ffc00000110f4000000004000010000002003fad9f3ff3fe400000022f5001ff5fffff5ef000000016f24001efdffffd5ffc00000116f2000000008010000000002001ff5ff3fc5fbc00000022f224000ff9ffdf76ffc00000012f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 36 38 0x4000080440000010000002007f5dbbffd7fec00000022f3000421084200800000002007b9cf7bde778000000122f1007fd5ffffe7fc000000110f20077fd7fffe7ffc00000116f002108401084210000003005ef5bdef63dec00000022f0008401004210840000010077bdef7bc6f7800000022f004210840100420000001003ded7bdee7bdc00000022f000421084200840000002007bdcf7bce77bc00000122f1007ff5ffff67ffc00000110f4003f9d7d5e67ff400000012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 38 40 0x31007f3dffff77f0000000110f44006ff5ffff77ff000000115f4003ffcffff77ffc00000116f2005ffdefff77ffc00000014f1110003bdffff77bfc00000110f42007d64efeb779bc00000012f34005f7dffffb7f0000000116f111111112222000001000080004000002007e3c3f1e178f000000025f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 40 47 0x22007ff5ffbff5ffc00000012f000004000001000000002007ff9ffdff6ffc00000022f340008401084210800000010077b9ef6bd6f7800000222f2002ff9ffeff77fc00000012f34000420084210840000001007bdcf7b5e77bc00000022f4005dfcfff7f7bfc00000012f222006ffd7ffbf7dfc00000012f33002040810004080000002005fbc7efdf3f7c00000123f2220076fcbffdf7ef400000012f000210842000420000002003ded7bdef3bdc00000122f000400200000080000002007bfddffef3f7c00000022f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 47 51 0x222007f7dfbffd7fec00000012f224007fbdfdffe7ff400000012f222001000004000010000001006ffdbebff7fec00000321f1115007ffdfeffe7fdc00000110f21000000000100008000002003d7d9ebec75f400000025f242007fedfb7ff3ffc00000012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 51 53 0x23005ffdefbff7ffc00000114f3005ffdefff77ffc00000114f4007dfdefbf77fbc00000012f221007fddf6fff7fc000000012f15007ffdd7fff7ff800000115f11112007ffdf7ff77ff800000115f0008401084010840000030077bde77bd6f7800000023f1000421004210840000000000bdcf7bde67bc00000123f0002108421000200000010001ed73def7bdc00000323f4002000050a00080000002001dd9c2e054b7400000024f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 53 55 0x30077fdbfffd700000000114f220000000000008400000020077fdbffdf76bc00000022f3007bfddffef780000000214f5007ff9dffff7fe800000115f5007ffcdffff7fec00000115f3007f7ddffef7ffc00000010f000100000400800000000007efddffbb77fc00000121f40002108421000200000010001ed5bdef7bdc00000322f500007dcffff7f7c00000314f500001ddffff7fd800000116f007bf8dffe97b5c00000012f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 55 58 0x22000420084210840000002007bdcd7bde77bc00000122f142007ffcffff77ff800000114f000420084200840000002007bdcf7bde77bc00000122f40002fcfffff7bfc00000315f005bfcdff567bfc00000012f223007fbd7fffb7f8000000114f10008400084210840000030077bd6f7bd6f7800000023f5007ffd77fff7efc00000010f1004210042100420000000003ded79def7bdc00000123f11115001ffd7ffff5fec00000116f4100007d7fffb7f7c00000114f000010000080000000002005ba960fc71e7c00000024f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 58 61 0x1007fedffff97fe000000110f4000000008004000000002007fedff7fb3f6000000022f0008001084210800000010077b5ef7bd6f0000000222f1007fd5fffbf7fc000000114f415001ff5fffff5bf000000115f4007f94ffbff5fd000000012f5007fd9fffff7f4000000116f12007ff9ffdff7fb800000216f5000ff9fffff6fb800000216f0007f9fffff77f800000110f50003f9fffff79f800000115f007fd9fbdff63f800000012f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 61 65 0x4006efdffbff600000000211f3000000080040000000002006efdf77fb7e0000000022f001004210842100000002006f71def7b5e0000000122f111007f7dffffd3f0000000210f1000f7dfffef6f0000000110f000004210842100000002000779def7b560000000122f000000200000100000002007f75cbffd660000000022f001000004000000000000006fbdfdbff7f8000000221f12000000101000000000002007fbded6fe7f8000000022f14007fddfefff3fc000000012f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 65 67 0x11006bfdffbff600000000211f1111110008401084210000000000073bdef7b5680000000223f100020003000180000000100003040182000000000200498ca4c65200000000035f12007dfdffdef7c0000000214f004010842100400000002003ded7bde7780000000122f10005fdfefff740000000114f000000000810000000001007dfdefd76740000000022f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,57),(2,35)] 0 67 71 0x13003ffdf7eff000000000012f4005fedfffff000000000210f1005ffdffbff400000000010f1000401400800000000001005be8bfa7f400000000022f4006f7dffbff600000000211f4006fbdffbff600000000211f3000000800400000000002006f3d7ffb7600000000022f310073fdfffef700000000214f0000401084210000000000077b5ef7bd600000000222f0001000408100000000000076fdbbf7e700000000223f111120077fdffdff300000000210f310077fdffffb700000000115f10017fdfbfff500000000114f40007fdfffff200000000210f0041448005100000000000022b11588a400000000122f = true := by decide +kernel
  have h16 : Free.Cover 36 ([(3,57),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app (Cheap.HC.of h15))))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,57),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h16
  exact h16

theorem seed36_57 : checkOwnerSeed 36 57 = true :=
  Free.cover_seed r36 (by decide) top36_57

set_option maxHeartbeats 0 in
abbrev top36_58 : Free.Cover 36 (Cert.seedSt 36 58) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 0 28 0x6bfffff7f6000000310f000073fffff7f7000000310f41500007bf7fff7e7800000010f1111100000100200000800000300007affdff3f7000000021f100007bfffff777800000310f1000001000020000000000000062933cd267800000225f00000021084210800000000003bdef7b5eb000000123f500000bfffff7dc000000016f111400000002c08058000000200000bfd2977a5000000025f1100000048024012000000200000bb3fd97ec800000022f10000000c8901910000002000003f372f66e000000025f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 28 31 0x20003fbffdff7bf800000310f0003fbffff77bf800000210f0003f3ffdf77bf800000016f0001bbfffff7d8000000310f0000108421004200000000001eb73def79d800000323f10001fbff7ff7df800000310f11420001bbf677f6ce800000015f200008001084200800000300007bdef7b5ef000000123f20000fbbffdf7ef800000012f00000084210042000000100000b7bdef7ac800000323f0000f9dffdf7ee800000016f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 31 33 0x3000fdbfffff6fc000000115f11211100007bfffff6f7800000310f2000dd9b7bbb6f7000000015f10007fbdfff777f800000214f0007fbf7fff77f800000210f0007fbfefff77f800000210f50007fbff7ff77e800000010f120007fbfff7777f800000214f0007fbffff777f800000214f0007fbffffd77f800000210f20007fb7fffe77f800000014f0003fbfffff73f800000210f0001fbfffff75f800000215f0000fbfffff76f800000210f00007bfffff777800000210f00000021084210800000300001bdef7b56d000000222f500000bfbfff77e800000114f0007fbd6674704800000111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 33 37 0x20077fb7fffe7ff800000116f2000a086800404300000010075f317ffa7b8800000026f21003efbdffff3e0000000114f22003dfbbffff3ff800000116f3003ffbfdfff3fb800000010f11003ffbdfff73ff800000114f2300000bdffff3fe800000114f0008421084210800000010016b1ad6b52d6800000023f31001fdbfefff5fc000000012f2001bfb7ffff5ff800000316f111122001ddb6fbbe5f7000000015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 37 40 0x333007fbbffff77f8000000110f3007ff3ffff77bf000000015f3007ffb7fff77fb800000015f13007ffbefff77ff000000015f2003ffbf7ff77ff800000116f11001080210042108000001006f7bdef735ef000000023f1112230007ebffff777f800000015f12000fb341f6603e800000015f000200081020408000000007dfbf7ef97bf000000124f332006ffb7fffd7ff800000116f232007ffafffbd7ff800000114f222006f7b7bdbd6de800000012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 40 51 0x2220006003001800c000000100797bcbfe57f2800000022f322007ffbbdfff7ff800000210f12230001fbfdfff79f800000114f00000bfdfff7fe800000210f005ef3bdef73de800000013f221240077dbfefbf7df000000015f24007bfbff7ff7ef800000015f122007efbffdff7fb800000015f22007f7bffeff7fd800000015f007ffbdff7f7ff800000210f002080009212070000000005f7bdf65e5f8800000121f000100200000800000001007efbdffbf77f800000021f000421084010840000001007bdaf7bde77b800000023f2005ffbfffef7ff800000016f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 51 52 0x223007f7bf7fff3f0000000015f1000421004210840000000007bd2f7bde77b000000123f12007ffbf7dff7ef800000110f11000200001020408000000007dfbf7eed7bf000000124f000100000040020000000007efbf7ff37fd800000122f13000efbf7fff6ff800000315f00003bf7fff7fb800000310f1000200004000080000002003c62f78c56f1800000025f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 52 54 0x23007ffbdfef77ff800000215f3007ffbdffdf3ff800000115f000240500012038000001003dbb8fede5fc000000026f2221121000421004210840000001007bdae7bde77b800000023f12007ffbefdff6ff800000012f111007ffbefff77ff800000310f121000ffbefdff6ff800000012f414400080001000020000000200348ae69154d2000000025f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 54 59 0x2007fe9fffff7fe000000310f1124004000080001000000002003be9f77db6ef800000025f5007ffaff7ff7fd800000116f2000008100000408000001007ff2ef7ff7b7000000026f000200081020408000000007dfb77efd7bf000000124f2002108021084200000000005ed3bdef73dc000000123f5007ffbb7fff7ff000000116f11000ffbbfdff6ff800000012f4000040100802010000002003f9ba7f3f4fe000000025f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 59 62 0x32007fdbdffff7bc000000010f111007fd3fffef7fc000000014f000fdbfffff6fc000000210f4004112089044800000001003ac9d64eb274000000022f001080210842100000000006f6bdef7b5ee000000123f222007fe3fffff7fe000000210f1007ff2fffff7ff000000210f007ff3dffff7ff000000210f11111411003ff3fffff3ff000000210f50007f3fffff76f000000116f44005ae0db5c136b000000015f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,58),(2,35)] 0 62 71 0x2003ffbffff7000000000115f005ffbfffff400000000110f1113000200081020000000001002dfbf7efd200000000224f000ffbfffff400000000310f006ffbcdff7000000000015f0021084210040000000020056f3bdef7300000000023f0077fbffff7700000000115f2007dfbfffff7c0000000110f002008421084200000001005ef3bdef73c0000000023f3001000210842100000000006f7bd6f7b5e0000000222f3001000210842100000000006f7bdef795e0000000222f001000210842100000000006f7bdef7a5e0000000222f005f7bf77fc7f0000000111f33007fbb7ffff7f8000000210f2007fbbfdffe7f8000000011f1000010028014000000002007fabfd77e3f8000000121f00202a2084108000000000057115d63e778000000121f = true := by decide +kernel
  have h12 : Free.Cover 36 ([(3,58),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app (Cheap.HC.of h11))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,58),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h12
  exact h12

theorem seed36_58 : checkOwnerSeed 36 58 = true :=
  Free.cover_seed r36 (by decide) top36_58

set_option maxHeartbeats 0 in
abbrev top36_59 : Free.Cover 36 (Cert.seedSt 36 59) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 0 30 0x410001f76ffff7df000000110f10000000008020000000020001d77ff3f5df000000022f10000f7affff7ef000000314f120000f7effdf7ef000000314f0000000288000000000020000f7bd55f7ef000000022f11000075effff7f7000000314f11000040a122c40000000020000155ad933f7000000024f000000100080800000002000037efff777b000000022f1000017fffbf7f9000000114f00000008a042000000002000017f75fb5f9000000022f5000007ebfff7fe000000314f2000007efffd7fe000000314f000000014002000000000000007fabfd5fe000000222f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 30 32 0x401084210800000020007b5ef7bd677000000022f1440007f5ffeff37d000000012f111110003f77ffff7bf000000115f150003f7fbfff7b7000000010f11110003f7fffdf7bf000000115f0003f7fffef7bf000000115f1115000077fbfff7b7000000010f1440002000100008000000020000c13a609530000000025f = true := by decide +kernel
  have h3 : Cheap.hClass 36 [23,11,13,5,7,17,29,31] 5 [(19,32),(3,59),(2,35)] 1 152333167805822140416 0x8420c2106100000000 = true := by decide +kernel
  have h4 : Cheap.hRange 36 7 [23,11,13,5,7,17,29,31] 5 [(19,32),(3,59),(2,35)] 152333167805822140416 0 71 0x15000df7fffff2c0000000016f11111000ff3ffdff6ff000000012f11111115000ff7ff7ff6fe000000010f11110008004000001000000030007f7bffdf6ef000000022f11111120000f7fffff6df000000315f1244 = true := by decide +kernel
  have h5 : Free.Cover 36 ([(19,32),(3,59),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,29,31] := Cheap.node_cover (Cheap.HC.of h4) (Cheap.CC.of h3)
  have h6 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,59),(2,35)]) (mask := 0) (j := 32) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl h5
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 33 37 0x7fb7ffffe7f8000000110f1112007fb7e5ffe7ef000000012f5003fe7fffff3be000000215f42003ff7ff7ff3fe000000010f1003f77ffffe3ff000000115f1001ff5fffff1ff000000110f2003fe7f77fe1fb000000012f12001fb7ff7ff5ff000000115f21001ef7ffffd5ff000000116f22001ff7ef3fd5e7000000012f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 37 40 0x12005ff7efff77ff000000014f2007fb7ffef77ff000000110f2007df7efef77fb000000012f21000204001020400000002007df3f7ef97bf000000023f13000ff77fffb6ff000000114f2007ef7e7bfb6fd000000012f1007ef7bfffd7e0000000114f12007ff7bffdd7ff000000114f1224000081040000010000002007e76f3fdc65e000000022f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 40 45 0x130075f7ffeff7c0000000110f2110005214a4294a50000003000ad6b5ad625a000000123f220079d7fceff677000000015f1005ff7fff3f400000000214f2142005ff6eff7f3bf000000012f342007df77ffbf7ff000000110f30001f7fffbf79f000000215f006f777ffbf7df000000012f310077f7fffde700000000210f14007bf7fff5f7ff000000010f3003ff7fffdd7ff000000115f20067f7bff5d7ef000000012f432007ff5dffef7ff000000114f2006bf7dffef7f7000000012f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 45 52 0x3007bf7f7fbf780000000214f2000204001020400000000007d73f7efd7b0000000123f41000204001020400000002007df3f7ef57bf000000123f000204001020400000002007df3f7ef97bf000000123f000421004200840000003007bd6f7bde77b000000122f4007a77777f27fd000000012f2215007ff6fbfff7f7000000110f111111240066f6b37f51bf000000015f3006bf7fdfff600000000114f22000037fdfff7fb000000110f006fb7fdffe7fb000000012f2007fd7fefff7ff000000012f22007fe7ff7ff3ff000000012f2007ff7ffbff5ff000000012f12122007db7fedff76f000000015f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 52 56 0x21007ff73ffff6ff000000110f13007bf77ff7f7ff000000010f2007ff77ffbf7fd000000014f110001f76ffff7df000000314f44006ff73fd3d7cb000000012f24220077f5bffdf7ef000000012f2420007f7dffff77e000000115f1000037dfffe7fb000000114f40008100040810200000020077c6dfbf7678000000024f3005ff7ebfff7ff000000114f000200000080040000002007df7ebff77fb000000022f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 56 60 0x23007ef3fffdf7e0000000114f007fb3fffff7f8000000110f12007ff3ffeff7df000000115f003ff3fffff3ff000000110f000ff3fffff6ff000000110f007cb3ffcff2ff000000012f3003ff5fffef000000000114f221007fe5fffef7fe000000114f22440027e5ffeff775000000012f3006ff6ffff7600000000114f5007ff2fffff7fd000000116f2007ff6effff5ff000000110f10007f6ffff777f000000114f002000000820410000002004ff2eff7d73e000000022f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 60 63 0x31001084210042100000002006f33def7b5e8000000022f000000020010000000002007db7fde7e7f8000000022f007ed7fffff7e0000000015f110001d7ffffb7dc000000110f000002000000040000002007ed5fefff7d8000000022f000400102040800000001007bc7efdfb77c000000223f122007fe7fff7f7fa000000014f41003fe7ffffd3fe000000110f007fc7bf7773fe000000012f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 63 65 0x3111001ef7fffff5e0000000115f000010080044000000002005ee757efb1e0000000022f1007e77fffef7e0000000110f1211007f77fffef7f0000000110f5007f77ffffd7e0000000216f1000777fffff670000000116f007e77eaded770000000012f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 65 67 0x111007bf7fffaf780000000214f007bf7ddfef780000000012f111111111111111111111000df3fffff6c0000000310f110018318c1cc600000000015f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 67 70 0x80000020000000002000001000800000000001005f76fff7d400000000032f20067f7ffff7600000000115f11111002100421084000000001004ef7bded7200000000223f1004201290094000000002002572d2b96000000000025f10037f7fffbf000000000214f10067f7ffeff600000000110f0000000400020000000020076f7fbfff500000000124f120057f7effff700000000014f10021004200840000000010056f7bdef7300000000022f10077f7fffb7700000000214f10007f7fffbf600000000214f000400204102000000002002207080c400000000000000f047823400000000132f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,59),(2,35)] 0 70 71 0x12003ff7fbfbf000000000214f1001006001000000000001002ff1b9eff000000000022f = true := by decide +kernel
  have h18 : Free.Cover 36 ([(3,59),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app (h6.app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app ((Cheap.HC.of h12).app ((Cheap.HC.of h13).app ((Cheap.HC.of h14).app ((Cheap.HC.of h15).app ((Cheap.HC.of h16).app (Cheap.HC.of h17)))))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,59),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h18
  exact h18

theorem seed36_59 : checkOwnerSeed 36 59 = true :=
  Free.cover_seed r36 (by decide) top36_59

set_option maxHeartbeats 0 in
abbrev top36_60 : Free.Cover 36 (Cert.seedSt 36 60) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 0 29 0xeff7fff7ee000000110f0000008421004200000010000ef7bdef6ac000000323f00000200a0400400000020000edf75fb6ea000000025f10000008421004200000010000677bdef7b4000000323f100000084210042000000100006e7bdef7b4000000323f411200006bf7fff7f6000000310f100006ffdffb7f6000000011f11111111000008004000000000003000067ffbff5f6000000022f100000084210002000000100006f7bdef7b4000000023f500002dfffff7f2000000016f000042859850b2000000215f00000210042108000000200002def7bd6f2000000022f100000012014028000000000002fed7ea7d2000000121f111100000400008000000000200000affeb57fc000000025f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 29 32 0x10007edffeff77e000000012f10007eebffff77e000000110f1211110007effffff57e000000115f10002002040040800000020005ecc9bd9136000000025f10003e7fdfff7be000000115f0002008421000200000000001ef7bdcf7bc000000323f00008102040010000000000036efdfaf7ae000000324f0003e7fffcf7be000000016f2212121000084a5294252000000000006318c6318c000000123f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 32 36 0x3003fef7ffff3fa000000015f11000004200080000000002003feb5ffd63fe000000025f001fefeffff5fe000000014f5001feffdfff5fa000000010f40017efffeff5fe000000010f112000200902100480000001001def6bdeb5b4000000222f001fefffffd5fe000000210f1001feffffde5fe000000214f50007effffff55e000000216f300002ffffff5f6000000115f2001fefeded8574000000111f1112111000fef7ffff4fe000000110f000fade7f7b4fe000000015f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 36 39 0x14a5294a12940000001006b4ad6b5a56a000000023f111007feeffffd7fe000000110f11007fefffff97fe000000110f2002000040000800000002004fccf9fb973e000000025f22007fe7ff7fe7fe000000110f2007defff7fe77e000000016f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 39 45 0x2113006fefffef77fe000000015f2007f6bffed77fc000000015f33007aeffff7f7e0000000110f2111000008004000000000001001fe7ffb7f5fe000000022f220076afeed7f5da000000015f2007fcffffbf7fe000000015f000421084010840000001007bcef7bde77a000000023f2007fe7fffef7fe000000015f4007befffff5780000000210f4007defffff57c0000000210f1007fcffffb77fc000000014f007febffff77fe000000114f3007fefdfff77be000000010f2007fefefff77de000000010f112007febffdf77fe000000114f004200842000420000001003def7bde77bc000000022f222400400a0050028000000010039c1ce0e7072000000022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 45 51 0x22007f6ffbffd7fe000000012f2215007feff5fff7fa000000110f5000feffdfff6fa000000110f2002fefb5fff6be000000015f220077effefff7de000000015f212007befff7df7ee000000015f000421080210840000001007bcef7bde77a000000023f311007fe79fdff3fe000000314f3007febffdff77e000000215f311007fef9f9ff3fe000000314f311001fef9fdff1fe000000314f2007fe3ff9ff4fe000000012f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 51 55 0x294a1294a52800000010056a5ad6b52d6000000023f2007fefdffff3fe000000015f11112007fed6fffa5fe000000015f3003feff77ff000000000211f1007febf7fdf7fe000000214f3007fef77fff77e000000215f3007fefb7fdf7fe000000214f5007feff5fff7fa000000010f12007feff7dff77e000000215f2007feff7f5f7fe000000214f13007feff7fdb7fe000000214f0000048421024200000010001eb73def59c000000222f10000eff7fdf7ee000000214f500006ff7fff6f6000000114f100000ff7ffd7fc000000210f003feb3593b7c4000000111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 55 59 0x14a1294a52940000001006b4ad6b5a56a000000023f225007fed7ffff7fa000000116f13110003edffbff7be000000111f100000dffffb7fc000000114f003ded7bdef7bc000000113f23007feaffffd7fe000000115f2007feedffff5fe000000110f3007feeffffe7fc000000116f50001eefffff5de000000110f2007deadfffe7d6000000016f223007be77ffff7fe000000316f2007fef5ffff7be000000010f111210007ef7ffff77e000000015f4005f675beee37c000000015f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 59 62 0x20000002040810000000010077cfdfbf7600000000224f1000401084210840000000007bcef5bde778000000123f4007fcffefff77c000000012f11001fcffefff5fc000000112f0003cffffff7bc000000116f40067cfecfbf59c000000015f22215007fe5fffff7fa000000016f10008000040810200000010077e7dfbf76fc000000024f111112007fe7ffff77be000000115f2007fe7ffffb7be000000115f110007e7fffff77e000000015f44005ae0db5c136a000000015f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 62 66 0x400801000000001007defbff7f6c0000000021f007aeffffff780000000115f1112007eefffeff760000000115f000001000020000000002007a6eff4fd7e0000000025f3007f6f7ffff770000000215f112007f6fffdff770000000215f007f6ffffdf7f0000000214f1007f6ffffdb7f0000000214f100076ffffdf770000000214f007f6f7d9db770000000111f21111110002008421004000000010005af7bdef738000000323f005e8ffbd3f778000000015f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,60),(2,35)] 0 66 71 0x1003feffffdf000000000115f11005feffffdd400000000210f4005fefffff9400000000210f005feffdfdb400000000111f33006fefff7ff200000000112f130077efff7ff300000000112f311007bebfffff780000000010f111111007befffff7780000000116f10071e33e3e6780000000015f = true := by decide +kernel
  have h12 : Free.Cover 36 ([(3,60),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app (Cheap.HC.of h11))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,60),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h12
  exact h12

theorem seed36_60 : checkOwnerSeed 36 60 = true :=
  Free.cover_seed r36 (by decide) top36_60

set_option maxHeartbeats 0 in
abbrev top36_61 : Free.Cover 36 (Cert.seedSt 36 61) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 0 32 0x10007ddbffff77c000000110f1100008102000010000000100075efdfbf76c000000023f0007ddffabf77c000000012f10003defffff5bc000000010f110003defff7d7bc000000012f00008080040000000000200015f7ffbf7dc000000022f20000dfcffff7ec000000314f500005feffff7e4000000314f0000004002020000000020000df9ffdf5e4000000022f1111400004085030440000000200001f5abcb324000000024f100000feffff7f8000000314f11100001bfffff7e8000000310f00000010008080000000200000feb7f7768000000022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 32 34 0x11001ddffffbf5c0000000010f000200842100400000001001dcf7bdef5bc000000023f112001fdf7ffff5f8000000015f1111114000000000810000000002000dc62f64e5f8000000024f1000fdbfffdf6fc000000014f111000fdbfb5ff6fc000000012f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 34 37 0x401084200800000003007b9ef7bde778000000222f2007ddf7fffe7fc000000115f1222007f9f7dffe7b0000000012f30021084210800000000020016d7bdef7300000000122f1003fcfffffd3fc000000010f2003fdfbfffd3fc000000014f112003fd7fffbf3fc000000014f110003dfeffff3bc000000314f50000ddfffff3ec000000110f0000001040208000000020017cfa739d32c000000022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 37 42 0x10077dbfffdf700000000114f222300005bfffdf7f4000000114f0077dfbffdf6e4000000012f000400200000480000002007bdfdffef7b4000000022f10077dfffef7700000000214f22002108421004200000002005ed7bdef53dc000000122f40075dfefff57f8000000012f007ddfffffb7c0000000110f1007edf7fffb7e0000000114f000204001020400000002007ddbf7ef97bc000000023f007fdffffdb7fc000000110f007cdff7fdb7fc000000012f31007ddfbfffd7c0000000114f000080040000000000002005d5ffbffd7fc000000022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 42 51 0x2222220076ddfbf7e7dc000000014f22007f9ffdffe7fc000000012f007fdffefff7fc000000012f004010842100400000001003dcf7b5ef780000000022f2230007dfff7ff67c000000215f007dcfff7ff37c000000012f22007fd7ffbff5fc000000012f32000004000001000000002006fdbffdff4fc000000022f222003fddffeff77c000000012f331007fdefff7f5fc000000010f2007bdf7ff7f7fc000000110f1130003dffff7f77c000000110f0002108421000000000010001cf7bd6f7bc000000322f30000dfeff7f7ec000000314f000004080011000000002004fda33f7e62c000000022f001000800000200000002006fdf7ffbf7dc000000022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 51 56 0x2230077df7fffb700000000114f411007fdf7efff7fc000000012f1113003bdf7ffff3fc000000316f400169f3ebcf3f4000000014f23007fcfbfffd7fc000000114f230000dfaffff7ec000000314f0077cfbffdf7ec000000012f2124007bdfdefef7f4000000012f2004000200010000000002001fdfcfffe7fc000000025f212000401004210840000000000bdef7bde678000000122f004000200000000000002003edfd5ffb6fc000000022f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 56 58 0x221007dddfffff3c0000000110f41006fd9ffbff7fc000000111f000100000000400000001007eddff7ff7bc000000024f4006fddffbff7fc000000011f2007fddffeff7f4000000014f50007ddfffff778000000116f10003ddffbff7bc000000311f001dd9ff2ff73c000000012f23006fdeffdff7fc000000010f22007fdefffdf5fc000000110f410007deffff777c000000114f44005fdeffd5f51c000000012f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 58 60 0x1007f57fffbf7f0000000114f2007fd7f7fff7ec000000010f4005fd7ffbff7fc000000010f3006fd7ffdff7fc000000010f5007fd7ffffd7ec000000116f007fd7ffffe7fc000000110f000401084210840000000001bd6f7bde578000000222f5000fd7fffff6ec000000116f000800800000400000002007757779fc4bc000000022f0004010842100000000010073daf7bde700000000222f007f5bfffff7f0000000110f2007fdbf7fdf7fc000000114f004210840100400000002003dcb7bdef7bc000000022f41000fdb7ffff6fc000000010f0000dbfffff7ec000000310f00775bf7dfe6ec000000012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 60 64 0x1007e5ffffef7e0000000110f2007f5f7fffb7f0000000014f112007e5f7bfbd7f0000000012f2007f9f7fffb7f8000000014f100001fffff77f0000000110f000000020010000000002007f9f7dffe7f0000000022f1007fc7ffffd7fc000000110f0008002040810000000000077cfdebf76fc000000123f1000000108004000000002007fc7ee7bf3fc000000022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 64 67 0x10079dfffffb780000000210f2007bdfbfeff780000000214f20042108420000000000020039cf7bdef780000000022f007bdfffff7780000000116f0079df9ffe7780000000012f1007d5ffffbf7c0000000110f112002000000400000000002005d5fedfb77c0000000022f1007e5ffffdf7e0000000110f004200842100400000001003ccf7bdef7a0000000022f007edf7ffff7e0000000115f1007edfffff77e0000000115f1001edffffdf5e0000000110f000400080040400000002007a4f77ef35a0000000022f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 67 70 0x134001084210040000000002004f5bdef7b400000000022f005fdedef7f400000000012f10067dfffeff600000000214f1131006fdfffedf600000000214f0000008404000000000010067dd5af9f600000000022f10073dfffeff700000000214f200779ffffff600000000215f1110004010042100000000010073def7bde700000000222f0021084010840000000010056d7bdef7300000000022f0010004081020000000010067dfbf76f500000000223f110077dfffef7700000000110f10077dfffefe700000000110f10037dfffffb300000000210f0007dffffff600000000215f001088c0462200000000200631415b04000000000022f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,61),(2,35)] 0 70 71 0x2002fdff7fff000000000014f1000004000010000000001002402001000000000002001bd9f6efe000000000032f = true := by decide +kernel
  have h13 : Free.Cover 36 ([(3,61),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app (Cheap.HC.of h12)))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,61),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h13
  exact h13

theorem seed36_61 : checkOwnerSeed 36 61 = true :=
  Free.cover_seed r36 (by decide) top36_61

set_option maxHeartbeats 0 in
abbrev top36_62 : Free.Cover 36 (Cert.seedSt 36 62) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 0 31 0x10002bfdffff7a0000000110f100039bfffff7b8000000116f10003beffff77b8000000014f1100003fdffff7b0000000110f0002bafff7f7b0000000012f0000100421004000000020001af7bdef798000000022f110001bfefffe7d8000000110f0001bf7ffbe7d8000000012f100003fffdff7e0000000114f0000b7fffff7e8000000116f110000bfd7fff7e8000000110f100008421080200000000300003bdef7b5e8000000022f10000bdfffff5e8000000115f10000bfffdff7a8000000114f0000379ffdb5a8000000012f100001fffeff7f0000000014f11111111111111100000c6e3c13e0000000014f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 31 34 0x1f9ffffff5f8000000115f001faffffff5f8000000215f1001fb6fffff5f8000000110f1000fbffffff4f8000000115f001f87ffbff4f8000000012f1000bbffdfff680000000114f1000fbbfffdf6f8000000014f11000fbf7fffe6f8000000110f10003bffdfff6b8000000114f000bbbffdfe6b8000000012f110002040800204000000020005bbf7efd738000000023f110007bfbffff378000000110f10001bffefff758000000114f0007bcffefe358000000012f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 34 39 0x31007e9fffffb7e0000000110f11005ebff6ffb7f8000000012f21007fbebfffd7f8000000114f111007fafffff97f8000000110f007f3ef9ff97f8000000012f12007dbfdfffe7f8000000115f12007fb7fffbe7f8000000014f007fbdddfbe7f8000000012f1003fadfffff3f8000000110f1003fb9fffff3f8000000110f003fbdfffff3f8000000110f1110003bff7fff3b8000000114f10000bff7fff3e8000000114f2003fa9fe7ff3a0000000012f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 39 44 0x14005fbff7f6f400000000211f23007fbff7f7f7e8000000010f2005fbef7f7f7b8000000012f23007bb7fffbf780000000114f22112003b3efdbbf7e8000000014f23003f9ffffdf7f8000000115f12003fbfdffdf7f8000000115f30007bbfffdf778000000114f200779f9ffdf768000000012f1007bbff7fef780000000211f23007fbff7fef7e8000000010f000000080000200000000007fbff7eef7d8000000121f22007bbfd7eef5f0000000012f200080210842100000000100773def7b56f0000000222f2005fbfefff77f8000000014f007fbfffbf77f8000000110f007fbffffd77f8000000110f2007d3fefbd77b8000000012f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 44 53 0x2000408002040800000000007ba7efdfb778000000124f1005fafeff7f7f8000000015f30077bff7fef700000000211f23007fbbf7fff7e8000000110f3007fbff7eff7e8000000110f20076bbf7efb7f8000000012f212007f3dfbffd7f8000000012f2007fbffdffe7f8000000012f2007f9ffefff7f8000000012f122007fafff7ff3d8000000012f10008102000810000000020077afdfbf56f8000000123f001fbfffbff5f8000000215f007fb7ffbfd5f8000000012f2001084010842100000001006f3bded7b5e8000000022f3007fbfefdff7e8000000114f2007fbbcfdff6f8000000012f12000204080020400000000007dbaf7efd7b8000000124f2003fbfff6ff7f8000000010f11122007e9eff4f77a0000000015f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 53 59 0x1003fbbfffff3f8000000110f5000fbbfffff6d8000000115f00003bfffff7f0000000110f007fbbffdff2f0000000012f2000408002040800000001007bb5efdfb778000000023f30077bdffeff7f8000000010f3007fbdfffe77f8000000114f0000001084210800000000007bdef7bd670000000122f003fbdefef7778000000012f2110003beffff77b8000000114f005fbefff7f7b8000000012f223007fbf3fffb7f8000000114f22004fbf3ffbf7d8000000012f22007fbfbffdf778000000110f20077bfbffdf7e8000000012f2112007fbfdffdf7b8000000110f12003fbb5ffda7f8000000015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 59 64 0x11007f3ffffed7f0000000110f007f3ffbffd7f0000000012f001000408102000000002006b9fbf7ef580000000123f1007f97ffffb7f8000000110f1000401084210800000000007b9ef6bde778000000122f2007f9fffdfb7f8000000110f007f9fffffb7f8000000010f2007f9fffffd6f8000000115f00039ffffff7b8000000116f007b97fadf97b8000000012f1001020400102000000002006f8fbf7ef5f8000000023f10008021084210800000010037adef7bd2f0000000222f007fafef3ff3f8000000012f1007eb7fffbf7e0000000114f2007fb7bfffd7f8000000014f11001fb7fffbf5f8000000114f007eb7bfbff5f8000000012f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 64 67 0x7bbefffff780000000116f2007bbf7ffff680000000010f001084010842000000001006b3bdef7b580000000022f1007bbffffdf780000000116f007bbffffef780000000116f007bbfffffd780000000116f0003bffffff700000000016f007bbe5dfcd700000000012f20040108421000000000020035af7bdef700000000123f11111111007dbffffbf7c0000000010f11110001bfdffff780000000010f0035b9c36b5380000000014f1007ebfffffb7e0000000115f1007ebffffde7e0000000110f007ebff7ffa7e0000000012f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 67 68 0x1100002040810200000000200679fbf7ef400000000024f11111111100408002040000000000200373efdfbf700000000024f111111111110077bfffeff700000000010f11111110000021084210000000000077bdef7bc600000000223f1120007bffffff400000000215f50 = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,62),(2,35)] 0 68 71 0x11111131111000020001000000000001001f8f0fc78000000000025f2005fbfff7f7400000000210f2005fbfffcff400000000214f1000001000800000000001005fbeff677400000000022f2006fbf7fdff600000000214f2006fbfffdbf600000000214f1006fbf7ffaf600000000012f = true := by decide +kernel
  have h11 : Free.Cover 36 ([(3,62),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app (Cheap.HC.of h10)))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,62),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h11
  exact h11

theorem seed36_62 : checkOwnerSeed 36 62 = true :=
  Free.cover_seed r36 (by decide) top36_62

set_option maxHeartbeats 0 in
abbrev top36_63 : Free.Cover 36 (Cert.seedSt 36 63) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 0 32 0x100067fbffff760000000110f000421084210000000002000356f7bde770000000122f100077bbffff770000000110f100077dffbff770000000011f1200077bfffdf770000000014f000000000100400000002000671ffecf730000000022f1100036fffffd7b0000000010f1111200037efff7f7b0000000112f1100002284114200000000000024d296694b0000000225f00000180060140000000200017e7ff9f690000000022f2100000004400000000000200007fbbbdf7e0000000022f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 32 36 0x3f6ffffff3f0000000115f1003f6fff7ff3f0000000012f21001b7efffff580000000110f11001f77ffbff5f0000000012f11111111111400020021001080000000200115348a9a450000000025f2000f7fffbff6f0000000116f000210840100400000002000d6f7bdef6b0000000022f000f7ffffef6f0000000010f100007ffdfff6e0000000114f000f7bff9ef6e0000000012f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 36 37 0x1003f7fff7fe000000000010f1005f7fffbfe400000000010f1001425294a4200000000000635ad6b5a500000000123f1111111004210842100400000000003d6f73dee7b0000000323f11111111200057fffffe770000000115f200017fffffe7b0000000115f0004218210c100000000000004c00660030000000225f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 37 40 0x4010842100400000001003d6f7bde7780000000022f4142007f3fffdf77f0000000110f1007f7effff67f0000000114f007d5fef9f67f0000000012f31007d5fffffb7c0000000110f002008421084200000002005e77bdef33c0000000022f000040000100200000002007f3ff7feb7d0000000021f001000020000000000002002c7ff5ffb7f0000000022f11000400000100200000002007b7ff3fed7d0000000022f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 40 46 0x213007f7bffdff6f0000000112f112000201010080800000002007d1afecd7760000000025f2000000004000200000002007f5fffaff7d0000000025f1005f6ffff7f400000000114f1007b5ffff7f7f0000000110f005214a52142500000000002d6a5ad6b5a0000000122f300037feff7f7b0000000314f005f5efff7f7b0000000012f23007d77fffbf7c0000000114f212006d7f7febf7d0000000012f100777feffdf700000000111f213003e7ffffdf3f0000000110f200777faffdf3e0000000012f2007f3ffffef7f0000000110f1007f7fff7ef7f0000000110f3005f7ffffcf7f0000000115f007b3fdf7cf7f0000000012f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 46 55 0x112005f7fafffd7f0000000015f2001004010842100000000006f7bdef6b5e0000000122f007b7fdffef7f0000000012f2211112001f3feffff5f0000000015f4400573feb9ff5c0000000015f22007e7ff7ffb7f0000000012f2007f7ffbffd7f0000000012f22007b7ffdfff6f0000000015f23006f7ffeffd7f0000000016f007f5ffeffd7f0000000012f221122006f4fbf7ef5f0000000014f11112005f7f6fbfb7d0000000015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 55 59 0x422007f7bffff77d0000000115f000f7bfffff6f0000000310f007f7bff9f76f0000000012f22007f7df7fff7e0000000115f1100077dfffef770000000114f003f7df7eff770000000012f121007f7effbf77d0000000015f221100080210842140000000200773d6e7bd6b0000000023f112200593e7efdf3f0000000014f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 59 62 0x21100775fffaff700000000114f1007b5fffeff780000000114f11007f5fffedf7f0000000114f00335ffefdf7f0000000012f21141003f6dfffff3f0000000010f006f6ffb5ff3f0000000012f221007b77fffbf780000000114f1007f37fffbf7f0000000114f111112005f77ffbff7f0000000010f15007f77ffffb7e0000000116f1000f77fffbf6f0000000114f1000000000110200000002003326e69ea650000000024f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 62 66 0x1004001020400000000000003d7efdfb77c0000000223f000008004000000000002007d77efbf77c0000000022f007e3ffffff7e0000000115f2007e7ff7fff3e0000000215f111007e7ffffdf7e0000000010f2007e3ff6e5b7e0000000012f300773ffffff500000000115f2007f3fffbff7d0000000014f00000002809000000000200773ffd3f67f0000000022f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 66 67 0x114007b7fffffe780000000116f003b7ffffff380000000116f1001b7ffff7f580000000110f007b7fdffe6180000000012f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 67 68 0x1411100757ffffbf700000000010f111111111111200777bf7fff700000000310f11100777ffafff700000000015f1100000400000100000000100777bffdff600000000022f11111100777bffff7700000000310f11100777bffffe700000000310f11150 = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,63),(2,35)] 0 68 71 0x2003f3fffdff000000000014f4003f7ffffaf000000000210f000102001080000000001003e3dffeb7000000000022f1005f7ffffed400000000115f000001000800000000002005f7efff7d400000000022f1000004210842000000000006f7bdef3b400000000222f000200101000000000002006d7f6febf600000000022f = true := by decide +kernel
  have h13 : Free.Cover 36 ([(3,63),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app ((Cheap.HC.of h9).app ((Cheap.HC.of h10).app ((Cheap.HC.of h11).app (Cheap.HC.of h12)))))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,63),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h13
  exact h13

theorem seed36_63 : checkOwnerSeed 36 63 = true :=
  Free.cover_seed r36 (by decide) top36_63

set_option maxHeartbeats 0 in
abbrev top36_64 : Free.Cover 36 (Cert.seedSt 36 64) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,64),(2,35)] 0 0 33 0xe7ffffff6e0000000116f1000eef7ffff6e0000000110f2111000e6ff7cdf6e0000000015f0006effffff760000000115f10006ffbbfff760000000014f20000010000200000000020006fef7ffd660000000024f1120006dfffffb760000000010f0006fffffff360000000215f0000a285142020000000100064d32699340000000022f11120002fbffdff7a0000000310f10002ffb5dff6a0000000015f00001084210040000000000006f7bdef780000000323f11111100007e7eefc7c0000000015f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,64),(2,35)] 0 33 37 0x2007ef7efffe7e0000000110f006200000300000000001001cffeffce7e0000000026f25003cf7fffff3e0000000116f5003cff7ffff3e0000000116f50000fffffff3a0000000116f000000208800000000001003e775f77f3a0000000026f000efffffff400000000315f0016fffffff500000000116f1110002fffffff5a0000000315f0000fffffff5c0000000116f0006ffecfff580000000015f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,64),(2,35)] 0 37 39 0x2130076ffbfefb7e0000000016f30076ffffffd700000000215f007cffffffd7c0000000215f007e7fffffd7e0000000215f007edfffffd7e0000000215f002000421084200000001005ef7bdef53c0000000222f007eff7fffd7e0000000215f2007effdfffd3e0000000014f1111007efffffdd7e0000000210f0000421084010000000020006bdef7bd660000000122f10000fffffdd7c0000000210f00545758f9d740000000111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,64),(2,35)] 0 39 43 0x2008421084200000000005ef7bdeb73c0000000123f0076fffffdf700000000110f121110076cffef9f7c0000000015f223005eeffffef7e0000000115f2007eff7ffee7e0000000014f121003cef7bdef7a0000000013f30066ffffff7700000000115f3007affffff5780000000015f002008421004200000000005e77bdef73c0000000123f411111111002008421004200000000005ef7bdef53c0000000123f2007278be4f17c0000000015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,64),(2,35)] 0 43 56 0x6000000300000000001001eff7ffcf7e0000000026f007effbffff7e0000000015f1007effeffff7e0000000016f23007eeff7ffb7e0000000112f000204001020400000000007cf3f7efd7a0000000124f13007efff7fdb7e0000000112f11000004002000000000001000efbf7dff6e0000000022f003ee6f7fcd6e0000000015f002000000000800000002005efffbfff760000000025f110008421004210000000010076bdef7bd6e0000000023f000421080210800000001007adef7bde760000000023f2006effffdff7e0000000010f20076ffffeff7e0000000010f002008421084200000000005ef5bde773c0000000222f007effbff7f7e0000000014f1007effffd7f7e0000000215f11007efffff5e7e0000000210f3003ebffff7f3e0000000114f30006bffff7f760000000114f007efd9fd3e360000000111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,64),(2,35)] 0 56 62 0x76dffffff700000000215f000400102040800000001007ad7efdfb760000000023f1111007edffffdf7e0000000010f007edfffffb7e0000000215f1001edfeffff5e0000000014f0024012009004000000010052d696b4b5a0000000022f21111000040000800000000002007caeffb5d7e0000000025f3005ef7ffbff400000000112f11000000004002000000000007ef7ffaff5e0000000122f007ef7ffff77e0000000215f310000f7ffffe7c0000000110f005ef7bdef73c0000000113f007efbfffff7e0000000010f123007edeffffd7e0000000114f2223007efeffffc7e0000000114f2007adef7bde760000000013f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,64),(2,35)] 0 62 67 0x21084210800000001007adef7bde700000000023f1005cfffffbf400000000110f1002000000800400000001005cfefff7f780000000022f2007cfffbfbf7c0000000110f21000081040004000000001007c7efbffd3c0000000022f1005cfcfbbf9740000000015f000002040810200000000007e7dfbf7e7c0000000124f3007ebfbfff77e0000000110f12007ebff7f7f7e0000000115f112007ebfa6bff5e0000000016f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,64),(2,35)] 0 67 71 0x11000210000210000000001003caefffde000000000026f1111111001eefb3ddf400000000015f10066ffffdff600000000110f111110066fdbcffb600000000015f00767ffffff700000000215f0076dffffff700000000215f20076f7ffdff700000000214f0076ff7ffff700000000215f0020084214840000000000056f79deb7300000000222f11110076ffffffd700000000215f00765759ebd700000000111f = true := by decide +kernel
  have h9 : Free.Cover 36 ([(3,64),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app (Cheap.HC.of h8)))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,64),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h9
  exact h9

theorem seed36_64 : checkOwnerSeed 36 64 = true :=
  Free.cover_seed r36 (by decide) top36_64

set_option maxHeartbeats 0 in
abbrev top36_65 : Free.Cover 36 (Cert.seedSt 36 65) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,65),(2,35)] 0 0 34 0x1084210840000000001000d7bdef7b5c0000000023f21000dfff5fff6c0000000115f1000dff7ffdf6c0000000110f000ddffdfdf6c0000000016f100057fbffff740000000110f0005bffffff740000000116f1120005ffb7fff740000000110f1120005fdffeff740000000012f1110005ffefff7740000000012f10005ffbffff640000000110f00000020000400000000200052bd2e57240000000025f110000000400008000000020001fff9bff700000000025f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,65),(2,35)] 0 34 38 0x111112003dfffffdd7c0000000015f2006deefdbdd780000000015f1111007dfffbffe7c0000000115f120000002000040000000020059ff1b7fe340000000025f1003d7ffffff3c0000000116f3003df7fffff380000000015f1111000001200020000000002002d76ddeed380000000025f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,65),(2,35)] 0 38 39 0x10842100000000001003def7bdeb000000000023f150055ffffffb700000000116f0079ffffffb780000000316f007cffffffb7c0000000015f1007ddfffffb7c0000000010f1001084210802000000003006d73def7b5c0000000123f111111111111111111001084210802000000000002d7bdef7b1c0000000123f2230000ffffffb780000000315f00204084081080000000215f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,65),(2,35)] 0 39 43 0x21007dfffffbb7c0000000110f007dddfffbb7c0000000015f1000080000000400000001007d7feffdf780000000021f211007df7effef5c0000000015f000010842100000000001003def7bde7000000000023f0079ffffff7780000000016f1007d7fefff77c0000000112f002108421004000000000005cb7bdef73c0000000123f1007ddffbff77c0000000111f1007df7efff77c0000000112f11002108421004000000000005cf7b5ef73c0000000123f1113007dffbff776c0000000011f0008421080210000000030075bdef7b56c0000000023f11001dffefff75c0000000112f1000001000020000000002003912e76254c0000000025f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,65),(2,35)] 0 43 55 0x13007dffbfffd740000000110f007dfebfffd7c0000000015f2007dffdffff3c0000000015f120004210042100000000000059def7bde400000000123f0004210042100000000030071def7bde700000000123f1111230005eff7fff740000000015f0015fdf2ffb640000000015f11004008000020000000001003df7feffd7c0000000021f3007defff7ff740000000015f2007defff7ff3c0000000012f22007df7ffbff5c0000000012f1212000004000080000000002006cfbfddf7780000000025f1007c7fffeff7c0000000115f130075fff7eff7c0000000110f007cffb7eff7c0000000016f000000080040000000001007cfff7f7b7c0000000022f001004210042000000003006d7bdef7b5c0000000123f211001084210042000000000006d7bdee7b5c0000000123f000000400001000000000007dffbff7d6c0000000121f007c3effc7d7c0000000015f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,65),(2,35)] 0 55 61 0x121007deffdffb7c0000000111f007dedfffdb7c0000000015f1003df7fffbf000000000210f1005df7ffbff400000000214f1007dd7ffbff7c0000000214f2007de7fffdf7c0000000014f12007df7dffff780000000010f12222007df3f7efd780000000213f000102000810000000002007cf5fbf7e7c0000000023f002100401084000000002005cf7bdef73c0000000022f11002100421084000000000005cf7bde773c0000000122f007df7fffbf7c0000000210f1007df7fffaf7c0000000210f007df7ffffe7c0000000215f000100421084000000002001cf7bdef71c0000000122f000100421084000000000000cf7bdef72c0000000122f0000004042020000000020001f7bfbdf580000000121f001dc780b2e480000000111f11007dfbffff77c0000000014f2007dfbefdf76c0000000012f2007dfdfffff3c0000000010f0008000020040000000000015feffdff1c0000000120f007dfefffff5c0000000010f112007dfb7fff67c0000000015f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,65),(2,35)] 0 61 64 0x3006d7ffffff200000000115f3007c7ffffff3c0000000115f11007d77fffef7c0000000110f00080000200400000000100757effdff3c0000000021f1111111111006c563dcac780000000015f1000004001020400000001007dbbf7efd780000000024f1001dbffff7f5c0000000115f007dbfe7fff5c0000000016f25007d5ffffff780000000116f11113003ddffffdf7c0000000015f30005dffffff640000000115f005d4ffbe9f740000000015f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,65),(2,35)] 0 64 67 0x2001000000000000071ffdffef700000000122f0078fffffff780000000116f1210020000400008000000020050fffa5ff700000000025f111121001cfffffdf5c0000000110f0000fffffff780000000315f006cffed9ff580000000015f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,65),(2,35)] 0 67 71 0x8010020000000001003df7feffd000000000021f0059fffffff400000000016f12005d7ffffff000000000015f1111005dfbffdff400000000012f100587fbb4ff400000000015f1006dfdffbff600000000111f1006dfffdeff600000000115f2006dfdffef7600000000016f1110075ff7ffbf700000000210f110075ffffbff700000000014f20074ffffdff700000000014f100401084a1000000000000035ef7b56f700000000222f10075ffbffdf700000000011f10075ffefff7700000000211f10075fffffbd700000000210f0075ffffffe700000000215f10035fffffbf300000000210f10015fffffbf500000000210f10005fff7fff600000000014f0075f93e854000000000111f = true := by decide +kernel
  have h10 : Free.Cover 36 ([(3,65),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app ((Cheap.HC.of h7).app ((Cheap.HC.of h8).app (Cheap.HC.of h9))))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,65),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h10
  exact h10

theorem seed36_65 : checkOwnerSeed 36 65 = true :=
  Free.cover_seed r36 (by decide) top36_65

set_option maxHeartbeats 0 in
abbrev top36_66 : Free.Cover 36 (Cert.seedSt 36 66) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,66),(2,35)] 0 0 34 0x19fffffff580000000216f2001bfdfffff580000000216f001bfefffff580000000010f1001bffeffff580000000014f11001bfffff7f580000000216f1001bf7fffef580000000014f001bffffff7580000000216f0003fffffff500000000216f0001000800400000000010018f4c7a63500000000022f000bbffffff680000000316f1000021004210800000001000bdef7bde600000000023f2000b7ffdfff680000000116f11000bbfe5f7f480000000015f11111110002000040000000000020000edfb9db700000000025f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,66),(2,35)] 0 34 39 0x21007b7dffffb780000000115f001084210802000000002006b7bdee7b580000000123f1007bdffffbb780000000110f1003bfdffffb380000000115f00737fffebb380000000016f11007b7ffbffd780000000012f111002108420084000000003005af7bdef5380000000023f007bffffffc780000000316f007a7e7fcfc780000000015f2007bdfffffe680000000015f22122007bdef7bde700000000113f0039fffffff380000000116f1003bffdffdf380000000115f20039ffffffe380000000116f00008008000000000000100397ff7fde380000000026f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,66),(2,35)] 0 39 47 0x2005bffffbff780000000010f0042108401000000000010039ef7bdef780000000023f11004002000000800000001003bfddfeef700000000022f000008102040800000000007bf7efd7b700000000124f21006bff7ffbf780000000012f211007beefffdd780000000015f121002000040000800000002005af7fbdef700000000025f007bfbffff7780000000014f2007bff7fff7680000000010f007bffff7f7780000000014f112007bffff7b7780000000214f007bfffffe7780000000216f007bffffff5780000000215f000108421004000000002001af7bdef7180000000122f000bffffff7680000000216f007bfb7f2a5480000000111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,66),(2,35)] 0 47 58 0x8401084210000000010073bdef7bd680000000023f004000000a00000000001003bfefff5f780000000026f10073ff7ffff600000000110f120020000400008000000020053ff7affe700000000025f0002000008010000000000001ffbff7f600000000120f007bffbffff700000000010f12007bffeffff580000000015f30073fff77ff700000000214f3007bbff77ff780000000214f2007bff77fff680000000010f13007b7ff7eff780000000014f3001bfff77ff580000000214f0060042004000000000000013bb17ebf580000000121f122007bbffdffe780000000012f20073fffefff780000000015f002000040000800000002005bfffb7ff700000000025f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,66),(2,35)] 0 58 63 0x211121000bbf7ffff680000000010f000000100002000000002003b3fe7e7f480000000025f2007bdffffff680000000016f30073efffffd700000000110f1007bcffefff780000000012f1112001beffffff580000000316f0073cfeef9f580000000015f0079f7fffff780000000316f11112110000040000800000000020079f2df3e5380000000025f23007b7bff7ff780000000214f1123007bfbff7fb780000000214f2006b7bdef7b580000000013f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,66),(2,35)] 0 63 67 0x100797ffffbf780000000110f111110040108421000000000000039ef7bd6f780000000123f10039fffffff380000000316f00792fdfa5f380000000015f10072fffffdf700000000110f11110072bffed7f780000000015f1007b3ffffef780000000110f1007b7dfffef780000000110f2007b7ffbffd780000000012f11001b7fffeff580000000115f003104088184000000001004a39f33e7180000000026f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,66),(2,35)] 0 67 71 0x21084210000000000003bdef7bde000000000123f005afffffff400000000015f1005bf7fbfff400000000114f1005bffbf7ff400000000014f12005b7fffeff400000000014f1005bffff7f7400000000214f1001bfffbfff000000000114f005af7bdef7000000000013f2004bffffbff600000000010f000084210842000000000006b7bdee7b400000000123f000000808080000000001006bff7f2f7600000000026f10071ffff7ff700000000214f100737ffff7f700000000210f10073dfff7ff700000000214f20073fdff7ff700000000214f0000080001100000000020073f77ffee700000000024f20073ffeffff500000000014f20073fff77ff700000000214f1200737fffeff700000000014f10073fffff77700000000210f0000230842110000000000013dcf7bde400000000222f00715d67af7500000000111f = true := by decide +kernel
  have h8 : Free.Cover 36 ([(3,66),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app (Cheap.HC.of h7))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,66),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h8
  exact h8

theorem seed36_66 : checkOwnerSeed 36 66 = true :=
  Free.cover_seed r36 (by decide) top36_66

set_option maxHeartbeats 0 in
abbrev top36_67 : Free.Cover 36 (Cert.seedSt 36 67) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,67),(2,35)] 0 0 37 0x110076f7ffffe700000000110f111110077fffffee700000000116f10066f76ddee500000000015f10033fffff7f300000000010f211220036fffffdf300000000010f10037fdfffef300000000110f0033ef9f7cf300000000012f110017f7ffbff500000000012f11110017e7eefcf500000000015f121200077ffdfff600000000116f0000080001000000000020007f7b1fef600000000025f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,67),(2,35)] 0 37 40 0x21084210040000000000052f7bdef7300000000123f10075ffefff7700000000112f00000004002000000000100777ffbff5700000000022f11111111110077ffbffd7700000000012f110071693e2d2700000000015f121120077dfefffb700000000110f10077ffffffa700000000115f0017ffffffb500000000115f0076fd2fdfa500000000015f20077bfffffd500000000015f10077fcffffd700000000114f120037ffff7fd700000000010f110007feffffd600000000114f0077bdef7bd600000000013f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,67),(2,35)] 0 40 54 0x220073ffdffef700000000012f120077fbf7fff700000000010f1130077bff7fe7700000000111f0000400001000000000000007bff7fef600000000121f0037fbb7ff7600000000015f12110077fefdfbe700000000115f0077bffdffe700000000012f120073ffff7ff700000000015f20075ffffbff700000000015f20076ffffdff700000000015f0077ffffeff700000000010f20004010842100000000010073def7b5e700000000023f1110004210842000000000010073def7b5e700000000023f10017fefff7f500000000112f0054000a800100000000200239f6573e400000000025f210067ff7ffbf700000000012f0076fffffdf700000000015f0076fffffdf700000000010f210076f7fffef700000000115f10077ffbffef700000000015f20077f7effef700000000115f130077f7ffbef700000000115f0004081000400000000010073f7efdeb700000000024f0056feab9ef700000000016f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,67),(2,35)] 0 54 63 0x21220073bffff7f700000000010f20057befdf7e700000000012f10077dffefff700000000012f20077efffffd700000000010f0040108421000000000010035e77bdef700000000023f11120075d7ffbaf700000000015f20077bbffff7700000000115f0077ebfffff700000000110f10077fbfffbf700000000110f10017fbffff7500000000115f0077abdffbf500000000016f220037fdffeff700000000012f122311130035ef7bdef700000000112f130077fd7ffff600000000110f130077ff7fdfe700000000114f20077ff7feff600000000110f230037ff7fff7700000000016f0007ff7ffff600000000110f0025f96fcb7600000000012f1 = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,67),(2,35)] 0 63 66 0x11110015fffffbf500000000110f0000200004000000000020075dfeebbf500000000025f10076ff7ffdf700000000110f20076fff7ffb700000000112f10004210802100000000010072def7bde700000000023f0076ffffdff700000000115f10076fffff5f700000000110f0076ff7597f700000000016f111111111111100001000020000000000200764caec99500000000025f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,67),(2,35)] 0 66 71 0x10033fff7fff000000000115f00008400008000000000100377bffef7000000000025f210037fff7ffd000000000115f0033ffffedd000000000016f10017ffffbff000000000110f1111110057ffffbf7400000000110f0017bbf3f77400000000015f10065ffffdff600000000110f11110065ffbcbff600000000015f11110073fffff7f700000000110f10073ffbffdf700000000012f10000080101000000000020073a6fe74d700000000025f = true := by decide +kernel
  have h7 : Free.Cover 36 ([(3,67),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app (Cheap.HC.of h6)))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,67),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h7
  exact h7

theorem seed36_67 : checkOwnerSeed 36 67 = true :=
  Free.cover_seed r36 (by decide) top36_67

set_option maxHeartbeats 0 in
abbrev top36_68 : Free.Cover 36 (Cert.seedSt 36 68) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,68),(2,35)] 0 0 39 0x2000100040810000000001006efdfbf7a600000000024f2004fffdfffb600000000116f10067fddbffb600000000016f1006fbfffffd600000000116f1111111006b9aff735600000000015f1111110069ff7d3fe600000000015f002108421080000000001000ef7bdef7200000000023f112000dffffbff400000000014f000ffdfebff400000000111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,68),(2,35)] 0 39 44 0x6bfffff7f600000000110f21111113006bfffff7b600000000110f1000008000100000000002006b959f72b200000000025f2006dfffffbf600000000010f1006f7ffdfdf600000000214f112006fdffefdf600000000012f2006ffffff5d600000000216f1006ffffdfdb600000000214f3006f7bdef5b400000000113f004210842000000000001002def7bdef600000000023f002fffffff7000000000116f0067ffffff7600000000215f000021084210000000001006bdef7bd6600000000023f11111111006ffffff77600000000115f1006fffffff6600000000215f20023ba66774400000000015f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,68),(2,35)] 0 44 61 0x13006bf7fffef600000000114f1006f77fdfff600000000214f3006fb7ffff7600000000215f110008100040800000000010067e7dfbf7600000000023f12006ff7f5fff600000000214f112006ff7ffdef600000000114f2006ff7fff6f600000000114f3006ff7fffee600000000114f006b358397e600000000111f006ffbfffff600000000010f22002ffdffeff600000000012f21006ffebff7f600000000115f004ffefff7f600000000012f2006fff7fffe600000000015f12006fffdffff200000000015f2000040000800000000002006fbfeff7f400000000025f2111006ff7b6fff600000000115f1000100000040000000000006efff7fdb600000000122f3004ffff7fef600000000015f002fe7b7fcf600000000015f1006ffffdfff600000000015f13002fffff7fe600000000110f002004000000000000001004ffbff7fe600000000021f22006ff7ffbff400000000012f006fffffdff600000000010f4006f7fffeff600000000015f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,68),(2,35)] 0 61 66 0x10069ffffbff600000000115f1006cffffbff600000000115f2006dff7ffff200000000116f1004010842100000000000002def79def600000000123f0008102000800000000010065efdfbf7600000000024f1006dffffbfd600000000115f20068ff6dbfc600000000016f2006efeffdff600000000115f2006effff7ff400000000116f0008102000800000000010066efdfbf7600000000024f006efeff3ff600000000016f1006b7ffffef600000000110f006e7ffffff600000000015f1112002f7fff7ff600000000010f111006f7f7ffbf600000000012f11006a5ddf4bb200000000015f111000000120002000000002006bbfed77f400000000025f1006fdffefff600000000012f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,68),(2,35)] 0 66 71 0x111002ff7ffbff000000000012f1211000020408000000000001002fdfbf7ef000000000024f002fffffff7000000000116f002bd3f77a7000000000015f1004ff7ffbff400000000012f2004ffbffdff400000000012f11000400200000000000001004bffdffef400000000022f004fffffff7400000000015f1004fefffffd400000000010f004ff2fbfe5400000000015f10047ffffdff400000000210f1120065ffffbff600000000014f0047fdfebff600000000111f10069fffffbf600000000010f006bffeffff600000000116f1110069ffef3ff400000000015f = true := by decide +kernel
  have h6 : Free.Cover 36 ([(3,68),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,68),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed36_68 : checkOwnerSeed 36 68 = true :=
  Free.cover_seed r36 (by decide) top36_68

set_option maxHeartbeats 0 in
abbrev top36_69 : Free.Cover 36 (Cert.seedSt 36 69) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,69),(2,35)] 0 0 39 0x1005efffffdb400000000010f4005ffff7ffb400000000116f1005fdfffefb400000000014f005eeff7efb400000000012f1005f7ffffed400000000010f14005f7ffbdfd400000000012f30053ffffffe400000000116f1005ebfffffe400000000315f111005fdfffefe400000000014f1005ff7ffffc400000000110f005bbfbdefc400000000012f2001fdfffeff000000000014f000a4294a5200000000020015ad6b5ad000000000022f2001effff7ff000000000014f1001fcfff7df000000000012f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,69),(2,35)] 0 39 44 0x1005ffefff7f400000000012f1001fffff7bf000000000010f111111111000048002000000000002001fa58fd2c400000000025f0008004000000000000020057ffbffdf400000000022f004400200000000000002001bffdffef400000000022f1004fffffff7400000000115f10057ffefff7400000000314f41111111111005ffefff77400000000012f3000fffffff7000000000115f0005af0b377000000000014f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,69),(2,35)] 0 44 59 0x112005dfbfefdf400000000015f230057fdfffff000000000110f20017fdffeff400000000012f2005ffefff7f400000000012f001000000400000000002004fff7ffbf400000000022f21005dffbff7f400000000011f22005bffdffef400000000012f22005dffefff7400000000012f41005efff7fdf400000000010f3005fffe7ffb400000000314f001efff7ffb400000000012f22005f7ffbffd400000000012f211005bdffdeff400000000015f2005fdffefff400000000012f22005fefff7ff000000000012f211005f3fff9ff400000000015f12005fbf7fdff400000000114f005ffb7fdff400000000012f004002000000000000002001ffdffeff400000000022f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,69),(2,35)] 0 59 65 0x1005afffffff400000000115f11111005effffff7400000000115f1000010400820000000002001aee8d774400000000025f2005f7ff7bff400000000114f11005f7fffb7f400000000114f1005f7fffbfd400000000114f005f7ff3f7d400000000012f112005fbefdffe400000000012f1111111005fcd7fe6b400000000015f111005eefff77f400000000015f3005ef7fffbf400000000114f111005ff7fffaf400000000215f005ef7bfbbf400000000012f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,69),(2,35)] 0 65 67 0x12005bfdfffff000000000010f11005bffffffd400000000116f005bdddffed400000000012f1005dfffefef400000000114f000000100080000000002005dffeffe7400000000022f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,69),(2,35)] 0 67 70 0x12004fff7ffbf400000000012f1110053fffff7f400000000010f111111111111110004210042100000000030053def7bde400000000023f1111120047ffffdff400000000010f10057f7ffeff400000000015f10000421080200000000030057bdef7bd400000000023f1110057bfffff7400000000010f0057ffffffb400000000016f10004210842000000000030053def7bde400000000023f150 = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 6 [(3,69),(2,35)] 0 70 71 0x111000002001000000000002001ff57beff000000000022f = true := by decide +kernel
  have h8 : Free.Cover 36 ([(3,69),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app ((Cheap.HC.of h5).app ((Cheap.HC.of h6).app (Cheap.HC.of h7))))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 6) (st := [(3,69),(2,35)]) (q := 19) (rest := [23,11,13,5,7,17,29,31]) rfl)
  rw [Free.seed_map] at h8
  exact h8

theorem seed36_69 : checkOwnerSeed 36 69 = true :=
  Free.cover_seed r36 (by decide) top36_69

set_option maxHeartbeats 0 in
abbrev top36_70 : Free.Cover 36 (Cert.seedSt 36 70) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,70),(2,35)] 0 0 39 0x108421080000000000000277bdef7b000000000123f003effffffb000000000015f003fdfffffb000000000110f111111003fdfffff3000000000110f0036d9fedb3000000000015f111111003ff7ffbfd000000000012f1002001000000000000001001ffefff7d000000000022f100080201004000000000200352cfea59000000000025f002008421080000000001001ef7bdef6000000000023f1003f77ffffe000000000110f1121111003e7c7fcf8000000000015f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,70),(2,35)] 0 39 43 0x8421080200000000010037bdef7bd000000000023f121003fcffff9f000000000015f00000a0500b0000000000003ff5fafe4000000000121f1002108421000000000000001e77bdef7000000000123f11003fb7ffff7000000000110f1111111003fbffffe7000000000110f3003bffffff5000000000015f001f52ebea5000000000015f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,70),(2,35)] 0 43 51 0x122003fbffdffe000000000012f1003ffbfefff000000000016f121002bfffd7ff000000000015f1211003efbffdf7000000000015f2003f7fffeff000000000015f1002001000000000000000000ffefff7f000000000122f1111002001000000000000000001fbefff7f000000000122f111110008000002000000000010037ffbff5f000000000022f11000204001020000000001003dfbf7e7d000000000024f11111111113003dfffff7e000000000015f0008060100c000000000215f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,70),(2,35)] 0 51 66 0x2003dffffffe000000000016f003efffffff000000000016f1121003f7ffff6f000000000110f1003f1fffe3f000000000015f12003fbffdffe000000000012f000210842100000000001003dcf7bdeb000000000222f003fdfffffb000000000010f2003feffffdf000000000015f1112003ff7fefef000000000114f113003ff7fffeb000000000114f4000210042100000000001003de77bded000000000222f003fb7daaf9000000000111f2003ffbffdff000000000012f11002ffafffff000000000115f12002ffefdffd000000000015f000400001000000000001003bff7feff000000000021f003fffbffff000000000015f11003bfff7fff000000000016f3003ffbf7dff000000000012f111003bfbd77f7000000000015f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,70),(2,35)] 0 66 71 0x12001fff7fffb000000000116f111000108421080000000000001ef7bde77000000000123f1001fffffbfe000000000110f001fbf4bf7e000000000015f1002dfffffbf000000000010f2002ffdffbff000000000011f1411000084210800000000003002f7bdef7b000000000123f1002dfcf5bf9000000000015f10037f7f7fff000000000214f1110037fff7ffd000000000214f0037f7faffd000000000111f21003bfff7fff000000000116f12200084210842000000000100339ce739c000000000023f = true := by decide +kernel
  have h6 : Free.Cover 36 ([(3,70),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h1).app ((Cheap.HC.of h2).app ((Cheap.HC.of h3).app ((Cheap.HC.of h4).app (Cheap.HC.of h5))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,70),(2,35)]) (q := 17) (rest := [23,11,13,5,7,19,29,31]) rfl)
  rw [Free.seed_map] at h6
  exact h6

theorem seed36_70 : checkOwnerSeed 36 70 = true :=
  Free.cover_seed r36 (by decide) top36_70

end A325480Modular

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H4 := by
  intro i hi hlo
  interval_cases i
  · exact A325480Modular.seed36_46
  · exact A325480Modular.seed36_47
  · exact A325480Modular.seed36_48
  · exact A325480Modular.seed36_49
  · exact A325480Modular.seed36_50
  · exact A325480Modular.seed36_51
  · exact A325480Modular.seed36_52
  · exact A325480Modular.seed36_53
  · exact A325480Modular.seed36_54
  · exact A325480Modular.seed36_55
  · exact A325480Modular.seed36_56
  · exact A325480Modular.seed36_57
  · exact A325480Modular.seed36_58
  · exact A325480Modular.seed36_59
  · exact A325480Modular.seed36_60
  · exact A325480Modular.seed36_61
  · exact A325480Modular.seed36_62
  · exact A325480Modular.seed36_63
  · exact A325480Modular.seed36_64
  · exact A325480Modular.seed36_65
  · exact A325480Modular.seed36_66
  · exact A325480Modular.seed36_67
  · exact A325480Modular.seed36_68
  · exact A325480Modular.seed36_69
  · exact A325480Modular.seed36_70
